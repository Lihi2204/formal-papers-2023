module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03817.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Semigroup Aperiodicity, Pure LTL Combinators, and Block Decomposition

This internal helper module provides the semigroup and pure-future LTL building blocks used to
prove Wilke's Theorem (`Wilke.lean`):

- `spow`, `IsAperiodicSemigroup`, `evalSemigroup`: semigroup powers, aperiodicity, and word
  evaluation.
- `RightIdeal`: the right ideal `s * S` of a semigroup `S` as a subsemigroup.
- `LTLMon.IsPure`, `LTLMon.bigOr`, `LTLMon.bigAnd`, `LTLMon.eventually`, `LTLMon.always`,
  `LTLMon.isLast`, `LTLMon.mapLetters`, and suffix invariance `LTLMon.IsPure.sat_drop`.
- `filterNeA` / `skipA`, `prefixBeforeA` / `relBeforeA`, and `longStarts` / `blockVal` /
  `longBlocks_evalSemigroup` for Wilke's two inductive cases.

All declarations live inside `namespace Papers.arxiv_2310_03817`.
-/

public section

namespace Papers.arxiv_2310_03817

/-! ### 1. Positive Semigroup Powers, Aperiodicity, Right Ideals, and Word Evaluation -/

/-- Positive semigroup power `spow x k = x ^ (k + 1)`. -/
def spow {S : Type*} [Semigroup S] (x : S) : ℕ → S
  | 0 => x
  | n + 1 => spow x n * x

theorem spow_zero {S : Type*} [Semigroup S] (x : S) : spow x 0 = x := by rfl

theorem spow_succ {S : Type*} [Semigroup S] (x : S) (n : ℕ) :
    spow x (n + 1) = spow x n * x := by rfl

theorem mul_spow {S : Type*} [Semigroup S] (x : S) (n : ℕ) :
    x * spow x n = spow x (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spow_succ, spow_succ, ← mul_assoc, ih]

theorem spow_add {S : Type*} [Semigroup S] (x : S) (m n : ℕ) :
    spow x m * spow x n = spow x (m + n + 1) := by
  induction n with
  | zero => simp [spow_zero, spow_succ]
  | succ n ih =>
    rw [spow_succ, ← mul_assoc, ih, ← spow_succ]
    exact congrArg (spow x) (by omega)

/-- A semigroup `S` is aperiodic if there exists `ω : ℕ` such that `x ^ (ω + 2) = x ^ (ω + 1)`
for every `x : S`. -/
def IsAperiodicSemigroup (S : Type*) [Semigroup S] : Prop :=
  ∃ ω : ℕ, ∀ x : S, spow x (ω + 1) = spow x ω

theorem isAperiodicSemigroup_iff {S : Type*} [Semigroup S] :
    IsAperiodicSemigroup S ↔ ∃ ω : ℕ, ∀ x : S, spow x (ω + 1) = spow x ω :=
  Iff.rfl

theorem spow_eq_of_ge {S : Type*} [Semigroup S] {ω : ℕ}
    (hω : ∀ x : S, spow x (ω + 1) = spow x ω) (x : S) {k : ℕ} (hk : ω ≤ k) :
    spow x k = spow x ω := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih =>
    change spow x ((ω + d) + 1) = spow x ω
    rw [spow_succ x (ω + d), ih (Nat.le_add_right ω d), ← spow_succ x ω, hω x]

/-- The right ideal `s * S` of a semigroup `S` as a standalone carrier. -/
@[ext]
structure RightIdeal (S : Type*) [Semigroup S] (s : S) where
  /-- The underlying element of `S`. -/
  val : S
  /-- Witness that `val = s * x` for some `x : S`. -/
  mem : ∃ x : S, s * x = val

instance instSemigroupRightIdeal {S : Type*} [Semigroup S] (s : S) :
    Semigroup (RightIdeal S s) where
  mul y₁ y₂ :=
    ⟨y₁.val * y₂.val, by
      obtain ⟨x₁, hx₁⟩ := y₁.mem
      exact ⟨x₁ * y₂.val, by rw [← mul_assoc, hx₁]⟩⟩
  mul_assoc x y z := RightIdeal.ext (mul_assoc x.val y.val z.val)

theorem RightIdeal.mul_val {S : Type*} [Semigroup S] {s : S} (x y : RightIdeal S s) :
    (x * y).val = x.val * y.val := by rfl

theorem RightIdeal.spow_val {S : Type*} [Semigroup S] {s : S} (y : RightIdeal S s) (k : ℕ) :
    (spow y k).val = spow y.val k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spow_succ, RightIdeal.mul_val, ih, spow_succ]

/-- Evaluation of a nonempty list `w : List α` in a semigroup `S` via `h : α → S`. -/
def evalSemigroup {α S : Type*} [Semigroup S] (h : α → S) : (w : List α) → w ≠ [] → S
  | [], hw => absurd rfl hw
  | [a], _ => h a
  | a :: b :: ws, _ => h a * evalSemigroup h (b :: ws) (List.cons_ne_nil _ _)

theorem evalSemigroup_congr {α S : Type*} [Semigroup S] (h : α → S) {u v : List α}
    (huv : u = v) (hu : u ≠ []) (hv : v ≠ []) :
    evalSemigroup h u hu = evalSemigroup h v hv := by
  subst huv; rfl

theorem evalSemigroup_singleton {α S : Type*} [Semigroup S] (h : α → S) (a : α) :
    evalSemigroup h [a] (List.cons_ne_nil _ _) = h a := by rfl

theorem evalSemigroup_cons {α S : Type*} [Semigroup S] (h : α → S) (a : α)
    {w : List α} (hw : w ≠ []) :
    evalSemigroup h (a :: w) (List.cons_ne_nil _ _) = h a * evalSemigroup h w hw := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b ws => rfl

theorem evalSemigroup_append {α S : Type*} [Semigroup S] (h : α → S)
    {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    evalSemigroup h (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v) =
      evalSemigroup h u hu * evalSemigroup h v hv := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a us ih =>
    cases us with
    | nil =>
      rw [evalSemigroup_congr h (show [a] ++ v = a :: v from rfl) _ (List.cons_ne_nil _ _),
        evalSemigroup_cons h a hv, evalSemigroup_singleton]
    | cons b bs =>
      have hbs : b :: bs ≠ [] := List.cons_ne_nil _ _
      rw [evalSemigroup_congr h (show (a :: b :: bs) ++ v = a :: ((b :: bs) ++ v) from rfl) _
          (List.cons_ne_nil _ _),
        evalSemigroup_cons h a (List.append_ne_nil_of_left_ne_nil hbs v),
        evalSemigroup_cons h a hbs, ih hbs, mul_assoc]

theorem evalSemigroup_replicate {α S : Type*} [Semigroup S] (h : α → S) (a : α) (k : ℕ) :
    evalSemigroup h (List.replicate (k + 1) a) (by simp) = spow (h a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : List.replicate (k + 1) a ≠ [] := by simp
    have hrep : List.replicate (k + 2) a = a :: List.replicate (k + 1) a := List.replicate_succ
    rw [evalSemigroup_congr h hrep _ (List.cons_ne_nil _ _),
      evalSemigroup_cons h a hne, ih, mul_spow]

theorem evalSemigroup_map {α β S : Type*} [Semigroup S] (h : β → S) (f : α → β)
    {w : List α} (hw : w ≠ []) :
    evalSemigroup h (w.map f) (by simp [hw]) = evalSemigroup (h ∘ f) w hw := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a ws ih =>
    cases ws with
    | nil => rfl
    | cons b bs =>
      have hbs : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hmc : (a :: b :: bs).map f = f a :: (b :: bs).map f := rfl
      rw [evalSemigroup_congr h hmc _ (List.cons_ne_nil _ _),
        evalSemigroup_cons h (f a) (by simp), evalSemigroup_cons (h ∘ f) a hbs, ih hbs]
      rfl

/-! ### 2. Pure-Future `LTLMon` Combinators and Suffix Invariance -/

/-- A formula of `LTLMon α` is pure if it uses no unary numerical predicates. -/
@[expose] def LTLMon.IsPure {α : Type*} : LTLMon α → Prop
  | .letter _ => True
  | .numPred _ => False
  | .bot => True
  | .not φ => φ.IsPure
  | .or φ ψ => φ.IsPure ∧ ψ.IsPure
  | .next φ => φ.IsPure
  | .untilOp φ ψ => φ.IsPure ∧ ψ.IsPure

/-- Pure-friendly derived `⊤` for internal LTL constructions. -/
@[expose] def lTop {α : Type*} : LTLMon α := .not .bot

/-- Pure-friendly derived conjunction `φ ∧ ψ`. -/
@[expose] def lAnd {α : Type*} (φ ψ : LTLMon α) : LTLMon α := .not (.or (.not φ) (.not ψ))

/-- Pure-friendly derived implication `φ → ψ`. -/
@[expose] def lImp {α : Type*} (φ ψ : LTLMon α) : LTLMon α := .or (.not φ) ψ

@[simp]
theorem sat_lTop {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length) :
    LTLMon.Sat w hw i lTop := by
  simp [lTop]

@[simp]
theorem sat_lAnd {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length) (φ ψ : LTLMon α) :
    LTLMon.Sat w hw i (lAnd φ ψ) ↔ LTLMon.Sat w hw i φ ∧ LTLMon.Sat w hw i ψ := by
  simp [lAnd]

@[simp]
theorem sat_lImp {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length) (φ ψ : LTLMon α) :
    LTLMon.Sat w hw i (lImp φ ψ) ↔ (LTLMon.Sat w hw i φ → LTLMon.Sat w hw i ψ) := by
  simp [lImp, imp_iff_not_or]

/-- Finite disjunction of a list of `LTLMon α` formulas. -/
def LTLMon.bigOr {α : Type*} : List (LTLMon α) → LTLMon α
  | [] => .bot
  | φ :: fs => .or φ (LTLMon.bigOr fs)

/-- Finite conjunction of a list of `LTLMon α` formulas. -/
def LTLMon.bigAnd {α : Type*} : List (LTLMon α) → LTLMon α
  | [] => lTop
  | φ :: fs => lAnd φ (LTLMon.bigAnd fs)

/-- Derived eventually operator `F φ := ⊤ U φ`. -/
def LTLMon.eventually {α : Type*} (φ : LTLMon α) : LTLMon α := .untilOp lTop φ

/-- Derived globally operator `G φ := ¬ F (¬ φ)`. -/
def LTLMon.always {α : Type*} (φ : LTLMon α) : LTLMon α := .not (.eventually (.not φ))

/-- Derived last-position predicate `last := ¬ X ⊤`. -/
def LTLMon.isLast {α : Type*} : LTLMon α := .not (.next lTop)

/-- Rename letters in an `LTLMon` formula along `f : α → β`. -/
def LTLMon.mapLetters {α β : Type*} (f : α → β) : LTLMon α → LTLMon β
  | .letter a => .letter (f a)
  | .numPred Θ => .numPred Θ
  | .bot => .bot
  | .not φ => .not (φ.mapLetters f)
  | .or φ ψ => .or (φ.mapLetters f) (ψ.mapLetters f)
  | .next φ => .next (φ.mapLetters f)
  | .untilOp φ ψ => .untilOp (φ.mapLetters f) (ψ.mapLetters f)

theorem isPure_lTop {α : Type*} : (lTop (α := α)).IsPure := trivial

theorem isPure_lAnd {α : Type*} {φ ψ : LTLMon α} (h₁ : φ.IsPure) (h₂ : ψ.IsPure) :
    (lAnd φ ψ).IsPure := ⟨h₁, h₂⟩

theorem isPure_lImp {α : Type*} {φ ψ : LTLMon α} (h₁ : φ.IsPure) (h₂ : ψ.IsPure) :
    (lImp φ ψ).IsPure := ⟨h₁, h₂⟩

theorem LTLMon.isPure_eventually {α : Type*} {φ : LTLMon α} (h : φ.IsPure) :
    φ.eventually.IsPure := ⟨trivial, h⟩

theorem LTLMon.isPure_always {α : Type*} {φ : LTLMon α} (h : φ.IsPure) :
    φ.always.IsPure := ⟨trivial, h⟩

theorem LTLMon.isPure_isLast {α : Type*} : (LTLMon.isLast (α := α)).IsPure := trivial

theorem LTLMon.isPure_bigOr {α : Type*} {fs : List (LTLMon α)} (h : ∀ φ ∈ fs, φ.IsPure) :
    (LTLMon.bigOr fs).IsPure := by
  induction fs with
  | nil => trivial
  | cons φ fs ih =>
    exact ⟨h φ List.mem_cons_self, ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)⟩

theorem LTLMon.isPure_bigAnd {α : Type*} {fs : List (LTLMon α)} (h : ∀ φ ∈ fs, φ.IsPure) :
    (LTLMon.bigAnd fs).IsPure := by
  induction fs with
  | nil => trivial
  | cons φ fs ih =>
    exact ⟨h φ List.mem_cons_self, ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)⟩

theorem LTLMon.isPure_mapLetters {α β : Type*} (f : α → β) {φ : LTLMon α} (h : φ.IsPure) :
    (φ.mapLetters f).IsPure := by
  induction φ with
  | letter _ => trivial
  | numPred _ => exact h
  | bot => trivial
  | not _ ih => exact ih h
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | next _ ih => exact ih h
  | untilOp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

theorem LTLMon.sat_bigOr {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length)
    (fs : List (LTLMon α)) :
    LTLMon.Sat w hw i (LTLMon.bigOr fs) ↔ ∃ φ ∈ fs, LTLMon.Sat w hw i φ := by
  induction fs with
  | nil => simp [LTLMon.bigOr]
  | cons φ fs ih => simp [LTLMon.bigOr, ih]

theorem LTLMon.sat_bigAnd {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length)
    (fs : List (LTLMon α)) :
    LTLMon.Sat w hw i (LTLMon.bigAnd fs) ↔ ∀ φ ∈ fs, LTLMon.Sat w hw i φ := by
  induction fs with
  | nil => simp [LTLMon.bigAnd]
  | cons φ fs ih => simp [LTLMon.bigAnd, ih]

theorem LTLMon.sat_eventually {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length)
    (φ : LTLMon α) :
    LTLMon.Sat w hw i φ.eventually ↔ ∃ j : Fin w.length, i ≤ j ∧ LTLMon.Sat w hw j φ := by
  simp [LTLMon.eventually, LTLMon.sat_untilOp]

theorem LTLMon.sat_always {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length)
    (φ : LTLMon α) :
    LTLMon.Sat w hw i φ.always ↔ ∀ j : Fin w.length, i ≤ j → LTLMon.Sat w hw j φ := by
  simp [LTLMon.always, LTLMon.sat_eventually]

theorem LTLMon.sat_isLast {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length) :
    LTLMon.Sat w hw i LTLMon.isLast ↔ i.val + 1 = w.length := by
  have hi := i.isLt
  simp only [LTLMon.isLast, LTLMon.sat_not, LTLMon.sat_next, sat_lTop]
  constructor
  · intro h
    have hnot : ¬ (i.val + 1 < w.length) := fun hlt ↦ h ⟨hlt, trivial⟩
    omega
  · intro h ⟨hlt, _⟩; omega

private theorem unaryNumPred_eval_congr (Θ : UnaryNumPred) {n m : ℕ} (hnm : n = m)
    (hn : 0 < n) (hm : 0 < m) (k : ℕ) (h1 : k < n + 1) (h2 : k < m + 1) :
    Θ.eval n hn ⟨k, h1⟩ = Θ.eval m hm ⟨k, h2⟩ := by
  subst hnm; rfl

theorem LTLMon.sat_mapLetters {α β : Type*} (e : α ≃ β) (w : List α) (hw : w ≠ [])
    (i : Fin w.length) (φ : LTLMon α) :
    LTLMon.Sat (w.map e) (by simp [hw]) ⟨i.val, by simp⟩ (φ.mapLetters e) ↔
      LTLMon.Sat w hw i φ := by
  induction φ generalizing i with
  | letter a =>
    simp [LTLMon.mapLetters, e.apply_eq_iff_eq]
  | numPred Θ =>
    simp only [LTLMon.mapLetters, LTLMon.sat_numPred]
    have hlen : (w.map e).length = w.length := List.length_map e
    have hpos1 : 0 < (w.map e).length := by rw [hlen]; exact List.length_pos_of_ne_nil hw
    have hpos2 : 0 < w.length := List.length_pos_of_ne_nil hw
    have hi : i.val < w.length := i.isLt
    have h := unaryNumPred_eval_congr Θ hlen hpos1 hpos2 i.val (by omega) (by omega)
    exact Iff.of_eq (congrArg (· = true) h)
  | bot => simp [LTLMon.mapLetters]
  | not φ ih => simp [LTLMon.mapLetters, ih]
  | or φ ψ ih₁ ih₂ => simp [LTLMon.mapLetters, ih₁, ih₂]
  | next φ ih =>
    simp only [LTLMon.mapLetters, LTLMon.sat_next, List.length_map]
    exact exists_congr fun h ↦ ih ⟨i.val + 1, h⟩
  | untilOp φ ψ ih₁ ih₂ =>
    simp only [LTLMon.mapLetters, LTLMon.sat_untilOp]
    constructor
    · rintro ⟨j, hij, hj, hall⟩
      have hjlt : j.val < w.length := by simpa using j.isLt
      refine ⟨⟨j.val, hjlt⟩, hij, (ih₂ ⟨j.val, hjlt⟩).mp hj, fun k hik hkj ↦ ?_⟩
      exact (ih₁ k).mp (hall ⟨k.val, by simp⟩ hik hkj)
    · rintro ⟨j, hij, hj, hall⟩
      refine ⟨⟨j.val, by simp⟩, hij, (ih₂ j).mpr hj, fun k hik hkj ↦ ?_⟩
      have hklt : k.val < w.length := by simpa using k.isLt
      exact (ih₁ ⟨k.val, hklt⟩).mpr (hall ⟨k.val, hklt⟩ hik hkj)

/-- Suffix invariance: satisfaction of a pure LTL formula at position `i` of `w` agrees with
satisfaction at position `0` of `w.drop i`. -/
theorem LTLMon.IsPure.sat_drop {α : Type*} {φ : LTLMon α} (hp : φ.IsPure) :
    ∀ (w : List α) (hw : w ≠ []) (i : Fin w.length),
      LTLMon.Sat w hw i φ ↔
        LTLMon.Sat (w.drop i.val) (by simp [List.drop_eq_nil_iff])
          ⟨0, by simp⟩ φ := by
  suffices hgen : ∀ (φ : LTLMon α), φ.IsPure →
      ∀ (w : List α) (hw : w ≠ []) (d : ℕ) (hd : d < w.length)
        (k : Fin (w.drop d).length),
        LTLMon.Sat (w.drop d) (by simp [List.drop_eq_nil_iff]; omega) k φ ↔
          LTLMon.Sat w hw ⟨d + k.val, by have := k.isLt; simp at this; omega⟩ φ by
    intro w hw i
    exact (hgen φ hp w hw i.val i.isLt ⟨0, by simp⟩).symm
  intro φ hp
  induction φ with
  | letter a =>
    intro w hw d hd k
    simp [List.getElem_drop]
  | numPred _ => exact False.elim hp
  | bot => intros; simp
  | not φ ih =>
    intro w hw d hd k
    simp [ih hp w hw d hd k]
  | or φ ψ ih₁ ih₂ =>
    intro w hw d hd k
    simp [ih₁ hp.1 w hw d hd k, ih₂ hp.2 w hw d hd k]
  | next φ ih =>
    intro w hw d hd k
    simp only [LTLMon.sat_next, List.length_drop]
    constructor
    · rintro ⟨hk, hsat⟩
      refine ⟨by omega, ?_⟩
      have := (ih hp w hw d hd ⟨k.val + 1, by simp; omega⟩).mp hsat
      convert this using 2
    · rintro ⟨hk, hsat⟩
      refine ⟨by omega, (ih hp w hw d hd ⟨k.val + 1, by simp; omega⟩).mpr ?_⟩
      convert hsat using 2
  | untilOp φ ψ ih₁ ih₂ =>
    intro w hw d hd k
    have hdlen : (w.drop d).length = w.length - d := List.length_drop
    have hklt : k.val < w.length - d := hdlen ▸ k.isLt
    simp only [LTLMon.sat_untilOp]
    constructor
    · rintro ⟨j, hkj, hj, hall⟩
      have hjlt_d : j.val < w.length - d := hdlen ▸ j.isLt
      have hkj' : k.val ≤ j.val := hkj
      refine ⟨⟨d + j.val, by omega⟩, Fin.le_def.mpr (by dsimp; omega),
        (ih₂ hp.2 w hw d hd j).mp hj, fun m hkm hmj ↦ ?_⟩
      have hkm' : d + k.val ≤ m.val := hkm
      have hmj' : m.val < d + j.val := hmj
      have hmlt : m.val - d < (w.drop d).length := by rw [hdlen]; omega
      have h := (ih₁ hp.1 w hw d hd ⟨m.val - d, hmlt⟩).mp
        (hall ⟨m.val - d, hmlt⟩ (Fin.le_def.mpr (by dsimp; omega))
          (Fin.lt_def.mpr (by dsimp; omega)))
      convert h using 1
      exact Fin.ext (by dsimp; omega)
    · rintro ⟨j, hkj, hj, hall⟩
      have hkj' : d + k.val ≤ j.val := hkj
      have hj_lt : j.val < w.length := j.isLt
      have hjlt : j.val - d < (w.drop d).length := by rw [hdlen]; omega
      refine ⟨⟨j.val - d, hjlt⟩, Fin.le_def.mpr (by dsimp; omega),
        (ih₂ hp.2 w hw d hd ⟨j.val - d, hjlt⟩).mpr
          (by convert hj using 1; exact Fin.ext (by dsimp; omega)),
        fun m hkm hmj ↦ ?_⟩
      have hkm' : k.val ≤ m.val := hkm
      have hmj' : m.val < j.val - d := hmj
      have hmlt : m.val < w.length - d := hdlen ▸ m.isLt
      exact (ih₁ hp.1 w hw d hd m).mpr
        (hall ⟨d + m.val, by omega⟩ (Fin.le_def.mpr (by dsimp; omega))
          (Fin.lt_def.mpr (by dsimp; omega)))

/-! ### 3. Relativizations (`skipA` and `relBeforeA`) for Wilke's Induction -/

section Relativizations

variable {α : Type*} [DecidableEq α] (a : α)

/-- Extract the subsequence of letters `≠ a` from `w : List α` as a list over `{x : α // x ≠ a}`. -/
def filterNeA : List α → List {x : α // x ≠ a}
  | [] => []
  | x :: xs => if h : x = a then filterNeA xs else ⟨x, h⟩ :: filterNeA xs

@[simp]
theorem filterNeA_nil : filterNeA a ([] : List α) = [] := by rfl

theorem filterNeA_cons_eq (xs : List α) : filterNeA a (a :: xs) = filterNeA a xs := by
  simp [filterNeA]

theorem filterNeA_cons_ne {x : α} (hx : x ≠ a) (xs : List α) :
    filterNeA a (x :: xs) = ⟨x, hx⟩ :: filterNeA a xs := by
  simp [filterNeA, hx]

theorem filterNeA_length_le (w : List α) : (filterNeA a w).length ≤ w.length := by
  induction w with
  | nil => simp [filterNeA]
  | cons x xs ih =>
    simp only [filterNeA]
    split_ifs <;> simp <;> omega

theorem filterNeA_eq_nil_iff (w : List α) :
    filterNeA a w = [] ↔ ∀ x ∈ w, x = a := by
  induction w with
  | nil => simp [filterNeA]
  | cons x xs ih =>
    simp only [filterNeA, List.mem_cons, forall_eq_or_imp]
    split_ifs with h
    · simp [h, ih]
    · simp [h]

theorem filterNeA_append (u v : List α) :
    filterNeA a (u ++ v) = filterNeA a u ++ filterNeA a v := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, filterNeA]
    split_ifs <;> simp [ih]

/-- Count of positions `< i` carrying letters `≠ a`. -/
def countNeABefore (w : List α) (i : ℕ) : ℕ :=
  (filterNeA a (w.take i)).length

theorem countNeABefore_zero (w : List α) : countNeABefore a w 0 = 0 := by
  simp [countNeABefore]

private theorem list_split_at {β : Type*} {w : List β} (i : Fin w.length) :
    w = w.take i.val ++ w[i] :: w.drop (i.val + 1) := by
  have h1 : w = w.take i.val ++ w.drop i.val := (List.take_append_drop i.val w).symm
  rw [List.drop_eq_getElem_cons i.isLt] at h1
  exact h1

theorem countNeABefore_lt {w : List α} {i : Fin w.length} (hi : w[i] ≠ a) :
    countNeABefore a w i.val < (filterNeA a w).length := by
  have hsplit := list_split_at i
  have hfn : filterNeA a w =
      filterNeA a (w.take i.val) ++ ⟨w[i], hi⟩ :: filterNeA a (w.drop (i.val + 1)) := by
    conv_lhs => rw [hsplit]
    rw [filterNeA_append]
    congr 1
    simp only [filterNeA, hi, ↓reduceDIte]
  rw [hfn]
  simp [countNeABefore]

theorem filterNeA_getElem_countNeABefore {w : List α} {i : Fin w.length} (hi : w[i] ≠ a) :
    ((filterNeA a w)[countNeABefore a w i.val]'(countNeABefore_lt a hi)).1 = w[i] := by
  have hsplit := list_split_at i
  have hfn : filterNeA a w =
      filterNeA a (w.take i.val) ++ ⟨w[i], hi⟩ :: filterNeA a (w.drop (i.val + 1)) := by
    conv_lhs => rw [hsplit]
    rw [filterNeA_append]
    congr 1
    simp only [filterNeA, hi, ↓reduceDIte]
  have hidx : (filterNeA a w)[countNeABefore a w i.val]'(countNeABefore_lt a hi) =
      (filterNeA a (w.take i.val) ++ ⟨w[i], hi⟩ :: filterNeA a (w.drop (i.val + 1)))[
        (filterNeA a (w.take i.val)).length]'(by simp) := by
    congr 1
  rw [hidx, List.getElem_append_right le_rfl]
  simp

theorem countNeABefore_mono {w : List α} {i j : ℕ} (hij : i ≤ j) :
    countNeABefore a w i ≤ countNeABefore a w j := by
  have htake : w.take j = w.take i ++ (w.drop i).take (j - i) := by
    rw [← List.take_append_drop i (w.take j), List.take_take, Nat.min_eq_left hij,
      List.drop_take]
  simp only [countNeABefore, htake, filterNeA_append, List.length_append]
  omega

theorem countNeABefore_strictMono {w : List α} {i j : Fin w.length}
    (hij : i < j) (hi : w[i] ≠ a) :
    countNeABefore a w i.val < countNeABefore a w j.val := by
  have htake : w.take j.val =
      w.take i.val ++ w[i] :: (w.drop (i.val + 1)).take (j.val - i.val - 1) := by
    have h1 : w.take j.val = w.take i.val ++ (w.drop i.val).take (j.val - i.val) := by
      rw [← List.take_append_drop i.val (w.take j.val), List.take_take,
        Nat.min_eq_left (le_of_lt hij), List.drop_take]
    rw [h1, List.drop_eq_getElem_cons i.isLt]
    have hlt : i.val < j.val := hij
    have hd : j.val - i.val = (j.val - i.val - 1) + 1 := by omega
    rw [hd]
    rfl
  simp only [countNeABefore, htake, filterNeA_append, filterNeA, hi, ↓reduceDIte,
    List.length_append, List.length_cons]
  omega

theorem countNeABefore_eq_of_all_a {w : List α} {i j : ℕ} (hij : i ≤ j)
    (halla : ∀ k (hk : k < w.length), i ≤ k → k < j → w[k] = a) :
    countNeABefore a w j = countNeABefore a w i := by
  have htake : w.take j = w.take i ++ (w.drop i).take (j - i) := by
    rw [← List.take_append_drop i (w.take j), List.take_take, Nat.min_eq_left hij, List.drop_take]
  simp only [countNeABefore, htake, filterNeA_append, List.length_append]
  have hnil : filterNeA a ((w.drop i).take (j - i)) = [] := by
    rw [filterNeA_eq_nil_iff]
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take, List.length_drop, lt_min_iff] at hm
    rw [List.getElem_take, List.getElem_drop]
    exact halla (i + m) (by omega) (by omega) (by omega)
  simp [hnil]

theorem exists_pos_of_countNeABefore {w : List α} {m : ℕ}
    (hm : m < (filterNeA a w).length) :
    ∃ j : Fin w.length, w[j] ≠ a ∧ countNeABefore a w j.val = m := by
  induction w generalizing m with
  | nil => simp [filterNeA] at hm
  | cons x xs ih =>
    simp only [filterNeA] at hm
    split_ifs at hm with hx
    · obtain ⟨j, hjne, hjc⟩ := ih hm
      refine ⟨j.succ, by simpa using hjne, ?_⟩
      simp only [countNeABefore, Fin.val_succ, List.take_succ_cons, filterNeA, hx, ↓reduceDIte]
      exact hjc
    · cases m with
      | zero => exact ⟨⟨0, by simp⟩, by simpa using hx, by simp [countNeABefore]⟩
      | succ m' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hm
        obtain ⟨j, hjne, hjc⟩ := ih hm
        refine ⟨j.succ, by simpa using hjne, ?_⟩
        simp only [countNeABefore, Fin.val_succ, List.take_succ_cons, filterNeA, hx, ↓reduceDIte,
          List.length_cons]
        exact congrArg Nat.succ hjc

/-- Translate a pure formula over `{x : α // x ≠ a}` to `LTLMon α` skipping all occurrences of
`a`. -/
def skipA : LTLMon {x : α // x ≠ a} → LTLMon α
  | .letter g => .letter g.1
  | .numPred Θ => .numPred Θ
  | .bot => .bot
  | .not φ => .not (skipA φ)
  | .or φ ψ => .or (skipA φ) (skipA ψ)
  | .next φ => .next (.untilOp (.letter a) (lAnd (.not (.letter a)) (skipA φ)))
  | .untilOp φ ψ => .untilOp (.or (.letter a) (skipA φ)) (lAnd (.not (.letter a)) (skipA ψ))

theorem isPure_skipA {α : Type*} (a : α) {φ : LTLMon {x : α // x ≠ a}} (hp : φ.IsPure) :
    (skipA a φ).IsPure := by
  induction φ with
  | letter _ => trivial
  | numPred _ => exact hp
  | bot => trivial
  | not _ ih => exact ih hp
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1, ih₂ hp.2⟩
  | next _ ih => exact ⟨trivial, isPure_lAnd trivial (ih hp)⟩
  | untilOp _ _ ih₁ ih₂ => exact ⟨⟨trivial, ih₁ hp.1⟩, isPure_lAnd trivial (ih₂ hp.2)⟩

theorem sat_skipA {φ : LTLMon {x : α // x ≠ a}} (hp : φ.IsPure)
    (w : List α) (hw : w ≠ []) (hw' : filterNeA a w ≠ []) :
    ∀ (i : Fin w.length) (hi : w[i] ≠ a),
      LTLMon.Sat w hw i (skipA a φ) ↔
        LTLMon.Sat (filterNeA a w) hw' ⟨countNeABefore a w i.val, countNeABefore_lt a hi⟩ φ := by
  induction φ with
  | letter g =>
    intro i hi
    simp only [skipA, LTLMon.sat_letter]
    have hget := filterNeA_getElem_countNeABefore a hi
    constructor
    · intro h; exact Subtype.ext (hget.trans h)
    · intro h; exact hget.symm.trans (congrArg Subtype.val h)
  | numPred _ => exact False.elim hp
  | bot => intros; simp [skipA]
  | not φ ih =>
    intro i hi
    simp [skipA, ih hp i hi]
  | or φ ψ ih₁ ih₂ =>
    intro i hi
    simp [skipA, ih₁ hp.1 i hi, ih₂ hp.2 i hi]
  | next φ ih =>
    intro i hi
    simp only [skipA, LTLMon.sat_next, LTLMon.sat_untilOp, sat_lAnd, LTLMon.sat_not,
      LTLMon.sat_letter]
    constructor
    · rintro ⟨hi1, j, hij, ⟨hjne, hjsat⟩, hmid⟩
      have hcnt_j : countNeABefore a w j.val = countNeABefore a w i.val + 1 := by
        have h1 : countNeABefore a w (i.val + 1) = countNeABefore a w i.val + 1 := by
          have htake : w.take (i.val + 1) = w.take i.val ++ [w[i]] :=
            List.take_succ_eq_append_getElem i.isLt
          simp only [countNeABefore, htake, filterNeA_append, filterNeA, hi, ↓reduceDIte,
            List.length_append, List.length_cons, List.length_nil]
        have h2 : countNeABefore a w j.val = countNeABefore a w (i.val + 1) :=
          countNeABefore_eq_of_all_a a hij fun k hk hik hkj ↦ hmid ⟨k, hk⟩ hik hkj
        omega
      refine ⟨by have := countNeABefore_lt a hjne; omega, ?_⟩
      have hsat := (ih hp j hjne).mp hjsat
      convert hsat using 2
      exact hcnt_j.symm
    · rintro ⟨hlt, hsat⟩
      obtain ⟨j, hjne, hjc⟩ := exists_pos_of_countNeABefore a hlt
      have hij : i < j := by
        by_contra hle
        have hji : j ≤ i := not_lt.mp hle
        rcases eq_or_lt_of_le hji with rfl | hlt'
        · omega
        · have := countNeABefore_strictMono a hlt' hjne
          omega
      have hjlt : j.val < w.length := j.isLt
      have hij' : i.val < j.val := hij
      refine ⟨by omega, j, Fin.le_def.mpr (by dsimp; omega),
        ⟨hjne, (ih hp j hjne).mpr (by convert hsat using 2)⟩, fun k hik hkj ↦ ?_⟩
      by_contra hkne
      have hik' : i.val + 1 ≤ k.val := hik
      have h1 := countNeABefore_strictMono a (Fin.lt_def.mpr (by omega) : i < k) hi
      have h2 := countNeABefore_strictMono a hkj hkne
      omega
  | untilOp φ ψ ih₁ ih₂ =>
    intro i hi
    simp only [skipA, LTLMon.sat_untilOp, sat_lAnd, LTLMon.sat_or, LTLMon.sat_not,
      LTLMon.sat_letter]
    constructor
    · rintro ⟨j, hij, ⟨hjne, hjsat⟩, hall⟩
      refine ⟨⟨countNeABefore a w j.val, countNeABefore_lt a hjne⟩,
        countNeABefore_mono a hij, (ih₂ hp.2 j hjne).mp hjsat, fun m him hmj ↦ ?_⟩
      obtain ⟨k, hkne, hkc⟩ := exists_pos_of_countNeABefore a m.isLt
      have hik : i ≤ k := by
        by_contra hlt'
        have := countNeABefore_strictMono a (not_le.mp hlt') hkne
        have him' : countNeABefore a w i.val ≤ m.val := him
        omega
      have hkj : k < j := by
        by_contra hle'
        rcases eq_or_lt_of_le (not_lt.mp hle') with rfl | hlt'
        · have hmj' : m.val < countNeABefore a w j.val := hmj
          omega
        · have := countNeABefore_strictMono a hlt' hjne
          have hmj' : m.val < countNeABefore a w j.val := hmj
          omega
      rcases hall k hik hkj with ha | hkphi
      · exact absurd ha hkne
      · convert (ih₁ hp.1 k hkne).mp hkphi using 2
        exact hkc.symm
    · rintro ⟨m, him, hmsat, hall⟩
      obtain ⟨j, hjne, hjc⟩ := exists_pos_of_countNeABefore a m.isLt
      have hij : i ≤ j := by
        by_contra hlt'
        have := countNeABefore_strictMono a (not_le.mp hlt') hjne
        have him' : countNeABefore a w i.val ≤ m.val := him
        omega
      refine ⟨j, hij, ⟨hjne, (ih₂ hp.2 j hjne).mpr (by convert hmsat using 2)⟩,
        fun k hik hkj ↦ ?_⟩
      by_cases hka : w[k] = a
      · exact Or.inl hka
      · refine Or.inr ((ih₁ hp.1 k hka).mpr ?_)
        exact hall ⟨countNeABefore a w k.val, countNeABefore_lt a hka⟩
          (countNeABefore_mono a hik)
          (Fin.lt_def.mpr (by rw [← hjc]; exact countNeABefore_strictMono a hkj hka))

/-- Maximal prefix of `w` before the first occurrence of `a`, over `{x : α // x ≠ a}`. -/
def prefixBeforeA : List α → List {x : α // x ≠ a}
  | [] => []
  | x :: xs => if h : x = a then [] else ⟨x, h⟩ :: prefixBeforeA xs

theorem prefixBeforeA_nil : prefixBeforeA a ([] : List α) = [] := by rfl

theorem prefixBeforeA_cons_eq (xs : List α) : prefixBeforeA a (a :: xs) = [] := by
  simp [prefixBeforeA]

theorem prefixBeforeA_cons_ne {x : α} (hx : x ≠ a) (xs : List α) :
    prefixBeforeA a (x :: xs) = ⟨x, hx⟩ :: prefixBeforeA a xs := by
  simp [prefixBeforeA, hx]

theorem prefixBeforeA_length_le (w : List α) : (prefixBeforeA a w).length ≤ w.length := by
  induction w with
  | nil => simp [prefixBeforeA]
  | cons x xs ih =>
    simp only [prefixBeforeA]
    split_ifs
    · simp
    · simp; omega

theorem prefixBeforeA_getElem {w : List α} {k : ℕ} (hk : k < (prefixBeforeA a w).length) :
    ∃ hkw : k < w.length, ((prefixBeforeA a w)[k]'hk).1 = w[k]'hkw ∧ w[k]'hkw ≠ a := by
  induction w generalizing k with
  | nil => simp [prefixBeforeA] at hk
  | cons x xs ih =>
    simp only [prefixBeforeA] at hk
    split_ifs at hk with hx
    · simp at hk
    · cases k with
      | zero =>
        refine ⟨Nat.zero_lt_succ _, ?_, hx⟩
        simp [prefixBeforeA, hx]
      | succ k' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
        obtain ⟨hkw, hget, hne⟩ := ih hk
        refine ⟨Nat.succ_lt_succ hkw, ?_, hne⟩
        simp only [prefixBeforeA, hx, ↓reduceDIte, List.getElem_cons_succ]
        exact hget

theorem prefixBeforeA_end {w : List α}
    (h : (prefixBeforeA a w).length < w.length) :
    w[(prefixBeforeA a w).length]'h = a := by
  induction w with
  | nil => simp at h
  | cons x xs ih =>
    simp only [prefixBeforeA] at h ⊢
    split_ifs at h ⊢ with hx
    · simp [hx]
    · simp only [List.length_cons] at h
      exact ih (Nat.lt_of_succ_lt_succ h)

theorem prefixBeforeA_eq_take (w : List α) :
    (prefixBeforeA a w).map Subtype.val = w.take (prefixBeforeA a w).length := by
  induction w with
  | nil => simp [prefixBeforeA]
  | cons x xs ih =>
    simp only [prefixBeforeA]
    split_ifs with hx
    · simp
    · simp [ih]

/-- Relativize a pure formula over `{x : α // x ≠ a}` to the maximal `a`-free prefix starting at
the current position. -/
def relBeforeA : LTLMon {x : α // x ≠ a} → LTLMon α
  | .letter g => .letter g.1
  | .numPred Θ => .numPred Θ
  | .bot => .bot
  | .not φ => .not (relBeforeA φ)
  | .or φ ψ => .or (relBeforeA φ) (relBeforeA ψ)
  | .next φ => .next (lAnd (.not (.letter a)) (relBeforeA φ))
  | .untilOp φ ψ =>
      .untilOp (lAnd (.not (.letter a)) (relBeforeA φ)) (lAnd (.not (.letter a)) (relBeforeA ψ))

theorem isPure_relBeforeA {α : Type*} (a : α) {φ : LTLMon {x : α // x ≠ a}} (hp : φ.IsPure) :
    (relBeforeA a φ).IsPure := by
  induction φ with
  | letter _ => trivial
  | numPred _ => exact hp
  | bot => trivial
  | not _ ih => exact ih hp
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1, ih₂ hp.2⟩
  | next _ ih => exact isPure_lAnd trivial (ih hp)
  | untilOp _ _ ih₁ ih₂ => exact ⟨isPure_lAnd trivial (ih₁ hp.1), isPure_lAnd trivial (ih₂ hp.2)⟩

theorem sat_relBeforeA {φ : LTLMon {x : α // x ≠ a}} (hp : φ.IsPure)
    (w : List α) (hw : w ≠ []) (hpne : prefixBeforeA a w ≠ []) :
    ∀ (k : Fin (prefixBeforeA a w).length),
      LTLMon.Sat w hw ⟨k.val, lt_of_lt_of_le k.isLt (prefixBeforeA_length_le a w)⟩
          (relBeforeA a φ) ↔
        LTLMon.Sat (prefixBeforeA a w) hpne k φ := by
  induction φ with
  | letter g =>
    intro k
    obtain ⟨_, hget, _⟩ := prefixBeforeA_getElem a k.isLt
    simp only [relBeforeA, LTLMon.sat_letter]
    constructor
    · intro h; exact Subtype.ext (hget.trans h)
    · intro h; exact hget.symm.trans (congrArg Subtype.val h)
  | numPred _ => exact False.elim hp
  | bot => intros; simp [relBeforeA]
  | not φ ih => intro k; simp [relBeforeA, ih hp k]
  | or φ ψ ih₁ ih₂ => intro k; simp [relBeforeA, ih₁ hp.1 k, ih₂ hp.2 k]
  | next φ ih =>
    intro k
    simp only [relBeforeA, LTLMon.sat_next, sat_lAnd, LTLMon.sat_not, LTLMon.sat_letter]
    constructor
    · rintro ⟨hk1, hne, hsat⟩
      have hlt : k.val + 1 < (prefixBeforeA a w).length := by
        by_contra hge
        have heq : k.val + 1 = (prefixBeforeA a w).length := by have := k.isLt; omega
        have ha : w[k.val + 1]'hk1 = a := by
          have := prefixBeforeA_end a (heq ▸ hk1)
          simpa [heq] using this
        exact hne ha
      exact ⟨hlt, (ih hp ⟨k.val + 1, hlt⟩).mp hsat⟩
    · rintro ⟨hlt, hsat⟩
      obtain ⟨hk1, _, hne⟩ := prefixBeforeA_getElem a hlt
      exact ⟨hk1, hne, (ih hp ⟨k.val + 1, hlt⟩).mpr hsat⟩
  | untilOp φ ψ ih₁ ih₂ =>
    intro k
    simp only [relBeforeA, LTLMon.sat_untilOp, sat_lAnd, LTLMon.sat_not, LTLMon.sat_letter]
    constructor
    · rintro ⟨j, hkj, ⟨hjne, hjsat⟩, hall⟩
      have hjlt : j.val < (prefixBeforeA a w).length := by
        by_contra hge
        have hlen_lt : (prefixBeforeA a w).length < w.length :=
          lt_of_le_of_lt (not_lt.mp hge) j.isLt
        have ha := prefixBeforeA_end a hlen_lt
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
        · exact hjne (by simpa [heq] using ha)
        · exact (hall ⟨(prefixBeforeA a w).length, hlen_lt⟩
            (Fin.le_def.mpr (by dsimp; have := k.isLt; omega))
            (Fin.lt_def.mpr (by dsimp; exact hlt))).1 ha
      refine ⟨⟨j.val, hjlt⟩, hkj, (ih₂ hp.2 ⟨j.val, hjlt⟩).mp hjsat, fun m hkm hmj ↦ ?_⟩
      have hm := hall ⟨m.val, lt_of_lt_of_le m.isLt (prefixBeforeA_length_le a w)⟩ hkm hmj
      exact (ih₁ hp.1 m).mp hm.2
    · rintro ⟨j, hkj, hjsat, hall⟩
      obtain ⟨hjlt, _, hjne⟩ := prefixBeforeA_getElem a j.isLt
      refine ⟨⟨j.val, hjlt⟩, hkj, ⟨hjne, (ih₂ hp.2 j).mpr hjsat⟩, fun m hkm hmj ↦ ?_⟩
      have hmlt : m.val < (prefixBeforeA a w).length := lt_trans hmj j.isLt
      obtain ⟨_, _, hmne⟩ := prefixBeforeA_getElem a hmlt
      exact ⟨hmne, (ih₁ hp.1 ⟨m.val, hmlt⟩).mpr (hall ⟨m.val, hmlt⟩ hkm hmj)⟩

end Relativizations

/-! ### 4. Long-Block Decomposition for Wilke's Case 2 -/

section LongBlocks

variable {α : Type*} [DecidableEq α] (a : α)

/-- Leading run of `a`s starting at position `0` of `w`. -/
def countLeadA : List α → ℕ
  | [] => 0
  | x :: xs => if x = a then countLeadA xs + 1 else 0

theorem countLeadA_le_length (w : List α) : countLeadA a w ≤ w.length := by
  induction w with
  | nil => simp [countLeadA]
  | cons x xs ih =>
    simp only [countLeadA]
    split_ifs
    · simp; omega
    · simp

theorem take_countLeadA (w : List α) :
    w.take (countLeadA a w) = List.replicate (countLeadA a w) a := by
  induction w with
  | nil => simp [countLeadA]
  | cons x xs ih =>
    simp only [countLeadA]
    split_ifs with hx
    · subst hx
      simp [List.take_succ_cons, List.replicate_succ, ih]
    · simp

theorem drop_countLeadA_head_ne {w : List α} (h : countLeadA a w < w.length) :
    (w.drop (countLeadA a w))[0]'(by simp; omega) ≠ a := by
  induction w with
  | nil => simp at h
  | cons x xs ih =>
    simp only [countLeadA] at h ⊢
    split_ifs at h ⊢ with hx
    · simp only [List.length_cons] at h
      simpa using ih (Nat.lt_of_succ_lt_succ h)
    · simpa using hx

theorem countLeadA_eq_length_iff (w : List α) :
    countLeadA a w = w.length ↔ ∀ x ∈ w, x = a := by
  induction w with
  | nil => simp [countLeadA]
  | cons x xs ih =>
    simp only [countLeadA, List.mem_cons, forall_eq_or_imp]
    split_ifs with hx
    · simp [hx, ih]
    · simp [hx]

/-- Pure LTL formula asserting that the run of `a`s starting at the current position has length at
least `r`. -/
def hasAtLeastA : ℕ → LTLMon α
  | 0 => lTop
  | 1 => .letter a
  | r + 2 => lAnd (.letter a) (.next (hasAtLeastA (r + 1)))

theorem isPure_hasAtLeastA {α : Type*} (a : α) (r : ℕ) : (hasAtLeastA a r).IsPure := by
  induction r with
  | zero => exact isPure_lTop
  | succ r ih =>
    cases r with
    | zero => trivial
    | succ r => exact isPure_lAnd trivial ih

theorem sat_hasAtLeastA (r : ℕ) :
    ∀ (w : List α) (hw : w ≠ []),
      LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ (hasAtLeastA a r) ↔
        r ≤ countLeadA a w := by
  induction r with
  | zero => intro w hw; simp [hasAtLeastA]
  | succ r ih =>
    cases r with
    | zero =>
      intro w hw
      cases w with
      | nil => exact absurd rfl hw
      | cons x xs =>
        simp only [hasAtLeastA, LTLMon.sat_letter, countLeadA]
        change x = a ↔ _
        split_ifs with hx <;> simp [hx]
    | succ r =>
      intro w hw
      cases w with
      | nil => exact absurd rfl hw
      | cons x xs =>
        simp only [hasAtLeastA, sat_lAnd, LTLMon.sat_letter, LTLMon.sat_next]
        cases xs with
        | nil =>
          have hno : ¬ ∃ h : 0 + 1 < ([x] : List α).length,
              LTLMon.Sat [x] hw ⟨0 + 1, h⟩ (hasAtLeastA a (r + 1)) := fun ⟨h, _⟩ ↦ by simp at h
          simp only [hno, and_false, false_iff, countLeadA]
          by_cases hx : x = a <;> simp [hx]
        | cons y ys =>
          have hys : y :: ys ≠ [] := List.cons_ne_nil _ _
          have hshift : LTLMon.Sat (x :: y :: ys) hw ⟨1, by simp⟩ (hasAtLeastA a (r + 1)) ↔
              LTLMon.Sat (y :: ys) hys ⟨0, by simp⟩ (hasAtLeastA a (r + 1)) :=
            (isPure_hasAtLeastA a (r + 1)).sat_drop (x :: y :: ys) hw ⟨1, by simp⟩
          have hnext : (∃ h : 0 + 1 < (x :: y :: ys).length,
              LTLMon.Sat (x :: y :: ys) hw ⟨0 + 1, h⟩ (hasAtLeastA a (r + 1))) ↔
              LTLMon.Sat (y :: ys) hys ⟨0, by simp⟩ (hasAtLeastA a (r + 1)) :=
            ⟨fun ⟨_, h⟩ ↦ hshift.mp h, fun h ↦ ⟨by simp, hshift.mpr h⟩⟩
          rw [hnext, ih (y :: ys) hys]
          simp only [countLeadA]
          change x = a ∧ _ ↔ _
          by_cases hx : x = a
          · simp [hx]
          · simp [hx]

/-- Pure LTL formula asserting that the run of `a`s starting at the current position has exact
length `r`. -/
def hasExactA (r : ℕ) : LTLMon α :=
  lAnd (hasAtLeastA a r) (.not (hasAtLeastA a (r + 1)))

theorem isPure_hasExactA {α : Type*} (a : α) (r : ℕ) : (hasExactA a r).IsPure :=
  isPure_lAnd (isPure_hasAtLeastA a r) (isPure_hasAtLeastA a (r + 1))

theorem sat_hasExactA (r : ℕ) (w : List α) (hw : w ≠ []) :
    LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ (hasExactA a r) ↔ countLeadA a w = r := by
  simp only [hasExactA, sat_lAnd, LTLMon.sat_not, sat_hasAtLeastA]
  omega

/-- The predecessor of a non-initial long-block start satisfies `¬a ∧ X (a ∧ X ⊤)`. -/
def isPreStart : LTLMon α :=
  lAnd (.not (.letter a)) (.next (lAnd (.letter a) (.next lTop)))

theorem isPure_isPreStart {α : Type*} (a : α) : (isPreStart a).IsPure :=
  isPure_lAnd trivial (isPure_lAnd trivial (isPure_lTop (α := α)))

theorem sat_isPreStart {α : Type*} (a : α) (w : List α) (hw : w ≠ []) (k : Fin w.length) :
    LTLMon.Sat w hw k (isPreStart a) ↔
      w[k] ≠ a ∧ ∃ hk1 : k.val + 1 < w.length, w[k.val + 1]'hk1 = a ∧ k.val + 2 < w.length := by
  simp only [isPreStart, sat_lAnd, LTLMon.sat_not, LTLMon.sat_letter, LTLMon.sat_next, sat_lTop]
  constructor
  · rintro ⟨hne, hk1, ha, hk2, _⟩; exact ⟨hne, hk1, ha, hk2⟩
  · rintro ⟨hne, hk1, ha, hk2⟩; exact ⟨hne, hk1, ha, hk2, trivial⟩

/-- List of all long-block start positions in `w`: positions `i` with `w[i] = a`, either `i = 0`
or `w[i - 1] ≠ a`, and `i + 1 < w.length`. -/
def longStarts (w : List α) : List (Fin w.length) :=
  (List.finRange w.length).filter fun i ↦
    decide (w[i] = a ∧ (∀ h0 : 0 < i.val, w[i.val - 1] ≠ a) ∧ i.val + 1 < w.length)

theorem mem_longStarts {w : List α} {i : Fin w.length} :
    i ∈ longStarts a w ↔
      w[i] = a ∧ (∀ h0 : 0 < i.val, w[i.val - 1] ≠ a) ∧ i.val + 1 < w.length := by
  simp [longStarts]

theorem pairwise_lt_longStarts (w : List α) :
    (longStarts a w).Pairwise (· < ·) := by
  unfold longStarts
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [Fin.lt_def] using hij

/-- Length of the single long block starting at position `i` of `w`: the maximal run of `a`s
from `i` plus the immediately following maximal run of non-`a`s. -/
def blockLen (w : List α) (i : ℕ) : ℕ :=
  let r := countLeadA a (w.drop i)
  let q := (prefixBeforeA a (w.drop (i + r))).length
  r + q

/-- Slice of `w` forming the long block starting at `i`. -/
def blockSlice (w : List α) (i : ℕ) : List α :=
  (w.drop i).take (blockLen a w i)

theorem blockLen_ge_two {w : List α} {i : Fin w.length}
    (hia : w[i] = a) (hi1 : i.val + 1 < w.length) :
    2 ≤ blockLen a w i.val := by
  dsimp only [blockLen]
  have hd0 : w.drop i.val = w[i] :: w.drop (i.val + 1) := List.drop_eq_getElem_cons i.isLt
  have hr1 : 1 ≤ countLeadA a (w.drop i.val) := by
    rw [hd0, countLeadA, hia]
    simp
  by_cases hr2 : 2 ≤ countLeadA a (w.drop i.val)
  · omega
  · have hreq : countLeadA a (w.drop i.val) = 1 := by omega
    rw [hreq]
    have hd1 : w.drop (i.val + 1) = w[i.val + 1]'hi1 :: w.drop (i.val + 2) :=
      List.drop_eq_getElem_cons hi1
    have hne : w[i.val + 1]'hi1 ≠ a := by
      have h := drop_countLeadA_head_ne a (w := w.drop i.val)
        (by rw [hreq, List.length_drop]; omega)
      simp only [hreq, List.drop_drop, List.getElem_drop, add_zero] at h
      exact h
    rw [hd1]
    simp only [prefixBeforeA, hne, ↓reduceDIte, List.length_cons]
    omega

theorem blockLen_le_drop {w : List α} (i : ℕ) :
    blockLen a w i ≤ (w.drop i).length := by
  dsimp only [blockLen]
  have hr := countLeadA_le_length a (w.drop i)
  have hq := prefixBeforeA_length_le a (w.drop (i + countLeadA a (w.drop i)))
  simp only [List.length_drop] at hr hq ⊢
  omega

theorem blockSlice_length {w : List α} (i : ℕ) :
    (blockSlice a w i).length = blockLen a w i := by
  dsimp only [blockSlice]
  rw [List.length_take, Nat.min_eq_left (blockLen_le_drop a i)]

theorem blockSlice_ne_nil {w : List α} {i : Fin w.length}
    (hia : w[i] = a) (hi1 : i.val + 1 < w.length) :
    blockSlice a w i.val ≠ [] := by
  have hlen := blockSlice_length a (w := w) i.val
  have h2 := blockLen_ge_two a hia hi1
  intro hnil
  rw [hnil] at hlen
  simp at hlen
  omega

omit [DecidableEq α] in
private theorem evalSemigroup_head_mul {S : Type*} [Semigroup S] (h : α → S)
    (blk : List α) (hblk : blk ≠ []) (h2 : 2 ≤ blk.length) (h0 : blk[0]'(by omega) = a) :
    ∃ x : S, h a * x = evalSemigroup h blk hblk := by
  cases blk with
  | nil => exact absurd rfl hblk
  | cons c cs =>
    cases cs with
    | nil => simp at h2
    | cons d ds =>
      have hc : c = a := h0
      subst hc
      exact ⟨evalSemigroup h (d :: ds) (List.cons_ne_nil _ _), rfl⟩

/-- Evaluation of a long block starting at `i` lies in `RightIdeal S (h a)`. -/
theorem evalSemigroup_blockSlice_mem {S : Type*} [Semigroup S] (h : α → S)
    {w : List α} {i : Fin w.length} (hia : w[i] = a) (hi1 : i.val + 1 < w.length) :
    ∃ x : S, h a * x = evalSemigroup h (blockSlice a w i.val) (blockSlice_ne_nil a hia hi1) := by
  have hlen := blockSlice_length a (w := w) i.val
  have h2 := blockLen_ge_two a hia hi1
  refine evalSemigroup_head_mul a h (blockSlice a w i.val) (blockSlice_ne_nil a hia hi1)
    (by omega) ?_
  have hget : (blockSlice a w i.val)[0]'(by rw [hlen]; omega) = w[i] := by
    simp [blockSlice, List.getElem_take, List.getElem_drop]
  exact hget.trans hia

/-- Semigroup value in `RightIdeal S (h a)` of the long block starting at `i` (dummy value off
`longStarts a w`). -/
def blockVal {S : Type*} [Semigroup S] (h : α → S) (w : List α) (i : Fin w.length) :
    RightIdeal S (h a) :=
  if hi : i ∈ longStarts a w then
    ⟨evalSemigroup h (blockSlice a w i.val)
      (blockSlice_ne_nil a ((mem_longStarts a).mp hi).1 ((mem_longStarts a).mp hi).2.2),
     evalSemigroup_blockSlice_mem a h ((mem_longStarts a).mp hi).1
       ((mem_longStarts a).mp hi).2.2⟩
  else ⟨h a * h a, ⟨h a, rfl⟩⟩

theorem blockVal_val_of_mem {S : Type*} [Semigroup S] (h : α → S) {w : List α}
    {i : Fin w.length} (hi : i ∈ longStarts a w) :
    (blockVal a h w i).val =
      evalSemigroup h (blockSlice a w i.val)
        (blockSlice_ne_nil a ((mem_longStarts a).mp hi).1 ((mem_longStarts a).mp hi).2.2) := by
  simp [blockVal, hi]

/-- Characterization of `evalSemigroup h (blockSlice a w i)` in terms of `countLeadA` and
`prefixBeforeA`. -/
theorem evalSemigroup_blockSlice_eq {S : Type*} [Semigroup S] (h : α → S)
    {w : List α} {i : Fin w.length} (hia : w[i] = a) (hi1 : i.val + 1 < w.length) :
    let r := countLeadA a (w.drop i.val)
    let u := prefixBeforeA a (w.drop (i.val + r))
    ∃ _ : 1 ≤ r,
      (u = [] → evalSemigroup h (blockSlice a w i.val) (blockSlice_ne_nil a hia hi1) =
        spow (h a) (r - 1)) ∧
      (∀ hu : u ≠ [], evalSemigroup h (blockSlice a w i.val) (blockSlice_ne_nil a hia hi1) =
        spow (h a) (r - 1) * evalSemigroup (h ∘ Subtype.val) u hu) := by
  dsimp only
  set r := countLeadA a (w.drop i.val)
  set u := prefixBeforeA a (w.drop (i.val + r))
  have hd0 : w.drop i.val = w[i] :: w.drop (i.val + 1) := List.drop_eq_getElem_cons i.isLt
  have hr1 : 1 ≤ r := by
    dsimp only [r]; rw [hd0, countLeadA, hia]; simp
  have hsplit : blockSlice a w i.val = List.replicate r a ++ u.map Subtype.val := by
    dsimp only [blockSlice, blockLen]
    rw [List.take_add, take_countLeadA, List.drop_drop, prefixBeforeA_eq_take]
  refine ⟨hr1, fun hu0 ↦ ?_, fun hu ↦ ?_⟩
  · have hblk : blockSlice a w i.val = List.replicate ((r - 1) + 1) a := by
      rw [hsplit, hu0, List.map_nil, List.append_nil, Nat.sub_add_cancel hr1]
    rw [evalSemigroup_congr h hblk _ (by simp), evalSemigroup_replicate]
  · have hrep_eq_r : List.replicate r a = List.replicate ((r - 1) + 1) a := by
      rw [Nat.sub_add_cancel hr1]
    have hrep : List.replicate ((r - 1) + 1) a ≠ [] := by simp
    have hmap : u.map Subtype.val ≠ [] := fun h ↦ hu (List.map_eq_nil_iff.mp h)
    have hblk : blockSlice a w i.val = List.replicate ((r - 1) + 1) a ++ u.map Subtype.val := by
      rw [hsplit, hrep_eq_r]
    rw [evalSemigroup_congr h hblk _ (List.append_ne_nil_of_left_ne_nil hrep _),
      evalSemigroup_append h hrep hmap, evalSemigroup_replicate, evalSemigroup_map h Subtype.val hu]

/-- Next long-block start after `i` is `i + blockLen a w i` (when `< w.length - 1`), and there are
no long-block starts strictly between `i` and `i + blockLen a w i`. -/
theorem longStarts_next_spec {w : List α} {i : Fin w.length} (hi : i ∈ longStarts a w) :
    let e := i.val + blockLen a w i.val
    (∀ j : Fin w.length, j ∈ longStarts a w → i < j → e ≤ j.val) ∧
    (∀ he : e + 1 < w.length, ⟨e, by omega⟩ ∈ longStarts a w) ∧
    (∀ he : e < w.length, w[e]'he = a ∧ 0 < e ∧ w[e - 1]'(by omega) ≠ a) := by
  dsimp only
  set r := countLeadA a (w.drop i.val)
  set q := (prefixBeforeA a (w.drop (i.val + r))).length
  set e := i.val + (r + q)
  have hia : w[i] = a := ((mem_longStarts a).mp hi).1
  have hr1 : 1 ≤ r := by
    dsimp only [r]
    have hia' : w[i.val] = a := hia
    rw [List.drop_eq_getElem_cons i.isLt]
    simp only [countLeadA, hia', ↓reduceIte]
    omega
  have hlead : ∀ k (hk : k < w.length), i.val ≤ k → k < i.val + r → w[k]'hk = a := by
    intro k hk hik hkr
    have h1 : (w.drop i.val).take r = List.replicate r a := take_countLeadA a (w.drop i.val)
    have hidx : k - i.val < ((w.drop i.val).take r).length := by
      rw [h1, List.length_replicate]; omega
    have hget : ((w.drop i.val).take r)[k - i.val]'hidx = a := by simp [h1]
    rw [List.getElem_take, List.getElem_drop] at hget
    simpa [Nat.add_sub_cancel' hik] using hget
  have hmid_ne : ∀ k (hk : k < w.length), i.val + r ≤ k → k < e → w[k]'hk ≠ a := by
    intro k hk hkr hke
    have hidx : k - (i.val + r) < q := by omega
    obtain ⟨_, _, hne⟩ := prefixBeforeA_getElem a hidx
    rw [List.getElem_drop] at hne
    simpa [Nat.add_sub_cancel' hkr] using hne
  have he_prop : ∀ he : e < w.length, w[e]'he = a ∧ 0 < e ∧ w[e - 1]'(by omega) ≠ a := by
    intro helt
    have hq_pos : 0 < q := by
      have hlen_lt : r < (w.drop i.val).length := by rw [List.length_drop]; omega
      have hne0 := drop_countLeadA_head_ne a hlen_lt
      have hd : w.drop (i.val + r) = w[i.val + r]'(by omega) :: w.drop (i.val + r + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hne' : w[i.val + r]'(by omega) ≠ a := by
        simpa [List.drop_drop, List.getElem_drop] using hne0
      dsimp only [q]; rw [hd]; simp only [prefixBeforeA, hne', ↓reduceDIte, List.length_cons]; omega
    have hwa : w[e]'helt = a := by
      have h := prefixBeforeA_end a (w := w.drop (i.val + r)) (by rw [List.length_drop]; omega)
      rw [List.getElem_drop] at h
      simpa [e, Nat.add_assoc] using h
    refine ⟨hwa, by omega, hmid_ne (e - 1) (by omega) (by omega) (by omega)⟩
  refine ⟨fun j hj hij ↦ ?_, fun he1 ↦ ?_, he_prop⟩
  · by_contra hlt
    have hje : j.val < e := not_le.mp hlt
    obtain ⟨hja, hjprev, _⟩ := (mem_longStarts a).mp hj
    have hij' : i.val < j.val := hij
    have hjlt : j.val < w.length := j.isLt
    by_cases hjr : j.val < i.val + r
    · have hprev := hjprev (by omega)
      have hprev_a := hlead (j.val - 1) (by omega) (by omega) (by omega)
      exact hprev hprev_a
    · exact hmid_ne j.val hjlt (not_lt.mp hjr) hje hja
  · change e + 1 < w.length at he1
    obtain ⟨hwa, _, hprev⟩ := he_prop (by omega)
    exact (mem_longStarts a).mpr ⟨hwa, fun _ ↦ by dsimp; exact hprev, he1⟩

/-- If `w` starts with `a` and has length `≥ 2`, then the product of `(longStarts a w).map
(blockVal a h w)` equals `evalSemigroup h w` (or times `h a` if `w` ends with `(¬a, a)`). -/
theorem longBlocks_evalSemigroup {S : Type*} [Semigroup S] (h : α → S)
    {w : List α} (hw : w ≠ []) (hw2 : 2 ≤ w.length) (hw0 : w[0]'(by omega) = a) :
    let ls := longStarts a w
    ∃ hls : ls ≠ [],
      let bs := ls.map (blockVal a h w)
      have hbs : bs ≠ [] := by simp [bs, hls]
      ((∃ hk : w.length - 2 < w.length,
          w[w.length - 2]'hk ≠ a ∧ w[w.length - 1]'(by omega) = a) →
        evalSemigroup h w hw = (evalSemigroup id bs hbs).val * h a) ∧
      ((¬ ∃ hk : w.length - 2 < w.length,
          w[w.length - 2]'hk ≠ a ∧ w[w.length - 1]'(by omega) = a) →
        evalSemigroup h w hw = (evalSemigroup id bs hbs).val) := by
  dsimp only
  set ls := longStarts a w
  have h0lt : 0 < w.length := by omega
  have h0mem : (⟨0, h0lt⟩ : Fin w.length) ∈ ls :=
    (mem_longStarts a).mpr ⟨hw0, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0), by dsimp; omega⟩
  have hls_ne : ls ≠ [] := fun hnil ↦ by rw [hnil] at h0mem; simp at h0mem
  refine ⟨hls_ne, ?_⟩
  have hstep : ∀ (d : ℕ) (t : ℕ) (ht : t < ls.length), ls.length - t = d →
      let bs' := (ls.drop t).map (blockVal a h w)
      have hbs' : bs' ≠ [] := by simp [bs', List.drop_eq_nil_iff]; omega
      let i := ls[t]'ht
      have hdrop_ne : w.drop i.val ≠ [] := by
        rw [ne_eq, List.drop_eq_nil_iff]; have := i.isLt; omega
      ((∃ hk : w.length - 2 < w.length,
          w[w.length - 2]'hk ≠ a ∧ w[w.length - 1]'(by omega) = a) →
        evalSemigroup h (w.drop i.val) hdrop_ne = (evalSemigroup id bs' hbs').val * h a) ∧
      ((¬ ∃ hk : w.length - 2 < w.length,
          w[w.length - 2]'hk ≠ a ∧ w[w.length - 1]'(by omega) = a) →
        evalSemigroup h (w.drop i.val) hdrop_ne = (evalSemigroup id bs' hbs').val) := by
    intro d
    induction d with
    | zero => intro t ht hd; omega
    | succ d ih =>
      intro t ht hd
      dsimp only
      set i := ls[t]'ht
      have hi_mem : i ∈ ls := List.getElem_mem ht
      have hia : w[i] = a := ((mem_longStarts a).mp hi_mem).1
      have hi1 : i.val + 1 < w.length := ((mem_longStarts a).mp hi_mem).2.2
      set e := i.val + blockLen a w i.val
      have he_le : e ≤ w.length := by
        have := blockLen_le_drop a (w := w) i.val
        simp only [List.length_drop] at this; omega
      obtain ⟨hnext_ge, hnext_mem, he_prop⟩ := longStarts_next_spec a hi_mem
      have hdrop_split : w.drop i.val = blockSlice a w i.val ++ w.drop e := by
        dsimp only [blockSlice, e]
        conv_lhs => rw [← List.take_append_drop (blockLen a w i.val) (w.drop i.val)]
        rw [List.drop_drop]
      by_cases he1 : e + 1 < w.length
      · have he_mem : (⟨e, by omega⟩ : Fin w.length) ∈ ls := hnext_mem he1
        obtain ⟨t', ht', hget'⟩ := List.mem_iff_getElem.mp he_mem
        have hpw := pairwise_lt_longStarts a w
        have ht'_eq : t' = t + 1 := by
          have h2 := blockLen_ge_two a hia hi1
          have ht_lt : t < t' := by
            by_contra hle
            rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
            · have := congrArg Fin.val hget'
              dsimp only [e] at this; omega
            · have hlt := List.pairwise_iff_getElem.mp hpw t' t ht' ht hgt
              rw [hget'] at hlt
              have hlt' : e < i.val := hlt
              dsimp only [e] at hlt'; omega
          by_contra hne
          have ht1_lt : t + 1 < ls.length := by omega
          have hlt1 := List.pairwise_iff_getElem.mp hpw t (t + 1) ht ht1_lt (by omega)
          have hlt2 := List.pairwise_iff_getElem.mp hpw (t + 1) t' ht1_lt ht' (by omega)
          have hge := hnext_ge (ls[t + 1]'ht1_lt) (List.getElem_mem ht1_lt) hlt1
          rw [hget'] at hlt2
          have hlt2' : (ls[t + 1]'ht1_lt).val < e := hlt2
          omega
        have ht1 : t + 1 < ls.length := by omega
        have hls_t1 : ls[t + 1]'ht1 = ⟨e, by omega⟩ := by simpa [ht'_eq] using hget'
        have hih := ih (t + 1) ht1 (by omega)
        have hbs_cons : (ls.drop t).map (blockVal a h w) =
            blockVal a h w i :: (ls.drop (t + 1)).map (blockVal a h w) := by
          rw [List.drop_eq_getElem_cons ht, List.map_cons]
        have hbs_tail_ne : (ls.drop (t + 1)).map (blockVal a h w) ≠ [] := by
          simp [List.drop_eq_nil_iff]; omega
        have hev_cons :
            (evalSemigroup id ((ls.drop t).map (blockVal a h w))
              (by simp [List.drop_eq_nil_iff]; omega)).val =
            evalSemigroup h (blockSlice a w i.val) (blockSlice_ne_nil a hia hi1) *
              (evalSemigroup id ((ls.drop (t + 1)).map (blockVal a h w)) hbs_tail_ne).val := by
          rw [evalSemigroup_congr id hbs_cons _ (List.cons_ne_nil _ _),
            evalSemigroup_cons id (blockVal a h w i) hbs_tail_ne, RightIdeal.mul_val, id_eq,
            blockVal_val_of_mem a h hi_mem]
        have hdrop_e_ne : w.drop e ≠ [] := by rw [ne_eq, List.drop_eq_nil_iff]; omega
        have hdrop_ev : evalSemigroup h (w.drop i.val)
            (by rw [ne_eq, List.drop_eq_nil_iff]; omega) =
            evalSemigroup h (blockSlice a w i.val) (blockSlice_ne_nil a hia hi1) *
              evalSemigroup h (w.drop e) hdrop_e_ne := by
          rw [evalSemigroup_congr h hdrop_split _
              (List.append_ne_nil_of_left_ne_nil (blockSlice_ne_nil a hia hi1) _),
            evalSemigroup_append]
        rw [hdrop_ev, hev_cons]
        have hih_e : ((∃ hk : w.length - 2 < w.length,
            w[w.length - 2]'hk ≠ a ∧ w[w.length - 1]'(by omega) = a) →
            evalSemigroup h (w.drop e) hdrop_e_ne =
              (evalSemigroup id ((ls.drop (t + 1)).map (blockVal a h w)) hbs_tail_ne).val * h a) ∧
          ((¬ ∃ hk : w.length - 2 < w.length,
            w[w.length - 2]'hk ≠ a ∧ w[w.length - 1]'(by omega) = a) →
            evalSemigroup h (w.drop e) hdrop_e_ne =
              (evalSemigroup id ((ls.drop (t + 1)).map (blockVal a h w)) hbs_tail_ne).val) := by
          simpa [hls_t1] using hih
        exact ⟨fun hend ↦ by rw [hih_e.1 hend, mul_assoc], fun hno ↦ by rw [hih_e.2 hno]⟩
      · have ht_last : t + 1 = ls.length := by
          by_contra hne
          have ht1 : t + 1 < ls.length := by omega
          have hpw := pairwise_lt_longStarts a w
          have hlt := List.pairwise_iff_getElem.mp hpw t (t + 1) ht ht1 (by omega)
          have hge := hnext_ge (ls[t + 1]'ht1) (List.getElem_mem ht1) hlt
          have h1 := ((mem_longStarts a).mp (List.getElem_mem ht1)).2.2
          omega
        have hbs_single : (ls.drop t).map (blockVal a h w) = [blockVal a h w i] := by
          rw [List.drop_eq_getElem_cons ht, List.drop_eq_nil_iff.mpr (by omega), List.map_singleton]
        have hbs_val :
            (evalSemigroup id ((ls.drop t).map (blockVal a h w))
              (by simp [List.drop_eq_nil_iff]; omega)).val =
            evalSemigroup h (blockSlice a w i.val) (blockSlice_ne_nil a hia hi1) := by
          rw [evalSemigroup_congr id hbs_single _ (List.cons_ne_nil _ _),
            evalSemigroup_singleton, id_eq, blockVal_val_of_mem a h hi_mem]
        rw [hbs_val]
        rcases (by omega : e = w.length ∨ e + 1 = w.length) with he_end | he_prev
        · have hnot_end : ¬ ∃ hk : w.length - 2 < w.length,
              w[w.length - 2]'hk ≠ a ∧ w[w.length - 1]'(by omega) = a := by
            rintro ⟨hk, hne2, ha1⟩
            have hi_le : i.val ≤ w.length - 2 := by omega
            set r := countLeadA a (w.drop i.val)
            by_cases hlt_r : w.length - 2 < i.val + r
            · have h1 : (w.drop i.val).take r = List.replicate r a :=
                take_countLeadA a (w.drop i.val)
              have hidx : (w.length - 2) - i.val < ((w.drop i.val).take r).length := by
                rw [h1, List.length_replicate]; omega
              have hget : ((w.drop i.val).take r)[(w.length - 2) - i.val]'hidx = a := by simp [h1]
              rw [List.getElem_take, List.getElem_drop] at hget
              exact hne2 (by simpa [Nat.add_sub_cancel' hi_le] using hget)
            · have hidx : (w.length - 1) - (i.val + r) <
                  (prefixBeforeA a (w.drop (i.val + r))).length := by
                have hbl : blockLen a w i.val = r + (prefixBeforeA a (w.drop (i.val + r))).length :=
                  rfl
                dsimp only [e] at he_end
                omega
              obtain ⟨_, _, hne1⟩ := prefixBeforeA_getElem a hidx
              rw [List.getElem_drop] at hne1
              exact hne1
                (by simpa [Nat.add_sub_cancel' (by omega : i.val + r ≤ w.length - 1)] using ha1)
          refine ⟨fun hend ↦ absurd hend hnot_end, fun _ ↦ ?_⟩
          have hde : w.drop e = [] := List.drop_eq_nil_iff.mpr (by omega)
          have hweq : w.drop i.val = blockSlice a w i.val := by
            rw [hdrop_split, hde, List.append_nil]
          exact evalSemigroup_congr h hweq _ (blockSlice_ne_nil a hia hi1)
        · obtain ⟨hwa, _, hprev⟩ := he_prop (by omega)
          have hend_true : ∃ hk : w.length - 2 < w.length,
              w[w.length - 2]'hk ≠ a ∧ w[w.length - 1]'(by omega) = a :=
            ⟨by omega, by simpa [show w.length - 2 = e - 1 by omega] using hprev,
              by simpa [show w.length - 1 = e by omega] using hwa⟩
          refine ⟨fun _ ↦ ?_, fun hno ↦ absurd hend_true hno⟩
          have hde : w.drop e = [a] := by
            rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_iff.mpr (by omega), hwa]
          rw [evalSemigroup_congr h (by rw [hdrop_split, hde]) _
              (List.append_ne_nil_of_left_ne_nil (blockSlice_ne_nil a hia hi1) _),
            evalSemigroup_append h (blockSlice_ne_nil a hia hi1) (List.cons_ne_nil a []),
            evalSemigroup_singleton]
  have h0_lt : 0 < ls.length := List.length_pos_of_ne_nil hls_ne
  have hls0 : ls[0]'h0_lt = ⟨0, h0lt⟩ := by
    obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp h0mem
    cases t with
    | zero => exact hget
    | succ t' =>
      have hpw := pairwise_lt_longStarts a w
      have hlt := List.pairwise_iff_getElem.mp hpw 0 (t' + 1) h0_lt ht (Nat.zero_lt_succ t')
      rw [hget] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
  simpa [hls0] using hstep ls.length 0 h0_lt (by omega)

end LongBlocks

end Papers.arxiv_2310_03817
