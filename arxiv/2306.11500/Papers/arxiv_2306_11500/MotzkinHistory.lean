module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "A Remark on
   Continued Fractions for Permutations and D-Permutations with a Weight -1 per Cycle",
   arXiv:2306.11500, https://arxiv.org/abs/2306.11500, DOI: https://doi.org/10.37236/12149.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Papers.arxiv_2306_11500.Defs

import Mathlib.Data.Finset.Sort

/-!
# Motzkin Histories and Prefix Automaton for Permutations and D-Permutations

This module develops the Motzkin-history representation underlying the Sokal--Zeng master
J-fraction (Theorem 2.9 of [Sokal--Zeng 2022]) and the Deb--Sokal master T-fraction for
D-permutations (Theorem 3.11 of [Deb--Sokal 2022]):

1. `MotzkinStepLabel` and `MotzkinHistoryPath`: labeled Motzkin paths recording at each step
   the 5-way cycle classification (`cval`, `cpeak`, `cdrise`, `cdfall`, `fix`) together with the
   index-refined crossing/nesting rank `ℓ`, plus `MotzkinHistoryPath.IsDPerm` characterizing
   D-permutations.
2. `permHeight` and exact extraction `historyOfPerm`: maps `σ : Perm (Fin n)` to a Motzkin
   history of length `n` from height `0` to `0`, preserving all five families of cycle-type
   and crossing/nesting weights (`weight_historyOfPerm`, `dpermWeight_historyOfPerm`).
-/

@[expose] public section

namespace Papers.arxiv_2306_11500

open Combinatorics
open Equiv
open Equiv.Perm

/-! ### Labeled Motzkin histories -/

section MotzkinHistoryTypes

/-- History label attached to a `MotzkinStep` starting at height `h`. -/
inductive MotzkinStepLabel : MotzkinStep → ℕ → Type
  | up (h : ℕ) (ℓ : Fin (h + 1)) : MotzkinStepLabel .up h
  | levelFix (h : ℕ) : MotzkinStepLabel .level h
  | levelCdrise (h : ℕ) (ℓ : Fin h) : MotzkinStepLabel .level h
  | levelCdfall (h : ℕ) (ℓ : Fin h) : MotzkinStepLabel .level h
  | down (h : ℕ) (ℓ : Fin h) : MotzkinStepLabel .down h
  deriving DecidableEq

namespace MotzkinStepLabel

/-- Equivalence between level step labels at height `h` and `Unit ⊕ Fin h ⊕ Fin h`. -/
def levelEquiv (h : ℕ) :
    MotzkinStepLabel .level h ≃ Unit ⊕ Fin h ⊕ Fin h where
  toFun
    | .levelFix _ => Sum.inl ()
    | .levelCdrise _ ℓ => Sum.inr (Sum.inl ℓ)
    | .levelCdfall _ ℓ => Sum.inr (Sum.inr ℓ)
  invFun
    | Sum.inl () => .levelFix h
    | Sum.inr (Sum.inl ℓ) => .levelCdrise h ℓ
    | Sum.inr (Sum.inr ℓ) => .levelCdfall h ℓ
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ℓ | ℓ <;> rfl

instance instFintype : ∀ (s : MotzkinStep) (h : ℕ), Fintype (MotzkinStepLabel s h)
  | .up, h =>
    Fintype.ofEquiv (Fin (h + 1))
      ⟨fun ℓ ↦ .up h ℓ, fun | .up _ ℓ => ℓ, fun _ ↦ rfl, fun | .up _ _ => rfl⟩
  | .level, h => Fintype.ofEquiv (Unit ⊕ Fin h ⊕ Fin h) (levelEquiv h).symm
  | .down, h =>
    Fintype.ofEquiv (Fin h)
      ⟨fun ℓ ↦ .down h ℓ, fun | .down _ ℓ => ℓ, fun _ ↦ rfl, fun | .down _ _ => rfl⟩

/-- Weight of a `MotzkinStepLabel` for the master J-fraction (`a, b, c, d, e`). -/
def weight {A : Type*} (a b c d : ℕ → ℕ → A) (e : ℕ → A) :
    ∀ {s : MotzkinStep} {h : ℕ}, MotzkinStepLabel s h → A
  | .up, h, .up _ ℓ => a ℓ.1 (h - ℓ.1)
  | .level, h, .levelFix _ => e h
  | .level, h, .levelCdrise _ ℓ => d ℓ.1 (h - 1 - ℓ.1)
  | .level, h, .levelCdfall _ ℓ => c ℓ.1 (h - 1 - ℓ.1)
  | .down, h, .down _ ℓ => b ℓ.1 (h - 1 - ℓ.1)

/-- Parity-sensitive weight of a `MotzkinStepLabel` for the master T-fraction (`a, b, c, d, e, f`):
`isEven = true` (`Even (i : ℕ)`, odd 1-based position) uses `f` on fixed points, while
`isEven = false` (`Odd (i : ℕ)`, even 1-based position) uses `e` on fixed points. -/
def dpermWeight {A : Type*} (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) :
    ∀ {s : MotzkinStep} {h : ℕ}, MotzkinStepLabel s h → A
  | .up, h, .up _ ℓ => a ℓ.1 (h - ℓ.1)
  | .level, h, .levelFix _ => if isEven then f h else e h
  | .level, h, .levelCdrise _ ℓ => d ℓ.1 (h - 1 - ℓ.1)
  | .level, h, .levelCdfall _ ℓ => c ℓ.1 (h - 1 - ℓ.1)
  | .down, h, .down _ ℓ => b ℓ.1 (h - 1 - ℓ.1)

/-- D-permutation admissibility of a step label at parity `isEven` (`true` for even 0-based
index, `false` for odd 0-based index). -/
def IsDPermStep (isEven : Bool) : ∀ {s : MotzkinStep} {h : ℕ}, MotzkinStepLabel s h → Prop
  | .up, _, _ => isEven = true
  | .down, _, _ => isEven = false
  | .level, _, .levelFix _ => True
  | .level, _, .levelCdrise _ _ => isEven = true
  | .level, _, .levelCdfall _ _ => isEven = false

instance instDecidableIsDPermStep (isEven : Bool) :
    ∀ {s : MotzkinStep} {h : ℕ} (lbl : MotzkinStepLabel s h),
      Decidable (lbl.IsDPermStep isEven)
  | .up, _, .up _ _ => inferInstanceAs (Decidable (isEven = true))
  | .down, _, .down _ _ => inferInstanceAs (Decidable (isEven = false))
  | .level, _, .levelFix _ => inferInstanceAs (Decidable True)
  | .level, _, .levelCdrise _ _ => inferInstanceAs (Decidable (isEven = true))
  | .level, _, .levelCdfall _ _ => inferInstanceAs (Decidable (isEven = false))

@[simp] theorem weight_up {A : Type*} (a b c d : ℕ → ℕ → A) (e : ℕ → A) (h : ℕ) (ℓ : Fin (h + 1)) :
    (up h ℓ).weight a b c d e = a ℓ.1 (h - ℓ.1) := rfl

@[simp] theorem weight_levelFix {A : Type*} (a b c d : ℕ → ℕ → A) (e : ℕ → A) (h : ℕ) :
    (levelFix h).weight a b c d e = e h := rfl

@[simp] theorem weight_levelCdrise {A : Type*} (a b c d : ℕ → ℕ → A) (e : ℕ → A)
    (h : ℕ) (ℓ : Fin h) :
    (levelCdrise h ℓ).weight a b c d e = d ℓ.1 (h - 1 - ℓ.1) := rfl

@[simp] theorem weight_levelCdfall {A : Type*} (a b c d : ℕ → ℕ → A) (e : ℕ → A)
    (h : ℕ) (ℓ : Fin h) :
    (levelCdfall h ℓ).weight a b c d e = c ℓ.1 (h - 1 - ℓ.1) := rfl

@[simp] theorem weight_down {A : Type*} (a b c d : ℕ → ℕ → A) (e : ℕ → A) (h : ℕ) (ℓ : Fin h) :
    (down h ℓ).weight a b c d e = b ℓ.1 (h - 1 - ℓ.1) := rfl

@[simp] theorem dpermWeight_up {A : Type*} (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool)
    (h : ℕ) (ℓ : Fin (h + 1)) :
    (up h ℓ).dpermWeight a b c d e f isEven = a ℓ.1 (h - ℓ.1) := rfl

@[simp] theorem dpermWeight_levelFix {A : Type*} (a b c d : ℕ → ℕ → A) (e f : ℕ → A)
    (isEven : Bool) (h : ℕ) :
    (levelFix h).dpermWeight a b c d e f isEven = if isEven then f h else e h := rfl

@[simp] theorem dpermWeight_levelCdrise {A : Type*} (a b c d : ℕ → ℕ → A) (e f : ℕ → A)
    (isEven : Bool) (h : ℕ) (ℓ : Fin h) :
    (levelCdrise h ℓ).dpermWeight a b c d e f isEven = d ℓ.1 (h - 1 - ℓ.1) := rfl

@[simp] theorem dpermWeight_levelCdfall {A : Type*} (a b c d : ℕ → ℕ → A) (e f : ℕ → A)
    (isEven : Bool) (h : ℕ) (ℓ : Fin h) :
    (levelCdfall h ℓ).dpermWeight a b c d e f isEven = c ℓ.1 (h - 1 - ℓ.1) := rfl

@[simp] theorem dpermWeight_down {A : Type*} (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool)
    (h : ℕ) (ℓ : Fin h) :
    (down h ℓ).dpermWeight a b c d e f isEven = b ℓ.1 (h - 1 - ℓ.1) := rfl

@[simp] theorem isDPermStep_up (isEven : Bool) (h : ℕ) (ℓ : Fin (h + 1)) :
    (up h ℓ).IsDPermStep isEven ↔ isEven = true := Iff.rfl

@[simp] theorem isDPermStep_down (isEven : Bool) (h : ℕ) (ℓ : Fin h) :
    (down h ℓ).IsDPermStep isEven ↔ isEven = false := Iff.rfl

@[simp] theorem isDPermStep_levelFix (isEven : Bool) (h : ℕ) :
    (levelFix h).IsDPermStep isEven ↔ True := Iff.rfl

@[simp] theorem isDPermStep_levelCdrise (isEven : Bool) (h : ℕ) (ℓ : Fin h) :
    (levelCdrise h ℓ).IsDPermStep isEven ↔ isEven = true := Iff.rfl

@[simp] theorem isDPermStep_levelCdfall (isEven : Bool) (h : ℕ) (ℓ : Fin h) :
    (levelCdfall h ℓ).IsDPermStep isEven ↔ isEven = false := Iff.rfl

end MotzkinStepLabel

/-- A **Motzkin history path** of length `p` from height `j` to height `l`. -/
inductive MotzkinHistoryPath : ℕ → ℕ → ℕ → Type
  | nil (j : ℕ) : MotzkinHistoryPath 0 j j
  | cons {p j k l : ℕ} (s : MotzkinStep) (hs : s.nextHeight? j = some k)
      (lbl : MotzkinStepLabel s j) (tail : MotzkinHistoryPath p k l) :
      MotzkinHistoryPath (p + 1) j l
  deriving DecidableEq

namespace MotzkinHistoryPath

/-- Decomposition of length-`p + 1` Motzkin histories by their first step and label. -/
def equivSuccLeft (p j l : ℕ) :
    MotzkinHistoryPath (p + 1) j l ≃
      (Σ _ : MotzkinStepLabel .up j, MotzkinHistoryPath p (j + 1) l) ⊕
      (Σ _ : MotzkinStepLabel .level j, MotzkinHistoryPath p j l) ⊕
      (match j with
        | 0 => Empty
        | j' + 1 => Σ _ : MotzkinStepLabel .down (j' + 1), MotzkinHistoryPath p j' l) where
  toFun
    | .cons .up hs lbl tail => Sum.inl ⟨lbl, Option.some.inj hs ▸ tail⟩
    | .cons .level hs lbl tail => Sum.inr (Sum.inl ⟨lbl, Option.some.inj hs ▸ tail⟩)
    | .cons .down hs lbl tail =>
      match j, hs, lbl, tail with
      | 0, hs, _, _ => False.elim (by simp at hs)
      | _ + 1, hs, lbl, tail => Sum.inr (Sum.inr ⟨lbl, Option.some.inj hs ▸ tail⟩)
  invFun
    | Sum.inl ⟨lbl, tail⟩ => .cons .up rfl lbl tail
    | Sum.inr (Sum.inl ⟨lbl, tail⟩) => .cons .level rfl lbl tail
    | Sum.inr (Sum.inr y) =>
      match j, y with
      | 0, y => y.elim
      | _ + 1, ⟨lbl, tail⟩ => .cons .down rfl lbl tail
  left_inv ω := by
    cases ω with
    | @cons _ _ k _ s hs _lbl _tail =>
      cases s with
      | up => obtain rfl : j + 1 = k := Option.some.inj hs; rfl
      | level => obtain rfl : j = k := Option.some.inj hs; rfl
      | down =>
        cases j with
        | zero => simp at hs
        | succ j' => obtain rfl : j' = k := Option.some.inj hs; rfl
  right_inv x := by
    rcases x with ⟨_, _⟩ | ⟨_, _⟩ | y
    · rfl
    · rfl
    · cases j with
      | zero => exact y.elim
      | succ j' => rfl

instance instFintype : ∀ {p j l : ℕ}, Fintype (MotzkinHistoryPath p j l)
  | 0, j, l =>
    if h : j = l then ⟨{h ▸ nil j}, fun ω ↦ by cases ω; simp⟩
    else ⟨∅, fun ω ↦ by cases ω; exact False.elim (h rfl)⟩
  | p + 1, j, l =>
    let _ : Fintype (MotzkinHistoryPath p (j + 1) l) := instFintype
    let _ : Fintype (MotzkinHistoryPath p j l) := instFintype
    let _ : Fintype (match j with
        | 0 => Empty
        | j' + 1 => Σ _ : MotzkinStepLabel .down (j' + 1), MotzkinHistoryPath p j' l) :=
      match j with
      | 0 => inferInstanceAs (Fintype Empty)
      | j' + 1 =>
        let _ : Fintype (MotzkinHistoryPath p j' l) := instFintype
        inferInstance
    Fintype.ofEquiv _ (equivSuccLeft p j l).symm

/-- Multiplicative weight of a `MotzkinHistoryPath` with parameters `a, b, c, d, e`. -/
def weight {A : Type*} [Mul A] [One A] (a b c d : ℕ → ℕ → A) (e : ℕ → A)
    {p j l : ℕ} : MotzkinHistoryPath p j l → A
  | .nil _ => 1
  | .cons _ _ lbl tail => lbl.weight a b c d e * tail.weight a b c d e

@[simp] theorem weight_nil {A : Type*} [Mul A] [One A] (a b c d : ℕ → ℕ → A) (e : ℕ → A)
    (j : ℕ) : (nil j).weight a b c d e = 1 := rfl

@[simp] theorem weight_cons {A : Type*} [Mul A] [One A] (a b c d : ℕ → ℕ → A) (e : ℕ → A)
    {p j k l : ℕ} (s : MotzkinStep) (hs : s.nextHeight? j = some k)
    (lbl : MotzkinStepLabel s j) (tail : MotzkinHistoryPath p k l) :
    (cons s hs lbl tail).weight a b c d e = lbl.weight a b c d e * tail.weight a b c d e := rfl

/-- Parity-sensitive multiplicative weight of a `MotzkinHistoryPath` with parameters
`a, b, c, d, e, f`, starting at step parity `isEven`. -/
def dpermWeight {A : Type*} [Mul A] [One A] (a b c d : ℕ → ℕ → A) (e f : ℕ → A)
    (isEven : Bool) {p j l : ℕ} : MotzkinHistoryPath p j l → A
  | .nil _ => 1
  | .cons _ _ lbl tail =>
      lbl.dpermWeight a b c d e f isEven * tail.dpermWeight a b c d e f (!isEven)

@[simp] theorem dpermWeight_nil {A : Type*} [Mul A] [One A] (a b c d : ℕ → ℕ → A)
    (e f : ℕ → A) (isEven : Bool) (j : ℕ) : (nil j).dpermWeight a b c d e f isEven = 1 := rfl

@[simp] theorem dpermWeight_cons {A : Type*} [Mul A] [One A] (a b c d : ℕ → ℕ → A)
    (e f : ℕ → A) (isEven : Bool) {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (lbl : MotzkinStepLabel s j)
    (tail : MotzkinHistoryPath p k l) :
    (cons s hs lbl tail).dpermWeight a b c d e f isEven =
      lbl.dpermWeight a b c d e f isEven * tail.dpermWeight a b c d e f (!isEven) := rfl

/-- Predicate asserting that every step of a `MotzkinHistoryPath` is D-permutation admissible
starting from step parity `isEven`. -/
def IsDPerm (isEven : Bool) : ∀ {p j l : ℕ}, MotzkinHistoryPath p j l → Prop
  | 0, _, _, .nil _ => True
  | _ + 1, _, _, .cons _ _ lbl tail => lbl.IsDPermStep isEven ∧ tail.IsDPerm (!isEven)

instance instDecidableIsDPerm (isEven : Bool) :
    ∀ {p j l : ℕ} (ω : MotzkinHistoryPath p j l), Decidable (ω.IsDPerm isEven)
  | 0, _, _, .nil _ => inferInstanceAs (Decidable True)
  | _ + 1, _, _, .cons _ _ lbl tail =>
    let _ := instDecidableIsDPerm (!isEven) tail
    inferInstanceAs (Decidable (lbl.IsDPermStep isEven ∧ tail.IsDPerm (!isEven)))

@[simp] theorem isDPerm_nil (isEven : Bool) (j : ℕ) :
    (MotzkinHistoryPath.nil j).IsDPerm isEven ↔ True := Iff.rfl

@[simp] theorem isDPerm_cons (isEven : Bool) {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (lbl : MotzkinStepLabel s j)
    (tail : MotzkinHistoryPath p k l) :
    (cons s hs lbl tail).IsDPerm isEven ↔ lbl.IsDPermStep isEven ∧ tail.IsDPerm (!isEven) :=
  Iff.rfl

/-- Cast the starting height of a `MotzkinHistoryPath`. -/
def castStart {p j₁ j₂ l : ℕ} (h : j₁ = j₂) (ω : MotzkinHistoryPath p j₁ l) :
    MotzkinHistoryPath p j₂ l :=
  h ▸ ω

@[simp] theorem weight_castStart {A : Type*} [Mul A] [One A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) {p j₁ j₂ l : ℕ} (h : j₁ = j₂)
    (ω : MotzkinHistoryPath p j₁ l) :
    (ω.castStart h).weight a b c d e = ω.weight a b c d e := by
  subst h; rfl

@[simp] theorem dpermWeight_castStart {A : Type*} [Mul A] [One A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (isEven : Bool) {p j₁ j₂ l : ℕ} (h : j₁ = j₂)
    (ω : MotzkinHistoryPath p j₁ l) :
    (ω.castStart h).dpermWeight a b c d e f isEven = ω.dpermWeight a b c d e f isEven := by
  subst h; rfl

@[simp] theorem isDPerm_castStart (isEven : Bool) {p j₁ j₂ l : ℕ} (h : j₁ = j₂)
    (ω : MotzkinHistoryPath p j₁ l) :
    (ω.castStart h).IsDPerm isEven ↔ ω.IsDPerm isEven := by
  subst h; rfl

@[simp] theorem castStart_rfl {p j l : ℕ} (h : j = j) (ω : MotzkinHistoryPath p j l) :
    ω.castStart h = ω := rfl

theorem castStart_heq {p j₁ j₂ l : ℕ} (h : j₁ = j₂) (ω : MotzkinHistoryPath p j₁ l) :
    HEq (ω.castStart h) ω := by
  subst h; rfl

end MotzkinHistoryPath

end MotzkinHistoryTypes

/-! ### Extraction of the Motzkin history from a permutation -/

section Extraction

attribute [local instance] instDecidablePredIsCyclePeakAt instDecidablePredIsCycleValleyAt
  instDecidablePredIsCycleDoubleRiseAt instDecidablePredIsCycleDoubleFallAt

/-- Height of `σ : Perm (Fin n)` at cut `m : ℕ` (`0 ≤ m ≤ n`), defined as the number of upper
arcs originating strictly before `m` and terminating at or after `m`. -/
def permHeight {n : ℕ} (σ : Perm (Fin n)) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < m ∧ m ≤ (σ x : ℕ)).card

theorem permHeight_def {n : ℕ} (σ : Perm (Fin n)) (m : ℕ) :
    permHeight σ m =
      (Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < m ∧ m ≤ (σ x : ℕ)).card := rfl

@[simp] theorem permHeight_zero {n : ℕ} (σ : Perm (Fin n)) : permHeight σ 0 = 0 := by
  simp [permHeight]

@[simp] theorem permHeight_self {n : ℕ} (σ : Perm (Fin n)) : permHeight σ n = 0 := by
  rw [permHeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun x _ ⟨_, hle⟩ ↦ not_lt_of_ge hle (σ x).isLt

theorem permHeight_eq_vCard {n : ℕ} (σ : Perm (Fin n)) (m : ℕ) :
    permHeight σ m =
      (Finset.univ.filter fun y : Fin n ↦ (y : ℕ) < m ∧ m ≤ (σ⁻¹ y : ℕ)).card := by
  let U : Finset (Fin n) := Finset.univ.filter fun x ↦ (x : ℕ) < m ∧ m ≤ (σ x : ℕ)
  let V : Finset (Fin n) := Finset.univ.filter fun y ↦ (y : ℕ) < m ∧ m ≤ (σ⁻¹ y : ℕ)
  let C₁ : Finset (Fin n) := Finset.univ.filter fun x ↦ (x : ℕ) < m ∧ (σ x : ℕ) < m
  let C₂ : Finset (Fin n) := Finset.univ.filter fun y ↦ (y : ℕ) < m ∧ (σ⁻¹ y : ℕ) < m
  have hU : U ∪ C₁ = Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < m := by
    ext x
    simp only [U, C₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hV : V ∪ C₂ = Finset.univ.filter fun y : Fin n ↦ (y : ℕ) < m := by
    ext y
    simp only [V, C₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj1 : Disjoint U C₁ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    simp only [U, C₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    omega
  have hdisj2 : Disjoint V C₂ := Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
    simp only [V, C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    omega
  have hC : C₁.card = C₂.card := by
    refine Finset.card_bij (fun x _ ↦ σ x) ?_ ?_ ?_
    · intro x hx
      simp only [C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, by simpa using hx.1⟩
    · intro x₁ _ x₂ _ h; exact σ.injective h
    · intro y hy
      simp only [C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨σ⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2, by simpa using hy.1⟩,
        by simp⟩
  have h1 := congrArg Finset.card hU
  have h2 := congrArg Finset.card hV
  rw [Finset.card_union_of_disjoint hdisj1] at h1
  rw [Finset.card_union_of_disjoint hdisj2] at h2
  rw [permHeight]
  change U.card = V.card
  omega

theorem permHeight_succ_eq {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    permHeight σ ((i : ℕ) + 1) =
      if σ.IsCycleValleyAt i then permHeight σ i + 1
      else if σ.IsCyclePeakAt i then permHeight σ i - 1
      else permHeight σ i := by
  let U0 : Finset (Fin n) := Finset.univ.filter fun x ↦ (x : ℕ) < i ∧ (i : ℕ) ≤ (σ x : ℕ)
  let U1 : Finset (Fin n) :=
    Finset.univ.filter fun x ↦ (x : ℕ) < (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ (σ x : ℕ)
  let Umid : Finset (Fin n) := Finset.univ.filter fun x ↦ (x : ℕ) < i ∧ (i : ℕ) + 1 ≤ (σ x : ℕ)
  have hsplit0 : U0 = (if (σ⁻¹ i : ℕ) < i then {σ⁻¹ i} else ∅) ∪ Umid := by
    ext x
    simp only [U0, Umid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hinv
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hge⟩
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact Or.inl ((σ.eq_symm_apply).mpr (Fin.ext heq.symm))
        · exact Or.inr ⟨hx, hlt⟩
      · rintro (rfl | ⟨hx, hgt⟩)
        · exact ⟨hinv, by simp⟩
        · exact ⟨hx, by omega⟩
    · simp only [Finset.notMem_empty, false_or]
      refine ⟨fun ⟨hx, hge⟩ ↦ ⟨hx, lt_of_le_of_ne hge fun h ↦ hinv ?_⟩,
        fun ⟨hx, hgt⟩ ↦ ⟨hx, by omega⟩⟩
      have hxeq : x = σ⁻¹ i := (σ.eq_symm_apply).mpr (Fin.ext h.symm)
      simpa [hxeq] using hx
  have hdisj0 : Disjoint (if (σ⁻¹ i : ℕ) < i then {σ⁻¹ i} else ∅) Umid := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    split_ifs at hx1 with hinv
    · simp only [Finset.mem_singleton] at hx1
      simp only [Umid, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
      have hge : (i : ℕ) + 1 ≤ (σ x : ℕ) := hx2.2
      simp only [hx1, Perm.inv_def, Equiv.apply_symm_apply] at hge
      omega
    · simp at hx1
  have hsplit1 : U1 = (if (i : ℕ) < σ i then {i} else ∅) ∪ Umid := by
    ext x
    simp only [U1, Umid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hgt
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hge⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hx) with heq | hlt
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨hlt, hge⟩
      · rintro (rfl | ⟨hx, hge⟩)
        · exact ⟨Nat.lt_succ_self _, hgt⟩
        · exact ⟨by omega, hge⟩
    · simp only [Finset.notMem_empty, false_or]
      refine ⟨fun ⟨hx, hge⟩ ↦ ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun h ↦ hgt ?_, hge⟩,
        fun ⟨hx, hge⟩ ↦ ⟨by omega, hge⟩⟩
      have hxeq : x = i := Fin.ext h
      subst hxeq
      exact hge
  have hdisj1 : Disjoint (if (i : ℕ) < σ i then {i} else ∅) Umid := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    split_ifs at hx1 with hgt
    · simp only [Finset.mem_singleton] at hx1
      simp only [Umid, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
      rw [hx1] at hx2
      exact absurd hx2.1 (lt_irrefl _)
    · simp at hx1
  have hc0 := congrArg Finset.card hsplit0
  have hc1 := congrArg Finset.card hsplit1
  rw [Finset.card_union_of_disjoint hdisj0] at hc0
  rw [Finset.card_union_of_disjoint hdisj1] at hc1
  have hcard0 : (if (σ⁻¹ i : ℕ) < (i : ℕ) then ({σ⁻¹ i} : Finset (Fin n)) else ∅).card =
      if (σ⁻¹ i : ℕ) < (i : ℕ) then 1 else 0 := by
    split_ifs <;> simp
  have hcard1 : (if (i : ℕ) < (σ i : ℕ) then ({i} : Finset (Fin n)) else ∅).card =
      if (i : ℕ) < (σ i : ℕ) then 1 else 0 := by
    split_ifs <;> simp
  rw [hcard0] at hc0
  rw [hcard1] at hc1
  change U1.card = _
  have hU0 : permHeight σ i = U0.card := rfl
  rw [← hU0] at hc0
  by_cases hv : σ.IsCycleValleyAt i
  · have h1 : ¬ ((σ⁻¹ i : ℕ) < (i : ℕ)) := Nat.not_lt.mpr (Nat.le_of_lt (Fin.lt_def.mp hv.1))
    have h2 : (i : ℕ) < (σ i : ℕ) := Fin.lt_def.mp hv.2
    simp only [hv, h1, h2, ↓reduceIte, zero_add] at hc0 hc1 ⊢
    omega
  · by_cases hp : σ.IsCyclePeakAt i
    · have h1 : (σ⁻¹ i : ℕ) < (i : ℕ) := Fin.lt_def.mp hp.1
      have h2 : ¬ ((i : ℕ) < (σ i : ℕ)) := Nat.not_lt.mpr (Nat.le_of_lt (Fin.lt_def.mp hp.2))
      simp only [hv, hp, h1, h2, ↓reduceIte, zero_add] at hc0 hc1 ⊢
      omega
    · have hequiv : ((σ⁻¹ i : ℕ) < (i : ℕ)) ↔ ((i : ℕ) < (σ i : ℕ)) := by
        constructor
        · intro hlt
          have hlt' : σ⁻¹ i < i := Fin.lt_def.mpr hlt
          by_contra hle
          have hle' : σ i ≤ i := Fin.le_def.mpr (Nat.not_lt.mp hle)
          rcases eq_or_lt_of_le hle' with heq | hlt2
          · exact hlt'.ne ((σ.inv_eq_iff_eq).mpr heq.symm)
          · exact hp ⟨hlt', hlt2⟩
        · intro hgt
          have hgt' : i < σ i := Fin.lt_def.mpr hgt
          by_contra hle
          have hle' : i ≤ σ⁻¹ i := Fin.le_def.mpr (Nat.not_lt.mp hle)
          rcases eq_or_lt_of_le hle' with heq | hlt2
          · exact hgt'.ne ((σ.inv_eq_iff_eq).mp heq.symm)
          · exact hv ⟨hlt2, hgt'⟩
      by_cases hgt : (i : ℕ) < (σ i : ℕ)
      · have hinv : (σ⁻¹ i : ℕ) < (i : ℕ) := hequiv.mpr hgt
        simp only [hv, hp, hgt, hinv, ↓reduceIte] at hc0 hc1 ⊢
        omega
      · have hinv : ¬ ((σ⁻¹ i : ℕ) < (i : ℕ)) := mt hequiv.mp hgt
        simp only [hv, hp, hgt, hinv, ↓reduceIte, zero_add] at hc0 hc1 ⊢
        omega

theorem upperCrossingsAt_add_upperNestingsAt_of_cval {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hi : σ.IsCycleValleyAt i) :
    σ.upperCrossingsAt i + σ.upperNestingsAt i = permHeight σ i := by
  let A := Finset.univ.filter fun x : Fin n ↦ x < i ∧ i < σ x ∧ σ x < σ i
  let B := Finset.univ.filter fun x : Fin n ↦ x < i ∧ i < σ i ∧ σ i < σ x
  let U := Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < (i : ℕ) ∧ (i : ℕ) ≤ (σ x : ℕ)
  have hAB : A ∪ B = U := by
    ext x
    simp only [A, B, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨hx, le_of_lt h1⟩
      · exact ⟨hx, le_of_lt (lt_trans h1 h2)⟩
    · rintro ⟨hx, hge⟩
      have hne_i : σ x ≠ i := fun heq ↦ by
        have hxeq : x = σ⁻¹ i := (σ.eq_symm_apply).mpr heq
        exact not_lt_of_ge (le_of_lt hi.1) (hxeq ▸ hx)
      have hgt_i : i < σ x := lt_of_le_of_ne hge hne_i.symm
      rcases lt_trichotomy (σ x) (σ i) with hlt | heq | hgt
      · exact Or.inl ⟨hx, hgt_i, hlt⟩
      · exact absurd (Fin.val_eq_of_eq (σ.injective heq)) hx.ne
      · exact Or.inr ⟨hx, hi.2, hgt⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hA hB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    exact lt_asymm hA.2.2 hB.2.2
  have hc := congrArg Finset.card hAB
  rw [Finset.card_union_of_disjoint hdisj] at hc
  simpa [upperCrossingsAt_def, upperNestingsAt_def, permHeight, A, B, U] using hc

theorem upperCrossingsAt_add_upperNestingsAt_of_cdrise {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hi : σ.IsCycleDoubleRiseAt i) :
    0 < permHeight σ i ∧ σ.upperCrossingsAt i + σ.upperNestingsAt i = permHeight σ i - 1 := by
  let A := Finset.univ.filter fun x : Fin n ↦ x < i ∧ i < σ x ∧ σ x < σ i
  let B := Finset.univ.filter fun x : Fin n ↦ x < i ∧ i < σ i ∧ σ i < σ x
  let U := Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < (i : ℕ) ∧ (i : ℕ) ≤ (σ x : ℕ)
  have hmem : σ⁻¹ i ∈ U := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi.1, by simp⟩
  have hpos : 0 < permHeight σ i := Finset.card_pos.mpr ⟨σ⁻¹ i, hmem⟩
  have hAB : insert (σ⁻¹ i) (A ∪ B) = U := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, A, B, U, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | ⟨hx, h1, _⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨hi.1, by simp⟩
      · exact ⟨hx, le_of_lt h1⟩
      · exact ⟨hx, le_of_lt (lt_trans h1 h2)⟩
    · rintro ⟨hx, hge⟩
      rcases eq_or_lt_of_le (Fin.le_def.mpr hge) with heq | hlt
      · exact Or.inl ((σ.eq_symm_apply).mpr heq.symm)
      · rcases lt_trichotomy (σ x) (σ i) with h1 | h2 | h3
        · exact Or.inr (Or.inl ⟨hx, hlt, h1⟩)
        · exact absurd (Fin.val_eq_of_eq (σ.injective h2)) hx.ne
        · exact Or.inr (Or.inr ⟨hx, hi.2, h3⟩)
  have hnotmem : σ⁻¹ i ∉ A ∪ B := by
    simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Perm.inv_def,
      σ.apply_symm_apply]
    rintro (⟨_, hlt, _⟩ | ⟨_, h1, h2⟩)
    · exact lt_irrefl _ hlt
    · exact lt_asymm h1 h2
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hA hB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    exact lt_asymm hA.2.2 hB.2.2
  have hc := congrArg Finset.card hAB
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj] at hc
  refine ⟨hpos, ?_⟩
  change A.card + B.card = U.card - 1
  omega

theorem lowerCrossingsAt_add_lowerNestingsAt_of_cpeak {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hi : σ.IsCyclePeakAt i) :
    0 < permHeight σ i ∧ σ.lowerCrossingsAt i + σ.lowerNestingsAt i = permHeight σ i - 1 := by
  let A := Finset.univ.filter fun l : Fin n ↦ σ i < σ l ∧ σ l < i ∧ i < l
  let B := Finset.univ.filter fun l : Fin n ↦ σ l < σ i ∧ σ i < i ∧ i < l
  let V := Finset.univ.filter fun y : Fin n ↦ (y : ℕ) < (i : ℕ) ∧ (i : ℕ) ≤ (σ⁻¹ y : ℕ)
  have hmem : σ i ∈ V := by
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi.2, by simp⟩
  have hpos : 0 < permHeight σ i := by
    rw [permHeight_eq_vCard]; exact Finset.card_pos.mpr ⟨σ i, hmem⟩
  have hmap : (A ∪ B).map σ.toEmbedding = V.erase (σ i) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_union, Equiv.toEmbedding_apply, Finset.mem_erase, A, B, V,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩, rfl⟩
      · exact ⟨h1.ne', h2, by simpa using le_of_lt h3⟩
      · exact ⟨h1.ne, lt_trans h1 h2, by simpa using le_of_lt h3⟩
    · rintro ⟨hne, hyi, hge⟩
      refine ⟨σ⁻¹ y, ?_, by simp⟩
      have hgt : i < σ⁻¹ y := lt_of_le_of_ne (Fin.le_def.mpr hge) fun h ↦
        hne ((σ.symm_apply_eq).mp h.symm)
      rcases lt_trichotomy (σ i) y with h1 | h2 | h3
      · exact Or.inl ⟨by simpa using h1, by simpa using hyi, hgt⟩
      · exact absurd h2.symm hne
      · exact Or.inr ⟨by simpa using h3, hi.2, hgt⟩
  have hc := congrArg Finset.card hmap
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun l hA hB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    exact lt_asymm hA.1 hB.1
  rw [Finset.card_map, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hmem] at hc
  refine ⟨hpos, ?_⟩
  rw [permHeight_eq_vCard]
  simpa [lowerCrossingsAt_def, lowerNestingsAt_def, V] using hc

theorem lowerCrossingsAt_add_lowerNestingsAt_of_cdfall {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hi : σ.IsCycleDoubleFallAt i) :
    0 < permHeight σ i ∧ σ.lowerCrossingsAt i + σ.lowerNestingsAt i = permHeight σ i - 1 := by
  let A := Finset.univ.filter fun l : Fin n ↦ σ i < σ l ∧ σ l < i ∧ i < l
  let B := Finset.univ.filter fun l : Fin n ↦ σ l < σ i ∧ σ i < i ∧ i < l
  let V := Finset.univ.filter fun y : Fin n ↦ (y : ℕ) < (i : ℕ) ∧ (i : ℕ) ≤ (σ⁻¹ y : ℕ)
  have hmem : σ i ∈ V := by
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi.1, by simp⟩
  have hpos : 0 < permHeight σ i := by
    rw [permHeight_eq_vCard]; exact Finset.card_pos.mpr ⟨σ i, hmem⟩
  have hmap : (A ∪ B).map σ.toEmbedding = V.erase (σ i) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_union, Equiv.toEmbedding_apply, Finset.mem_erase, A, B, V,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩, rfl⟩
      · exact ⟨h1.ne', h2, by simpa using le_of_lt h3⟩
      · exact ⟨h1.ne, lt_trans h1 h2, by simpa using le_of_lt h3⟩
    · rintro ⟨hne, hyi, hge⟩
      refine ⟨σ⁻¹ y, ?_, by simp⟩
      have hgt : i < σ⁻¹ y := lt_of_le_of_ne (Fin.le_def.mpr hge) fun h ↦
        hne ((σ.symm_apply_eq).mp h.symm)
      rcases lt_trichotomy (σ i) y with h1 | h2 | h3
      · exact Or.inl ⟨by simpa using h1, by simpa using hyi, hgt⟩
      · exact absurd h2.symm hne
      · exact Or.inr ⟨by simpa using h3, hi.1, hgt⟩
  have hc := congrArg Finset.card hmap
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun l hA hB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    exact lt_asymm hA.1 hB.1
  rw [Finset.card_map, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hmem] at hc
  refine ⟨hpos, ?_⟩
  rw [permHeight_eq_vCard]
  simpa [lowerCrossingsAt_def, lowerNestingsAt_def, V] using hc

theorem pseudoNestingsAt_eq_permHeight {n : ℕ} {σ : Perm (Fin n)} {i : Fin n} (hi : σ i = i) :
    σ.pseudoNestingsAt i = permHeight σ i := by
  rw [pseudoNestingsAt_def, permHeight]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, hgt⟩; exact ⟨hx, le_of_lt hgt⟩
  · rintro ⟨hx, hge⟩
    exact ⟨hx, lt_of_le_of_ne (Fin.le_def.mpr hge) fun heq ↦
      hx.ne (Fin.val_eq_of_eq (σ.injective (heq.symm.trans hi.symm)))⟩

theorem nextHeight_up_of_cval {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hv : σ.IsCycleValleyAt i) :
    MotzkinStep.up.nextHeight? (permHeight σ i) = some (permHeight σ ((i : ℕ) + 1)) := by
  rw [permHeight_succ_eq σ i]
  simp only [hv, ↓reduceIte]
  rfl

theorem nextHeight_down_of_cpeak {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hv : ¬ σ.IsCycleValleyAt i) (hp : σ.IsCyclePeakAt i) :
    MotzkinStep.down.nextHeight? (permHeight σ i) = some (permHeight σ ((i : ℕ) + 1)) := by
  have hpos := (lowerCrossingsAt_add_lowerNestingsAt_of_cpeak hp).1
  rw [permHeight_succ_eq σ i, MotzkinStep.nextHeight?_down]
  simp only [hv, hp, hpos.ne', ↓reduceIte]

theorem nextHeight_level_of_neither {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hv : ¬ σ.IsCycleValleyAt i) (hp : ¬ σ.IsCyclePeakAt i) :
    MotzkinStep.level.nextHeight? (permHeight σ i) = some (permHeight σ ((i : ℕ) + 1)) := by
  rw [permHeight_succ_eq σ i]
  simp only [hv, hp, ↓reduceIte]
  rfl

theorem permHeight_eq_zero_of_eq {n : ℕ} (σ : Perm (Fin n)) {m : ℕ} (hm : m = n) :
    0 = permHeight σ m := by
  rw [hm, permHeight_self σ]

theorem upperCrossingsAt_lt_succ_of_cval {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hv : σ.IsCycleValleyAt i) : σ.upperCrossingsAt i < permHeight σ i + 1 := by
  have h := upperCrossingsAt_add_upperNestingsAt_of_cval hv
  omega

theorem lowerCrossingsAt_lt_of_cpeak {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hp : σ.IsCyclePeakAt i) : σ.lowerCrossingsAt i < permHeight σ i := by
  have h := lowerCrossingsAt_add_lowerNestingsAt_of_cpeak hp
  omega

theorem upperCrossingsAt_lt_of_cdrise {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hr : σ.IsCycleDoubleRiseAt i) : σ.upperCrossingsAt i < permHeight σ i := by
  have h := upperCrossingsAt_add_upperNestingsAt_of_cdrise hr
  omega

theorem lowerCrossingsAt_lt_of_cdfall {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hf : σ.IsCycleDoubleFallAt i) : σ.lowerCrossingsAt i < permHeight σ i := by
  have h := lowerCrossingsAt_add_lowerNestingsAt_of_cdfall hf
  omega

/-- Single-step labeled Motzkin transition associated to vertex `i : Fin n` of `σ`. -/
def stepHistoryOfPerm {n p : ℕ} (σ : Perm (Fin n)) (i : Fin n)
    (tail : MotzkinHistoryPath p (permHeight σ ((i : ℕ) + 1)) 0) :
    MotzkinHistoryPath (p + 1) (permHeight σ i) 0 :=
  if hv : σ.IsCycleValleyAt i then
    .cons .up (nextHeight_up_of_cval hv)
      (.up (permHeight σ i) ⟨σ.upperCrossingsAt i, upperCrossingsAt_lt_succ_of_cval hv⟩) tail
  else if hp : σ.IsCyclePeakAt i then
    .cons .down (nextHeight_down_of_cpeak hv hp)
      (.down (permHeight σ i) ⟨σ.lowerCrossingsAt i, lowerCrossingsAt_lt_of_cpeak hp⟩) tail
  else
    let hs := nextHeight_level_of_neither hv hp
    if hr : σ.IsCycleDoubleRiseAt i then
      .cons .level hs
        (.levelCdrise (permHeight σ i) ⟨σ.upperCrossingsAt i, upperCrossingsAt_lt_of_cdrise hr⟩)
        tail
    else if hf : σ.IsCycleDoubleFallAt i then
      .cons .level hs
        (.levelCdfall (permHeight σ i) ⟨σ.lowerCrossingsAt i, lowerCrossingsAt_lt_of_cdfall hf⟩)
        tail
    else
      .cons .level hs (.levelFix (permHeight σ i)) tail

/-- Recursive extraction of the Motzkin history suffix from cut `m` over `p` steps. -/
def historyOfPermAux {n : ℕ} (σ : Perm (Fin n)) :
    ∀ (p m : ℕ), m + p = n → MotzkinHistoryPath p (permHeight σ m) 0
  | 0, m, hm => permHeight_eq_zero_of_eq σ (Nat.add_zero m ▸ hm) ▸ MotzkinHistoryPath.nil 0
  | p + 1, m, hm =>
    stepHistoryOfPerm σ
      ⟨m, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos p)) hm.le⟩
      (historyOfPermAux σ p (m + 1) ((Nat.add_right_comm m 1 p).symm ▸ hm))

/-- Extract the Motzkin history path of length `n` associated to `σ : Perm (Fin n)`. -/
def historyOfPerm {n : ℕ} (σ : Perm (Fin n)) : MotzkinHistoryPath n 0 0 :=
  MotzkinHistoryPath.castStart (permHeight_zero σ) (historyOfPermAux σ n 0 (zero_add n))

theorem stepHistoryOfPerm_cval {n p : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hv : σ.IsCycleValleyAt i)
    (tail : MotzkinHistoryPath p (permHeight σ ((i : ℕ) + 1)) 0) :
    stepHistoryOfPerm σ i tail =
      .cons .up (nextHeight_up_of_cval hv)
        (.up (permHeight σ i) ⟨σ.upperCrossingsAt i, upperCrossingsAt_lt_succ_of_cval hv⟩)
        tail := by
  simp only [stepHistoryOfPerm, hv, ↓reduceDIte]

theorem stepHistoryOfPerm_cpeak {n p : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hp : σ.IsCyclePeakAt i)
    (tail : MotzkinHistoryPath p (permHeight σ ((i : ℕ) + 1)) 0) :
    stepHistoryOfPerm σ i tail =
      .cons .down (nextHeight_down_of_cpeak (fun h ↦ lt_asymm hp.2 h.2) hp)
        (.down (permHeight σ i) ⟨σ.lowerCrossingsAt i, lowerCrossingsAt_lt_of_cpeak hp⟩)
        tail := by
  have hv : ¬ σ.IsCycleValleyAt i := fun h ↦ lt_asymm hp.2 h.2
  simp only [stepHistoryOfPerm, hv, hp, ↓reduceDIte]

theorem stepHistoryOfPerm_cdrise {n p : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hr : σ.IsCycleDoubleRiseAt i)
    (tail : MotzkinHistoryPath p (permHeight σ ((i : ℕ) + 1)) 0) :
    stepHistoryOfPerm σ i tail =
      .cons .level
        (nextHeight_level_of_neither
          (fun h ↦ lt_asymm hr.1 h.1) (fun h ↦ lt_asymm hr.2 h.2))
        (.levelCdrise (permHeight σ i) ⟨σ.upperCrossingsAt i, upperCrossingsAt_lt_of_cdrise hr⟩)
        tail := by
  have hv : ¬ σ.IsCycleValleyAt i := fun h ↦ lt_asymm hr.1 h.1
  have hp : ¬ σ.IsCyclePeakAt i := fun h ↦ lt_asymm hr.2 h.2
  simp only [stepHistoryOfPerm, hv, hp, hr, ↓reduceDIte]

theorem stepHistoryOfPerm_cdfall {n p : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hf : σ.IsCycleDoubleFallAt i)
    (tail : MotzkinHistoryPath p (permHeight σ ((i : ℕ) + 1)) 0) :
    stepHistoryOfPerm σ i tail =
      .cons .level
        (nextHeight_level_of_neither
          (fun h ↦ lt_asymm hf.1 h.2) (fun h ↦ lt_asymm hf.2 h.1))
        (.levelCdfall (permHeight σ i) ⟨σ.lowerCrossingsAt i, lowerCrossingsAt_lt_of_cdfall hf⟩)
        tail := by
  have hv : ¬ σ.IsCycleValleyAt i := fun h ↦ lt_asymm hf.1 h.2
  have hp : ¬ σ.IsCyclePeakAt i := fun h ↦ lt_asymm hf.2 h.1
  have hr : ¬ σ.IsCycleDoubleRiseAt i := fun h ↦ lt_asymm hf.1 h.2
  simp only [stepHistoryOfPerm, hv, hp, hr, hf, ↓reduceDIte]

theorem stepHistoryOfPerm_fix {n p : ℕ} {σ : Perm (Fin n)} {i : Fin n} (hfix : σ i = i)
    (tail : MotzkinHistoryPath p (permHeight σ ((i : ℕ) + 1)) 0) :
    stepHistoryOfPerm σ i tail =
      .cons .level
        (nextHeight_level_of_neither (fun h ↦ h.2.ne' hfix) (fun h ↦ h.2.ne hfix))
        (.levelFix (permHeight σ i)) tail := by
  have hv : ¬ σ.IsCycleValleyAt i := fun h ↦ h.2.ne' hfix
  have hp : ¬ σ.IsCyclePeakAt i := fun h ↦ h.2.ne hfix
  have hr : ¬ σ.IsCycleDoubleRiseAt i := fun h ↦ h.2.ne' hfix
  have hf : ¬ σ.IsCycleDoubleFallAt i := fun h ↦ h.1.ne hfix
  simp only [stepHistoryOfPerm, hv, hp, hr, hf, ↓reduceDIte]

theorem historyOfPermAux_zero {n : ℕ} (σ : Perm (Fin n)) (m : ℕ) (hm : m + 0 = n) :
    historyOfPermAux σ 0 m hm =
      MotzkinHistoryPath.castStart (permHeight_eq_zero_of_eq σ (Nat.add_zero m ▸ hm))
        (MotzkinHistoryPath.nil 0) := rfl

theorem historyOfPermAux_succ {n : ℕ} (σ : Perm (Fin n)) (p m : ℕ) (hm : m + (p + 1) = n) :
    historyOfPermAux σ (p + 1) m hm =
      stepHistoryOfPerm σ
        ⟨m, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos p)) hm.le⟩
        (historyOfPermAux σ p (m + 1) ((Nat.add_right_comm m 1 p).symm ▸ hm)) := rfl

theorem historyOfPerm_def {n : ℕ} (σ : Perm (Fin n)) :
    historyOfPerm σ =
      MotzkinHistoryPath.castStart (permHeight_zero σ)
        (historyOfPermAux σ n 0 (zero_add n)) := rfl

private lemma weight_stepHistoryOfPerm {n : ℕ} {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) (σ : Perm (Fin n)) (i : Fin n)
    {p : ℕ} (tail : MotzkinHistoryPath p (permHeight σ ((i : ℕ) + 1)) 0) :
    (stepHistoryOfPerm σ i tail).weight a b c d e =
      (if σ.IsCycleValleyAt i then a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)
        else if σ.IsCyclePeakAt i then b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)
        else if σ.IsCycleDoubleFallAt i then c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)
        else if σ.IsCycleDoubleRiseAt i then d (σ.upperCrossingsAt i) (σ.upperNestingsAt i)
        else e (σ.pseudoNestingsAt i)) * tail.weight a b c d e := by
  by_cases hv : σ.IsCycleValleyAt i
  · have hsum := upperCrossingsAt_add_upperNestingsAt_of_cval hv
    have hsub : permHeight σ (i : ℕ) - σ.upperCrossingsAt i = σ.upperNestingsAt i := by omega
    simp only [stepHistoryOfPerm, hv, ↓reduceDIte, ↓reduceIte, MotzkinHistoryPath.weight_cons,
      MotzkinStepLabel.weight, hsub]
  · by_cases hp : σ.IsCyclePeakAt i
    · have hsum := lowerCrossingsAt_add_lowerNestingsAt_of_cpeak hp
      have hsub : permHeight σ (i : ℕ) - 1 - σ.lowerCrossingsAt i = σ.lowerNestingsAt i := by
        omega
      simp only [stepHistoryOfPerm, hv, hp, ↓reduceDIte, ↓reduceIte,
        MotzkinHistoryPath.weight_cons, MotzkinStepLabel.weight, hsub]
    · by_cases hr : σ.IsCycleDoubleRiseAt i
      · have hsum := upperCrossingsAt_add_upperNestingsAt_of_cdrise hr
        have hsub : permHeight σ (i : ℕ) - 1 - σ.upperCrossingsAt i = σ.upperNestingsAt i := by
          omega
        have hnf : ¬ σ.IsCycleDoubleFallAt i := fun h' ↦ lt_asymm hr.2 h'.1
        simp only [stepHistoryOfPerm, hv, hp, hr, hnf, ↓reduceDIte, ↓reduceIte,
          MotzkinHistoryPath.weight_cons, MotzkinStepLabel.weight, hsub]
      · by_cases hf : σ.IsCycleDoubleFallAt i
        · have hsum := lowerCrossingsAt_add_lowerNestingsAt_of_cdfall hf
          have hsub : permHeight σ (i : ℕ) - 1 - σ.lowerCrossingsAt i =
              σ.lowerNestingsAt i := by omega
          simp only [stepHistoryOfPerm, hv, hp, hr, hf, ↓reduceDIte, ↓reduceIte,
            MotzkinHistoryPath.weight_cons, MotzkinStepLabel.weight, hsub]
        · have hfix : σ i = i := by
            rcases lt_trichotomy i (σ i) with hlt | heq | hgt
            · rcases lt_trichotomy i (σ⁻¹ i) with h1 | h2 | h3
              · exact absurd ⟨h1, hlt⟩ hv
              · exact absurd ((σ.inv_eq_iff_eq).mp h2.symm) hlt.ne
              · exact absurd ⟨h3, hlt⟩ hr
            · exact heq.symm
            · rcases lt_trichotomy (σ⁻¹ i) i with h1 | h2 | h3
              · exact absurd ⟨h1, hgt⟩ hp
              · exact absurd ((σ.inv_eq_iff_eq).mp h2) hgt.ne'
              · exact absurd ⟨hgt, h3⟩ hf
          simp only [stepHistoryOfPerm, hv, hp, hr, hf, ↓reduceDIte, ↓reduceIte,
            MotzkinHistoryPath.weight_cons, MotzkinStepLabel.weight,
            pseudoNestingsAt_eq_permHeight hfix]

private theorem weight_historyOfPermAux {n : ℕ} {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) (σ : Perm (Fin n)) :
    ∀ (p m : ℕ) (hmp : m + p = n),
      (historyOfPermAux σ p m hmp).weight a b c d e =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
          if σ.IsCycleValleyAt i then a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)
          else if σ.IsCyclePeakAt i then b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)
          else if σ.IsCycleDoubleFallAt i then c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)
          else if σ.IsCycleDoubleRiseAt i then d (σ.upperCrossingsAt i) (σ.upperNestingsAt i)
          else e (σ.pseudoNestingsAt i)
  | 0, m, hmp => by
    have hemp : Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; omega
    rw [hemp, Finset.prod_empty, historyOfPermAux]
    change (MotzkinHistoryPath.castStart
      (permHeight_eq_zero_of_eq σ (Nat.add_zero m ▸ hmp)) (MotzkinHistoryPath.nil 0)).weight
      a b c d e = 1
    rw [MotzkinHistoryPath.weight_castStart, MotzkinHistoryPath.weight_nil]
  | p + 1, m, hmp => by
    let i0 : Fin n := ⟨m, by omega⟩
    have hsplit : Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)) =
        insert i0 (Finset.univ.filter fun i : Fin n ↦ m + 1 ≤ (i : ℕ)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; change (m ≤ (i : ℕ)) ↔ ((i : ℕ) = m ∨ m + 1 ≤ (i : ℕ)); omega
    have hnot : i0 ∉ Finset.univ.filter (fun i : Fin n ↦ m + 1 ≤ (i : ℕ)) := by
      simp [i0]
    rw [hsplit, Finset.prod_insert hnot]
    have ih := weight_historyOfPermAux a b c d e σ p (m + 1) (by omega)
    rw [← ih]
    exact weight_stepHistoryOfPerm a b c d e σ i0 (historyOfPermAux σ p (m + 1) (by omega))

theorem weight_historyOfPerm {n : ℕ} {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) (σ : Perm (Fin n)) :
    (historyOfPerm σ).weight a b c d e =
      (∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
        (∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
        (∏ i ∈ σ.cycleDoubleFallSet, c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
        (∏ i ∈ σ.cycleDoubleRiseSet, d (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
        (∏ i ∈ σ.fixedPointFinset, e (σ.pseudoNestingsAt i)) := by
  have hw := weight_historyOfPermAux a b c d e σ n 0 (zero_add n)
  rw [historyOfPerm, MotzkinHistoryPath.weight_castStart, hw]
  have huniv : Finset.univ.filter (fun i : Fin n ↦ 0 ≤ (i : ℕ)) = Finset.univ := by
    ext i; simp
  rw [huniv]
  let f : Fin n → A := fun i ↦
    if σ.IsCycleValleyAt i then a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)
    else if σ.IsCyclePeakAt i then b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)
    else if σ.IsCycleDoubleFallAt i then c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)
    else if σ.IsCycleDoubleRiseAt i then d (σ.upperCrossingsAt i) (σ.upperNestingsAt i)
    else e (σ.pseudoNestingsAt i)
  have hpart : (Finset.univ : Finset (Fin n)) =
      σ.cycleValleySet ∪ σ.cyclePeakSet ∪ σ.cycleDoubleFallSet ∪ σ.cycleDoubleRiseSet ∪
        σ.fixedPointFinset := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, mem_cycleValleySet_iff, mem_cyclePeakSet_iff,
      mem_cycleDoubleFallSet_iff, mem_cycleDoubleRiseSet_iff, mem_fixedPointFinset_iff, true_iff]
    rcases lt_trichotomy i (σ i) with hlt | heq | hgt <;>
      rcases lt_trichotomy i (σ⁻¹ i) with h1 | h2 | h3
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, hlt⟩)))
    · exact absurd ((σ.inv_eq_iff_eq).mp h2.symm) hlt.ne
    · exact Or.inl (Or.inr ⟨h3, hlt⟩)
    · exact absurd ((σ.inv_eq_iff_eq).mpr heq) h1.ne'
    · exact Or.inr heq.symm
    · exact absurd ((σ.inv_eq_iff_eq).mpr heq) h3.ne
    · exact Or.inl (Or.inl (Or.inr ⟨hgt, h1⟩))
    · exact absurd ((σ.inv_eq_iff_eq).mp h2.symm) hgt.ne'
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h3, hgt⟩)))
  change ∏ i : Fin n, f i = _
  conv_lhs => rw [hpart]
  rw [Finset.prod_union, Finset.prod_union, Finset.prod_union, Finset.prod_union]
  · have h1 : ∏ i ∈ σ.cycleValleySet, f i =
        ∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hv : σ.IsCycleValleyAt i := (mem_cycleValleySet_iff _ _).mp hi
        simp only [f, hv, ↓reduceIte]
    have h2 : ∏ i ∈ σ.cyclePeakSet, f i =
        ∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hp : σ.IsCyclePeakAt i := (mem_cyclePeakSet_iff _ _).mp hi
        have hv : ¬ σ.IsCycleValleyAt i := fun h ↦ lt_asymm hp.2 h.2
        simp only [f, hv, hp, ↓reduceIte]
    have h3 : ∏ i ∈ σ.cycleDoubleFallSet, f i =
        ∏ i ∈ σ.cycleDoubleFallSet, c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hf : σ.IsCycleDoubleFallAt i := (mem_cycleDoubleFallSet_iff _ _).mp hi
        have hv : ¬ σ.IsCycleValleyAt i := fun h ↦ lt_asymm hf.1 h.2
        have hp : ¬ σ.IsCyclePeakAt i := fun h ↦ lt_asymm hf.2 h.1
        simp only [f, hv, hp, hf, ↓reduceIte]
    have h4 : ∏ i ∈ σ.cycleDoubleRiseSet, f i =
        ∏ i ∈ σ.cycleDoubleRiseSet, d (σ.upperCrossingsAt i) (σ.upperNestingsAt i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hr : σ.IsCycleDoubleRiseAt i := (mem_cycleDoubleRiseSet_iff _ _).mp hi
        have hv : ¬ σ.IsCycleValleyAt i := fun h ↦ lt_asymm hr.1 h.1
        have hp : ¬ σ.IsCyclePeakAt i := fun h ↦ lt_asymm hr.2 h.2
        have hf : ¬ σ.IsCycleDoubleFallAt i := fun h ↦ lt_asymm hr.2 h.1
        simp only [f, hv, hp, hf, hr, ↓reduceIte]
    have h5 : ∏ i ∈ σ.fixedPointFinset, f i =
        ∏ i ∈ σ.fixedPointFinset, e (σ.pseudoNestingsAt i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hfix : σ i = i := (mem_fixedPointFinset_iff).mp hi
        have hv : ¬ σ.IsCycleValleyAt i := fun h ↦ h.2.ne' hfix
        have hp : ¬ σ.IsCyclePeakAt i := fun h ↦ h.2.ne hfix
        have hf : ¬ σ.IsCycleDoubleFallAt i := fun h ↦ h.1.ne hfix
        have hr : ¬ σ.IsCycleDoubleRiseAt i := fun h ↦ h.2.ne' hfix
        simp only [f, hv, hp, hf, hr, ↓reduceIte]
    rw [h1, h2, h3, h4, h5]
  · exact σ.disjoint_cyclePeakSet_cycleValleySet.symm
  · exact Finset.disjoint_union_left.mpr ⟨σ.disjoint_cycleValleySet_cycleDoubleFallSet,
      σ.disjoint_cyclePeakSet_cycleDoubleFallSet⟩
  · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨σ.disjoint_cycleValleySet_cycleDoubleRiseSet,
        σ.disjoint_cyclePeakSet_cycleDoubleRiseSet⟩,
      σ.disjoint_cycleDoubleRiseSet_cycleDoubleFallSet.symm⟩
  · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨σ.disjoint_cycleValleySet_fixedPointFinset,
        σ.disjoint_cyclePeakSet_fixedPointFinset⟩,
        σ.disjoint_cycleDoubleFallSet_fixedPointFinset⟩,
      σ.disjoint_cycleDoubleRiseSet_fixedPointFinset⟩

end Extraction

end Papers.arxiv_2306_11500
