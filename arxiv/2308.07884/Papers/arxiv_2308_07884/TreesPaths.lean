module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Grand Motzkin paths and
   $\{0,1,2\}$-trees -- a simple bijection", arXiv:2308.07884, https://arxiv.org/abs/2308.07884.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Motzkin Paths, `{0,1,2}`-Trees, and the Deutsch–Shapiro Pre-Order Bijection

This module formalizes Section 1 and the first part of Section 2 (Figures 1 and 2) of Helmut
Prodinger, *"Grand Motzkin paths and $\{0,1,2\}$-trees -- a simple bijection"*
(`arXiv:2308.07884v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.07884».stepDelta`, `Papers.«arxiv-2308.07884».stepVector`,
  `Papers.«arxiv-2308.07884».StepWalk`, `Papers.«arxiv-2308.07884».walkHeight`,
  `Papers.«arxiv-2308.07884».walkPoint`: step displacements, unconstrained walks, and profiles.
- `Papers.«arxiv-2308.07884».MotzkinPathToLevel`,
  `Papers.«arxiv-2308.07884».motzkinPathToLevelEquiv`,
  `Papers.«arxiv-2308.07884».OrdinaryMotzkinPath`, `Papers.«arxiv-2308.07884».figureOnePaths`,
  `Papers.«arxiv-2308.07884».card_ordinaryMotzkinPath_four`,
  `Papers.«arxiv-2308.07884».firstReturnEquiv`,
  `Papers.«arxiv-2308.07884».card_ordinaryMotzkinPath`: Motzkin paths ending at level `k`,
  all `9` length-`4` Motzkin paths, first-return decomposition, and Motzkin enumeration.
- `Papers.«arxiv-2308.07884».LengthSplit`, `Papers.«arxiv-2308.07884».MotzkinChain`,
  `Papers.«arxiv-2308.07884».splitLastZeroEquiv`,
  `Papers.«arxiv-2308.07884».motzkinPathToLevelDecompEquiv`,
  `Papers.«arxiv-2308.07884».card_motzkinPathToLevel`: last-visit decomposition of Motzkin paths
  ending at level `k` into `k + 1` ordinary Motzkin paths separated by `k` up-steps.
- `Papers.«arxiv-2308.07884».edgeCount`, `Papers.«arxiv-2308.07884».OrderedTreeOfNodes`,
  `Papers.«arxiv-2308.07884».orderedTreeRootDecompEquiv`,
  `Papers.«arxiv-2308.07884».card_orderedTreeOfNodes_succ`,
  `Papers.«arxiv-2308.07884».IsUnaryBinaryTree`, `Papers.«arxiv-2308.07884».UnaryBinaryTree`,
  `Papers.«arxiv-2308.07884».unaryBinaryTreeRootEquiv`,
  `Papers.«arxiv-2308.07884».deutschShapiroEquiv`,
  `Papers.«arxiv-2308.07884».card_unaryBinaryTree_succ`: ordered trees, Catalan count, `{0,1,2}`
  trees, and the Deutsch–Shapiro pre-order bijection with ordinary Motzkin paths.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.07884v1`):

- Section 1, lines 100–177 & Figure 1 (`\label{all1}`): `stepDelta`, `stepVector`, `StepWalk`,
  `walkHeight`, `walkPoint`, `MotzkinPathToLevel`, `OrdinaryMotzkinPath`, `figureOnePaths`,
  `firstReturnEquiv`, `card_ordinaryMotzkinPath`, `OrderedTreeOfNodes`, `UnaryBinaryTree`,
  `deutschShapiroEquiv`, `card_unaryBinaryTree_succ`.
- Section 2, lines 178–229 & Figure 2 (lines 182–227, $z^k M^{k+1}$): `MotzkinChain`,
  `splitLastZeroEquiv`, `motzkinPathToLevelDecompEquiv`, `card_motzkinPathToLevel`.
-/

public section

open Finset

namespace Papers.arxiv_2308_07884

/-! ### 1. Elementary Lattice Steps, Unconstrained Walks, and Step-List Calculus -/

/-- Vertical displacement of a Motzkin step: `+1` for `.up`, `0` for `.level`, `-1` for `.down`. -/
def stepDelta : Combinatorics.MotzkinStep → ℤ | .up => 1 | .level => 0 | .down => -1

/-- Definitional characterization of `stepDelta`. -/
theorem stepDelta_def (s : Combinatorics.MotzkinStep) :
    stepDelta s = match s with | .up => 1 | .level => 0 | .down => -1 := by rfl

@[simp, grind =] theorem stepDelta_up : stepDelta .up = 1 := by rfl
@[simp, grind =] theorem stepDelta_level : stepDelta .level = 0 := by rfl
@[simp, grind =] theorem stepDelta_down : stepDelta .down = -1 := by rfl

/-- Reversing a Motzkin step negates its vertical displacement. -/
@[simp, grind =] theorem stepDelta_reverse (s : Combinatorics.MotzkinStep) :
    stepDelta s.reverse = -stepDelta s := by cases s <;> rfl

/-- Lower bound `-1 ≤ stepDelta s`. -/
theorem neg_one_le_stepDelta (s : Combinatorics.MotzkinStep) : -1 ≤ stepDelta s := by
  cases s <;> decide

/-- Upper bound `stepDelta s ≤ 1`. -/
theorem stepDelta_le_one (s : Combinatorics.MotzkinStep) : stepDelta s ≤ 1 := by cases s <;> decide

/-- Characterization of `.up` by vertical displacement `1`. -/
theorem stepDelta_eq_one_iff {s : Combinatorics.MotzkinStep} : stepDelta s = 1 ↔ s = .up := by
  cases s <;> simp

/-- Characterization of `.level` by vertical displacement `0`. -/
theorem stepDelta_eq_zero_iff {s : Combinatorics.MotzkinStep} : stepDelta s = 0 ↔ s = .level := by
  cases s <;> simp

/-- Characterization of `.down` by vertical displacement `-1`. -/
theorem stepDelta_eq_neg_one_iff {s : Combinatorics.MotzkinStep} :
    stepDelta s = -1 ↔ s = .down := by cases s <;> simp

/-- Planar step vector `(1, Δy) ∈ ℤ × ℤ` of an elementary Motzkin step. -/
def stepVector (s : Combinatorics.MotzkinStep) : ℤ × ℤ := (1, stepDelta s)

/-- Definitional characterization of `stepVector`. -/
theorem stepVector_def (s : Combinatorics.MotzkinStep) : stepVector s = (1, stepDelta s) := by rfl

@[simp, grind =] theorem stepVector_up : stepVector .up = (1, 1) := by rfl
@[simp, grind =] theorem stepVector_level : stepVector .level = (1, 0) := by rfl
@[simp, grind =] theorem stepVector_down : stepVector .down = (1, -1) := by rfl

/-- An unconstrained lattice step walk of length `n` with steps in `{up, level, down}`. -/
abbrev StepWalk (n : ℕ) : Type := Fin n → Combinatorics.MotzkinStep

/-- There are `3 ^ n` unconstrained step walks of length `n`. -/
theorem card_stepWalk (n : ℕ) : Fintype.card (StepWalk n) = 3 ^ n := by
  have hcard : Fintype.card Combinatorics.MotzkinStep = 3 := rfl
  simp [StepWalk, hcard]

/-- Height profile `t ↦ y_t` of an unconstrained step walk `w : StepWalk n` starting at `0`. -/
def walkHeight {n : ℕ} (w : StepWalk n) (t : Fin (n + 1)) : ℤ :=
  Fin.induction 0 (fun i acc ↦ acc + stepDelta (w i)) t

/-- Definitional characterization of `walkHeight`. -/
theorem walkHeight_def {n : ℕ} (w : StepWalk n) (t : Fin (n + 1)) :
    walkHeight w t = Fin.induction 0 (fun i acc ↦ acc + stepDelta (w i)) t := by rfl

@[simp, grind =] theorem walkHeight_zero {n : ℕ} (w : StepWalk n) : walkHeight w 0 = 0 := by rfl
@[simp, grind =] theorem walkHeight_succ {n : ℕ} (w : StepWalk n) (t : Fin n) :
    walkHeight w t.succ = walkHeight w t.castSucc + stepDelta (w t) := by rfl

/-- Two-dimensional lattice point `(t, walkHeight w t) ∈ ℤ × ℤ` visited at time `t`. -/
def walkPoint {n : ℕ} (w : StepWalk n) (t : Fin (n + 1)) : ℤ × ℤ := (t.1, walkHeight w t)

/-- Definitional characterization of `walkPoint`. -/
theorem walkPoint_def {n : ℕ} (w : StepWalk n) (t : Fin (n + 1)) :
    walkPoint w t = ((t.1 : ℤ), walkHeight w t) := by rfl

@[simp, grind =] theorem walkPoint_zero {n : ℕ} (w : StepWalk n) : walkPoint w 0 = (0, 0) := by rfl
@[simp, grind =] theorem walkPoint_succ {n : ℕ} (w : StepWalk n) (t : Fin n) :
    walkPoint w t.succ = walkPoint w t.castSucc + stepVector (w t) := by
  ext <;> simp [walkPoint, stepVector, add_comm]

/-- Total vertical displacement of a list of Motzkin steps. -/
def listDeltaSum (l : List Combinatorics.MotzkinStep) : ℤ := (l.map stepDelta).sum
@[simp] theorem listDeltaSum_nil : listDeltaSum [] = 0 := by simp [listDeltaSum]
@[simp] theorem listDeltaSum_cons (s : Combinatorics.MotzkinStep)
    (l : List Combinatorics.MotzkinStep) :
    listDeltaSum (s :: l) = stepDelta s + listDeltaSum l := by simp [listDeltaSum]
@[simp] theorem listDeltaSum_append (l₁ l₂ : List Combinatorics.MotzkinStep) :
    listDeltaSum (l₁ ++ l₂) = listDeltaSum l₁ + listDeltaSum l₂ := by simp [listDeltaSum]

/-- Cumulative height after the first `m` steps of a list of Motzkin steps. -/
def listHeight (l : List Combinatorics.MotzkinStep) (m : ℕ) : ℤ := listDeltaSum (l.take m)
theorem listHeight_def (l : List Combinatorics.MotzkinStep) (m : ℕ) :
    listHeight l m = listDeltaSum (l.take m) := by simp [listHeight]
@[simp] theorem listHeight_nil (m : ℕ) : listHeight [] m = 0 := by simp [listHeight]
@[simp] theorem listHeight_zero (l : List Combinatorics.MotzkinStep) :
    listHeight l 0 = 0 := by simp [listHeight]
@[simp] theorem listHeight_cons_succ (s : Combinatorics.MotzkinStep)
    (l : List Combinatorics.MotzkinStep) (m : ℕ) :
    listHeight (s :: l) (m + 1) = stepDelta s + listHeight l m := by simp [listHeight]

theorem listHeight_of_length_le {l : List Combinatorics.MotzkinStep} {m : ℕ}
    (hm : l.length ≤ m) : listHeight l m = listDeltaSum l := by
  rw [listHeight, List.take_of_length_le hm]

@[simp] theorem listHeight_length (l : List Combinatorics.MotzkinStep) :
    listHeight l l.length = listDeltaSum l := listHeight_of_length_le le_rfl

theorem listHeight_succ_of_lt :
    ∀ (l : List Combinatorics.MotzkinStep) {m : ℕ} (hm : m < l.length),
      listHeight l (m + 1) = listHeight l m + stepDelta l[m]
  | [], _, hm => nomatch hm
  | _ :: _, 0, _ => by simp
  | _ :: l, _ + 1, hm => by
    simp only [listHeight_cons_succ, List.getElem_cons_succ]
    rw [listHeight_succ_of_lt l (by simpa using hm)]; omega

theorem listHeight_append_left :
    ∀ (l₁ l₂ : List Combinatorics.MotzkinStep) {m : ℕ}, m ≤ l₁.length →
      listHeight (l₁ ++ l₂) m = listHeight l₁ m
  | _, _, 0, _ => by simp
  | [], _, _ + 1, hm => by simp at hm
  | _ :: l₁, l₂, _ + 1, hm => by
    simp only [List.cons_append, listHeight_cons_succ]
    rw [listHeight_append_left l₁ l₂ (by simpa using hm)]

theorem listHeight_append_right :
    ∀ (l₁ l₂ : List Combinatorics.MotzkinStep) (r : ℕ),
      listHeight (l₁ ++ l₂) (l₁.length + r) = listDeltaSum l₁ + listHeight l₂ r
  | [], _, _ => by simp
  | _ :: l₁, l₂, r => by
    simp only [List.cons_append, List.length_cons, Nat.succ_add, listHeight_cons_succ,
      listDeltaSum_cons]
    rw [listHeight_append_right l₁ l₂ r]; omega

/-- Time-reversal and vertical reflection of a list of Motzkin steps. -/
def revSteps (l : List Combinatorics.MotzkinStep) : List Combinatorics.MotzkinStep :=
  (l.map Combinatorics.MotzkinStep.reverse).reverse

@[simp] theorem length_revSteps (l : List Combinatorics.MotzkinStep) :
    (revSteps l).length = l.length := by simp [revSteps]
@[simp] theorem revSteps_append (l₁ l₂ : List Combinatorics.MotzkinStep) :
    revSteps (l₁ ++ l₂) = revSteps l₂ ++ revSteps l₁ := by simp [revSteps]
@[simp] theorem revSteps_cons (s : Combinatorics.MotzkinStep)
    (l : List Combinatorics.MotzkinStep) :
    revSteps (s :: l) = revSteps l ++ [s.reverse] := by simp [revSteps]
@[simp] theorem revSteps_nil : revSteps [] = [] := by simp [revSteps]
@[simp] theorem revSteps_revSteps (l : List Combinatorics.MotzkinStep) :
    revSteps (revSteps l) = l := by
  simp [revSteps, List.map_reverse, Function.comp_def]
@[simp] theorem listDeltaSum_revSteps (l : List Combinatorics.MotzkinStep) :
    listDeltaSum (revSteps l) = -listDeltaSum l := by
  induction l with
  | nil => simp
  | cons s rest ih => simp [ih, stepDelta_reverse]

theorem listHeight_revSteps (l : List Combinatorics.MotzkinStep) {u : ℕ}
    (hu : u ≤ l.length) :
    listHeight (revSteps l) u = listHeight l (l.length - u) - listDeltaSum l := by
  let A := l.take (l.length - u); let B := l.drop (l.length - u)
  have hAB : l = A ++ B := (List.take_append_drop (l.length - u) l).symm
  have hrev : revSteps l = revSteps B ++ revSteps A := by
    rw [congrArg revSteps hAB, revSteps_append]
  have hlenB : (revSteps B).length = u := by simp [B]; omega
  have h1 := listHeight_append_right (revSteps B) (revSteps A) 0
  rw [hlenB, add_zero, ← hrev, listHeight_zero, add_zero, listDeltaSum_revSteps] at h1
  have h2 : listDeltaSum l = listHeight l (l.length - u) + listDeltaSum B := by
    conv_lhs => rw [hAB]
    rw [listDeltaSum_append]; rfl
  omega

/-- Converts a list `l` of length `n` into a `StepWalk n`. -/
def walkOfList {n : ℕ} (l : List Combinatorics.MotzkinStep) (hl : l.length = n) :
    StepWalk n := fun i ↦ l[i.1]'(by omega)
@[simp] theorem ofFn_walkOfList {n : ℕ} (l : List Combinatorics.MotzkinStep)
    (hl : l.length = n) : List.ofFn (walkOfList l hl) = l :=
  List.ext_getElem (by simp [hl]) (fun _ _ _ ↦ by simp [walkOfList])

theorem walkHeight_eq_listHeight {n : ℕ} (w : StepWalk n) (t : Fin (n + 1)) :
    walkHeight w t = listHeight (List.ofFn w) t.1 := by
  refine Fin.induction (by simp) (fun i ih ↦ ?_) t
  rw [walkHeight_succ, ih, Fin.val_succ, listHeight_succ_of_lt (List.ofFn w) (by simp)]; simp

theorem walkHeight_last_eq_listDeltaSum {n : ℕ} (w : StepWalk n) :
    walkHeight w (Fin.last n) = listDeltaSum (List.ofFn w) := by
  rw [walkHeight_eq_listHeight, Fin.val_last, listHeight_of_length_le (by simp)]

theorem walkHeight_cons {n : ℕ} (s : Combinatorics.MotzkinStep) (w : StepWalk n)
    (t : Fin (n + 1)) : walkHeight (Fin.cons s w) t.succ = stepDelta s + walkHeight w t := by
  refine Fin.induction (by rw [walkHeight_succ]; simp) (fun i ih ↦ ?_) t
  rw [walkHeight_succ, Fin.cons_succ, Fin.castSucc_succ, ih, walkHeight_succ]; omega

/-! ### 2. Motzkin Paths Ending at Level `k`, Figure 1, Last-Visit & First-Return Splits -/

/-- A Motzkin path of length `n` starting at `(0, 0)`, staying weakly above the `x`-axis at all
intermediate steps, and ending at height `k`. -/
abbrev MotzkinPathToLevel (n k : ℕ) : Type :=
  {w : StepWalk n // (∀ t : Fin (n + 1), 0 ≤ walkHeight w t) ∧ walkHeight w (Fin.last n) = k}

/-- Every intermediate height along a `MotzkinPathToLevel` is nonnegative. -/
@[simp] theorem motzkinPathToLevel_walkHeight_nonneg {n k : ℕ} (p : MotzkinPathToLevel n k)
    (t : Fin (n + 1)) : 0 ≤ walkHeight p.1 t := p.2.1 t

/-- The terminal height of `p : MotzkinPathToLevel n k` is `k`. -/
@[simp] theorem motzkinPathToLevel_walkHeight_last {n k : ℕ} (p : MotzkinPathToLevel n k) :
    walkHeight p.1 (Fin.last n) = k := p.2.2

private theorem nextHeight?_iff_int {y y' : ℕ} {s : Combinatorics.MotzkinStep} :
    s.nextHeight? y = some y' ↔ (y' : ℤ) = (y : ℤ) + stepDelta s := by
  cases s with
  | up => simp; omega | level => simp; omega
  | down => cases y with | zero => simp | succ _ => simp; omega

private theorem motzkinPath_height_eq_walkHeight {p j l : ℕ}
    (ω : Combinatorics.MotzkinPath p j l) (t : Fin (p + 1)) :
    (ω.height t : ℤ) = (j : ℤ) + walkHeight ω.step t := by
  induction ω with
  | nil _ => obtain rfl : t = 0 := Fin.ext (by omega); simp
  | @cons p j k l s hs tail ih =>
    refine Fin.cases (by simp) (fun i ↦ ?_) t
    have hstep : Combinatorics.MotzkinPath.step (.cons s hs tail) = Fin.cons s tail.step :=
      funext (Fin.cases rfl (fun _ ↦ rfl))
    have := nextHeight?_iff_int.mp hs
    rw [Combinatorics.MotzkinPath.height_cons_succ, ih i, hstep, walkHeight_cons]; omega

private def walkToMotzkinPathFrom :
    ∀ (p j l : ℕ) (w : StepWalk p),
      (∀ t : Fin (p + 1), 0 ≤ (j : ℤ) + walkHeight w t) →
      (j : ℤ) + walkHeight w (Fin.last p) = l → Combinatorics.MotzkinPath p j l
  | 0, j, l, _, _, hlast => (show j = l by simpa using hlast) ▸ .nil j
  | p + 1, j, l, w, hnn, hlast =>
    let s := w 0; let k := ((j : ℤ) + stepDelta s).toNat
    have hk_nn : 0 ≤ (j : ℤ) + stepDelta s := by
      have h1 := hnn (0 : Fin (p + 1)).succ; rw [walkHeight_succ] at h1; simpa [s] using h1
    let tail : StepWalk p := fun i ↦ w i.succ
    have hw_cons : w = Fin.cons s tail := funext (Fin.cases rfl (fun _ ↦ rfl))
    .cons s (nextHeight?_iff_int.mpr (Int.toNat_of_nonneg hk_nn))
      (walkToMotzkinPathFrom p k l tail
        (fun t ↦ by
          have ht := hnn t.succ; have := Int.toNat_of_nonneg hk_nn
          rw [hw_cons, walkHeight_cons] at ht; omega)
        (by
          have hl := hlast; have := Int.toNat_of_nonneg hk_nn
          rw [show Fin.last (p + 1) = (Fin.last p).succ from rfl, hw_cons, walkHeight_cons] at hl
          omega))

private theorem step_walkToMotzkinPathFrom :
    ∀ (p j l : ℕ) (w : StepWalk p) (hnn : ∀ t : Fin (p + 1), 0 ≤ (j : ℤ) + walkHeight w t)
      (hlast : (j : ℤ) + walkHeight w (Fin.last p) = l),
      (walkToMotzkinPathFrom p j l w hnn hlast).step = w
  | 0, _, _, _, _, _ => funext fun i ↦ i.elim0
  | p + 1, _, l, _, _, _ => funext <| Fin.cases rfl fun m ↦ by
    simp only [walkToMotzkinPathFrom, Combinatorics.MotzkinPath.step_cons_succ]
    exact congrFun (step_walkToMotzkinPathFrom p _ l _ _ _) m

/-- Canonical equivalence between `MotzkinPathToLevel n k` and `Combinatorics.MotzkinPath n 0 k`. -/
def motzkinPathToLevelEquiv (n k : ℕ) :
    MotzkinPathToLevel n k ≃ Combinatorics.MotzkinPath n 0 k where
  toFun p := walkToMotzkinPathFrom n 0 k p.1 (fun _ ↦ by simp) (by simp)
  invFun ω := ⟨ω.step, ⟨fun t ↦ by have := motzkinPath_height_eq_walkHeight ω t; omega,
    by simpa using (motzkinPath_height_eq_walkHeight ω (Fin.last n)).symm⟩⟩
  left_inv p := Subtype.ext (step_walkToMotzkinPathFrom n 0 k p.1 _ _)
  right_inv ω :=
    Combinatorics.MotzkinPath.step_injective (step_walkToMotzkinPathFrom n 0 k ω.step _ _)

@[simp, grind =] theorem motzkinPathToLevelEquiv_symm_val {n k : ℕ}
    (ω : Combinatorics.MotzkinPath n 0 k) :
    ((motzkinPathToLevelEquiv n k).symm ω).1 = ω.step := by rfl
@[simp, grind =] theorem step_motzkinPathToLevelEquiv {n k : ℕ} (p : MotzkinPathToLevel n k) :
    (motzkinPathToLevelEquiv n k p).step = p.1 := by
  exact step_walkToMotzkinPathFrom n 0 k p.1 _ _

/-- An ordinary Motzkin path of length `n`: starts at `(0, 0)`, never goes below the `x`-axis,
and ends at `(n, 0)`. -/
abbrev OrdinaryMotzkinPath (n : ℕ) : Type := MotzkinPathToLevel n 0

instance instUniqueOrdinaryMotzkinPathZero : Unique (OrdinaryMotzkinPath 0) where
  default := ⟨Fin.elim0, ⟨fun t ↦ by fin_cases t; simp, by simp⟩⟩
  uniq _ := Subtype.ext (funext fun i ↦ i.elim0)

private def mkMotzkinFour (s₀ s₁ s₂ s₃ : Combinatorics.MotzkinStep)
    (hnn : ∀ t : Fin 5, 0 ≤ walkHeight ![s₀, s₁, s₂, s₃] t)
    (hlast : walkHeight ![s₀, s₁, s₂, s₃] (Fin.last 4) = 0) : OrdinaryMotzkinPath 4 :=
  ⟨![s₀, s₁, s₂, s₃], ⟨hnn, hlast⟩⟩

/-- The nine ordinary Motzkin paths of length `4` in exact left-to-right, top-to-bottom order:
`FFFF`, `FFUD`, `UDUD`, `FUFD`, `UFFD`, `UFDF`, `UDFF`, `FUDF`, and `UUDD`. -/
def figureOnePaths : List (OrdinaryMotzkinPath 4) :=
  [mkMotzkinFour .level .level .level .level (by decide) (by decide),
   mkMotzkinFour .level .level .up .down (by decide) (by decide),
   mkMotzkinFour .up .down .up .down (by decide) (by decide),
   mkMotzkinFour .level .up .level .down (by decide) (by decide),
   mkMotzkinFour .up .level .level .down (by decide) (by decide),
   mkMotzkinFour .up .level .down .level (by decide) (by decide),
   mkMotzkinFour .up .down .level .level (by decide) (by decide),
   mkMotzkinFour .level .up .down .level (by decide) (by decide),
   mkMotzkinFour .up .up .down .down (by decide) (by decide)]

@[simp] theorem figureOnePaths_length : figureOnePaths.length = 9 := by rfl

/-- All `9` listed length-`4` Motzkin paths are pairwise distinct. -/
theorem figureOnePaths_nodup : figureOnePaths.Nodup := by decide

/-- Every ordinary Motzkin path of length `4` belongs to `figureOnePaths`. -/
theorem mem_figureOnePaths (p : OrdinaryMotzkinPath 4) : p ∈ figureOnePaths := by revert p; decide

/-- `Finset.univ` on `OrdinaryMotzkinPath 4` equals `figureOnePaths.toFinset`. -/
theorem univ_ordinaryMotzkinPath_four :
    (Finset.univ : Finset (OrdinaryMotzkinPath 4)) = figureOnePaths.toFinset := by
  ext p; simp [mem_figureOnePaths]

/-- There are `9` ordinary Motzkin paths of length `4`. -/
theorem card_ordinaryMotzkinPath_four : Fintype.card (OrdinaryMotzkinPath 4) = 9 := by
  change (Finset.univ : Finset (OrdinaryMotzkinPath 4)).card = 9
  rw [univ_ordinaryMotzkinPath_four, List.toFinset_card_of_nodup figureOnePaths_nodup,
    figureOnePaths_length]

/-- Constructs a `MotzkinPathToLevel n k` from a list of `n` Motzkin steps with nonnegative
cumulative heights and net displacement `k`. -/
def mkMotzkinPathToLevelOfList {n k : ℕ} (l : List Combinatorics.MotzkinStep)
    (hlen : l.length = n) (hnn : ∀ m : ℕ, 0 ≤ listHeight l m)
    (hsum : listDeltaSum l = k) : MotzkinPathToLevel n k :=
  ⟨walkOfList l hlen,
    ⟨fun t ↦ by rw [walkHeight_eq_listHeight, ofFn_walkOfList]; exact hnn t.1,
     by rw [walkHeight_last_eq_listDeltaSum, ofFn_walkOfList, hsum]⟩⟩

@[simp] theorem ofFn_mkMotzkinPathToLevelOfList {n k : ℕ}
    (l : List Combinatorics.MotzkinStep) (hlen : l.length = n)
    (hnn : ∀ m : ℕ, 0 ≤ listHeight l m) (hsum : listDeltaSum l = k) :
    List.ofFn (mkMotzkinPathToLevelOfList l hlen hnn hsum).1 = l := ofFn_walkOfList l hlen

theorem listHeight_motzkinPathToLevel {n k : ℕ} (p : MotzkinPathToLevel n k) (m : ℕ) :
    0 ≤ listHeight (List.ofFn p.1) m := by
  by_cases hm : m ≤ n
  · simpa [walkHeight_eq_listHeight] using p.2.1 ⟨m, by omega⟩
  · rw [listHeight_of_length_le (by simp; omega), ← walkHeight_last_eq_listDeltaSum, p.2.2]; omega

theorem listDeltaSum_motzkinPathToLevel {n k : ℕ} (p : MotzkinPathToLevel n k) :
    listDeltaSum (List.ofFn p.1) = k := by rw [← walkHeight_last_eq_listDeltaSum, p.2.2]

theorem sigmaFinPathPair_ext {n a b : ℕ} {j i : Fin n} (hj : j.1 = i.1)
    {q₁ : MotzkinPathToLevel j.1 a} {p₁ : MotzkinPathToLevel i.1 a}
    {q₂ : MotzkinPathToLevel (n - 1 - j.1) b} {p₂ : MotzkinPathToLevel (n - 1 - i.1) b}
    (h1 : List.ofFn q₁.1 = List.ofFn p₁.1) (h2 : List.ofFn q₂.1 = List.ofFn p₂.1) :
    (⟨j, q₁, q₂⟩ : Σ m : Fin n, MotzkinPathToLevel m.1 a × MotzkinPathToLevel (n - 1 - m.1) b) =
      ⟨i, p₁, p₂⟩ := by
  obtain rfl : j = i := Fin.ext hj
  exact congrArg (Sigma.mk j)
    (Prod.ext (Subtype.ext (List.ofFn_injective h1)) (Subtype.ext (List.ofFn_injective h2)))

/-- A tuple of `m` natural-number lengths whose sum plus `r` equals `n`. -/
@[ext]
structure LengthSplit (m r n : ℕ) : Type where
  /-- Component lengths indexed by `Fin m`. -/
  val : Fin m → ℕ
  /-- Sum of component lengths plus `r` equals `n`. -/
  sum_add_eq : (∑ i, val i) + r = n

instance instDecidableEqLengthSplit (m r n : ℕ) : DecidableEq (LengthSplit m r n) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) LengthSplit.ext_iff.symm

/-- Every component of `s : LengthSplit m r n` is at most `n`. -/
theorem LengthSplit.val_le {m r n : ℕ} (s : LengthSplit m r n) (i : Fin m) : s.val i ≤ n := by
  have := Finset.single_le_sum (f := s.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have := s.sum_add_eq; omega

instance instFintypeLengthSplit (m r n : ℕ) : Fintype (LengthSplit m r n) :=
  Fintype.ofEquiv {g : Fin m → Fin (n + 1) // (∑ i, (g i : ℕ)) + r = n}
    { toFun := fun g ↦ ⟨fun i ↦ (g.1 i).1, g.2⟩
      invFun := fun s ↦ ⟨fun i ↦ ⟨s.val i, Nat.lt_succ_of_le (s.val_le i)⟩, s.sum_add_eq⟩
      left_inv := fun _ ↦ by ext i; rfl
      right_inv := fun _ ↦ by ext i; rfl }

/-- Chain of `k + 1` ordinary Motzkin paths whose lengths plus `k` separating up-steps sum to
`n`. -/
abbrev MotzkinChain (n k : ℕ) : Type :=
  Σ s : LengthSplit (k + 1) k n, ∀ i : Fin (k + 1), OrdinaryMotzkinPath (s.val i)

private def lastZeroTime {n k : ℕ} (p : MotzkinPathToLevel n (k + 1)) : ℕ :=
  let S := (Finset.Icc 0 n).filter (fun r ↦ listHeight (List.ofFn p.1) r = 0)
  S.max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, by simp⟩⟩

private theorem lastZeroTime_spec {n k : ℕ} (p : MotzkinPathToLevel n (k + 1)) :
    lastZeroTime p < n ∧ listHeight (List.ofFn p.1) (lastZeroTime p) = 0 ∧
      ∀ r : ℕ, lastZeroTime p < r → r ≤ n → 1 ≤ listHeight (List.ofFn p.1) r := by
  let S := (Finset.Icc 0 n).filter (fun r ↦ listHeight (List.ofFn p.1) r = 0)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, by simp⟩
  have hmax : lastZeroTime p ∈ S := Finset.max'_mem S ⟨0, h0⟩
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hmax
  have hne_n : lastZeroTime p ≠ n := fun heq ↦ by
    have hz := hmax.2
    rw [heq, listHeight_of_length_le (by simp), listDeltaSum_motzkinPathToLevel p] at hz; omega
  refine ⟨by omega, hmax.2, fun r hlt hle ↦ ?_⟩
  have := listHeight_motzkinPathToLevel p r
  have : listHeight (List.ofFn p.1) r ≠ 0 := fun hz ↦ by
    have hrmax : r ≤ lastZeroTime p :=
      Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩, hz⟩)
    omega
  omega

private theorem lastZero_list_decomp {n k : ℕ} (p : MotzkinPathToLevel n (k + 1)) :
    List.ofFn p.1 =
      (List.ofFn p.1).take (lastZeroTime p) ++
        (.up :: (List.ofFn p.1).drop (lastZeroTime p + 1)) ∧
      listDeltaSum ((List.ofFn p.1).take (lastZeroTime p)) = 0 ∧
      listDeltaSum ((List.ofFn p.1).drop (lastZeroTime p + 1)) = k ∧
      (∀ u, 0 ≤ listHeight ((List.ofFn p.1).take (lastZeroTime p)) u) ∧
      (∀ v, 0 ≤ listHeight ((List.ofFn p.1).drop (lastZeroTime p + 1)) v) := by
  have hs := lastZeroTime_spec p; set m := lastZeroTime p
  have hlen : (List.ofFn p.1).length = n := List.length_ofFn
  have hlen_drop : ((List.ofFn p.1).drop m).length = n - m := by simp [hlen]
  rcases hdrop : (List.ofFn p.1).drop m with _ | ⟨smid, l₂⟩
  · simp only [hdrop, List.length_nil] at hlen_drop; omega
  have hsplit : List.ofFn p.1 = (List.ofFn p.1).take m ++ (smid :: l₂) := by
    rw [← hdrop, List.take_append_drop]
  have hlen_take : ((List.ofFn p.1).take m).length = m := by simp [hlen]; omega
  have hl₂_eq : (List.ofFn p.1).drop (m + 1) = l₂ := by rw [← List.drop_drop, hdrop]; rfl
  have hsum₁ : listDeltaSum ((List.ofFn p.1).take m) = 0 := by
    have hz := hs.2.1; have happ := listHeight_append_right ((List.ofFn p.1).take m) (smid :: l₂) 0
    rw [hlen_take, add_zero, ← hsplit] at happ; simpa using happ.symm.trans hz
  have hsmid : smid = .up := by
    have hpos := hs.2.2 (m + 1) (by omega) (by omega)
    have happ := listHeight_append_right ((List.ofFn p.1).take m) (smid :: l₂) 1
    rw [hlen_take, ← hsplit] at happ
    simp only [hsum₁, zero_add, listHeight_cons_succ, listHeight_zero, add_zero] at happ
    have := stepDelta_le_one smid; exact stepDelta_eq_one_iff.mp (by omega)
  have hsum₂ : listDeltaSum l₂ = k := by
    have htot := listDeltaSum_motzkinPathToLevel p
    rw [hsplit, hsmid] at htot; simp [hsum₁] at htot; omega
  refine ⟨by rw [hl₂_eq, ← hsmid]; exact hsplit, hsum₁, by rw [hl₂_eq]; exact hsum₂,
    fun u ↦ ?_, fun v ↦ ?_⟩
  · by_cases hu : u ≤ m
    · have hnn := listHeight_motzkinPathToLevel p u
      rwa [hsplit, listHeight_append_left _ _ (by omega)] at hnn
    · rw [listHeight_of_length_le (by omega), hsum₁]
  · rw [hl₂_eq]
    by_cases hv : v ≤ n - 1 - m
    · have hpos := hs.2.2 (m + (v + 1)) (by omega) (by omega)
      have happ := listHeight_append_right ((List.ofFn p.1).take m) (smid :: l₂) (v + 1)
      rw [hlen_take, ← hsplit, hsmid] at happ; rw [happ] at hpos; simp [hsum₁] at hpos; omega
    · rw [listHeight_of_length_le
          (by have := congrArg List.length hdrop; simp [hlen] at this; omega), hsum₂]; omega

private def lastZeroAssemble (n k : ℕ) :
    (Σ i : Fin n, OrdinaryMotzkinPath i.1 × MotzkinPathToLevel (n - 1 - i.1) k) →
    MotzkinPathToLevel n (k + 1)
  | ⟨i, p₀, q⟩ =>
    mkMotzkinPathToLevelOfList (List.ofFn p₀.1 ++ (.up :: List.ofFn q.1)) (by simp; omega)
      (fun u ↦ by
        by_cases hu : u ≤ i.1
        · rw [listHeight_append_left _ _ (by simp; omega)]; exact listHeight_motzkinPathToLevel p₀ u
        · obtain ⟨r, rfl⟩ : ∃ r, u = (List.ofFn p₀.1).length + r := ⟨u - i.1, by simp; omega⟩
          rw [listHeight_append_right, listDeltaSum_motzkinPathToLevel p₀]
          cases r with
          | zero => simp | succ r' => have := listHeight_motzkinPathToLevel q r'; simp; omega)
      (by simp [listDeltaSum_motzkinPathToLevel p₀, listDeltaSum_motzkinPathToLevel q]; omega)

/-- Decomposition of `MotzkinPathToLevel n (k + 1)` at the last time the path visits level `0`. -/
def splitLastZeroEquiv (n k : ℕ) :
    MotzkinPathToLevel n (k + 1) ≃
      Σ i : Fin n, OrdinaryMotzkinPath i.1 × MotzkinPathToLevel (n - 1 - i.1) k where
  toFun p :=
    have hs := lastZeroTime_spec p; have hd := lastZero_list_decomp p
    ⟨⟨lastZeroTime p, hs.1⟩,
      mkMotzkinPathToLevelOfList ((List.ofFn p.1).take (lastZeroTime p))
        (by simp; omega) hd.2.2.2.1 (by simpa using hd.2.1),
      mkMotzkinPathToLevelOfList ((List.ofFn p.1).drop (lastZeroTime p + 1))
        (by simp; omega) hd.2.2.2.2 hd.2.2.1⟩
  invFun := lastZeroAssemble n k
  left_inv p := by
    apply Subtype.ext; apply List.ofFn_injective; dsimp only [lastZeroAssemble]
    rw [ofFn_mkMotzkinPathToLevelOfList, ofFn_mkMotzkinPathToLevelOfList,
      ofFn_mkMotzkinPathToLevelOfList]
    exact (lastZero_list_decomp p).1.symm
  right_inv := fun ⟨i, p₀, q⟩ ↦ by
    let w := lastZeroAssemble n k ⟨i, p₀, q⟩
    have hwL : List.ofFn w.1 = List.ofFn p₀.1 ++ (.up :: List.ofFn q.1) := by
      dsimp only [w, lastZeroAssemble]; rw [ofFn_mkMotzkinPathToLevelOfList]
    have hlz : lastZeroTime w = i.1 := by
      have hs := lastZeroTime_spec w
      have hlen₀ : (List.ofFn p₀.1).length = i.1 := List.length_ofFn
      have hz : listHeight (List.ofFn w.1) i.1 = 0 := by
        have happ := listHeight_append_right (List.ofFn p₀.1) (.up :: List.ofFn q.1) 0
        rw [hlen₀, add_zero, ← hwL] at happ; simp [happ, listDeltaSum_motzkinPathToLevel p₀]
      have hpos : ∀ r, i.1 < r → 1 ≤ listHeight (List.ofFn w.1) r := fun r hr ↦ by
        obtain ⟨v, rfl⟩ : ∃ v, r = (List.ofFn p₀.1).length + (v + 1) :=
          ⟨r - 1 - i.1, by simp; omega⟩
        rw [hwL, listHeight_append_right, listDeltaSum_motzkinPathToLevel p₀]
        have := listHeight_motzkinPathToLevel q v; simp; omega
      by_contra hne
      rcases lt_trichotomy (lastZeroTime w) i.1 with hlt | heq | hgt
      · have := hs.2.2 i.1 hlt (by omega); omega
      · exact hne heq
      · have := hpos (lastZeroTime w) hgt; omega
    refine sigmaFinPathPair_ext (j := ⟨lastZeroTime w, _⟩) hlz ?_ ?_
    · rw [ofFn_mkMotzkinPathToLevelOfList, hwL, hlz, List.take_append_of_le_length (by simp)]; simp
    · rw [ofFn_mkMotzkinPathToLevelOfList, hwL, hlz]
      have hd := List.drop_append (l₁ := List.ofFn p₀.1) (l₂ := .up :: List.ofFn q.1) (i := i.1 + 1)
      rw [hd, List.drop_of_length_le (by simp)]; simp

private def revOrdinaryFun {m : ℕ} (p : OrdinaryMotzkinPath m) : OrdinaryMotzkinPath m :=
  mkMotzkinPathToLevelOfList (revSteps (List.ofFn p.1)) (by simp)
    (fun u ↦ by
      by_cases hu : u ≤ m
      · rw [listHeight_revSteps _ (by simp; omega), listDeltaSum_motzkinPathToLevel p]
        have := listHeight_motzkinPathToLevel p ((List.ofFn p.1).length - u); omega
      · rw [listHeight_of_length_le (by simp; omega), listDeltaSum_revSteps,
          listDeltaSum_motzkinPathToLevel p]; simp)
    (by simp [listDeltaSum_motzkinPathToLevel p])

private def revOrdinaryEquiv (m : ℕ) : OrdinaryMotzkinPath m ≃ OrdinaryMotzkinPath m where
  toFun := revOrdinaryFun
  invFun := revOrdinaryFun
  left_inv p := Subtype.ext <| List.ofFn_injective <| by simp [revOrdinaryFun]
  right_inv p := Subtype.ext <| List.ofFn_injective <| by simp [revOrdinaryFun]

private def step0SplitAux {n : ℕ} (p : OrdinaryMotzkinPath (n + 1)) :
    ∀ s : Combinatorics.MotzkinStep, p.1 0 = s → OrdinaryMotzkinPath n ⊕ MotzkinPathToLevel n 1
  | .level, hs =>
    let tail := (List.ofFn p.1).drop 1
    have hcons : List.ofFn p.1 = p.1 0 :: tail := by rw [List.ofFn_succ]; simp [tail]
    Sum.inl <| mkMotzkinPathToLevelOfList tail (by simp [tail])
      (fun u ↦ by
        have h := listHeight_motzkinPathToLevel p (u + 1)
        rw [hcons, hs, listHeight_cons_succ] at h; simpa using h)
      (by have h := listDeltaSum_motzkinPathToLevel p; rw [hcons, hs] at h; simpa using h)
  | .up, hs =>
    let tail := (List.ofFn p.1).drop 1
    have hcons : List.ofFn p.1 = p.1 0 :: tail := by rw [List.ofFn_succ]; simp [tail]
    have hsum_tail : listDeltaSum tail = -1 := by
      have h := listDeltaSum_motzkinPathToLevel p
      rw [hcons, hs, listDeltaSum_cons, stepDelta_up] at h; omega
    Sum.inr <| mkMotzkinPathToLevelOfList (revSteps tail) (by simp [tail])
      (fun u ↦ by
        by_cases hu : u ≤ n
        · have hlen_t : tail.length = n := by simp [tail]
          rw [listHeight_revSteps tail (by omega), hlen_t, hsum_tail]
          have h := listHeight_motzkinPathToLevel p (n - u + 1)
          rw [hcons, hs, listHeight_cons_succ, stepDelta_up] at h; omega
        · rw [listHeight_of_length_le (by simp [tail]; omega), listDeltaSum_revSteps, hsum_tail]
          omega)
      (by simp [hsum_tail])
  | .down, hs =>
    False.elim (by
      have h := p.2.1 (0 : Fin (n + 1)).succ
      rw [walkHeight_succ, Fin.castSucc_zero, walkHeight_zero, zero_add, hs, stepDelta_down] at h
      omega)

private def step0Assemble (n : ℕ) :
    OrdinaryMotzkinPath n ⊕ MotzkinPathToLevel n 1 → OrdinaryMotzkinPath (n + 1)
  | Sum.inl q =>
    mkMotzkinPathToLevelOfList (.level :: List.ofFn q.1) (by simp)
      (fun u ↦ by cases u with
        | zero => simp | succ u' => simpa using listHeight_motzkinPathToLevel q u')
      (by simp [listDeltaSum_motzkinPathToLevel q])
  | Sum.inr r =>
    mkMotzkinPathToLevelOfList (.up :: revSteps (List.ofFn r.1)) (by simp)
      (fun u ↦ by
        cases u with
        | zero => simp
        | succ u' =>
          rw [listHeight_cons_succ, stepDelta_up]
          by_cases hu : u' ≤ n
          · rw [listHeight_revSteps _ (by simp; omega), listDeltaSum_motzkinPathToLevel r]
            have := listHeight_motzkinPathToLevel r ((List.ofFn r.1).length - u'); omega
          · rw [listHeight_of_length_le (by simp; omega), listDeltaSum_revSteps,
              listDeltaSum_motzkinPathToLevel r]; simp)
      (by simp [listDeltaSum_motzkinPathToLevel r])

private theorem step0Assemble_splitAux {n : ℕ} (p : OrdinaryMotzkinPath (n + 1))
    (s : Combinatorics.MotzkinStep) (hs : p.1 0 = s) :
    step0Assemble n (step0SplitAux p s hs) = p := by
  have hcons : List.ofFn p.1 = p.1 0 :: (List.ofFn p.1).drop 1 := by rw [List.ofFn_succ]; simp
  cases s with
  | up =>
    apply Subtype.ext; apply List.ofFn_injective; dsimp only [step0SplitAux, step0Assemble]
    rw [ofFn_mkMotzkinPathToLevelOfList, ofFn_mkMotzkinPathToLevelOfList, revSteps_revSteps,
      ← hs, ← hcons]
  | level =>
    apply Subtype.ext; apply List.ofFn_injective; dsimp only [step0SplitAux, step0Assemble]
    rw [ofFn_mkMotzkinPathToLevelOfList, ofFn_mkMotzkinPathToLevelOfList, ← hs, ← hcons]
  | down =>
    have h := p.2.1 (0 : Fin (n + 1)).succ
    rw [walkHeight_succ, Fin.castSucc_zero, walkHeight_zero, zero_add, hs, stepDelta_down] at h
    omega

private theorem step0SplitAux_mk_level {n : ℕ} (q : OrdinaryMotzkinPath n) :
    step0SplitAux (step0Assemble n (Sum.inl q)) ((step0Assemble n (Sum.inl q)).1 0) rfl =
      Sum.inl q := by
  have hfst : (step0Assemble n (Sum.inl q)).1 0 = .level := rfl
  have hstep : ∀ s (hs : (step0Assemble n (Sum.inl q)).1 0 = s),
      step0SplitAux (step0Assemble n (Sum.inl q)) s hs = Sum.inl q := by
    rintro s hs; rw [hfst] at hs; subst hs
    dsimp only [step0SplitAux, step0Assemble]
    congr 1; apply Subtype.ext; apply List.ofFn_injective
    rw [ofFn_mkMotzkinPathToLevelOfList, ofFn_mkMotzkinPathToLevelOfList]; rfl
  exact hstep _ rfl

private theorem step0SplitAux_mk_up {n : ℕ} (r : MotzkinPathToLevel n 1) :
    step0SplitAux (step0Assemble n (Sum.inr r)) ((step0Assemble n (Sum.inr r)).1 0) rfl =
      Sum.inr r := by
  have hfst : (step0Assemble n (Sum.inr r)).1 0 = .up := rfl
  have hstep : ∀ s (hs : (step0Assemble n (Sum.inr r)).1 0 = s),
      step0SplitAux (step0Assemble n (Sum.inr r)) s hs = Sum.inr r := by
    rintro s hs; rw [hfst] at hs; subst hs
    dsimp only [step0SplitAux, step0Assemble]
    congr 1; apply Subtype.ext; apply List.ofFn_injective
    rw [ofFn_mkMotzkinPathToLevelOfList, ofFn_mkMotzkinPathToLevelOfList]
    simp
  exact hstep _ rfl

private def step0SplitEquiv (n : ℕ) :
    OrdinaryMotzkinPath (n + 1) ≃ OrdinaryMotzkinPath n ⊕ MotzkinPathToLevel n 1 where
  toFun p := step0SplitAux p (p.1 0) rfl
  invFun := step0Assemble n
  left_inv p := step0Assemble_splitAux p (p.1 0) rfl
  right_inv
    | Sum.inl q => step0SplitAux_mk_level q
    | Sum.inr r => step0SplitAux_mk_up r

private def flipRevPairEquiv (n : ℕ) :
    (Σ j : Fin n, OrdinaryMotzkinPath j.1 × OrdinaryMotzkinPath (n - 1 - j.1)) ≃
      (Σ i : Fin n, OrdinaryMotzkinPath i.1 × OrdinaryMotzkinPath (n - 1 - i.1)) where
  toFun := fun ⟨j, q₀, q₁⟩ ↦
    ⟨⟨n - 1 - j.1, by omega⟩, revOrdinaryEquiv _ q₁,
      (show j.1 = n - 1 - (n - 1 - j.1) by omega) ▸ revOrdinaryEquiv _ q₀⟩
  invFun := fun ⟨i, p₁, p₂⟩ ↦
    ⟨⟨n - 1 - i.1, by omega⟩, revOrdinaryEquiv _ p₂,
      (show i.1 = n - 1 - (n - 1 - i.1) by omega) ▸ revOrdinaryEquiv _ p₁⟩
  left_inv := fun ⟨j, q₀, q₁⟩ ↦ by
    have hcast : ∀ {a b : ℕ} (h : a = b) (x : OrdinaryMotzkinPath a),
        List.ofFn (h ▸ x).1 = List.ofFn x.1 := by rintro a b rfl x; rfl
    refine sigmaFinPathPair_ext (by simp; omega) ?_ ?_ <;>
      simp [revOrdinaryEquiv, revOrdinaryFun, hcast]
  right_inv := fun ⟨i, p₁, p₂⟩ ↦ by
    have hcast : ∀ {a b : ℕ} (h : a = b) (x : OrdinaryMotzkinPath a),
        List.ofFn (h ▸ x).1 = List.ofFn x.1 := by rintro a b rfl x; rfl
    refine sigmaFinPathPair_ext (by simp; omega) ?_ ?_ <;>
      simp [revOrdinaryEquiv, revOrdinaryFun, hcast]

/-- First-return decomposition of length-`(n + 1)` ordinary Motzkin paths: either an initial flat
step followed by a length-`n` Motzkin path, or `.up · P₁ · .down · P₂` with first return to `0` at
`i + 2`. -/
def firstReturnEquiv (n : ℕ) :
    OrdinaryMotzkinPath (n + 1) ≃
      OrdinaryMotzkinPath n ⊕
        (Σ i : Fin n, OrdinaryMotzkinPath i.1 × OrdinaryMotzkinPath (n - 1 - i.1)) :=
  (step0SplitEquiv n).trans <|
    Equiv.sumCongr (Equiv.refl _) ((splitLastZeroEquiv n 0).trans (flipRevPairEquiv n))

private theorem ofFn_firstReturnEquiv_symm_inl {n : ℕ} (q : OrdinaryMotzkinPath n) :
    List.ofFn ((firstReturnEquiv n).symm (Sum.inl q)).1 = .level :: List.ofFn q.1 := by
  change List.ofFn (step0Assemble n (Sum.inl q)).1 = .level :: List.ofFn q.1
  dsimp only [step0Assemble]; rw [ofFn_mkMotzkinPathToLevelOfList]

private theorem ofFn_firstReturnEquiv_symm_inr {n : ℕ} (i : Fin n)
    (p₁ : OrdinaryMotzkinPath i.1) (p₂ : OrdinaryMotzkinPath (n - 1 - i.1)) :
    List.ofFn ((firstReturnEquiv n).symm (Sum.inr ⟨i, p₁, p₂⟩)).1 =
      (.up :: List.ofFn p₁.1) ++ (.down :: List.ofFn p₂.1) := by
  have hcast : ∀ {a b : ℕ} (h : a = b) (x : OrdinaryMotzkinPath a),
      List.ofFn (h ▸ x).1 = List.ofFn x.1 := by rintro a b rfl x; rfl
  let j : Fin n := ⟨n - 1 - i.1, by omega⟩
  have hij : i.1 = n - 1 - j.1 := by dsimp [j]; omega
  have hflip : (flipRevPairEquiv n).symm ⟨i, p₁, p₂⟩ =
      ⟨j, revOrdinaryEquiv _ p₂, hij ▸ revOrdinaryEquiv _ p₁⟩ := rfl
  change List.ofFn (step0Assemble n (Sum.inr
    (lastZeroAssemble n 0 ((flipRevPairEquiv n).symm ⟨i, p₁, p₂⟩)))).1 = _
  rw [hflip]
  dsimp only [step0Assemble, lastZeroAssemble, revOrdinaryEquiv, revOrdinaryFun, Equiv.coe_fn_mk]
  rw [ofFn_mkMotzkinPathToLevelOfList, ofFn_mkMotzkinPathToLevelOfList,
    ofFn_mkMotzkinPathToLevelOfList, hcast, ofFn_mkMotzkinPathToLevelOfList]
  simp only [revSteps_append, revSteps_cons, revSteps_revSteps,
    Combinatorics.MotzkinStep.reverse_up, List.append_assoc, List.singleton_append]
  rfl

/-- Ordinary Motzkin paths of length `n` are enumerated by `Nat.motzkin n`. -/
theorem card_ordinaryMotzkinPath (n : ℕ) :
    Fintype.card (OrdinaryMotzkinPath n) = Nat.motzkin n := by
  refine Nat.eq_motzkin_of_rec (f := fun m ↦ Fintype.card (OrdinaryMotzkinPath m))
    (by simp) (by rw [Fintype.card_congr (firstReturnEquiv 0)]; simp) (fun m ↦ ?_) n
  rw [Fintype.card_congr (firstReturnEquiv (m + 1)), Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_prod, Nat.add_sub_cancel_right]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ Fintype.card (OrdinaryMotzkinPath k) * Fintype.card (OrdinaryMotzkinPath (m - k)))]

/-- Equivalence between `OrdinaryMotzkinPath n` and `MotzkinChain n 0`. -/
def motzkinChainZeroEquiv (n : ℕ) : OrdinaryMotzkinPath n ≃ MotzkinChain n 0 where
  toFun p := ⟨⟨fun _ ↦ n, by simp⟩, fun _ ↦ p⟩
  invFun := fun ⟨s, ps⟩ ↦ (show s.val 0 = n by have := s.sum_add_eq; simpa using this) ▸ ps 0
  left_inv _ := rfl
  right_inv := fun ⟨s, ps⟩ ↦ by
    have hs : s = ⟨fun _ ↦ n, by simp⟩ := by
      ext i; fin_cases i; have := s.sum_add_eq; simpa using this
    subst hs; exact congrArg (Sigma.mk _) (funext fun i ↦ by fin_cases i; rfl)

/-- Cons-step equivalence peeling the first `OrdinaryMotzkinPath` from `MotzkinChain n (k + 1)`. -/
def motzkinChainSuccEquiv (n k : ℕ) :
    (Σ i : Fin n, OrdinaryMotzkinPath i.1 × MotzkinChain (n - 1 - i.1) k) ≃
      MotzkinChain n (k + 1) where
  toFun := fun ⟨i, p₀, ⟨s', ps⟩⟩ ↦
    ⟨⟨Fin.cons i.1 s'.val, by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        have := s'.sum_add_eq; omega⟩,
      Fin.cases p₀ ps⟩
  invFun := fun ⟨s, ps⟩ ↦
    have hs : (s.val 0 + ∑ j : Fin (k + 1), s.val j.succ) + (k + 1) = n := by
      rw [← Fin.sum_univ_succ]; exact s.sum_add_eq
    ⟨⟨s.val 0, by omega⟩, ps 0, ⟨⟨fun j ↦ s.val j.succ, by simp; omega⟩, fun j ↦ ps j.succ⟩⟩
  left_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨s, ps⟩ ↦ by
    have hcons : Fin.cons (s.val 0) (fun j : Fin (k + 1) ↦ s.val j.succ) = s.val :=
      funext (Fin.cases rfl (fun _ ↦ rfl))
    have hhelper : ∀ (s' : LengthSplit (k + 2) (k + 1) n) (hs : s'.val = s.val)
        (ps' : ∀ j : Fin (k + 2), OrdinaryMotzkinPath (s'.val j))
        (hps : ∀ j : Fin (k + 2), List.ofFn (ps' j).1 = List.ofFn (ps j).1),
        (⟨s', ps'⟩ : MotzkinChain n (k + 1)) = ⟨s, ps⟩ := fun s' hs ps' hps ↦ by
      obtain rfl : s' = s := LengthSplit.ext hs
      exact congrArg (Sigma.mk s') (funext fun j ↦ Subtype.ext (List.ofFn_injective (hps j)))
    exact hhelper _ hcons _ (Fin.cases rfl (fun _ ↦ rfl))

/-- Last-visit decomposition of `MotzkinPathToLevel n k` into `MotzkinChain n k`, matching
$z^k M(z)^{k+1}$. -/
def motzkinPathToLevelDecompEquiv (n : ℕ) : ∀ k : ℕ, MotzkinPathToLevel n k ≃ MotzkinChain n k
  | 0 => motzkinChainZeroEquiv n
  | k + 1 =>
    (splitLastZeroEquiv n k).trans <|
      (Equiv.sigmaCongrRight fun i ↦
        Equiv.prodCongrRight fun _ ↦ motzkinPathToLevelDecompEquiv (n - 1 - i.1) k).trans
        (motzkinChainSuccEquiv n k)

/-- If `n < k`, there are no Motzkin paths of length `n` ending at level `k`. -/
theorem isEmpty_motzkinPathToLevel_of_lt {n k : ℕ} (h : n < k) :
    IsEmpty (MotzkinPathToLevel n k) :=
  ⟨fun p ↦ by have := (motzkinPathToLevelDecompEquiv n k p).1.sum_add_eq; omega⟩

/-- Combinatorial enumeration of `MotzkinPathToLevel n k` as the `(k + 1)`-fold Motzkin
convolution over `LengthSplit (k + 1) k n`. -/
theorem card_motzkinPathToLevel (n k : ℕ) :
    Fintype.card (MotzkinPathToLevel n k) =
      ∑ s : LengthSplit (k + 1) k n, ∏ i : Fin (k + 1), Nat.motzkin (s.val i) := by
  rw [Fintype.card_congr (motzkinPathToLevelDecompEquiv n k), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.card_pi]; exact Finset.prod_congr rfl fun i _ ↦ card_ordinaryMotzkinPath (s.val i)

/-! ### 3. Ordered Trees, `{0,1,2}`-Trees, and Deutsch–Shapiro Pre-Order Bijection -/

/-- Number of edges in a rooted ordered tree `t`, equal to `t.nodeCount - 1`. -/
def edgeCount {α : Type*} (t : OrderedTree α) : ℕ := t.nodeCount - 1

/-- Definitional characterization of `edgeCount`. -/
theorem edgeCount_def {α : Type*} (t : OrderedTree α) : edgeCount t = t.nodeCount - 1 := by rfl

/-- Adding `1` to `edgeCount t` recovers `t.nodeCount`. -/
@[simp, grind =] theorem edgeCount_add_one {α : Type*} (t : OrderedTree α) :
    edgeCount t + 1 = t.nodeCount := by have := t.one_le_nodeCount; rw [edgeCount_def]; omega

/-- The vertex count of an ordered tree equals `edgeCount t + 1`. -/
theorem nodeCount_eq_edgeCount_add_one {α : Type*} (t : OrderedTree α) :
    t.nodeCount = edgeCount t + 1 := (edgeCount_add_one t).symm

@[simp, grind =] theorem edgeCount_leaf {α : Type*} (a : α) :
    edgeCount (OrderedTree.node a []) = 0 := by rfl

/-- Prepend a first-child subtree `c` to the children of `t` on `Unit`-labelled ordered trees. -/
def consChildPair : OrderedTree Unit × OrderedTree Unit → OrderedTree Unit
  | (c, t) => .node () (c :: t.children)

/-- `consChildPair` is injective on `OrderedTree Unit × OrderedTree Unit`. -/
theorem consChildPair_injective : Function.Injective consChildPair := by
  rintro ⟨c₁, t₁⟩ ⟨c₂, t₂⟩ h
  simp only [consChildPair, OrderedTree.node.injEq, List.cons.injEq, true_and] at h
  exact Prod.ext h.1 (OrderedTree.ext (Subsingleton.elim _ _) h.2)

/-- Finite set of all `Unit`-labelled rooted ordered trees with exactly `n` vertices. -/
def orderedTreesOfNodes : ℕ → Finset (OrderedTree Unit)
  | 0 => ∅
  | 1 => {.node () []}
  | n + 2 =>
    (Finset.antidiagonal n).attach.biUnion fun ijh ↦
      ((orderedTreesOfNodes (ijh.1.1 + 1)) ×ˢ (orderedTreesOfNodes (ijh.1.2 + 1))).map
        ⟨consChildPair, consChildPair_injective⟩
  decreasing_by
    · have := Finset.mem_antidiagonal.mp ijh.2; omega
    · have := Finset.mem_antidiagonal.mp ijh.2; omega

@[simp] theorem orderedTreesOfNodes_zero : orderedTreesOfNodes 0 = ∅ := by rw [orderedTreesOfNodes]
@[simp] theorem orderedTreesOfNodes_one : orderedTreesOfNodes 1 = {.node () []} := by
  rw [orderedTreesOfNodes]

/-- Unfolding identity for `orderedTreesOfNodes (n + 2)` via first-child / sibling-forest split. -/
theorem orderedTreesOfNodes_add_two (n : ℕ) :
    orderedTreesOfNodes (n + 2) =
      (Finset.antidiagonal n).biUnion fun ij ↦
        ((orderedTreesOfNodes (ij.1 + 1)) ×ˢ (orderedTreesOfNodes (ij.2 + 1))).map
          ⟨consChildPair, consChildPair_injective⟩ := by
  rw [orderedTreesOfNodes]; ext t
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩

/-- Membership in `orderedTreesOfNodes n` characterizes ordered trees of vertex count `n`. -/
@[simp] theorem mem_orderedTreesOfNodes {t : OrderedTree Unit} {n : ℕ} :
    t ∈ orderedTreesOfNodes n ↔ t.nodeCount = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp only [orderedTreesOfNodes_zero, Finset.notMem_empty, false_iff]
      have := t.one_le_nodeCount; omega
    · rw [Nat.zero_add, orderedTreesOfNodes_one, Finset.mem_singleton,
        OrderedTree.nodeCount_eq_one_iff]
      rcases t with ⟨⟨⟩, cs⟩; exact ⟨fun h ↦ by injection h, fun h ↦ by subst h; rfl⟩
    · rw [orderedTreesOfNodes_add_two, Finset.mem_biUnion]; constructor
      · rintro ⟨⟨i, j⟩, hij, hmap⟩; rw [Finset.mem_antidiagonal] at hij
        simp only [Finset.mem_map, Finset.mem_product, Function.Embedding.coeFn_mk] at hmap
        rcases hmap with ⟨⟨c, ⟨⟨⟩, cs₂⟩⟩, ⟨hc, ht₂⟩, rfl⟩; dsimp only at hc ht₂
        rw [ih (i + 1) (by omega)] at hc; rw [ih (j + 1) (by omega)] at ht₂
        simp only [OrderedTree.nodeCount_node] at ht₂
        simp only [consChildPair, OrderedTree.nodeCount_node, OrderedTree.children_node,
          List.map_cons, List.sum_cons]; omega
      · intro ht; rcases t with ⟨⟨⟩, _ | ⟨c, rest⟩⟩
        · simp only [OrderedTree.nodeCount_node, List.map_nil, List.sum_nil, add_zero] at ht; omega
        · simp only [OrderedTree.nodeCount_node, List.map_cons, List.sum_cons] at ht
          have := c.one_le_nodeCount
          refine ⟨(c.nodeCount - 1, (rest.map OrderedTree.nodeCount).sum),
            Finset.mem_antidiagonal.mpr (by omega), ?_⟩
          simp only [Finset.mem_map, Finset.mem_product, Function.Embedding.coeFn_mk]
          refine ⟨(c, .node () rest), ⟨?_, ?_⟩, rfl⟩
          · dsimp only; exact (ih (c.nodeCount - 1 + 1) (by omega)).mpr (by omega)
          · dsimp only; exact (ih (_ + 1) (by omega)).mpr (by simp; omega)

/-- The `n`-th Catalan number counts `Unit`-labelled ordered trees on `n + 1` vertices. -/
theorem card_orderedTreesOfNodes_succ (n : ℕ) :
    (orderedTreesOfNodes (n + 1)).card = catalan n := by
  induction n using Nat.case_strong_induction_on with
  | zero => simp
  | succ m ih =>
    rw [orderedTreesOfNodes_add_two, Finset.card_biUnion, catalan_succ']
    · refine Finset.sum_congr rfl fun ⟨i, j⟩ hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [Finset.card_map, Finset.card_product, ih i (by omega), ih j (by omega)]
    · intro x _ y _ hxy; rw [Function.onFun, Finset.disjoint_left]; intro t htx hty
      simp only [Finset.mem_map, Finset.mem_product, Function.Embedding.coeFn_mk] at htx hty
      rcases htx with ⟨⟨c₁, t₁⟩, ⟨hc₁, ht₁⟩, rfl⟩; rcases hty with ⟨⟨c₂, t₂⟩, ⟨hc₂, ht₂⟩, heq⟩
      rcases Prod.mk.inj (consChildPair_injective heq) with ⟨rfl, rfl⟩
      rw [mem_orderedTreesOfNodes] at hc₁ ht₁ hc₂ ht₂; exact hxy (by ext <;> omega)

/-- Finite type of `Unit`-labelled rooted ordered trees with `n` vertices. -/
abbrev OrderedTreeOfNodes (n : ℕ) : Type := {t : OrderedTree Unit // t.nodeCount = n}

instance instFintypeOrderedTreeOfNodes (n : ℕ) : Fintype (OrderedTreeOfNodes n) where
  elems := (orderedTreesOfNodes n).subtype (fun t : OrderedTree Unit ↦ t.nodeCount = n)
  complete := fun ⟨_, ht⟩ ↦ Finset.mem_subtype.mpr (mem_orderedTreesOfNodes.mpr ht)

instance instIsEmptyOrderedTreeOfNodesZero : IsEmpty (OrderedTreeOfNodes 0) :=
  ⟨fun ⟨t, ht⟩ ↦ by have := t.one_le_nodeCount; omega⟩

/-- Ordered trees with `n + 1` vertices are enumerated by `catalan n`. -/
@[simp] theorem card_orderedTreeOfNodes_succ (n : ℕ) :
    Fintype.card (OrderedTreeOfNodes (n + 1)) = catalan n := by
  change ((orderedTreesOfNodes (n + 1)).subtype (fun t : OrderedTree Unit ↦
    t.nodeCount = n + 1)).card = catalan n
  rw [Finset.card_subtype, Finset.filter_true_of_mem (fun _ ht ↦ mem_orderedTreesOfNodes.mp ht),
    card_orderedTreesOfNodes_succ]

theorem sum_ofFn_eq_univ_sum {d : ℕ} (g : Fin d → ℕ) :
    ((List.ofFn g).sum : ℕ) = ∑ i : Fin d, g i := by
  induction d with
  | zero => simp | succ _ ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

theorem list_length_le_sum_nodeCount {α : Type*} (cs : List (OrderedTree α)) :
    cs.length ≤ (cs.map OrderedTree.nodeCount).sum := by
  induction cs with
  | nil => simp | cons c _ ih => have := c.one_le_nodeCount; simp; omega

/-- Root-children decomposition of `OrderedTreeOfNodes (n + 1)` by root outdegree `d` and positive
child subtree sizes, corresponding to $P = z + zP + zP^2 + zP^3 + \dots$. -/
def orderedTreeRootDecompEquiv (n : ℕ) :
    OrderedTreeOfNodes (n + 1) ≃
      Σ d : Fin (n + 1), Σ s : LengthSplit d.1 d.1 n,
        ∀ i : Fin d.1, OrderedTreeOfNodes (s.val i + 1) where
  toFun t :=
    let cs := t.1.children
    have hcs_sum : (cs.map OrderedTree.nodeCount).sum = n := by
      have h := t.2; rcases ht1 : t.1 with ⟨⟨⟩, l⟩; rw [ht1, OrderedTree.nodeCount_node] at h
      have : cs = l := by simp [cs, ht1]
      rw [this]; omega
    let d : Fin (n + 1) := ⟨cs.length, by have := list_length_le_sum_nodeCount cs; omega⟩
    let f : Fin d.1 → ℕ := fun i ↦ (cs[i.1]'i.2).nodeCount - 1
    have hf_sum : (∑ i : Fin d.1, f i) + d.1 = n := by
      have hmap : List.ofFn (fun i : Fin d.1 ↦ f i + 1) = cs.map OrderedTree.nodeCount :=
        List.ext_getElem (by simp [d]) fun k hk₁ _ ↦ by
          have := (cs[k]'(by simpa [d] using hk₁)).one_le_nodeCount; simp [f]; omega
      have hs := congrArg List.sum hmap
      rw [sum_ofFn_eq_univ_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at hs; omega
    ⟨d, ⟨f, hf_sum⟩, fun i ↦ ⟨cs[i.1]'i.2, by
      have := (cs[i.1]'i.2).one_le_nodeCount; dsimp [f]; omega⟩⟩
  invFun := fun ⟨d, s, sub⟩ ↦
    ⟨.node () (List.ofFn (fun i : Fin d.1 ↦ (sub i).1)), by
      simp only [OrderedTree.nodeCount_node]
      have hmap : (List.ofFn (fun i : Fin d.1 ↦ (sub i).1)).map OrderedTree.nodeCount =
          List.ofFn (fun i : Fin d.1 ↦ s.val i + 1) :=
        List.ext_getElem (by simp) fun k hk₁ _ ↦ by simp [(sub ⟨k, by simpa using hk₁⟩).2]
      rw [hmap, sum_ofFn_eq_univ_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, s.sum_add_eq]; omega⟩
  left_inv := fun ⟨⟨⟨⟩, cs⟩, _⟩ ↦ by
    apply Subtype.ext; dsimp only; congr 1
    exact List.ext_getElem (by simp) (fun _ _ _ ↦ by simp)
  right_inv := fun ⟨d, s, sub⟩ ↦ by
    have hhelper : ∀ (d' : Fin (n + 1)) (hd : d'.1 = d.1) (s' : LengthSplit d'.1 d'.1 n)
        (hs : ∀ i : Fin d'.1, s'.val i = s.val ⟨i.1, by omega⟩)
        (sub' : ∀ i : Fin d'.1, OrderedTreeOfNodes (s'.val i + 1))
        (hsub : ∀ i : Fin d'.1, (sub' i).1 = (sub ⟨i.1, by omega⟩).1),
        (⟨d', s', sub'⟩ : Σ k : Fin (n + 1), Σ l : LengthSplit k.1 k.1 n,
          ∀ i : Fin k.1, OrderedTreeOfNodes (l.val i + 1)) = ⟨d, s, sub⟩ := by
      intro d' hd s' hs sub' hsub
      obtain rfl : d' = d := Fin.ext hd
      obtain rfl : s' = s := LengthSplit.ext (funext hs)
      obtain rfl : sub' = sub := funext fun i ↦ Subtype.ext (hsub i)
      rfl
    refine hhelper _ (by simp) _ (fun i ↦ ?_) _ (fun _ ↦ by simp)
    have hc := (sub ⟨i.1, by simpa using i.2⟩).2; simp [hc]

mutual
  /-- Predicate asserting that every vertex of an ordered tree has outdegree at most `2`
  (a `{0,1,2}`-tree / unary-binary tree). -/
  def IsUnaryBinaryTree {α : Type*} : OrderedTree α → Prop
    | .node _ cs => cs.length ≤ 2 ∧ IsUnaryBinaryList cs

  /-- Auxiliary predicate asserting `IsUnaryBinaryTree` for every tree in a list. -/
  def IsUnaryBinaryList {α : Type*} : List (OrderedTree α) → Prop
    | [] => True | c :: cs => IsUnaryBinaryTree c ∧ IsUnaryBinaryList cs
end

private theorem isUnaryBinaryList_iff {α : Type*} :
    ∀ {cs : List (OrderedTree α)}, IsUnaryBinaryList cs ↔ ∀ c ∈ cs, IsUnaryBinaryTree c
  | [] => by simp [IsUnaryBinaryList]
  | _ :: _ => by
    simp only [IsUnaryBinaryList, List.mem_cons, forall_eq_or_imp, isUnaryBinaryList_iff]

/-- Node characterization of `IsUnaryBinaryTree`. -/
@[simp, grind =]
theorem isUnaryBinaryTree_node_iff {α : Type*} (u : α) (cs : List (OrderedTree α)) :
    IsUnaryBinaryTree (.node u cs) ↔ cs.length ≤ 2 ∧ ∀ c ∈ cs, IsUnaryBinaryTree c := by
  rw [IsUnaryBinaryTree, isUnaryBinaryList_iff]

mutual
  /-- Boolean check for `IsUnaryBinaryTree`. -/
  def isUnaryBinaryTreeBool {α : Type*} : OrderedTree α → Bool
    | .node _ cs => decide (cs.length ≤ 2) && isUnaryBinaryListBool cs

  /-- Boolean check for `IsUnaryBinaryList`. -/
  def isUnaryBinaryListBool {α : Type*} : List (OrderedTree α) → Bool
    | [] => true | c :: cs => isUnaryBinaryTreeBool c && isUnaryBinaryListBool cs
end

/-- `isUnaryBinaryTreeBool` reflects `IsUnaryBinaryTree`. -/
theorem isUnaryBinaryTreeBool_eq_true_iff {α : Type*} (t : OrderedTree α) :
    isUnaryBinaryTreeBool t = true ↔ IsUnaryBinaryTree t := by
  induction t with
  | node _ cs ih =>
    rw [isUnaryBinaryTreeBool, isUnaryBinaryTree_node_iff, Bool.and_eq_true, decide_eq_true_eq]
    refine and_congr Iff.rfl ?_
    induction cs with
    | nil => simp [isUnaryBinaryListBool]
    | cons c _ ihcs =>
      simp only [isUnaryBinaryListBool, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      exact and_congr (ih c List.mem_cons_self)
        (ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd))

instance instDecidableIsUnaryBinaryTree {α : Type*} (t : OrderedTree α) :
    Decidable (IsUnaryBinaryTree t) :=
  decidable_of_iff (isUnaryBinaryTreeBool t = true) (isUnaryBinaryTreeBool_eq_true_iff t)

/-- Finite type of `Unit`-labelled `{0,1,2}`-trees with `n` vertices. -/
abbrev UnaryBinaryTree (n : ℕ) : Type :=
  {t : OrderedTree Unit // IsUnaryBinaryTree t ∧ t.nodeCount = n}

instance instFintypeUnaryBinaryTree (n : ℕ) : Fintype (UnaryBinaryTree n) where
  elems := ((orderedTreesOfNodes n).filter IsUnaryBinaryTree).subtype
    (fun t : OrderedTree Unit ↦ IsUnaryBinaryTree t ∧ t.nodeCount = n)
  complete := fun ⟨_, h1, h2⟩ ↦ by simp [Finset.mem_subtype, h1, h2]

instance instIsEmptyUnaryBinaryTreeZero : IsEmpty (UnaryBinaryTree 0) :=
  ⟨fun ⟨t, _, ht⟩ ↦ by have := t.one_le_nodeCount; omega⟩

instance instUniqueUnaryBinaryTreeOne : Unique (UnaryBinaryTree 1) where
  default := ⟨.node () [], ⟨by simp, by simp⟩⟩
  uniq t := by
    apply Subtype.ext; rcases t with ⟨⟨⟨⟩, cs⟩, _, hcnt⟩
    obtain rfl : cs = [] := (OrderedTree.nodeCount_eq_one_iff (.node () cs)).mp hcnt; rfl

/-- Root outdegree decomposition of `UnaryBinaryTree (n + 2)` into outdegree `1` and outdegree `2`
(together with `Unique (UnaryBinaryTree 1)` for outdegree `0`), matching $Q = z + zQ + zQ^2$. -/
def unaryBinaryTreeRootEquiv (n : ℕ) :
    UnaryBinaryTree (n + 2) ≃
      UnaryBinaryTree (n + 1) ⊕
        (Σ i : Fin n, UnaryBinaryTree (i.1 + 1) × UnaryBinaryTree (n - 1 - i.1 + 1)) where
  toFun t :=
    match ht : t.1 with
    | .node () [] => False.elim (by have hc := t.2.2; rw [ht] at hc; simp at hc)
    | .node () [t₁] =>
      Sum.inl ⟨t₁, by
        have hub := t.2.1; have hc := t.2.2; rw [ht] at hub hc
        simp only [isUnaryBinaryTree_node_iff, List.mem_singleton, forall_eq,
          OrderedTree.nodeCount_node, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero] at hub hc
        exact ⟨hub.2, by omega⟩⟩
    | .node () [t₁, t₂] =>
      have hub := t.2.1; have hc := t.2.2
      have hcnt : 1 + t₁.nodeCount + t₂.nodeCount = n + 2 := by
        rw [ht] at hc; simpa [OrderedTree.nodeCount_node, add_assoc] using hc
      have hub12 : IsUnaryBinaryTree t₁ ∧ IsUnaryBinaryTree t₂ := by
        rw [ht, isUnaryBinaryTree_node_iff] at hub
        exact ⟨hub.2 t₁ List.mem_cons_self, hub.2 t₂ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      have hc₁ := t₁.one_le_nodeCount; have hc₂ := t₂.one_le_nodeCount
      let i₀ : Fin n := ⟨t₁.nodeCount - 1, by omega⟩
      Sum.inr ⟨i₀, ⟨t₁, hub12.1, by dsimp [i₀]; omega⟩,
        ⟨t₂, hub12.2, by dsimp [i₀]; omega⟩⟩
    | .node () (_ :: _ :: _ :: _) =>
      False.elim (by
        have hub := t.2.1; rw [ht, isUnaryBinaryTree_node_iff] at hub
        have hlen := hub.1; simp at hlen)
  invFun
    | Sum.inl t₁ => ⟨.node () [t₁.1], ⟨by simp [t₁.2.1], by simp [t₁.2.2]; omega⟩⟩
    | Sum.inr ⟨_, t₁, t₂⟩ =>
      ⟨.node () [t₁.1, t₂.1], ⟨by simp [t₁.2.1, t₂.2.1], by simp [t₁.2.2, t₂.2.2]; omega⟩⟩
  left_inv t := by
    rcases t with ⟨⟨⟨⟩, _ | ⟨t₁, _ | ⟨t₂, _ | ⟨_, _⟩⟩⟩⟩, hub, hc⟩
    · simp at hc
    · rfl
    · rfl
    · rw [isUnaryBinaryTree_node_iff] at hub; have hlen := hub.1; simp at hlen
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨i, t₁, t₂⟩ => by
      dsimp only; congr 1
      have hi : (⟨t₁.1.nodeCount - 1, by have := t₁.2.2; have := t₂.1.one_le_nodeCount; omega⟩ :
          Fin n) = i := Fin.ext (by have := t₁.2.2; simp; omega)
      have hhelper : ∀ (j : Fin n) (hj : j = i) (u₁ : UnaryBinaryTree (j.1 + 1)) (hu₁ : u₁.1 = t₁.1)
          (u₂ : UnaryBinaryTree (n - 1 - j.1 + 1)) (hu₂ : u₂.1 = t₂.1),
          (⟨j, u₁, u₂⟩ : Σ k : Fin n, UnaryBinaryTree (k.1 + 1) × UnaryBinaryTree (n - 1 - k.1 + 1))
            = ⟨i, t₁, t₂⟩ := by
        intro j hj u₁ hu₁ u₂ hu₂; subst hj
        exact congrArg (Sigma.mk j) (Prod.ext (Subtype.ext hu₁) (Subtype.ext hu₂))
      exact hhelper _ hi _ rfl _ rfl

/-- Edge classification in a `{0,1,2}`-tree: sole child edge, left child edge, or right child
edge. -/
inductive TreeEdgeKind : Type
  | single : TreeEdgeKind | left : TreeEdgeKind | right : TreeEdgeKind
  deriving DecidableEq, Repr

/-- Step translation of a classified tree edge: `.single ↦ .level`, `.left ↦ .up`,
`.right ↦ .down`. -/
def TreeEdgeKind.toMotzkinStep : TreeEdgeKind → Combinatorics.MotzkinStep
  | .single => .level | .left => .up | .right => .down

@[simp, grind =] theorem TreeEdgeKind.toMotzkinStep_single :
    TreeEdgeKind.single.toMotzkinStep = .level := by rfl
@[simp, grind =] theorem TreeEdgeKind.toMotzkinStep_left :
    TreeEdgeKind.left.toMotzkinStep = .up := by rfl
@[simp, grind =] theorem TreeEdgeKind.toMotzkinStep_right :
    TreeEdgeKind.right.toMotzkinStep = .down := by rfl

/-- Depth-first pre-order traversal of the classified edges of a `{0,1,2}`-tree. -/
def preOrderEdgeKinds {α : Type*} : OrderedTree α → List TreeEdgeKind
  | .node _ [] => []
  | .node _ [t₁] => .single :: preOrderEdgeKinds t₁
  | .node _ [t₁, t₂] => (.left :: preOrderEdgeKinds t₁) ++ (.right :: preOrderEdgeKinds t₂)
  | .node _ (_ :: _ :: _ :: _) => []
termination_by t => t.nodeCount
decreasing_by
  · exact OrderedTree.nodeCount_child_lt List.mem_cons_self
  · exact OrderedTree.nodeCount_child_lt List.mem_cons_self
  · exact OrderedTree.nodeCount_child_lt (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Pre-order Motzkin step list produced from an ordered tree. -/
def preOrderSteps {α : Type*} (t : OrderedTree α) : List Combinatorics.MotzkinStep :=
  (preOrderEdgeKinds t).map TreeEdgeKind.toMotzkinStep

/-- Definitional characterization of `preOrderSteps`. -/
theorem preOrderSteps_def {α : Type*} (t : OrderedTree α) :
    preOrderSteps t = (preOrderEdgeKinds t).map TreeEdgeKind.toMotzkinStep := by rfl

@[simp, grind =] theorem preOrderSteps_leaf {α : Type*} (u : α) :
    preOrderSteps (OrderedTree.node u []) = [] := by simp [preOrderSteps, preOrderEdgeKinds]
@[simp, grind =] theorem preOrderSteps_single {α : Type*} (u : α) (t₁ : OrderedTree α) :
    preOrderSteps (OrderedTree.node u [t₁]) = .level :: preOrderSteps t₁ := by
  simp [preOrderSteps, preOrderEdgeKinds]
@[simp, grind =] theorem preOrderSteps_pair {α : Type*} (u : α) (t₁ t₂ : OrderedTree α) :
    preOrderSteps (OrderedTree.node u [t₁, t₂]) =
      (.up :: preOrderSteps t₁) ++ (.down :: preOrderSteps t₂) := by
  simp [preOrderSteps, preOrderEdgeKinds]

/-- On any `{0,1,2}`-tree `t`, `preOrderSteps t` has length `edgeCount t`. -/
theorem length_preOrderSteps {α : Type*} {t : OrderedTree α} (ht : IsUnaryBinaryTree t) :
    (preOrderSteps t).length = edgeCount t := by
  induction t with
  | node _ cs ih =>
    rw [isUnaryBinaryTree_node_iff] at ht
    rcases cs with _ | ⟨t₁, _ | ⟨t₂, _ | ⟨_, _⟩⟩⟩
    · simp
    · have ih₁ := ih t₁ List.mem_cons_self (ht.2 t₁ List.mem_cons_self)
      have := t₁.one_le_nodeCount
      simp only [preOrderSteps_single, List.length_cons, ih₁, edgeCount_def,
        OrderedTree.nodeCount_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]; omega
    · have hm₁ : t₁ ∈ [t₁, t₂] := List.mem_cons_self
      have hm₂ : t₂ ∈ [t₁, t₂] := List.mem_cons_of_mem _ List.mem_cons_self
      have ih₁ := ih t₁ hm₁ (ht.2 t₁ hm₁); have ih₂ := ih t₂ hm₂ (ht.2 t₂ hm₂)
      have := t₁.one_le_nodeCount; have := t₂.one_le_nodeCount
      simp only [preOrderSteps_pair, List.length_append, List.length_cons, ih₁, ih₂,
        edgeCount_def, OrderedTree.nodeCount_node, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]; omega
    · have hlen := ht.1; simp at hlen

/-- **Deutsch–Shapiro pre-order bijection**: `Unit`-labelled `{0,1,2}`-trees with `n + 1` vertices
(`n` edges) are in canonical bijection with ordinary Motzkin paths of length `n`. -/
def deutschShapiroEquiv : ∀ n : ℕ, UnaryBinaryTree (n + 1) ≃ OrdinaryMotzkinPath n
  | 0 =>
    { toFun := fun _ ↦ default, invFun := fun _ ↦ default
      left_inv := Subsingleton.elim _, right_inv := Subsingleton.elim _ }
  | n + 1 =>
    (unaryBinaryTreeRootEquiv n).trans <|
      (Equiv.sumCongr (deutschShapiroEquiv n)
        (Equiv.sigmaCongrRight fun (i : Fin n) ↦
          Equiv.prodCongr (deutschShapiroEquiv i.1) (deutschShapiroEquiv (n - 1 - i.1)))).trans
        (firstReturnEquiv n).symm

/-- Applying `deutschShapiroEquiv` produces the exact pre-order step list `preOrderSteps t.1`. -/
@[simp, grind =]
theorem ofFn_deutschShapiroEquiv (n : ℕ) (t : UnaryBinaryTree (n + 1)) :
    List.ofFn (deutschShapiroEquiv n t).1 = preOrderSteps t.1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases t with ⟨⟨⟨⟩, _ | ⟨t₁, _ | ⟨t₂, _ | ⟨_, _⟩⟩⟩⟩, hub, hcnt⟩
    · obtain rfl : n = 0 := by simp at hcnt; omega
      simp [deutschShapiroEquiv]
    · have hc₁ := t₁.one_le_nodeCount
      obtain rfl : n = (t₁.nodeCount - 1) + 1 := by simp at hcnt; omega
      rw [deutschShapiroEquiv]
      change List.ofFn ((firstReturnEquiv (t₁.nodeCount - 1)).symm
        (Sum.inl (deutschShapiroEquiv (t₁.nodeCount - 1) ⟨t₁, _⟩))).1 = _
      rw [ofFn_firstReturnEquiv_symm_inl, ih (t₁.nodeCount - 1) (by omega), preOrderSteps_single]
    · have hc₁ := t₁.one_le_nodeCount; have hc₂ := t₂.one_le_nodeCount
      let m := (t₁.nodeCount - 1) + (t₂.nodeCount - 1) + 1
      obtain rfl : n = m + 1 := by
        simp only [OrderedTree.nodeCount_node, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero] at hcnt
        dsimp [m]; omega
      rw [deutschShapiroEquiv]
      change List.ofFn ((firstReturnEquiv m).symm (Sum.inr ⟨⟨t₁.nodeCount - 1, _⟩,
        deutschShapiroEquiv (t₁.nodeCount - 1) ⟨t₁, _⟩,
        deutschShapiroEquiv (m - 1 - (t₁.nodeCount - 1)) ⟨t₂, _⟩⟩)).1 = _
      rw [ofFn_firstReturnEquiv_symm_inr, ih (t₁.nodeCount - 1) (by dsimp [m]; omega),
        ih (m - 1 - (t₁.nodeCount - 1)) (by dsimp [m]; omega), preOrderSteps_pair]
    · rw [isUnaryBinaryTree_node_iff] at hub; have hlen := hub.1; simp at hlen

/-- `{0,1,2}`-trees with `n + 1` vertices (`n` edges) are enumerated by `Nat.motzkin n`. -/
@[simp] theorem card_unaryBinaryTree_succ (n : ℕ) :
    Fintype.card (UnaryBinaryTree (n + 1)) = Nat.motzkin n := by
  rw [Fintype.card_congr (deutschShapiroEquiv n), card_ordinaryMotzkinPath]

end Papers.arxiv_2308_07884
