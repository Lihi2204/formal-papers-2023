module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Excursion Paths and State Tracking for Two Random-Selection LERRW Walkers on $P_3$

Combinatorial excursion paths, transition weights, and structural invariants for two interacting
linearly edge-reinforced random walkers with random walker selection on the 3-node segment
$P_3 = \{-1, 0, 1\}$, formalized from Nina Gantert, Fabian Michel, and Guilherme Reis,
*Interacting Edge-Reinforced Random Walks* (`arXiv:2311.08796v1`, `main.tex`).

Starting with both walkers at the center vertex $0$ and initial edge weights $a, b \in \mathbb{N}$
on the left edge $\{-1, 0\}$ and right edge $\{0, 1\}$, an excursion path of length $2l$
($l \ge 1$) is a valid sequence of $2l$ walker moves returning to $(0, 0)$ for the first time at
step $2l$.

## Main declarations

- `Papers.arxiv_2311_08796.SegmentStep`: the four elementary moves $1_l, 1_r, 2_l, 2_r$ of two
  walkers on $P_3 = \{-1, 0, 1\}$, with `walker`, `stepDelta`, and `ofWalker`.
- `Papers.arxiv_2311_08796.applyStep`, `stepValid`, `walkPos`, `leftCrossings`, `stepProb`,
  `pathProb`, `pathRatio`: step dynamics, left-edge crossing count $d(\rho)$, path probability
  $\mathbb{P}_{\rho, a, b}$, and final left-edge weight proportion $f_{\rho, a, b}$.
- `Papers.arxiv_2311_08796.isExcursionPath`, `excursionPaths`, `IsMixedPos`, `isOuterLeft`,
  `outerReturnStep`: the finite set $\mathrm{Path}_{2l}$ of first-return excursions of length
  $2l$, prefix parity invariants, and the final-return side indicator $\mathrm{left}(\rho)$.
- `Papers.arxiv_2311_08796.extendSuffix`, `extendPath`: the four 3-step recursive extensions
  $p_1(\rho), p_2(\rho), p_3(\rho), p_4(\rho)$ indexed by `Fin 4`.
-/

namespace Papers.arxiv_2311_08796

@[expose] public section

/-! ### Elementary steps and state tracking on $P_3 = \{-1, 0, 1\}$ -/

/-- Elementary move of one of two walkers on the 3-node segment $P_3 = \{-1, 0, 1\}$,
corresponding to the four path symbols $1_l, 1_r, 2_l, 2_r$. -/
inductive SegmentStep : Type
  /-- First walker moves left by $-1$ (symbol $1_l$). -/
  | w1Left
  /-- First walker moves right by $+1$ (symbol $1_r$). -/
  | w1Right
  /-- Second walker moves left by $-1$ (symbol $2_l$). -/
  | w2Left
  /-- Second walker moves right by $+1$ (symbol $2_r$). -/
  | w2Right
  deriving DecidableEq, Repr

/-- `Fintype` instance enumerating the four elementary steps on $P_3$. -/
instance instFintypeSegmentStep : Fintype SegmentStep where
  elems := {.w1Left, .w1Right, .w2Left, .w2Right}
  complete := fun s ↦ by cases s <;> simp

/-- Index (`0` or `1`) of the walker that moves in `s`. -/
def SegmentStep.walker : SegmentStep → Fin 2
  | .w1Left | .w1Right => 0
  | .w2Left | .w2Right => 1

/-- Displacement (`-1` or `+1`) applied to the active walker in `s`. -/
def SegmentStep.stepDelta : SegmentStep → ℤ
  | .w1Left | .w2Left => -1
  | .w1Right | .w2Right => 1

/-- Constructs the elementary step for walker `w` moving left (`goLeft = true`) or right
(`goLeft = false`). -/
def SegmentStep.ofWalker (w : Fin 2) (goLeft : Bool) : SegmentStep :=
  if w = 0 then (if goLeft then .w1Left else .w1Right)
  else (if goLeft then .w2Left else .w2Right)

lemma SegmentStep.ofWalker_def (w : Fin 2) (goLeft : Bool) :
    SegmentStep.ofWalker w goLeft =
      if w = 0 then (if goLeft then .w1Left else .w1Right)
      else (if goLeft then .w2Left else .w2Right) := rfl

@[simp] lemma SegmentStep.walker_w1Left : SegmentStep.w1Left.walker = 0 := rfl
@[simp] lemma SegmentStep.walker_w1Right : SegmentStep.w1Right.walker = 0 := rfl
@[simp] lemma SegmentStep.walker_w2Left : SegmentStep.w2Left.walker = 1 := rfl
@[simp] lemma SegmentStep.walker_w2Right : SegmentStep.w2Right.walker = 1 := rfl
@[simp] lemma SegmentStep.stepDelta_w1Left : SegmentStep.w1Left.stepDelta = -1 := rfl
@[simp] lemma SegmentStep.stepDelta_w1Right : SegmentStep.w1Right.stepDelta = 1 := rfl
@[simp] lemma SegmentStep.stepDelta_w2Left : SegmentStep.w2Left.stepDelta = -1 := rfl
@[simp] lemma SegmentStep.stepDelta_w2Right : SegmentStep.w2Right.stepDelta = 1 := rfl

@[simp]
lemma SegmentStep.walker_ofWalker (w : Fin 2) (goLeft : Bool) :
    (SegmentStep.ofWalker w goLeft).walker = w := by
  fin_cases w <;> cases goLeft <;> rfl

@[simp]
lemma SegmentStep.stepDelta_ofWalker (w : Fin 2) (goLeft : Bool) :
    (SegmentStep.ofWalker w goLeft).stepDelta = if goLeft then -1 else 1 := by
  fin_cases w <;> cases goLeft <;> rfl

/-- Updates walker positions `pos` by moving `s.walker` by `s.stepDelta` while keeping the other
walker fixed. -/
def applyStep (pos : Fin 2 → ℤ) (s : SegmentStep) : Fin 2 → ℤ :=
  fun i ↦ if i = s.walker then pos i + s.stepDelta else pos i

lemma applyStep_def (pos : Fin 2 → ℤ) (s : SegmentStep) (i : Fin 2) :
    applyStep pos s i = if i = s.walker then pos i + s.stepDelta else pos i := rfl

@[simp]
lemma applyStep_self (pos : Fin 2 → ℤ) (s : SegmentStep) :
    applyStep pos s s.walker = pos s.walker + s.stepDelta := by simp [applyStep]

@[simp]
lemma applyStep_of_ne (pos : Fin 2 → ℤ) (s : SegmentStep) {i : Fin 2} (hi : i ≠ s.walker) :
    applyStep pos s i = pos i := by simp [applyStep, hi]

/-- Returns `true` iff applying `s` from `pos` keeps the moving walker inside
$P_3 = \{-1, 0, 1\}$. -/
def stepValid (pos : Fin 2 → ℤ) (s : SegmentStep) : Bool :=
  let p := applyStep pos s s.walker
  p == -1 || p == 0 || p == 1

lemma stepValid_def (pos : Fin 2 → ℤ) (s : SegmentStep) :
    stepValid pos s =
      (applyStep pos s s.walker == -1 ||
        applyStep pos s s.walker == 0 ||
        applyStep pos s s.walker == 1) := rfl

@[simp]
lemma stepValid_eq_true_iff (pos : Fin 2 → ℤ) (s : SegmentStep) :
    stepValid pos s = true ↔
      applyStep pos s s.walker = -1 ∨
        applyStep pos s s.walker = 0 ∨
        applyStep pos s s.walker = 1 := by simp [stepValid, or_assoc]

/-- Position of both walkers after executing `ρ` starting from `pos`. -/
def walkPosFrom (pos : Fin 2 → ℤ) (ρ : List SegmentStep) : Fin 2 → ℤ :=
  ρ.foldl applyStep pos

lemma walkPosFrom_def (pos : Fin 2 → ℤ) (ρ : List SegmentStep) :
    walkPosFrom pos ρ = ρ.foldl applyStep pos := rfl

@[simp] lemma walkPosFrom_nil (pos : Fin 2 → ℤ) : walkPosFrom pos [] = pos := rfl

@[simp]
lemma walkPosFrom_cons (pos : Fin 2 → ℤ) (s : SegmentStep) (ρ : List SegmentStep) :
    walkPosFrom pos (s :: ρ) = walkPosFrom (applyStep pos s) ρ := rfl

lemma walkPosFrom_append (pos : Fin 2 → ℤ) (ρ σ : List SegmentStep) :
    walkPosFrom pos (ρ ++ σ) = walkPosFrom (walkPosFrom pos ρ) σ := by
  simp [walkPosFrom, List.foldl_append]

/-- Position of both walkers after executing `ρ` starting from both walkers at `(0, 0)`. -/
def walkPos (ρ : List SegmentStep) : Fin 2 → ℤ :=
  walkPosFrom (fun _ ↦ 0) ρ

lemma walkPos_def (ρ : List SegmentStep) : walkPos ρ = walkPosFrom (fun _ ↦ 0) ρ := rfl
@[simp] lemma walkPos_nil : walkPos [] = fun _ ↦ 0 := rfl

lemma walkPos_append (ρ σ : List SegmentStep) :
    walkPos (ρ ++ σ) = walkPosFrom (walkPos ρ) σ := walkPosFrom_append (fun _ ↦ 0) ρ σ

lemma walkPos_concat (ρ : List SegmentStep) (s : SegmentStep) :
    walkPos (ρ ++ [s]) = applyStep (walkPos ρ) s := by simp [walkPos_append]

/-- Returns `true` iff every step of `ρ`, executed sequentially from `pos`, satisfies
`stepValid`. -/
def allStepsValidFrom (pos : Fin 2 → ℤ) : List SegmentStep → Bool
  | [] => true
  | s :: ρ => stepValid pos s && allStepsValidFrom (applyStep pos s) ρ

@[simp] lemma allStepsValidFrom_nil (pos : Fin 2 → ℤ) : allStepsValidFrom pos [] = true := rfl

@[simp]
lemma allStepsValidFrom_cons (pos : Fin 2 → ℤ) (s : SegmentStep) (ρ : List SegmentStep) :
    allStepsValidFrom pos (s :: ρ) = (stepValid pos s && allStepsValidFrom (applyStep pos s) ρ) :=
  rfl

lemma allStepsValidFrom_append (pos : Fin 2 → ℤ) (ρ σ : List SegmentStep) :
    allStepsValidFrom pos (ρ ++ σ) =
      (allStepsValidFrom pos ρ && allStepsValidFrom (walkPosFrom pos ρ) σ) := by
  induction ρ generalizing pos with
  | nil => simp
  | cons s ρ ih => simp [allStepsValidFrom, walkPosFrom_cons, ih, Bool.and_assoc]

/-- Returns `true` iff every step of `ρ` starting from `(0, 0)` stays inside $P_3$. -/
def allStepsValid (ρ : List SegmentStep) : Bool :=
  allStepsValidFrom (fun _ ↦ 0) ρ

lemma allStepsValid_def (ρ : List SegmentStep) :
    allStepsValid ρ = allStepsValidFrom (fun _ ↦ 0) ρ := rfl

lemma allStepsValid_append (ρ σ : List SegmentStep) :
    allStepsValid (ρ ++ σ) = (allStepsValid ρ && allStepsValidFrom (walkPos ρ) σ) :=
  allStepsValidFrom_append (fun _ ↦ 0) ρ σ

/-- Every prefix of a valid walk on $P_3$ is valid. -/
lemma allStepsValid_take {ρ : List SegmentStep} (hvalid : allStepsValid ρ = true) (k : ℕ) :
    allStepsValid (ρ.take k) = true := by
  have h := hvalid
  rw [← List.take_append_drop k ρ, allStepsValid_append, Bool.and_eq_true] at h
  exact h.1

/-- Returns `true` iff step `s` from `pos` traverses the left edge $\{-1, 0\}$ (moving either
$0 \to -1$ or $-1 \to 0$). -/
def isLeftEdgeStep (pos : Fin 2 → ℤ) (s : SegmentStep) : Bool :=
  (pos s.walker == 0 && s.stepDelta == -1) || (pos s.walker == -1 && s.stepDelta == 1)

lemma isLeftEdgeStep_def (pos : Fin 2 → ℤ) (s : SegmentStep) :
    isLeftEdgeStep pos s =
      ((pos s.walker == 0 && s.stepDelta == -1) || (pos s.walker == -1 && s.stepDelta == 1)) :=
  rfl

/-- Number of traversals of the left edge $\{-1, 0\}$ along `ρ` starting from `pos`. -/
def leftCrossingsFrom (pos : Fin 2 → ℤ) : List SegmentStep → ℕ
  | [] => 0
  | s :: ρ => (if isLeftEdgeStep pos s then 1 else 0) + leftCrossingsFrom (applyStep pos s) ρ

@[simp] lemma leftCrossingsFrom_nil (pos : Fin 2 → ℤ) : leftCrossingsFrom pos [] = 0 := rfl

@[simp]
lemma leftCrossingsFrom_cons (pos : Fin 2 → ℤ) (s : SegmentStep) (ρ : List SegmentStep) :
    leftCrossingsFrom pos (s :: ρ) =
      (if isLeftEdgeStep pos s then 1 else 0) + leftCrossingsFrom (applyStep pos s) ρ := rfl

lemma leftCrossingsFrom_append (pos : Fin 2 → ℤ) (ρ σ : List SegmentStep) :
    leftCrossingsFrom pos (ρ ++ σ) =
      leftCrossingsFrom pos ρ + leftCrossingsFrom (walkPosFrom pos ρ) σ := by
  induction ρ generalizing pos with
  | nil => simp
  | cons s ρ ih => simp [leftCrossingsFrom, walkPosFrom_cons, ih, Nat.add_assoc]

lemma leftCrossingsFrom_le_length (pos : Fin 2 → ℤ) (ρ : List SegmentStep) :
    leftCrossingsFrom pos ρ ≤ ρ.length := by
  induction ρ generalizing pos with
  | nil => simp
  | cons s ρ ih =>
    simp only [leftCrossingsFrom_cons, List.length_cons]
    have h := ih (applyStep pos s)
    split_ifs <;> omega

/-- Number $d(\rho)$ of traversals of the left edge $\{-1, 0\}$ along `ρ` starting from
`(0, 0)`. -/
def leftCrossings (ρ : List SegmentStep) : ℕ :=
  leftCrossingsFrom (fun _ ↦ 0) ρ

lemma leftCrossings_def (ρ : List SegmentStep) :
    leftCrossings ρ = leftCrossingsFrom (fun _ ↦ 0) ρ := rfl

@[simp] lemma leftCrossings_nil : leftCrossings [] = 0 := rfl

lemma leftCrossings_append (ρ σ : List SegmentStep) :
    leftCrossings (ρ ++ σ) = leftCrossings ρ + leftCrossingsFrom (walkPos ρ) σ :=
  leftCrossingsFrom_append (fun _ ↦ 0) ρ σ

lemma leftCrossings_le_length (ρ : List SegmentStep) : leftCrossings ρ ≤ ρ.length :=
  leftCrossingsFrom_le_length (fun _ ↦ 0) ρ

/-! ### Excursion path set $\mathrm{Path}_{2l}$, return side, and 3-step extensions -/

/-- Returns `true` iff both walkers occupy the center vertex `0`. -/
def isOrigin (pos : Fin 2 → ℤ) : Bool :=
  pos 0 == 0 && pos 1 == 0

/-- Function extensionality on `Fin 2 → ℤ`. -/
lemma fin2_fun_ext {f g : Fin 2 → ℤ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := by
  funext i; fin_cases i <;> assumption

@[simp]
lemma isOrigin_eq_true_iff (pos : Fin 2 → ℤ) :
    isOrigin pos = true ↔ pos = fun _ ↦ 0 := by
  simp only [isOrigin, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨h0, h1⟩ ↦ fin2_fun_ext h0 h1, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Boolean predicate characterizing first-return excursion paths of length $2l$ ($l \ge 1$) on
$P_3$: valid paths starting and ending at `(0, 0)` that never visit `(0, 0)` at any intermediate
time $1 \le k < 2l$. -/
def isExcursionPath (l : ℕ) (ρ : List SegmentStep) : Bool :=
  decide (1 ≤ l) &&
    decide (ρ.length = 2 * l) &&
    allStepsValid ρ &&
    isOrigin (walkPos ρ) &&
    (List.range (2 * l)).all (fun k ↦ decide (k = 0) || !isOrigin (walkPos (ρ.take k)))

lemma isExcursionPath_eq_true_iff (l : ℕ) (ρ : List SegmentStep) :
    isExcursionPath l ρ = true ↔
      1 ≤ l ∧ ρ.length = 2 * l ∧ allStepsValid ρ = true ∧
        walkPos ρ = (fun _ ↦ 0) ∧
        ∀ k, 1 ≤ k → k < 2 * l → walkPos (ρ.take k) ≠ fun _ ↦ 0 := by
  simp only [isExcursionPath, Bool.and_eq_true, decide_eq_true_eq, isOrigin_eq_true_iff,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, and_assoc]
  refine ⟨?_, ?_⟩
  · rintro ⟨hl, hlen, hval, hend, hmid⟩
    refine ⟨hl, hlen, hval, hend, fun k hk1 hk2 h0 ↦ ?_⟩
    rcases hmid k hk2 with hk0 | hne
    · omega
    · exact hne h0
  · rintro ⟨hl, hlen, hval, hend, hmid⟩
    refine ⟨hl, hlen, hval, hend, fun k hk2 ↦ ?_⟩
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · exact Or.inr (hmid k (by omega) hk2)

/-- Finite set $\mathrm{Path}_{2l}$ of all first-return excursion paths of length $2l$ on
$P_3$. -/
def excursionPaths (l : ℕ) : Finset (List SegmentStep) :=
  ((Finset.univ : Finset (Fin (2 * l) → SegmentStep)).image List.ofFn).filter
    (fun ρ ↦ isExcursionPath l ρ = true)

lemma excursionPaths_def (l : ℕ) :
    excursionPaths l =
      ((Finset.univ : Finset (Fin (2 * l) → SegmentStep)).image List.ofFn).filter
        (fun ρ ↦ isExcursionPath l ρ = true) := rfl

@[simp]
lemma mem_excursionPaths {l : ℕ} {ρ : List SegmentStep} :
    ρ ∈ excursionPaths l ↔ isExcursionPath l ρ = true := by
  simp only [excursionPaths, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hlen : ρ.length = 2 * l := ((isExcursionPath_eq_true_iff l ρ).mp h).2.1
  refine ⟨fun i ↦ ρ[i.val]'(by omega), ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2; simp

/-- Returns `true` iff the outer walker after `ρ.length - 1` steps occupies the left node `-1`
(corresponding to $\mathrm{left}(\rho) = 1$). -/
def isOuterLeft (ρ : List SegmentStep) : Bool :=
  walkPos ρ.dropLast 0 == -1 || walkPos ρ.dropLast 1 == -1

lemma isOuterLeft_def (ρ : List SegmentStep) :
    isOuterLeft ρ = (walkPos ρ.dropLast 0 == -1 || walkPos ρ.dropLast 1 == -1) := rfl

/-- The unique step returning the outer walker to `0` from a mixed position `pos`. -/
def outerReturnStep (pos : Fin 2 → ℤ) : SegmentStep :=
  let o : Fin 2 := if pos 0 = 0 then 1 else 0
  SegmentStep.ofWalker o (decide (pos o = 1))

lemma outerReturnStep_def (pos : Fin 2 → ℤ) :
    outerReturnStep pos =
      SegmentStep.ofWalker (if pos 0 = 0 then 1 else 0)
        (decide (pos (if pos 0 = 0 then 1 else 0) = 1)) := rfl

/-- The 3-step suffix appended to `ρ.dropLast` from a mixed position `pos`, indexed by `k : Fin 4`
for the four completions $p_1, p_2, p_3, p_4$:
- `0` ($p_1$): center moves left, center returns immediately, then outer returns;
- `1` ($p_2$): center moves left, outer returns first, then center returns;
- `2` ($p_3$): center moves right, center returns immediately, then outer returns;
- `3` ($p_4$): center moves right, outer returns first, then center returns. -/
def extendSuffix (pos : Fin 2 → ℤ) (k : Fin 4) : List SegmentStep :=
  let c : Fin 2 := if pos 0 = 0 then 0 else 1
  let cLeft := SegmentStep.ofWalker c true
  let cRight := SegmentStep.ofWalker c false
  let retOuter := outerReturnStep pos
  match k with
  | 0 => [cLeft, cRight, retOuter]
  | 1 => [cLeft, retOuter, cRight]
  | 2 => [cRight, cLeft, retOuter]
  | 3 => [cRight, retOuter, cLeft]

lemma extendSuffix_def (pos : Fin 2 → ℤ) (k : Fin 4) :
    extendSuffix pos k =
      let c : Fin 2 := if pos 0 = 0 then 0 else 1
      let cLeft := SegmentStep.ofWalker c true
      let cRight := SegmentStep.ofWalker c false
      let retOuter := outerReturnStep pos
      match k with
      | 0 => [cLeft, cRight, retOuter]
      | 1 => [cLeft, retOuter, cRight]
      | 2 => [cRight, cLeft, retOuter]
      | 3 => [cRight, retOuter, cLeft] := rfl

/-- Recursive path extension $p_{k+1}(\rho)$ obtained by deleting the last step of `ρ` and
appending the 3-step completion `extendSuffix (walkPos ρ.dropLast) k`. -/
def extendPath (k : Fin 4) (ρ : List SegmentStep) : List SegmentStep :=
  ρ.dropLast ++ extendSuffix (walkPos ρ.dropLast) k

lemma extendPath_def (k : Fin 4) (ρ : List SegmentStep) :
    extendPath k ρ = ρ.dropLast ++ extendSuffix (walkPos ρ.dropLast) k := rfl

@[simp]
lemma extendSuffix_length (pos : Fin 2 → ℤ) (k : Fin 4) : (extendSuffix pos k).length = 3 := by
  fin_cases k <;> rfl

lemma extendPath_length {l : ℕ} {ρ : List SegmentStep} (hρ : ρ ∈ excursionPaths l)
    (k : Fin 4) : (extendPath k ρ).length = 2 * (l + 1) := by
  rcases (isExcursionPath_eq_true_iff l ρ).mp (mem_excursionPaths.mp hρ) with ⟨_, hlen, _⟩
  simp only [extendPath, List.length_append, List.length_dropLast, extendSuffix_length, hlen]
  omega

end

public section

/-! ### Path probabilities, weight proportions, and excursion parity invariants -/

/-- Single-step transition probability for random walker selection on $P_3$ from positions `pos`
with current left-edge weight `wL` and right-edge weight `wR`. -/
noncomputable def stepProb (pos : Fin 2 → ℤ) (wL wR : ℕ) (s : SegmentStep) : ℝ :=
  if !stepValid pos s then 0
  else if pos s.walker = 0 then
    (1 / 2 : ℝ) *
      (if s.stepDelta = -1 then (wL : ℝ) / ((wL : ℝ) + wR)
       else (wR : ℝ) / ((wL : ℝ) + wR))
  else if pos s.walker = -1 ∨ pos s.walker = 1 then
    1 / 2
  else 0

lemma stepProb_def (pos : Fin 2 → ℤ) (wL wR : ℕ) (s : SegmentStep) :
    stepProb pos wL wR s =
      if !stepValid pos s then 0
      else if pos s.walker = 0 then
        (1 / 2 : ℝ) *
          (if s.stepDelta = -1 then (wL : ℝ) / ((wL : ℝ) + wR)
           else (wR : ℝ) / ((wL : ℝ) + wR))
      else if pos s.walker = -1 ∨ pos s.walker = 1 then
        1 / 2
      else 0 := by rfl

/-- Product of single-step transition probabilities along `ρ` starting from positions `pos` and
edge weights `(wL, wR)`, incrementing the traversed edge weight by `1` at each valid step. -/
noncomputable def pathProbFrom (pos : Fin 2 → ℤ) (wL wR : ℕ) : List SegmentStep → ℝ
  | [] => 1
  | s :: ρ =>
    let wL' := if isLeftEdgeStep pos s then wL + 1 else wL
    let wR' := if stepValid pos s && !isLeftEdgeStep pos s then wR + 1 else wR
    stepProb pos wL wR s * pathProbFrom (applyStep pos s) wL' wR' ρ

@[simp]
lemma pathProbFrom_nil (pos : Fin 2 → ℤ) (wL wR : ℕ) :
    pathProbFrom pos wL wR [] = 1 := by rfl

lemma pathProbFrom_cons (pos : Fin 2 → ℤ) (wL wR : ℕ) (s : SegmentStep)
    (ρ : List SegmentStep) :
    pathProbFrom pos wL wR (s :: ρ) =
      stepProb pos wL wR s *
        pathProbFrom (applyStep pos s)
          (if isLeftEdgeStep pos s then wL + 1 else wL)
          (if stepValid pos s && !isLeftEdgeStep pos s then wR + 1 else wR) ρ := by rfl

lemma pathProbFrom_append {pos : Fin 2 → ℤ} {wL wR : ℕ} {ρ σ : List SegmentStep}
    (hvalid : allStepsValidFrom pos ρ = true) :
    pathProbFrom pos wL wR (ρ ++ σ) =
      pathProbFrom pos wL wR ρ *
        pathProbFrom (walkPosFrom pos ρ)
          (wL + leftCrossingsFrom pos ρ)
          (wR + (ρ.length - leftCrossingsFrom pos ρ)) σ := by
  induction ρ generalizing pos wL wR with
  | nil => simp
  | cons s ρ ih =>
    simp only [allStepsValidFrom_cons, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨hs, hρ⟩
    simp only [List.cons_append, pathProbFrom_cons, walkPosFrom_cons, leftCrossingsFrom_cons,
      List.length_cons]
    rw [ih hρ, mul_assoc]
    congr 2
    have hle := leftCrossingsFrom_le_length (applyStep pos s) ρ
    cases hleft : isLeftEdgeStep pos s
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
      congr 1 <;> omega
    · simp only [hs, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true]
      congr 1 <;> omega

/-- Path probability $\mathbb{P}_{\rho, a, b}$ of executing `ρ` from `(0, 0)` with initial left
and right edge weights `a` and `b`. -/
noncomputable def pathProb (a b : ℕ) (ρ : List SegmentStep) : ℝ :=
  pathProbFrom (fun _ ↦ 0) a b ρ

lemma pathProb_def (a b : ℕ) (ρ : List SegmentStep) :
    pathProb a b ρ = pathProbFrom (fun _ ↦ 0) a b ρ := by rfl

lemma pathProb_append {a b : ℕ} {ρ σ : List SegmentStep} (hvalid : allStepsValid ρ = true) :
    pathProb a b (ρ ++ σ) =
      pathProb a b ρ *
        pathProbFrom (walkPos ρ) (a + leftCrossings ρ)
          (b + (ρ.length - leftCrossings ρ)) σ :=
  pathProbFrom_append hvalid

/-- Final left-edge weight proportion $f_{\rho, a, b} = \frac{a + d(\rho)}{a + b + |\rho|}$
after executing `ρ` from initial edge weights `a` and `b`. -/
noncomputable def pathRatio (a b : ℕ) (ρ : List SegmentStep) : ℝ :=
  ((a : ℝ) + leftCrossings ρ) / ((a : ℝ) + b + ρ.length)

lemma pathRatio_def (a b : ℕ) (ρ : List SegmentStep) :
    pathRatio a b ρ = ((a : ℝ) + leftCrossings ρ) / ((a : ℝ) + b + ρ.length) := by rfl

/-- Predicate stating that one walker occupies the center `0` while the other occupies an outer
vertex `-1` or `1`. -/
def IsMixedPos (pos : Fin 2 → ℤ) : Prop :=
  (pos 0 = 0 ∧ (pos 1 = -1 ∨ pos 1 = 1)) ∨ (pos 1 = 0 ∧ (pos 0 = -1 ∨ pos 0 = 1))

/-- Explicit four-case characterization of `IsMixedPos`. -/
lemma isMixedPos_cases {pos : Fin 2 → ℤ} (hmix : IsMixedPos pos) :
    pos = (fun i : Fin 2 ↦ if i = 0 then 0 else -1) ∨
      pos = (fun i : Fin 2 ↦ if i = 0 then 0 else 1) ∨
      pos = (fun i : Fin 2 ↦ if i = 0 then -1 else 0) ∨
      pos = (fun i : Fin 2 ↦ if i = 0 then 1 else 0) := by
  rcases hmix with ⟨h0, h1 | h1⟩ | ⟨h1, h0 | h0⟩
  · exact Or.inl (fin2_fun_ext h0 h1)
  · exact Or.inr (Or.inl (fin2_fun_ext h0 h1))
  · exact Or.inr (Or.inr (Or.inl (fin2_fun_ext h0 h1)))
  · exact Or.inr (Or.inr (Or.inr (fin2_fun_ext h0 h1)))

private lemma walkPosFrom_mem_segment {pos : Fin 2 → ℤ} {ρ : List SegmentStep}
    (hpos : ∀ i, pos i = -1 ∨ pos i = 0 ∨ pos i = 1)
    (hvalid : allStepsValidFrom pos ρ = true) :
    ∀ i, walkPosFrom pos ρ i = -1 ∨ walkPosFrom pos ρ i = 0 ∨ walkPosFrom pos ρ i = 1 := by
  induction ρ generalizing pos with
  | nil => exact hpos
  | cons s ρ ih =>
    simp only [allStepsValidFrom_cons, Bool.and_eq_true, stepValid_eq_true_iff] at hvalid
    apply ih _ hvalid.2
    intro i
    by_cases hi : i = s.walker
    · subst hi; exact hvalid.1
    · rw [applyStep_of_ne pos s hi]; exact hpos i

private lemma walkPosFrom_sum_mod_two (pos : Fin 2 → ℤ) (ρ : List SegmentStep) :
    (walkPosFrom pos ρ 0 + walkPosFrom pos ρ 1) % 2 =
      (pos 0 + pos 1 + (ρ.length : ℤ)) % 2 := by
  induction ρ generalizing pos with
  | nil => simp
  | cons s ρ ih =>
    rw [walkPosFrom_cons, ih, List.length_cons]
    have hstep : applyStep pos s 0 + applyStep pos s 1 = pos 0 + pos 1 + s.stepDelta := by
      cases s <;> simp [applyStep] <;> ring
    have hΔ : s.stepDelta = -1 ∨ s.stepDelta = 1 := by cases s <;> simp
    rw [hstep]; push_cast; omega

/-- At every odd prefix length `2 * k + 1 < 2 * l` of an excursion path `ρ ∈ excursionPaths l`,
one walker is at `0` and the other is at `±1`. -/
theorem excursionPath_odd_pos {l : ℕ} {ρ : List SegmentStep} (hρ : ρ ∈ excursionPaths l)
    {k : ℕ} (hk : 2 * k + 1 < 2 * l) :
    IsMixedPos (walkPos (ρ.take (2 * k + 1))) := by
  rcases (isExcursionPath_eq_true_iff l ρ).mp (mem_excursionPaths.mp hρ) with
    ⟨_, _, hval, _, _⟩
  have hseg : ∀ i, walkPos (ρ.take (2 * k + 1)) i = -1 ∨
      walkPos (ρ.take (2 * k + 1)) i = 0 ∨ walkPos (ρ.take (2 * k + 1)) i = 1 :=
    walkPosFrom_mem_segment (fun _ ↦ Or.inr (Or.inl rfl)) (allStepsValid_take hval (2 * k + 1))
  have h0 := hseg 0
  have h1 := hseg 1
  have hpar : (walkPos (ρ.take (2 * k + 1)) 0 + walkPos (ρ.take (2 * k + 1)) 1) % 2 =
      ((ρ.take (2 * k + 1)).length : ℤ) % 2 := by
    simpa [walkPos] using walkPosFrom_sum_mod_two (fun _ ↦ 0) (ρ.take (2 * k + 1))
  have htlen : (ρ.take (2 * k + 1)).length = 2 * k + 1 := by rw [List.length_take]; omega
  rw [htlen] at hpar
  unfold IsMixedPos
  omega

/-- At every positive even prefix length `0 < 2 * k < 2 * l` of an excursion path
`ρ ∈ excursionPaths l`, both walkers occupy outer vertices `±1`. -/
theorem excursionPath_even_pos {l : ℕ} {ρ : List SegmentStep} (hρ : ρ ∈ excursionPaths l)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k < 2 * l) :
    (walkPos (ρ.take (2 * k)) 0 = -1 ∨ walkPos (ρ.take (2 * k)) 0 = 1) ∧
      (walkPos (ρ.take (2 * k)) 1 = -1 ∨ walkPos (ρ.take (2 * k)) 1 = 1) := by
  rcases (isExcursionPath_eq_true_iff l ρ).mp (mem_excursionPaths.mp hρ) with
    ⟨_, _, hval, _, hmid⟩
  have hseg : ∀ i, walkPos (ρ.take (2 * k)) i = -1 ∨
      walkPos (ρ.take (2 * k)) i = 0 ∨ walkPos (ρ.take (2 * k)) i = 1 :=
    walkPosFrom_mem_segment (fun _ ↦ Or.inr (Or.inl rfl)) (allStepsValid_take hval (2 * k))
  have h0 := hseg 0
  have h1 := hseg 1
  have hpar : (walkPos (ρ.take (2 * k)) 0 + walkPos (ρ.take (2 * k)) 1) % 2 =
      ((ρ.take (2 * k)).length : ℤ) % 2 := by
    simpa [walkPos] using walkPosFrom_sum_mod_two (fun _ ↦ 0) (ρ.take (2 * k))
  have htlen : (ρ.take (2 * k)).length = 2 * k := by rw [List.length_take]; omega
  rw [htlen] at hpar
  have hnot0 : ¬ (walkPos (ρ.take (2 * k)) 0 = 0 ∧ walkPos (ρ.take (2 * k)) 1 = 0) :=
    fun ⟨hz0, hz1⟩ ↦ hmid (2 * k) (by omega) hk2 (fin2_fun_ext hz0 hz1)
  omega

/-- After deleting the final step of an excursion path `ρ ∈ excursionPaths l`, one walker is at
`0` and the other is at `±1`. -/
theorem excursionPath_dropLast_isMixedPos {l : ℕ} {ρ : List SegmentStep}
    (hρ : ρ ∈ excursionPaths l) :
    IsMixedPos (walkPos ρ.dropLast) := by
  rcases (isExcursionPath_eq_true_iff l ρ).mp (mem_excursionPaths.mp hρ) with
    ⟨hl, hlen, _, _, _⟩
  have hdl : ρ.dropLast = ρ.take (2 * (l - 1) + 1) := by
    rw [List.dropLast_eq_take, hlen]; congr 1; omega
  rw [hdl]
  exact excursionPath_odd_pos hρ (by omega)

/-- Any excursion path in `excursionPaths l` is nonempty. -/
lemma excursionPath_ne_nil {l : ℕ} {ρ : List SegmentStep} (hρ : ρ ∈ excursionPaths l) :
    ρ ≠ [] := by
  rcases (isExcursionPath_eq_true_iff l ρ).mp (mem_excursionPaths.mp hρ) with ⟨hl, hlen, _⟩
  intro h; subst h; simp at hlen; omega

private lemma unique_return_step {pos : Fin 2 → ℤ} {s : SegmentStep}
    (hmix : IsMixedPos pos) (hret : applyStep pos s = fun _ ↦ 0) :
    s = outerReturnStep pos := by
  have h0 : applyStep pos s 0 = 0 := congr_fun hret 0
  have h1 : applyStep pos s 1 = 0 := congr_fun hret 1
  rcases hmix with ⟨hp0, hp1 | hp1⟩ | ⟨hp1, hp0 | hp0⟩ <;>
    cases s <;>
    simp [outerReturnStep, SegmentStep.ofWalker, applyStep, hp0, hp1] at h0 h1 ⊢

/-- The final step of an excursion path `ρ ∈ excursionPaths l` is the unique return step
`outerReturnStep (walkPos ρ.dropLast)`. -/
lemma excursionPath_getLast_eq {l : ℕ} {ρ : List SegmentStep} (hρ : ρ ∈ excursionPaths l) :
    ρ.getLast (excursionPath_ne_nil hρ) = outerReturnStep (walkPos ρ.dropLast) := by
  have hne := excursionPath_ne_nil hρ
  have hend : walkPos ρ = fun _ ↦ 0 :=
    ((isExcursionPath_eq_true_iff l ρ).mp (mem_excursionPaths.mp hρ)).2.2.2.1
  have hret : applyStep (walkPos ρ.dropLast) (ρ.getLast hne) = fun _ ↦ 0 := by
    rw [← walkPos_concat, List.dropLast_append_getLast hne, hend]
  exact unique_return_step (excursionPath_dropLast_isMixedPos hρ) hret

/-- An excursion path `ρ ∈ excursionPaths l` is uniquely determined by `ρ.dropLast`. -/
lemma excursionPath_eq_of_dropLast_eq {l : ℕ} {ρ₁ ρ₂ : List SegmentStep}
    (hρ₁ : ρ₁ ∈ excursionPaths l) (hρ₂ : ρ₂ ∈ excursionPaths l)
    (hdl : ρ₁.dropLast = ρ₂.dropLast) : ρ₁ = ρ₂ := by
  rw [← List.dropLast_append_getLast (excursionPath_ne_nil hρ₁),
    ← List.dropLast_append_getLast (excursionPath_ne_nil hρ₂), hdl]
  congr 2
  rw [excursionPath_getLast_eq hρ₁, excursionPath_getLast_eq hρ₂, hdl]

end

end Papers.arxiv_2311_08796
