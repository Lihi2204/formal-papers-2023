module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Lin, Shaowei Cai, Mengchuan Zou, and Jinkun Lin, "New Characterizations and Efficient Local
Search for General Integer Linear Programming", arXiv:2305.00188v4,
https://arxiv.org/abs/2305.00188. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_00188.Defs

import Mathlib.Tactic.Linarith

/-!
# Tight Move Operator, Weighting Scheme, and Scoring Function

This module formalizes Section 4 (*Tight Move Operator*) of Lin, Cai, Zou, and Lin,
*New Characterizations and Efficient Local Search for General Integer Linear Programming*
(`arXiv:2305.00188v4`):

- **Clamping arithmetic** (`clampAbove`, `clampBelow`): clamping integer candidates against
  extended integer upper bounds (`WithTop ℤ`) and lower bounds (`WithBot ℤ`).
- **Tight move operator** (`tightMoveVal`, `tightMove`, Section 4.1, Definition 1): updating a
  variable $x_j$ to tighten constraint $con_i$ while preserving
  global variable bounds, together with its equivalence to the four signed-min formulas and its
  operational properties (`tightMove_violated_characterization`,
  `tightMove_satisfied_characterization`).
- **Weighting scheme** (`conWeightUpperLimit`, `objWeightUpperLimit`, `smoothingProb`,
  `updateConWeight`, `updateConWeights`, `updateObjWeight`, Section 4.2.1): upper limits
  $ul_{con} = \max(1000, m)$ and $ul_{obj} = ul_{con} / 10$, smoothing probability
  $sp = 0.0003$, constraint and objective weight updates parameterized by `(smooth : Bool)`, and
  interval invariants `[1, ul_{con}]` and `[1, ul_{obj}]`.
- **Tight move scoring function** (`tightMoveReduceReward`, `tightMoveReduceScore`,
  `tightMoveImproveScore`, `tightMoveScore`, Section 4.2.2, Definition 2): constraint-violation
  reduction reward, objective improvement score, and combined score $score_{tm}(op)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2305_00188

open Optimization.IntegerProgramming

/-! ### Clamping arithmetic against extended integer bounds -/

/-- Clamp an integer `v` from above by an extended upper bound `u : WithTop ℤ`. -/
def clampAbove (v : ℤ) (u : WithTop ℤ) : ℤ :=
  match u with | (u' : ℤ) => min v u' | ⊤ => v

/-- Definitional equality for `clampAbove`. -/
lemma clampAbove_def (v : ℤ) (u : WithTop ℤ) :
    clampAbove v u = match u with | (u' : ℤ) => min v u' | ⊤ => v := rfl

/-- Clamping from above by `⊤` leaves `v` unchanged. -/
@[simp] lemma clampAbove_top (v : ℤ) : clampAbove v ⊤ = v := rfl

/-- Clamping from above by a finite bound `u` computes `min v u`. -/
@[simp] lemma clampAbove_coe (v u : ℤ) : clampAbove v (u : WithTop ℤ) = min v u := rfl

/-- `clampAbove v u` is at most `v`. -/
lemma clampAbove_le_left (v : ℤ) (u : WithTop ℤ) : clampAbove v u ≤ v := by cases u <;> simp

/-- `clampAbove v u` satisfies the extended upper bound `u`. -/
lemma clampAbove_le_ub (v : ℤ) (u : WithTop ℤ) : (clampAbove v u : WithTop ℤ) ≤ u := by
  cases u with | top => exact le_top | coe u' => exact WithTop.coe_le_coe.mpr (min_le_right v u')

/-- If `l ≤ v` and `(l : WithTop ℤ) ≤ u`, then `l ≤ clampAbove v u`. -/
lemma le_clampAbove {l v : ℤ} {u : WithTop ℤ} (hlv : l ≤ v) (hlu : (l : WithTop ℤ) ≤ u) :
    l ≤ clampAbove v u := by
  cases u with | top => simpa using hlv | coe u' => exact le_min hlv (WithTop.coe_le_coe.mp hlu)

/-- If `(v : WithTop ℤ) ≤ u`, clamping from above leaves `v` unchanged. -/
lemma clampAbove_eq_self_of_le {v : ℤ} {u : WithTop ℤ} (h : (v : WithTop ℤ) ≤ u) :
    clampAbove v u = v := by
  cases u with | top => rfl | coe u' => exact min_eq_left (WithTop.coe_le_coe.mp h)

/-- `clampAbove v u` either equals `v` or equals the finite upper bound `u'`. -/
lemma clampAbove_eq_or_eq_ub (v : ℤ) (u : WithTop ℤ) :
    clampAbove v u = v ∨ ∃ u' : ℤ, u = (u' : WithTop ℤ) ∧ clampAbove v u = u' := by
  cases u with
  | top => exact Or.inl rfl
  | coe u' => exact (min_choice v u').imp id fun h ↦ ⟨u', rfl, h⟩

/-- Clamp an integer `v` from below by an extended lower bound `l : WithBot ℤ`. -/
def clampBelow (v : ℤ) (l : WithBot ℤ) : ℤ :=
  match l with | (l' : ℤ) => max v l' | ⊥ => v

/-- Definitional equality for `clampBelow`. -/
lemma clampBelow_def (v : ℤ) (l : WithBot ℤ) :
    clampBelow v l = match l with | (l' : ℤ) => max v l' | ⊥ => v := rfl

/-- Clamping from below by `⊥` leaves `v` unchanged. -/
@[simp] lemma clampBelow_bot (v : ℤ) : clampBelow v ⊥ = v := rfl

/-- Clamping from below by a finite bound `l` computes `max v l`. -/
@[simp] lemma clampBelow_coe (v l : ℤ) : clampBelow v (l : WithBot ℤ) = max v l := rfl

/-- `v` is at most `clampBelow v l`. -/
lemma le_clampBelow_left (v : ℤ) (l : WithBot ℤ) : v ≤ clampBelow v l := by cases l <;> simp

/-- `clampBelow v l` satisfies the extended lower bound `l`. -/
lemma lb_le_clampBelow (v : ℤ) (l : WithBot ℤ) : l ≤ (clampBelow v l : WithBot ℤ) := by
  cases l with | bot => exact bot_le | coe l' => exact WithBot.coe_le_coe.mpr (le_max_right v l')

/-- If `v ≤ u` and `l ≤ (u : WithBot ℤ)`, then `clampBelow v l ≤ u`. -/
lemma clampBelow_le {v u : ℤ} {l : WithBot ℤ} (hvu : v ≤ u) (hlu : l ≤ (u : WithBot ℤ)) :
    clampBelow v l ≤ u := by
  cases l with | bot => simpa using hvu | coe l' => exact max_le hvu (WithBot.coe_le_coe.mp hlu)

/-- If `l ≤ (v : WithBot ℤ)`, clamping from below leaves `v` unchanged. -/
lemma clampBelow_eq_self_of_le {v : ℤ} {l : WithBot ℤ} (h : l ≤ (v : WithBot ℤ)) :
    clampBelow v l = v := by
  cases l with | bot => rfl | coe l' => exact max_eq_left (WithBot.coe_le_coe.mp h)

/-- `clampBelow v l` either equals `v` or equals the finite lower bound `l'`. -/
lemma clampBelow_eq_or_eq_lb (v : ℤ) (l : WithBot ℤ) :
    clampBelow v l = v ∨ ∃ l' : ℤ, l = (l' : WithBot ℤ) ∧ clampBelow v l = l' := by
  cases l with
  | bot => exact Or.inl rfl
  | coe l' => exact (max_choice v l').imp id fun h ↦ ⟨l', rfl, h⟩

/-! ### Tight move operator (Section 4.1, Definition 1) -/

section TightMoveDefs

variable {m n : Type*} [Fintype n]

/-- Target integer value for variable `x_j` under `tm(x_j, con_i, x)` (Section 4.1, Definition
1), clamped to `[lb j, ub j]`. -/
noncomputable def tightMoveVal (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ) : ℤ :=
  if Q.slack i x < 0 then
    if Q.A i j < 0 then clampAbove (x j + ⌈Q.slack i x / Q.A i j⌉) (Q.ub j)
    else if 0 < Q.A i j then clampBelow (x j + ⌊Q.slack i x / Q.A i j⌋) (Q.lb j) else x j
  else
    if Q.A i j < 0 then clampBelow (x j + ⌈Q.slack i x / Q.A i j⌉) (Q.lb j)
    else if 0 < Q.A i j then clampAbove (x j + ⌊Q.slack i x / Q.A i j⌋) (Q.ub j) else x j

/-- Definitional equality for `tightMoveVal`. -/
lemma tightMoveVal_def (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ) :
    tightMoveVal Q j i x =
      if Q.slack i x < 0 then
        if Q.A i j < 0 then clampAbove (x j + ⌈Q.slack i x / Q.A i j⌉) (Q.ub j)
        else if 0 < Q.A i j then clampBelow (x j + ⌊Q.slack i x / Q.A i j⌋) (Q.lb j) else x j
      else
        if Q.A i j < 0 then clampBelow (x j + ⌈Q.slack i x / Q.A i j⌉) (Q.lb j)
        else if 0 < Q.A i j then clampAbove (x j + ⌊Q.slack i x / Q.A i j⌋) (Q.ub j) else x j :=
  rfl

private lemma tightMoveVal_of_neg_neg (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ)
    (hΔ : Q.slack i x < 0) (hA : Q.A i j < 0) :
    tightMoveVal Q j i x = clampAbove (x j + ⌈Q.slack i x / Q.A i j⌉) (Q.ub j) := by
  simp [tightMoveVal_def, hΔ, hA]

private lemma tightMoveVal_of_neg_pos (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ)
    (hΔ : Q.slack i x < 0) (hA : 0 < Q.A i j) :
    tightMoveVal Q j i x = clampBelow (x j + ⌊Q.slack i x / Q.A i j⌋) (Q.lb j) := by
  simp [tightMoveVal_def, hΔ, not_lt.mpr hA.le, hA]

private lemma tightMoveVal_of_nonneg_neg (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ)
    (hΔ : 0 ≤ Q.slack i x) (hA : Q.A i j < 0) :
    tightMoveVal Q j i x = clampBelow (x j + ⌈Q.slack i x / Q.A i j⌉) (Q.lb j) := by
  simp [tightMoveVal_def, not_lt.mpr hΔ, hA]

private lemma tightMoveVal_of_nonneg_pos (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ)
    (hΔ : 0 ≤ Q.slack i x) (hA : 0 < Q.A i j) :
    tightMoveVal Q j i x = clampAbove (x j + ⌊Q.slack i x / Q.A i j⌋) (Q.ub j) := by
  simp [tightMoveVal_def, not_lt.mpr hΔ, not_lt.mpr hA.le, hA]

/-- The tight move operator `tm(x_j, con_i, x)` (Section 4.1, Definition 1),
updating coordinate `j` of `x` to `tightMoveVal Q j i x`. -/
noncomputable def tightMove [DecidableEq n]
    (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ) : n → ℤ :=
  Function.update x j (tightMoveVal Q j i x)

/-- Definitional equality for `tightMove`. -/
lemma tightMove_def [DecidableEq n] (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ) :
    tightMove Q j i x = Function.update x j (tightMoveVal Q j i x) := rfl

/-- Value of `tightMove Q j i x` at the updated coordinate `j`. -/
@[simp] lemma tightMove_apply_same [DecidableEq n]
    (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ) :
    tightMove Q j i x j = tightMoveVal Q j i x := by simp [tightMove_def]

/-- Value of `tightMove Q j i x` at any coordinate `k ≠ j`. -/
@[simp] lemma tightMove_apply_ne [DecidableEq n]
    (Q : BoundedILPInstance m n) {j k : n} (i : m) (x : n → ℤ) (hk : k ≠ j) :
    tightMove Q j i x k = x k := by simp [tightMove_def, Function.update_of_ne hk]

/-- `tightMoveVal` preserves the global bounds `[lb j, ub j]` of variable `j`. -/
theorem satisfiesVarBounds_tightMoveVal (Q : BoundedILPInstance m n) (j : n) (i : m)
    {x : n → ℤ} (hx : Q.SatisfiesVarBounds j (x j)) :
    Q.SatisfiesVarBounds j (tightMoveVal Q j i x) := by
  rcases hx with ⟨hxl, hxu⟩
  by_cases hΔ : Q.slack i x < 0
  · rcases lt_trichotomy (Q.A i j) 0 with hneg | hzero | hpos
    · have hnn := Int.ceil_nonneg (div_pos_of_neg_of_neg hΔ hneg).le
      rw [tightMoveVal_of_neg_neg Q j i x hΔ hneg]
      exact ⟨le_trans hxl (WithBot.coe_le_coe.mpr (le_clampAbove (by omega) hxu)),
        clampAbove_le_ub _ _⟩
    · simp only [tightMoveVal_def, hΔ, ↓reduceIte, hzero, lt_irrefl]; exact ⟨hxl, hxu⟩
    · have hnp := Int.floor_nonpos (div_nonpos_of_nonpos_of_nonneg hΔ.le hpos.le)
      rw [tightMoveVal_of_neg_pos Q j i x hΔ hpos]
      exact ⟨lb_le_clampBelow _ _,
        le_trans (WithTop.coe_le_coe.mpr (clampBelow_le (by omega) hxl)) hxu⟩
  · push Not at hΔ
    rcases lt_trichotomy (Q.A i j) 0 with hneg | hzero | hpos
    · have hnp : ⌈Q.slack i x / Q.A i j⌉ ≤ 0 :=
        Int.ceil_le.mpr (by simpa using div_nonpos_of_nonneg_of_nonpos hΔ hneg.le)
      rw [tightMoveVal_of_nonneg_neg Q j i x hΔ hneg]
      exact ⟨lb_le_clampBelow _ _,
        le_trans (WithTop.coe_le_coe.mpr (clampBelow_le (by omega) hxl)) hxu⟩
    · simp only [tightMoveVal_def, not_lt.mpr hΔ, ↓reduceIte, hzero, lt_irrefl]; exact ⟨hxl, hxu⟩
    · have hnn := Int.floor_nonneg.mpr (div_nonneg hΔ hpos.le)
      rw [tightMoveVal_of_nonneg_pos Q j i x hΔ hpos]
      exact ⟨le_trans hxl (WithBot.coe_le_coe.mpr (le_clampAbove (by omega) hxu)),
        clampAbove_le_ub _ _⟩

/-- The tight move operator preserves all global variable bounds. -/
theorem satisfiesBounds_tightMove [DecidableEq n] (Q : BoundedILPInstance m n) (j : n) (i : m)
    {x : n → ℤ} (hx : Q.SatisfiesBounds x) : Q.SatisfiesBounds (tightMove Q j i x) :=
  Q.satisfiesBounds_update hx (satisfiesVarBounds_tightMoveVal Q j i (hx j))

/-! ### Equivalence with the four signed-min formulas (Definition 1) -/

/-- Case (1a) of Definition 1: $\Delta < 0$, $A_{ij} < 0$, finite upper bound $u$. -/
theorem tightMoveVal_eq_add_min_of_violated_neg (Q : BoundedILPInstance m n) (j : n) (i : m)
    (x : n → ℤ) (hΔ : Q.slack i x < 0) (hA : Q.A i j < 0) {u : ℤ}
    (hu : Q.ub j = (u : WithTop ℤ)) :
    tightMoveVal Q j i x = x j + min ⌈Q.slack i x / Q.A i j⌉ (u - x j) := by
  rw [tightMoveVal_of_neg_neg Q j i x hΔ hA, hu, clampAbove_coe]; omega

/-- Case (1b) of Definition 1: $\Delta < 0$, $A_{ij} > 0$, finite lower bound $l$. -/
theorem tightMoveVal_eq_sub_min_of_violated_pos (Q : BoundedILPInstance m n) (j : n) (i : m)
    {x : n → ℤ} (hx : Q.SatisfiesVarBounds j (x j)) (hΔ : Q.slack i x < 0)
    (hA : 0 < Q.A i j) {l : ℤ} (hl : Q.lb j = (l : WithBot ℤ)) :
    tightMoveVal Q j i x = x j - min |⌊Q.slack i x / Q.A i j⌋| |l - x j| := by
  rw [tightMoveVal_of_neg_pos Q j i x hΔ hA, hl, clampBelow_coe]
  have hfl := Int.floor_nonpos (div_nonpos_of_nonpos_of_nonneg hΔ.le hA.le)
  have hlx : l - x j ≤ 0 := sub_nonpos.mpr (((Q.satisfiesVarBounds_iff j (x j)).mp hx).1 l hl)
  rw [abs_of_nonpos hfl, abs_of_nonpos hlx]; omega

/-- Case (2a) of Definition 1: $\Delta \ge 0$, $A_{ij} < 0$, finite lower bound $l$. -/
theorem tightMoveVal_eq_sub_min_of_satisfied_neg (Q : BoundedILPInstance m n) (j : n) (i : m)
    {x : n → ℤ} (hx : Q.SatisfiesVarBounds j (x j)) (hΔ : 0 ≤ Q.slack i x)
    (hA : Q.A i j < 0) {l : ℤ} (hl : Q.lb j = (l : WithBot ℤ)) :
    tightMoveVal Q j i x = x j - min |⌈Q.slack i x / Q.A i j⌉| |l - x j| := by
  rw [tightMoveVal_of_nonneg_neg Q j i x hΔ hA, hl, clampBelow_coe]
  have hcl := (Int.ceil_le (z := 0)).mpr (by simpa using div_nonpos_of_nonneg_of_nonpos hΔ hA.le)
  have hlx : l - x j ≤ 0 := sub_nonpos.mpr (((Q.satisfiesVarBounds_iff j (x j)).mp hx).1 l hl)
  rw [abs_of_nonpos hcl, abs_of_nonpos hlx]; omega

/-- Case (2b) of Definition 1: $\Delta \ge 0$, $A_{ij} > 0$, finite upper bound $u$. -/
theorem tightMoveVal_eq_add_min_of_satisfied_pos (Q : BoundedILPInstance m n) (j : n) (i : m)
    (x : n → ℤ) (hΔ : 0 ≤ Q.slack i x) (hA : 0 < Q.A i j) {u : ℤ}
    (hu : Q.ub j = (u : WithTop ℤ)) :
    tightMoveVal Q j i x = x j + min ⌊Q.slack i x / Q.A i j⌋ (u - x j) := by
  rw [tightMoveVal_of_nonneg_pos Q j i x hΔ hA, hu, clampAbove_coe]; omega

/-! ### Operational properties of the tight move operator (Section 4.1, items 1–2) -/

private lemma sub_mul_nonneg_iff (Δ a : ℝ) (d : ℤ) : 0 ≤ Δ - a * (d : ℝ) ↔ a * (d : ℝ) ≤ Δ := by
  constructor <;> intro h <;> linarith

private lemma satisfiesConstraint_update_iff_of_neg [DecidableEq n]
    (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ) (ha : Q.A i j < 0) (v : ℤ) :
    Q.SatisfiesConstraint i (Function.update x j v) ↔ x j + ⌈Q.slack i x / Q.A i j⌉ ≤ v := by
  rw [Q.satisfiesConstraint_iff_slack_nonneg, Q.slack_update, ← Int.cast_sub,
    sub_mul_nonneg_iff, ← div_le_iff_of_neg' ha, ← Int.ceil_le]; omega

private lemma satisfiesConstraint_update_iff_of_pos [DecidableEq n]
    (Q : BoundedILPInstance m n) (j : n) (i : m) (x : n → ℤ) (ha : 0 < Q.A i j) (v : ℤ) :
    Q.SatisfiesConstraint i (Function.update x j v) ↔ v ≤ x j + ⌊Q.slack i x / Q.A i j⌋ := by
  rw [Q.satisfiesConstraint_iff_slack_nonneg, Q.slack_update, ← Int.cast_sub,
    sub_mul_nonneg_iff, ← le_div_iff₀' ha, ← Int.le_floor]; omega

private lemma tightMove_max_neg_slack_le [DecidableEq n] (Q : BoundedILPInstance m n)
    (j : n) (i : m) (x : n → ℤ) (hΔ : Q.slack i x < 0) (hA : Q.A i j ≠ 0)
    {v : ℤ} (hv : Q.SatisfiesVarBounds j v) :
    max 0 (-Q.slack i (tightMove Q j i x)) ≤ max 0 (-Q.slack i (Function.update x j v)) := by
  by_cases hsat : 0 ≤ Q.slack i (tightMove Q j i x)
  · rw [max_eq_left (by linarith)]; exact le_max_left _ _
  · push Not at hsat
    rcases lt_or_gt_of_ne hA with hneg | hpos
    · have hval := tightMoveVal_of_neg_neg Q j i x hΔ hneg
      rcases clampAbove_eq_or_eq_ub (x j + ⌈Q.slack i x / Q.A i j⌉) (Q.ub j) with
        h | ⟨u, hu, heq⟩
      · exfalso
        have := (satisfiesConstraint_update_iff_of_neg Q j i x hneg (tightMoveVal Q j i x)).mpr
          (by rw [hval, h])
        rw [← tightMove_def, Q.satisfiesConstraint_iff_slack_nonneg] at this; linarith
      · have hvu : (v : ℝ) ≤ (u : ℝ) :=
          Int.cast_le.mpr (((Q.satisfiesVarBounds_iff j v).mp hv).2 u hu)
        have hmul : Q.A i j * ((u : ℝ) - (v : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr hvu)
        rw [tightMove_def, hval, heq, Q.slack_update, Q.slack_update]
        exact max_le_max_left 0 (by linarith)
    · have hval := tightMoveVal_of_neg_pos Q j i x hΔ hpos
      rcases clampBelow_eq_or_eq_lb (x j + ⌊Q.slack i x / Q.A i j⌋) (Q.lb j) with
        h | ⟨l, hl, heq⟩
      · exfalso
        have := (satisfiesConstraint_update_iff_of_pos Q j i x hpos (tightMoveVal Q j i x)).mpr
          (by rw [hval, h])
        rw [← tightMove_def, Q.satisfiesConstraint_iff_slack_nonneg] at this; linarith
      · have hlv : (l : ℝ) ≤ (v : ℝ) :=
          Int.cast_le.mpr (((Q.satisfiesVarBounds_iff j v).mp hv).1 l hl)
        have hmul : 0 ≤ Q.A i j * ((v : ℝ) - (l : ℝ)) :=
          mul_nonneg hpos.le (sub_nonneg.mpr hlv)
        rw [tightMove_def, hval, heq, Q.slack_update, Q.slack_update]
        exact max_le_max_left 0 (by linarith)

/-- Operational property (1) (Section 4.1): when `con_i` is violated ($\Delta < 0$) and
$A_{ij} \ne 0$, `tightMove Q j i x` preserves `x_j`'s bounds, minimizes residual violation
`max 0 (-Q.slack i _)` over bound-respecting single-coordinate updates, and achieves minimal
coordinate displacement `|tightMoveVal Q j i x - x j|` whenever `con_i` is satisfiable. -/
theorem tightMove_violated_characterization [DecidableEq n] (Q : BoundedILPInstance m n)
    (j : n) (i : m) {x : n → ℤ} (hx : Q.SatisfiesVarBounds j (x j))
    (hΔ : Q.slack i x < 0) (hA : Q.A i j ≠ 0) :
    Q.SatisfiesVarBounds j (tightMoveVal Q j i x) ∧
      (∀ v : ℤ, Q.SatisfiesVarBounds j v →
        max 0 (-Q.slack i (tightMove Q j i x)) ≤
          max 0 (-Q.slack i (Function.update x j v))) ∧
      (∀ v : ℤ, Q.SatisfiesVarBounds j v →
        Q.SatisfiesConstraint i (Function.update x j v) →
          Q.SatisfiesConstraint i (tightMove Q j i x) ∧
            |tightMoveVal Q j i x - x j| ≤ |v - x j|) := by
  refine ⟨satisfiesVarBounds_tightMoveVal Q j i hx,
    fun v hv ↦ tightMove_max_neg_slack_le Q j i x hΔ hA hv, fun v hv hcon ↦ ?_⟩
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · have htv := (satisfiesConstraint_update_iff_of_neg Q j i x hneg v).mp hcon
    have hval : tightMoveVal Q j i x = x j + ⌈Q.slack i x / Q.A i j⌉ := by
      rw [tightMoveVal_of_neg_neg Q j i x hΔ hneg,
        clampAbove_eq_self_of_le (le_trans (WithTop.coe_le_coe.mpr htv) hv.2)]
    have hceil := Int.ceil_nonneg (div_pos_of_neg_of_neg hΔ hneg).le
    rw [tightMove_def, satisfiesConstraint_update_iff_of_neg Q j i x hneg, hval]
    refine ⟨le_rfl, ?_⟩; rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
  · have hvt := (satisfiesConstraint_update_iff_of_pos Q j i x hpos v).mp hcon
    have hval : tightMoveVal Q j i x = x j + ⌊Q.slack i x / Q.A i j⌋ := by
      rw [tightMoveVal_of_neg_pos Q j i x hΔ hpos,
        clampBelow_eq_self_of_le (le_trans hv.1 (WithBot.coe_le_coe.mpr hvt))]
    have hfl := Int.floor_nonpos (div_nonpos_of_nonpos_of_nonneg hΔ.le hpos.le)
    rw [tightMove_def, satisfiesConstraint_update_iff_of_pos Q j i x hpos, hval]
    refine ⟨le_rfl, ?_⟩; rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]; omega

/-- Operational property (2) (Section 4.1): when `con_i` is satisfied ($\Delta \ge 0$) and
$A_{ij} \ne 0$, `tightMove Q j i x` preserves `x_j`'s bounds and `con_i` while pushing `x_j` to
its extreme feasible value (`≤ v` when $A_{ij} < 0$, and `≥ v` when $A_{ij} > 0$). -/
theorem tightMove_satisfied_characterization [DecidableEq n] (Q : BoundedILPInstance m n)
    (j : n) (i : m) {x : n → ℤ} (hx : Q.SatisfiesVarBounds j (x j))
    (hΔ : 0 ≤ Q.slack i x) (hA : Q.A i j ≠ 0) :
    Q.SatisfiesVarBounds j (tightMoveVal Q j i x) ∧
      Q.SatisfiesConstraint i (tightMove Q j i x) ∧
      (Q.A i j < 0 → tightMoveVal Q j i x ≤ x j ∧
        ∀ v : ℤ, Q.SatisfiesVarBounds j v →
          Q.SatisfiesConstraint i (Function.update x j v) → tightMoveVal Q j i x ≤ v) ∧
      (0 < Q.A i j → x j ≤ tightMoveVal Q j i x ∧
        ∀ v : ℤ, Q.SatisfiesVarBounds j v →
          Q.SatisfiesConstraint i (Function.update x j v) → v ≤ tightMoveVal Q j i x) := by
  refine ⟨satisfiesVarBounds_tightMoveVal Q j i hx, ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hA with hneg | hpos
    · rw [tightMove_def, satisfiesConstraint_update_iff_of_neg Q j i x hneg,
        tightMoveVal_of_nonneg_neg Q j i x hΔ hneg]
      exact le_clampBelow_left _ _
    · rw [tightMove_def, satisfiesConstraint_update_iff_of_pos Q j i x hpos,
        tightMoveVal_of_nonneg_pos Q j i x hΔ hpos]
      exact clampAbove_le_left _ _
  · intro hneg
    have hceil : ⌈Q.slack i x / Q.A i j⌉ ≤ 0 :=
      Int.ceil_le.mpr (by simpa using div_nonpos_of_nonneg_of_nonpos hΔ hneg.le)
    rw [tightMoveVal_of_nonneg_neg Q j i x hΔ hneg]
    exact ⟨clampBelow_le (by omega) hx.1, fun v hv hcon ↦
      clampBelow_le ((satisfiesConstraint_update_iff_of_neg Q j i x hneg v).mp hcon) hv.1⟩
  · intro hpos
    have hfl := Int.floor_nonneg.mpr (div_nonneg hΔ hpos.le)
    rw [tightMoveVal_of_nonneg_pos Q j i x hΔ hpos]
    exact ⟨le_clampAbove (by omega) hx.2, fun v hv hcon ↦
      le_clampAbove ((satisfiesConstraint_update_iff_of_pos Q j i x hpos v).mp hcon) hv.2⟩

end TightMoveDefs

/-! ### Weighting scheme and weight update invariants (Section 4.2.1) -/

/-- Upper limit $ul_{con} = \max(1000, nCons)$ on constraint weights (Section 4.2.1, line 492). -/
def conWeightUpperLimit (m : Type*) [Fintype m] : ℕ := max 1000 (Fintype.card m)

/-- Definitional equality for `conWeightUpperLimit`. -/
lemma conWeightUpperLimit_def (m : Type*) [Fintype m] :
    conWeightUpperLimit m = max 1000 (Fintype.card m) := rfl

/-- `conWeightUpperLimit m` is at least `1`. -/
lemma one_le_conWeightUpperLimit (m : Type*) [Fintype m] : 1 ≤ conWeightUpperLimit m := by
  rw [conWeightUpperLimit_def]; omega

/-- Upper limit $ul_{obj} = ul_{con} / 10$ on the objective weight (Section 4.2.1, line 494). -/
def objWeightUpperLimit (m : Type*) [Fintype m] : ℕ := conWeightUpperLimit m / 10

/-- Definitional equality for `objWeightUpperLimit`. -/
lemma objWeightUpperLimit_def (m : Type*) [Fintype m] :
    objWeightUpperLimit m = conWeightUpperLimit m / 10 := rfl

/-- `objWeightUpperLimit m` is at least `1` (since `1000 / 10 = 100 ≥ 1`). -/
lemma one_le_objWeightUpperLimit (m : Type*) [Fintype m] : 1 ≤ objWeightUpperLimit m := by
  rw [objWeightUpperLimit_def, conWeightUpperLimit_def]; omega

/-- Smoothing probability $sp = 0.0003 = 3 / 10000$ in the probabilistic PAWS weighting scheme
(Section 4.2.1, line 502). -/
noncomputable def smoothingProb : ℝ := 3 / 10000

/-- Definitional equality for `smoothingProb`. -/
lemma smoothingProb_def : smoothingProb = 3 / 10000 := rfl

/-- `smoothingProb` lies strictly in `(0, 1)`. -/
lemma smoothingProb_pos_and_lt_one : 0 < smoothingProb ∧ smoothingProb < 1 := by
  rw [smoothingProb_def]; constructor <;> norm_num

/-- Single-constraint weight update in the probabilistic PAWS scheme (Section 4.2.1,
lines 505–507): on the `1 - sp` branch (`smooth = false`), if violated (`Δ < 0`) and `w < ul`,
increment `w`; on the `sp` smoothing branch (`smooth = true`), if satisfied (`0 ≤ Δ`) and `1 < w`,
decrement `w`. -/
noncomputable def updateConWeight (ul : ℕ) (smooth : Bool) (Δ : ℝ) (w : ℕ) : ℕ :=
  if smooth then (if 0 ≤ Δ ∧ 1 < w then w - 1 else w)
  else (if Δ < 0 ∧ w < ul then w + 1 else w)

/-- Definitional equality for `updateConWeight`. -/
lemma updateConWeight_def (ul : ℕ) (smooth : Bool) (Δ : ℝ) (w : ℕ) :
    updateConWeight ul smooth Δ w =
      if smooth then (if 0 ≤ Δ ∧ 1 < w then w - 1 else w)
      else (if Δ < 0 ∧ w < ul then w + 1 else w) := rfl

/-- `updateConWeight` preserves `[1, ul]`. -/
lemma updateConWeight_mem_Icc (ul : ℕ) (smooth : Bool) (Δ : ℝ) {w : ℕ}
    (hw : w ∈ Set.Icc 1 ul) :
    updateConWeight ul smooth Δ w ∈ Set.Icc 1 ul := by
  rw [Set.mem_Icc] at hw ⊢; rw [updateConWeight_def]; split_ifs <;> omega

/-- Pointwise constraint-weight update across all constraints of `Q` in the probabilistic PAWS
scheme (Section 4.2.1, lines 505–507). -/
noncomputable def updateConWeights {m n : Type*} [Fintype m] [Fintype n]
    (Q : BoundedILPInstance m n) (smooth : Bool) (x : n → ℤ) (w : m → ℕ) : m → ℕ :=
  fun i ↦ updateConWeight (conWeightUpperLimit m) smooth (Q.slack i x) (w i)

/-- Definitional equality for `updateConWeights`. -/
lemma updateConWeights_def {m n : Type*} [Fintype m] [Fintype n]
    (Q : BoundedILPInstance m n) (smooth : Bool) (x : n → ℤ) (w : m → ℕ) :
    updateConWeights Q smooth x w =
      fun i ↦ updateConWeight (conWeightUpperLimit m) smooth (Q.slack i x) (w i) := rfl

/-- Pointwise evaluation of `updateConWeights`. -/
@[simp] lemma updateConWeights_apply {m n : Type*} [Fintype m] [Fintype n]
    (Q : BoundedILPInstance m n) (smooth : Bool) (x : n → ℤ) (w : m → ℕ) (i : m) :
    updateConWeights Q smooth x w i =
      updateConWeight (conWeightUpperLimit m) smooth (Q.slack i x) (w i) := rfl

/-- Invariant for `updateConWeights`: `[1, conWeightUpperLimit m]` is preserved. -/
theorem updateConWeights_mem_Icc {m n : Type*} [Fintype m] [Fintype n]
    (Q : BoundedILPInstance m n) (smooth : Bool) (x : n → ℤ) {w : m → ℕ}
    (hw : ∀ i : m, w i ∈ Set.Icc 1 (conWeightUpperLimit m)) :
    ∀ i : m, updateConWeights Q smooth x w i ∈ Set.Icc 1 (conWeightUpperLimit m) :=
  fun i ↦ updateConWeight_mem_Icc (conWeightUpperLimit m) smooth (Q.slack i x) (hw i)

/-- Objective-function weight update in the probabilistic PAWS scheme (Section 4.2.1,
lines 509–511): when a feasible incumbent objective `bestObj = (opt : ℝ)` exists, on the
`1 - sp` branch (`smooth = false`), if `opt ≤ curObj` and `wObj < objWeightUpperLimit m`,
increment `wObj`; on the `sp` smoothing branch (`smooth = true`), if `curObj < opt` and `1 < wObj`,
decrement `wObj`. When `bestObj = ⊤`, `wObj` is unchanged. -/
noncomputable def updateObjWeight (m : Type*) [Fintype m]
    (smooth : Bool) (curObj : ℝ) (bestObj : WithTop ℝ) (wObj : ℕ) : ℕ :=
  match bestObj with
  | ⊤ => wObj
  | (opt : ℝ) =>
    if smooth then (if curObj < opt ∧ 1 < wObj then wObj - 1 else wObj)
    else (if opt ≤ curObj ∧ wObj < objWeightUpperLimit m then wObj + 1 else wObj)

/-- Definitional equality for `updateObjWeight`. -/
lemma updateObjWeight_def (m : Type*) [Fintype m]
    (smooth : Bool) (curObj : ℝ) (bestObj : WithTop ℝ) (wObj : ℕ) :
    updateObjWeight m smooth curObj bestObj wObj =
      match bestObj with
      | ⊤ => wObj
      | (opt : ℝ) =>
        if smooth then (if curObj < opt ∧ 1 < wObj then wObj - 1 else wObj)
        else (if opt ≤ curObj ∧ wObj < objWeightUpperLimit m then wObj + 1 else wObj) := rfl

/-- When no feasible incumbent exists (`bestObj = ⊤`), `updateObjWeight` leaves `wObj` unchanged. -/
@[simp] lemma updateObjWeight_top (m : Type*) [Fintype m]
    (smooth : Bool) (curObj : ℝ) (wObj : ℕ) :
    updateObjWeight m smooth curObj ⊤ wObj = wObj := rfl

/-- Invariant for `updateObjWeight`: `[1, objWeightUpperLimit m]` is preserved. -/
theorem updateObjWeight_mem_Icc (m : Type*) [Fintype m]
    (smooth : Bool) (curObj : ℝ) (bestObj : WithTop ℝ) {wObj : ℕ}
    (hw : wObj ∈ Set.Icc 1 (objWeightUpperLimit m)) :
    updateObjWeight m smooth curObj bestObj wObj ∈ Set.Icc 1 (objWeightUpperLimit m) := by
  cases bestObj with
  | top => simpa using hw
  | coe opt =>
    rw [Set.mem_Icc] at hw ⊢; rw [updateObjWeight_def]; dsimp only
    split_ifs <;> omega

/-! ### Tight move scoring function (Section 4.2.2, Definition 2) -/

section TightMoveScoring

variable {m n : Type*} [Fintype n]

/-- Per-constraint reward for moving from `x` to `x'` on `con_i` with weight `w` and parameter
`β ∈ [0, 1]` (Section 4.2.2, cases (1)–(3)). -/
noncomputable def tightMoveReduceReward
    (Q : BoundedILPInstance m n) (i : m) (x x' : n → ℤ) (β : ℝ) (w : ℕ) : ℝ :=
  if 0 ≤ Q.slack i x then (if 0 ≤ Q.slack i x' then 0 else -(w : ℝ))
  else if 0 ≤ Q.slack i x' then (w : ℝ)
  else if Q.slack i x < Q.slack i x' then β * (w : ℝ)
  else if Q.slack i x' < Q.slack i x then -(β * (w : ℝ)) else 0

/-- Definitional equality for `tightMoveReduceReward`. -/
lemma tightMoveReduceReward_def
    (Q : BoundedILPInstance m n) (i : m) (x x' : n → ℤ) (β : ℝ) (w : ℕ) :
    tightMoveReduceReward Q i x x' β w =
      if 0 ≤ Q.slack i x then (if 0 ≤ Q.slack i x' then 0 else -(w : ℝ))
      else if 0 ≤ Q.slack i x' then (w : ℝ)
      else if Q.slack i x < Q.slack i x' then β * (w : ℝ)
      else if Q.slack i x' < Q.slack i x then -(β * (w : ℝ)) else 0 := rfl

/-- Performing a null move (`x' = x`) yields zero reward on every constraint. -/
@[simp] lemma tightMoveReduceReward_self
    (Q : BoundedILPInstance m n) (i : m) (x : n → ℤ) (β : ℝ) (w : ℕ) :
    tightMoveReduceReward Q i x x β w = 0 := by
  rw [tightMoveReduceReward_def]; by_cases h : 0 ≤ Q.slack i x <;> simp [h]

/-- Case (1): a violated constraint that becomes satisfied incurs reward `w`. -/
lemma tightMoveReduceReward_violated_to_satisfied
    (Q : BoundedILPInstance m n) (i : m) {x x' : n → ℤ} (β : ℝ) (w : ℕ)
    (hx : ¬ Q.SatisfiesConstraint i x) (hx' : Q.SatisfiesConstraint i x') :
    tightMoveReduceReward Q i x x' β w = (w : ℝ) := by
  rw [Q.satisfiesConstraint_iff_slack_nonneg] at hx hx'
  simp [tightMoveReduceReward_def, hx, hx']

/-- Case (2): a satisfied constraint that becomes violated incurs reward `-w`. -/
lemma tightMoveReduceReward_satisfied_to_violated
    (Q : BoundedILPInstance m n) (i : m) {x x' : n → ℤ} (β : ℝ) (w : ℕ)
    (hx : Q.SatisfiesConstraint i x) (hx' : ¬ Q.SatisfiesConstraint i x') :
    tightMoveReduceReward Q i x x' β w = -(w : ℝ) := by
  rw [Q.satisfiesConstraint_iff_slack_nonneg] at hx hx'
  simp [tightMoveReduceReward_def, hx, hx']

/-- Case (3a): a violated constraint staying violated with strictly larger slack incurs reward
`β * w`. -/
lemma tightMoveReduceReward_violated_improved
    (Q : BoundedILPInstance m n) (i : m) {x x' : n → ℤ} (β : ℝ) (w : ℕ)
    (hx : ¬ Q.SatisfiesConstraint i x) (hx' : ¬ Q.SatisfiesConstraint i x')
    (hinc : Q.slack i x < Q.slack i x') :
    tightMoveReduceReward Q i x x' β w = β * (w : ℝ) := by
  rw [Q.satisfiesConstraint_iff_slack_nonneg] at hx hx'
  simp [tightMoveReduceReward_def, hx, hx', hinc]

/-- Case (3b): a violated constraint staying violated with strictly smaller slack incurs reward
`-(β * w)`. -/
lemma tightMoveReduceReward_violated_worsened
    (Q : BoundedILPInstance m n) (i : m) {x x' : n → ℤ} (β : ℝ) (w : ℕ)
    (hx : ¬ Q.SatisfiesConstraint i x) (hx' : ¬ Q.SatisfiesConstraint i x')
    (hdec : Q.slack i x' < Q.slack i x) :
    tightMoveReduceReward Q i x x' β w = -(β * (w : ℝ)) := by
  rw [Q.satisfiesConstraint_iff_slack_nonneg] at hx hx'
  simp [tightMoveReduceReward_def, hx, hx', hdec, lt_asymm hdec]

/-- Constraint-violation reduction score $score_{reduce}(tm(x_j, con_{i_0}, x))$ summed over all
constraints (Section 4.2.2, line 530). -/
noncomputable def tightMoveReduceScore [Fintype m] [DecidableEq n]
    (Q : BoundedILPInstance m n) (j : n) (i₀ : m) (x : n → ℤ) (β : ℝ) (w : m → ℕ) : ℝ :=
  ∑ i : m, tightMoveReduceReward Q i x (tightMove Q j i₀ x) β (w i)

/-- Definitional equality for `tightMoveReduceScore`. -/
lemma tightMoveReduceScore_def [Fintype m] [DecidableEq n]
    (Q : BoundedILPInstance m n) (j : n) (i₀ : m) (x : n → ℤ) (β : ℝ) (w : m → ℕ) :
    tightMoveReduceScore Q j i₀ x β w =
      ∑ i : m, tightMoveReduceReward Q i x (tightMove Q j i₀ x) β (w i) := rfl

/-- Objective improvement score $score_{improve}(tm(x_j, con_{i_0}, x))$ (Section 4.2.2, line 532):
`wObj` if the resulting objective is strictly below `bestObj`, and `-wObj` otherwise. -/
noncomputable def tightMoveImproveScore [DecidableEq n]
    (Q : BoundedILPInstance m n) (j : n) (i₀ : m) (x : n → ℤ)
    (bestObj : WithTop ℝ) (wObj : ℕ) : ℝ :=
  if (Q.obj (tightMove Q j i₀ x) : WithTop ℝ) < bestObj then (wObj : ℝ) else -(wObj : ℝ)

/-- Definitional equality for `tightMoveImproveScore`. -/
lemma tightMoveImproveScore_def [DecidableEq n]
    (Q : BoundedILPInstance m n) (j : n) (i₀ : m) (x : n → ℤ)
    (bestObj : WithTop ℝ) (wObj : ℕ) :
    tightMoveImproveScore Q j i₀ x bestObj wObj =
      if (Q.obj (tightMove Q j i₀ x) : WithTop ℝ) < bestObj then (wObj : ℝ) else -(wObj : ℝ) :=
  rfl

/-- In Search mode (`bestObj = ⊤`), `tightMoveImproveScore` is the constant `wObj`. -/
@[simp] lemma tightMoveImproveScore_top [DecidableEq n]
    (Q : BoundedILPInstance m n) (j : n) (i₀ : m) (x : n → ℤ) (wObj : ℕ) :
    tightMoveImproveScore Q j i₀ x ⊤ wObj = (wObj : ℝ) := by
  simp [tightMoveImproveScore_def, WithTop.coe_lt_top]

/-- Combined tight move score $score_{tm}(op) = score_{reduce}(op) + score_{improve}(op)$
(Section 4.2.2, Definition 2, lines 533–535). -/
noncomputable def tightMoveScore [Fintype m] [DecidableEq n]
    (Q : BoundedILPInstance m n) (j : n) (i₀ : m) (x : n → ℤ)
    (β : ℝ) (w : m → ℕ) (bestObj : WithTop ℝ) (wObj : ℕ) : ℝ :=
  tightMoveReduceScore Q j i₀ x β w + tightMoveImproveScore Q j i₀ x bestObj wObj

/-- Definitional equality for `tightMoveScore`. -/
lemma tightMoveScore_def [Fintype m] [DecidableEq n]
    (Q : BoundedILPInstance m n) (j : n) (i₀ : m) (x : n → ℤ)
    (β : ℝ) (w : m → ℕ) (bestObj : WithTop ℝ) (wObj : ℕ) :
    tightMoveScore Q j i₀ x β w bestObj wObj =
      tightMoveReduceScore Q j i₀ x β w + tightMoveImproveScore Q j i₀ x bestObj wObj := rfl

end TightMoveScoring

/-! ### Concrete intended-domain witness -/

/-- Non-degenerate intended-domain witness for `tightMoveVal` and `tightMove` on
`sampleTwoVarInstance`: starting from the bound-feasible assignment `![3, 2]` where constraint `0`
is violated (`slack 0 ![3, 2] = -1 < 0`), tightening constraint `0` on coordinate `0` yields
`tightMoveVal = 2` and the feasible point `![2, 2]`. -/
theorem sampleTwoVarInstance_tightMove_witness :
    sampleTwoVarInstance.SatisfiesBounds ![3, 2] ∧
      sampleTwoVarInstance.slack 0 ![3, 2] = -1 ∧
      ¬ sampleTwoVarInstance.SatisfiesConstraint 0 ![3, 2] ∧
      tightMoveVal sampleTwoVarInstance 0 0 ![3, 2] = 2 ∧
      tightMove sampleTwoVarInstance 0 0 ![3, 2] = ![2, 2] ∧
      sampleTwoVarInstance.IsFeasible (tightMove sampleTwoVarInstance 0 0 ![3, 2]) := by
  have hsb : sampleTwoVarInstance.SatisfiesBounds ![3, 2] := by
    intro j
    fin_cases j <;>
      exact ⟨WithBot.coe_le_coe.mpr (by decide), WithTop.coe_le_coe.mpr (by decide)⟩
  have hb0 : sampleTwoVarInstance.b 0 = 4 := rfl
  have hA00 : sampleTwoVarInstance.A 0 0 = 1 := rfl
  have hA01 : sampleTwoVarInstance.A 0 1 = 1 := rfl
  have hlb0 : sampleTwoVarInstance.lb 0 = (0 : ℤ) := rfl
  have hsl : sampleTwoVarInstance.slack 0 ![3, 2] = -1 := by
    rw [BoundedILPInstance.slack_def, Optimization.IntegerProgramming.ILPInstance.slack_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb0, hA00, hA01]
    norm_num
  have hviol : ¬ sampleTwoVarInstance.SatisfiesConstraint 0 ![3, 2] := by
    rw [sampleTwoVarInstance.satisfiesConstraint_iff_slack_nonneg, hsl]
    norm_num
  have hval : tightMoveVal sampleTwoVarInstance 0 0 ![3, 2] = 2 := by
    rw [tightMoveVal_of_neg_pos sampleTwoVarInstance 0 0 ![3, 2]
      (by rw [hsl]; norm_num) (by rw [hA00]; norm_num), hsl, hA00, hlb0]
    norm_num
    decide
  have htm : tightMove sampleTwoVarInstance 0 0 ![3, 2] = ![2, 2] := by
    ext k
    fin_cases k
    · simp [hval]
    · simp
  have hfeas : sampleTwoVarInstance.IsFeasible (tightMove sampleTwoVarInstance 0 0 ![3, 2]) := by
    rw [htm, sampleTwoVarInstance_isFeasible_iff]
    decide
  exact ⟨hsb, hsl, hviol, hval, htm, hfeas⟩

end Papers.arxiv_2305_00188
