module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Hamilton, Nicholas Tawn (Nick Tawn),
   and David Firth, "The many routes to the ubiquitous Bradley-Terry model", arXiv:2312.13619v2
   (2025-08-07 revision), https://arxiv.org/abs/2312.13619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13619.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Definitional Simplicity of the Bradley–Terry Model

This module formalizes Sections 3.4 and 3.5 of Ian Hamilton, Nicholas Tawn, and David Firth,
*The many routes to the ubiquitous Bradley-Terry model* (`arXiv:2312.13619v2`, 2025-08-07),
establishing the uniqueness of the Bradley–Terry choice probability as the simplest arithmetic
formula satisfying natural boundary and symmetry criteria.

## Main declarations

- `Papers.arxiv_2312_13619.ArithOp`, `Papers.arxiv_2312_13619.ArithOp.eval`: the four basic
  arithmetic operations (`+`, `-`, `*`, `/`) and their evaluation on `ℝ`.
- `Papers.arxiv_2312_13619.Expr2`, `Papers.arxiv_2312_13619.Expr2.flops`,
  `Papers.arxiv_2312_13619.Expr2.eval`: two-variable arithmetic expression ASTs and flop
  complexity.
- `Papers.arxiv_2312_13619.SatisfiesSimplicityCriteria2`,
  `Papers.arxiv_2312_13619.btExpr2`,
  `Papers.arxiv_2312_13619.not_satisfiesSimplicityCriteria2_of_flops_le_one`,
  `Papers.arxiv_2312_13619.eval_eq_bt_of_flops_le_two`: Section 3.4 impossibility for
  `≤ 1` flops and uniqueness of `x / (x + y)` for `≤ 2` flops, together with minimal subset
  characterizations (`eval_eq_bt_of_flops_le_two_of_crit_one_two_five`,
  `eval_eq_bt_of_flops_le_two_of_crit_two_three_five`,
  `eval_eq_bt_of_flops_le_two_of_crit_two_four_six`,
  `eval_eq_bt_of_flops_le_two_without_four`).
- `Papers.arxiv_2312_13619.Expr1`, `Papers.arxiv_2312_13619.Expr1.flops`,
  `Papers.arxiv_2312_13619.Expr1.eval`, `Papers.arxiv_2312_13619.SatisfiesSimplicityCriteria1`,
  `Papers.arxiv_2312_13619.btExpr1`,
  `Papers.arxiv_2312_13619.not_satisfiesSimplicityCriteria1_of_flops_le_one`,
  `Papers.arxiv_2312_13619.eval_eq_div_one_add_of_flops_le_two`: Section 3.5 one-variable ratio
  impossibility for `≤ 1` flops and uniqueness of `x / (1 + x)` for `≤ 2` flops.

## Source correspondence

Corresponds to `Bradley-Terry.tex` (`arXiv:2312.13619v2`,
2025-08-07):
- Section 3.4 (*Definitional simplicity 1*): `Expr2`, `SatisfiesSimplicityCriteria2`, `btExpr2`,
  `not_satisfiesSimplicityCriteria2_of_flops_le_one`, `eval_eq_bt_of_flops_le_two`, and subset
  uniqueness theorems.
- Section 3.5 (*Definitional simplicity 2*): `Expr1`, `SatisfiesSimplicityCriteria1`, `btExpr1`,
  `not_satisfiesSimplicityCriteria1_of_flops_le_one`, `eval_eq_div_one_add_of_flops_le_two`, and
  `btExpr1_eval_div`.
-/

public section

namespace Papers.arxiv_2312_13619

open Filter
open scoped Topology

section ArithOps

/-- The four basic arithmetic binary operators (`+`, `-`, `*`, `/`) counted by flop simplicity. -/
inductive ArithOp : Type
  /-- Addition `+`. -/
  | add
  /-- Subtraction `-`. -/
  | sub
  /-- Multiplication `*`. -/
  | mul
  /-- Division `/`. -/
  | div
  deriving DecidableEq

/-- Real-valued semantics of an arithmetic operator `ArithOp`. -/
noncomputable def ArithOp.eval : ArithOp → ℝ → ℝ → ℝ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b

@[simp, grind =] theorem ArithOp.eval_add (a b : ℝ) : ArithOp.eval .add a b = a + b := by rfl
@[simp, grind =] theorem ArithOp.eval_sub (a b : ℝ) : ArithOp.eval .sub a b = a - b := by rfl
@[simp, grind =] theorem ArithOp.eval_mul (a b : ℝ) : ArithOp.eval .mul a b = a * b := by rfl
@[simp, grind =] theorem ArithOp.eval_div (a b : ℝ) : ArithOp.eval .div a b = a / b := by rfl

end ArithOps

section Expressions

/-- Arithmetic expression ASTs in two strength variables `x` (`π_i`) and `y` (`π_j`), with
arbitrary real constants and bracketing captured by tree structure. -/
inductive Expr2 : Type
  /-- First competitor strength variable `π_i`. -/
  | varX
  /-- Second competitor strength variable `π_j`. -/
  | varY
  /-- Real constant `c`. -/
  | const (c : ℝ)
  /-- Binary arithmetic operation `l op r`. -/
  | bin (op : ArithOp) (l r : Expr2)

/-- Number of basic arithmetic operators (flops) in a two-variable expression `Expr2`. -/
def Expr2.flops : Expr2 → ℕ
  | .varX | .varY | .const _ => 0
  | .bin _ l r => 1 + l.flops + r.flops

@[simp, grind =] theorem Expr2.flops_varX : Expr2.varX.flops = 0 := by rfl
@[simp, grind =] theorem Expr2.flops_varY : Expr2.varY.flops = 0 := by rfl
@[simp, grind =] theorem Expr2.flops_const (c : ℝ) : (Expr2.const c).flops = 0 := by rfl
@[simp, grind =] theorem Expr2.flops_bin (op : ArithOp) (l r : Expr2) :
    (Expr2.bin op l r).flops = 1 + l.flops + r.flops := by rfl

/-- Evaluation of a two-variable expression `Expr2` at real strengths `x` and `y`. -/
noncomputable def Expr2.eval : Expr2 → ℝ → ℝ → ℝ
  | .varX, x, _ => x
  | .varY, _, y => y
  | .const c, _, _ => c
  | .bin op l r, x, y => op.eval (l.eval x y) (r.eval x y)

@[simp, grind =] theorem Expr2.eval_varX (x y : ℝ) : Expr2.varX.eval x y = x := by rfl
@[simp, grind =] theorem Expr2.eval_varY (x y : ℝ) : Expr2.varY.eval x y = y := by rfl
@[simp, grind =] theorem Expr2.eval_const (c x y : ℝ) : (Expr2.const c).eval x y = c := by rfl
@[simp, grind =] theorem Expr2.eval_bin (op : ArithOp) (l r : Expr2) (x y : ℝ) :
    (Expr2.bin op l r).eval x y = op.eval (l.eval x y) (r.eval x y) := by rfl

/-- Whether a two-variable expression `Expr2` uses the division operator `.div`. -/
def Expr2.hasDiv : Expr2 → Bool
  | .varX | .varY | .const _ => false
  | .bin op l r => decide (op = .div) || l.hasDiv || r.hasDiv

@[simp] theorem Expr2.hasDiv_varX : Expr2.varX.hasDiv = false := by rfl
@[simp] theorem Expr2.hasDiv_varY : Expr2.varY.hasDiv = false := by rfl
@[simp] theorem Expr2.hasDiv_const (c : ℝ) : (Expr2.const c).hasDiv = false := by rfl
@[simp] theorem Expr2.hasDiv_bin (op : ArithOp) (l r : Expr2) :
    (Expr2.bin op l r).hasDiv = (decide (op = .div) || l.hasDiv || r.hasDiv) := by rfl

/-- Arithmetic expression ASTs in one ratio variable `x` (`π_i / π_j`), with arbitrary real
constants and bracketing captured by tree structure. -/
inductive Expr1 : Type
  /-- Ratio variable `x = π_i / π_j`. -/
  | var
  /-- Real constant `c`. -/
  | const (c : ℝ)
  /-- Binary arithmetic operation `l op r`. -/
  | bin (op : ArithOp) (l r : Expr1)

/-- Number of basic arithmetic operators (flops) in a one-variable expression `Expr1`. -/
def Expr1.flops : Expr1 → ℕ
  | .var | .const _ => 0
  | .bin _ l r => 1 + l.flops + r.flops

@[simp, grind =] theorem Expr1.flops_var : Expr1.var.flops = 0 := by rfl
@[simp, grind =] theorem Expr1.flops_const (c : ℝ) : (Expr1.const c).flops = 0 := by rfl
@[simp, grind =] theorem Expr1.flops_bin (op : ArithOp) (l r : Expr1) :
    (Expr1.bin op l r).flops = 1 + l.flops + r.flops := by rfl

/-- Evaluation of a one-variable expression `Expr1` at `x : ℝ`. -/
noncomputable def Expr1.eval : Expr1 → ℝ → ℝ
  | .var, x => x
  | .const c, _ => c
  | .bin op l r, x => op.eval (l.eval x) (r.eval x)

@[simp, grind =] theorem Expr1.eval_var (x : ℝ) : Expr1.var.eval x = x := by rfl
@[simp, grind =] theorem Expr1.eval_const (c x : ℝ) : (Expr1.const c).eval x = c := by rfl
@[simp, grind =] theorem Expr1.eval_bin (op : ArithOp) (l r : Expr1) (x : ℝ) :
    (Expr1.bin op l r).eval x = op.eval (l.eval x) (r.eval x) := by rfl

/-- Whether a one-variable expression `Expr1` uses the division operator `.div`. -/
def Expr1.hasDiv : Expr1 → Bool
  | .var | .const _ => false
  | .bin op l r => decide (op = .div) || l.hasDiv || r.hasDiv

@[simp] theorem Expr1.hasDiv_var : Expr1.var.hasDiv = false := by rfl
@[simp] theorem Expr1.hasDiv_const (c : ℝ) : (Expr1.const c).hasDiv = false := by rfl
@[simp] theorem Expr1.hasDiv_bin (op : ArithOp) (l r : Expr1) :
    (Expr1.bin op l r).hasDiv = (decide (op = .div) || l.hasDiv || r.hasDiv) := by rfl

/-- Fix the second variable `varY` to a constant `y : ℝ`, obtaining a one-variable `Expr1`. -/
def Expr2.substY (y : ℝ) : Expr2 → Expr1
  | .varX => .var
  | .varY => .const y
  | .const c => .const c
  | .bin op l r => .bin op (l.substY y) (r.substY y)

@[simp] theorem Expr2.substY_varX (y : ℝ) : Expr2.varX.substY y = .var := by rfl
@[simp] theorem Expr2.substY_varY (y : ℝ) : Expr2.varY.substY y = .const y := by rfl
@[simp] theorem Expr2.substY_const (y c : ℝ) : (Expr2.const c).substY y = .const c := by rfl
@[simp] theorem Expr2.substY_bin (y : ℝ) (op : ArithOp) (l r : Expr2) :
    (Expr2.bin op l r).substY y = .bin op (l.substY y) (r.substY y) := by rfl

/-- Substituting `y` for `varY` preserves the flop count. -/
@[simp] theorem Expr2.flops_substY (y : ℝ) (e : Expr2) : (e.substY y).flops = e.flops := by
  induction e <;> simp [*]

/-- Evaluating `e.substY y` at `x` equals evaluating `e` at `(x, y)`. -/
@[simp] theorem Expr2.eval_substY (y : ℝ) (e : Expr2) (x : ℝ) :
    (e.substY y).eval x = e.eval x y := by
  induction e <;> simp [*]

/-- Substituting `y` for `varY` preserves whether division is used. -/
@[simp] theorem Expr2.hasDiv_substY (y : ℝ) (e : Expr2) : (e.substY y).hasDiv = e.hasDiv := by
  induction e <;> simp [*]

/-- Fix the first variable `varX` to a constant `x : ℝ`, obtaining a one-variable `Expr1`. -/
def Expr2.substX (x : ℝ) : Expr2 → Expr1
  | .varX => .const x
  | .varY => .var
  | .const c => .const c
  | .bin op l r => .bin op (l.substX x) (r.substX x)

@[simp] theorem Expr2.substX_varX (x : ℝ) : Expr2.varX.substX x = .const x := by rfl
@[simp] theorem Expr2.substX_varY (x : ℝ) : Expr2.varY.substX x = .var := by rfl
@[simp] theorem Expr2.substX_const (x c : ℝ) : (Expr2.const c).substX x = .const c := by rfl
@[simp] theorem Expr2.substX_bin (x : ℝ) (op : ArithOp) (l r : Expr2) :
    (Expr2.bin op l r).substX x = .bin op (l.substX x) (r.substX x) := by rfl

/-- Substituting `x` for `varX` preserves the flop count. -/
@[simp] theorem Expr2.flops_substX (x : ℝ) (e : Expr2) : (e.substX x).flops = e.flops := by
  induction e <;> simp [*]

/-- Evaluating `e.substX x` at `y` equals evaluating `e` at `(x, y)`. -/
@[simp] theorem Expr2.eval_substX (x : ℝ) (e : Expr2) (y : ℝ) :
    (e.substX x).eval y = e.eval x y := by
  induction e <;> simp [*]

end Expressions

section CriteriaAndWitnesses

/-- The six reasonableness criteria for a two-variable pairwise comparison probability function
`f : ℝ → ℝ → ℝ` on positive strengths: range `[0, 1]` on `(0, ∞) × (0, ∞)`, `f x x = 2⁻¹`,
limits `0` as `x → 0⁺` or `y → ∞`, and limits `1` as `y → 0⁺` or `x → ∞`. -/
def SatisfiesSimplicityCriteria2 (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ x > 0, ∀ y > 0, f x y ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x > 0, f x x = (2 : ℝ)⁻¹) ∧
    (∀ y > 0, Tendsto (fun x ↦ f x y) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ x > 0, Tendsto (fun y ↦ f x y) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ y > 0, Tendsto (fun x ↦ f x y) atTop (𝓝 1)) ∧
    (∀ x > 0, Tendsto (fun y ↦ f x y) atTop (𝓝 0))

/-- Definitional characterization of `SatisfiesSimplicityCriteria2`. -/
theorem satisfiesSimplicityCriteria2_iff (f : ℝ → ℝ → ℝ) :
    SatisfiesSimplicityCriteria2 f ↔
      (∀ x > 0, ∀ y > 0, f x y ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x > 0, f x x = (2 : ℝ)⁻¹) ∧
        (∀ y > 0, Tendsto (fun x ↦ f x y) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ x > 0, Tendsto (fun y ↦ f x y) (𝓝[>] 0) (𝓝 1)) ∧
        (∀ y > 0, Tendsto (fun x ↦ f x y) atTop (𝓝 1)) ∧
        (∀ x > 0, Tendsto (fun y ↦ f x y) atTop (𝓝 0)) := by
  exact Iff.rfl

/-- Canonical 2-flop Bradley–Terry two-variable expression `x / (x + y)`. -/
def btExpr2 : Expr2 := .bin .div .varX (.bin .add .varX .varY)

/-- Definitional unfolding of `btExpr2`. -/
theorem btExpr2_def : btExpr2 = Expr2.bin .div .varX (.bin .add .varX .varY) := by rfl

/-- `btExpr2` uses exactly `2` flops. -/
@[simp] theorem btExpr2_flops : btExpr2.flops = 2 := by simp [btExpr2_def]

/-- `btExpr2` evaluates to `x / (x + y)`. -/
@[simp] theorem btExpr2_eval (x y : ℝ) : btExpr2.eval x y = x / (x + y) := by simp [btExpr2_def]

/-- `btExpr2.eval x y` equals the Bradley–Terry pairwise probability `btProb ![x, y] 0 1`. -/
theorem btExpr2_eval_eq_btProb (x y : ℝ) : btExpr2.eval x y = btProb ![x, y] 0 1 := by
  simp [btProb_def]

/-- The Bradley–Terry formula `btExpr2.eval` satisfies all six two-variable simplicity
criteria. -/
theorem satisfiesSimplicityCriteria2_btExpr2 : SatisfiesSimplicityCriteria2 btExpr2.eval := by
  rw [satisfiesSimplicityCriteria2_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    simp only [btExpr2_eval, Set.mem_Icc]
    exact ⟨div_nonneg hx.le (add_pos hx hy).le,
      div_le_one_of_le₀ (le_add_of_nonneg_right hy.le) (add_pos hx hy).le⟩
  · intro x hx
    simp only [btExpr2_eval]
    rw [← two_mul, div_mul_eq_div_div_swap, div_self hx.ne', one_div]
  · intro y hy
    simp only [btExpr2_eval]
    have hcont : ContinuousAt (fun x : ℝ ↦ x / (x + y)) 0 :=
      continuousAt_id.div (continuousAt_id.add continuousAt_const) (by linarith)
    simpa [hy.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · intro x hx
    simp only [btExpr2_eval]
    have hcont : ContinuousAt (fun y : ℝ ↦ x / (x + y)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith)
    simpa [hx.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · intro y hy
    simp only [btExpr2_eval]
    have hlim : Tendsto (fun x : ℝ ↦ 1 - y / (x + y)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ y tendsto_id))
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    field_simp [(by linarith : x + y ≠ 0)]; ring
  · intro x _
    simp only [btExpr2_eval]
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ x tendsto_id)

/-- The four reasonableness criteria for a one-variable ratio probability function `f : ℝ → ℝ`
on positive ratios `x = π_i / π_j`: range `[0, 1]` on `(0, ∞)`, `f 1 = 2⁻¹`, `f x → 0` as
`x → 0⁺`, and `f x → 1` as `x → ∞`. -/
def SatisfiesSimplicityCriteria1 (f : ℝ → ℝ) : Prop :=
  (∀ x > 0, f x ∈ Set.Icc (0 : ℝ) 1) ∧
    f 1 = (2 : ℝ)⁻¹ ∧ Tendsto f (𝓝[>] 0) (𝓝 0) ∧ Tendsto f atTop (𝓝 1)

/-- Definitional characterization of `SatisfiesSimplicityCriteria1`. -/
theorem satisfiesSimplicityCriteria1_iff (f : ℝ → ℝ) :
    SatisfiesSimplicityCriteria1 f ↔
      (∀ x > 0, f x ∈ Set.Icc (0 : ℝ) 1) ∧
        f 1 = (2 : ℝ)⁻¹ ∧ Tendsto f (𝓝[>] 0) (𝓝 0) ∧ Tendsto f atTop (𝓝 1) := by
  exact Iff.rfl

/-- Canonical 2-flop one-variable Bradley–Terry ratio expression `x / (1 + x)`. -/
def btExpr1 : Expr1 := .bin .div .var (.bin .add (.const 1) .var)

/-- Definitional unfolding of `btExpr1`. -/
theorem btExpr1_def : btExpr1 = Expr1.bin .div .var (.bin .add (.const 1) .var) := by rfl

/-- `btExpr1` uses exactly `2` flops. -/
@[simp] theorem btExpr1_flops : btExpr1.flops = 2 := by simp [btExpr1_def]

/-- `btExpr1` evaluates to `x / (1 + x)`. -/
@[simp] theorem btExpr1_eval (x : ℝ) : btExpr1.eval x = x / (1 + x) := by simp [btExpr1_def]

/-- Evaluating `btExpr1` at the strength ratio `x / y` yields `x / (x + y)` for `x, y > 0`. -/
theorem btExpr1_eval_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    btExpr1.eval (x / y) = x / (x + y) := by
  simp only [btExpr1_eval]
  field_simp [hy.ne', (add_pos hx hy).ne']; ring

/-- Evaluating `btExpr1` at `x / y` yields the Bradley–Terry probability `btProb ![x, y] 0 1`. -/
theorem btExpr1_eval_div_eq_btProb {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    btExpr1.eval (x / y) = btProb ![x, y] 0 1 := by
  rw [btExpr1_eval_div hx hy, btProb_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The ratio formula `btExpr1.eval` satisfies all four one-variable simplicity criteria. -/
theorem satisfiesSimplicityCriteria1_btExpr1 : SatisfiesSimplicityCriteria1 btExpr1.eval := by
  rw [satisfiesSimplicityCriteria1_iff, show btExpr1.eval = fun x : ℝ ↦ x / (1 + x) from
    funext btExpr1_eval]
  refine ⟨fun x hx ↦ ⟨div_nonneg hx.le (by linarith),
    div_le_one_of_le₀ (by linarith) (by linarith)⟩, by norm_num, ?_, ?_⟩
  · have hcont : ContinuousAt (fun x : ℝ ↦ x / (1 + x)) 0 :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hlim : Tendsto (fun x : ℝ ↦ 1 - 1 / (1 + x)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id))
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    field_simp [(by linarith : 1 + x ≠ 0)]; ring

end CriteriaAndWitnesses

section AlgebraicClassification

private def AgreePos (f g : ℝ → ℝ) : Prop := ∀ x > 0, f x = g x

private def OneFlopForm (f : ℝ → ℝ) : Prop :=
  (∃ d : ℝ, AgreePos f (fun _ ↦ d)) ∨
    (∃ a b : ℝ, a ≠ 0 ∧ AgreePos f (fun x ↦ a * x + b)) ∨
    AgreePos f (fun x ↦ x * x) ∨
    (∃ c : ℝ, c ≠ 0 ∧ AgreePos f (fun x ↦ c / x))

private def TwoFlopForm (f : ℝ → ℝ) : Prop :=
  (∃ a b c d : ℝ, AgreePos f (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d)) ∨
    (∃ c : ℝ, AgreePos f (fun x ↦ c / (x * x))) ∨
    (∃ a c : ℝ, a ≠ 0 ∧ AgreePos f (fun x ↦ a * x + c / x)) ∨
    (∃ a b c d : ℝ, c ≠ 0 ∧ (a = 0 ∨ b = 0 ∨ d = 0) ∧
      AgreePos f (fun x ↦ (a * x + b) / (c * x + d)))

private lemma twoFlopForm_congr {f g : ℝ → ℝ} (hfg : AgreePos f g) (hg : TwoFlopForm g) :
    TwoFlopForm f := by
  have ht : ∀ h, AgreePos g h → AgreePos f h := fun h hgh x hx ↦ (hfg x hx).trans (hgh x hx)
  rcases hg with ⟨a, b, c, d, h⟩ | ⟨c, h⟩ | ⟨a, c, ha, h⟩ | ⟨a, b, c, d, hc, hz, h⟩
  · exact Or.inl ⟨a, b, c, d, ht _ h⟩
  · exact Or.inr (Or.inl ⟨c, ht _ h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, c, ha, ht _ h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, b, c, d, hc, hz, ht _ h⟩))

private lemma oneFlopForm_of_flops_le_one {e : Expr1} (h : e.flops ≤ 1) :
    OneFlopForm e.eval := by
  cases e with
  | var => exact Or.inr (Or.inl ⟨1, 0, one_ne_zero, fun x _ ↦ by simp⟩)
  | const c => exact Or.inl ⟨c, fun _ _ ↦ rfl⟩
  | bin op l r =>
      have hl : l.flops = 0 := by simp at h; omega
      have hr : r.flops = 0 := by simp at h; omega
      cases l with
      | bin => simp at hl
      | const a =>
          cases r with
          | bin => simp at hr
          | const b => exact Or.inl ⟨op.eval a b, fun _ _ ↦ rfl⟩
          | var =>
              cases op with
              | add => exact Or.inr (Or.inl ⟨1, a, one_ne_zero, fun x _ ↦ by simp; ring⟩)
              | sub => exact Or.inr (Or.inl ⟨-1, a, by norm_num, fun x _ ↦ by simp; ring⟩)
              | mul =>
                  by_cases ha : a = 0
                  · exact Or.inl ⟨0, fun x _ ↦ by simp [ha]⟩
                  · exact Or.inr (Or.inl ⟨a, 0, ha, fun x _ ↦ by simp⟩)
              | div =>
                  by_cases ha : a = 0
                  · exact Or.inl ⟨0, fun x _ ↦ by simp [ha]⟩
                  · exact Or.inr (Or.inr (Or.inr ⟨a, ha, fun _ _ ↦ rfl⟩))
      | var =>
          cases r with
          | bin => simp at hr
          | const b =>
              cases op with
              | add => exact Or.inr (Or.inl ⟨1, b, one_ne_zero, fun x _ ↦ by simp⟩)
              | sub => exact Or.inr (Or.inl ⟨1, -b, one_ne_zero, fun x _ ↦ by simp; ring⟩)
              | mul =>
                  by_cases hb : b = 0
                  · exact Or.inl ⟨0, fun x _ ↦ by simp [hb]⟩
                  · exact Or.inr (Or.inl ⟨b, 0, hb, fun x _ ↦ by simp; ring⟩)
              | div =>
                  by_cases hb : b = 0
                  · exact Or.inl ⟨0, fun x _ ↦ by simp [hb]⟩
                  · exact Or.inr (Or.inl ⟨b⁻¹, 0, inv_ne_zero hb, fun x _ ↦ by simp; ring⟩)
          | var =>
              cases op with
              | add => exact Or.inr (Or.inl ⟨2, 0, by norm_num, fun x _ ↦ by simp; ring⟩)
              | sub => exact Or.inl ⟨0, fun x _ ↦ by simp⟩
              | mul => exact Or.inr (Or.inr (Or.inl fun _ _ ↦ rfl))
              | div => exact Or.inl ⟨1, fun x hx ↦ by simp [div_self hx.ne']⟩

private lemma twoFlopForm_of_oneFlopForm {f : ℝ → ℝ} (hf : OneFlopForm f) : TwoFlopForm f := by
  rcases hf with ⟨d, hd⟩ | ⟨a, b, _, hab⟩ | hsq | ⟨c, _, hc⟩
  · exact Or.inl ⟨0, 0, 0, d, fun x hx ↦ by rw [hd x hx]; ring⟩
  · exact Or.inl ⟨0, 0, a, b, fun x hx ↦ by rw [hab x hx]; ring⟩
  · exact Or.inl ⟨0, 1, 0, 0, fun x hx ↦ by rw [hsq x hx]; ring⟩
  · exact Or.inr (Or.inr (Or.inr ⟨0, c, 1, 0, one_ne_zero, Or.inl rfl,
      fun x hx ↦ by rw [hc x hx]; field_simp [hx.ne']; ring⟩))

private lemma twoFlopForm_op_const_right (op : ArithOp) {f : ℝ → ℝ} (hf : OneFlopForm f)
    (k : ℝ) : TwoFlopForm (fun x ↦ op.eval (f x) k) := by
  rcases hf with ⟨d, hd⟩ | ⟨a, b, _, hab⟩ | hsq | ⟨c, _, hc⟩
  · exact Or.inl ⟨0, 0, 0, op.eval d k, fun x hx ↦ by simp [hd x hx]⟩
  · cases op with
    | add => exact Or.inl ⟨0, 0, a, b + k, fun x hx ↦ by simp [hab x hx]; ring⟩
    | sub => exact Or.inl ⟨0, 0, a, b - k, fun x hx ↦ by simp [hab x hx]; ring⟩
    | mul => exact Or.inl ⟨0, 0, a * k, b * k, fun x hx ↦ by simp [hab x hx]; ring⟩
    | div => exact Or.inl ⟨0, 0, a / k, b / k, fun x hx ↦ by simp [hab x hx]; ring⟩
  · cases op with
    | add => exact Or.inl ⟨0, 1, 0, k, fun x hx ↦ by simp [hsq x hx]; ring⟩
    | sub => exact Or.inl ⟨0, 1, 0, -k, fun x hx ↦ by simp [hsq x hx]; ring⟩
    | mul => exact Or.inl ⟨0, k, 0, 0, fun x hx ↦ by simp [hsq x hx]; ring⟩
    | div => exact Or.inl ⟨0, k⁻¹, 0, 0, fun x hx ↦ by simp [hsq x hx]; ring⟩
  · cases op with
    | add => exact Or.inr (Or.inr (Or.inr ⟨k, c, 1, 0, one_ne_zero, Or.inr (Or.inr rfl),
        fun x hx ↦ by simp only [ArithOp.eval_add, hc x hx]; field_simp [hx.ne']; ring⟩))
    | sub => exact Or.inr (Or.inr (Or.inr ⟨-k, c, 1, 0, one_ne_zero, Or.inr (Or.inr rfl),
        fun x hx ↦ by simp only [ArithOp.eval_sub, hc x hx]; field_simp [hx.ne']; ring⟩))
    | mul => exact Or.inr (Or.inr (Or.inr ⟨0, c * k, 1, 0, one_ne_zero, Or.inl rfl,
        fun x hx ↦ by simp only [ArithOp.eval_mul, hc x hx]; field_simp [hx.ne']; ring⟩))
    | div => exact Or.inr (Or.inr (Or.inr ⟨0, c / k, 1, 0, one_ne_zero, Or.inl rfl,
        fun x hx ↦ by simp only [ArithOp.eval_div, hc x hx]; field_simp [hx.ne']; ring⟩))

private lemma twoFlopForm_op_var_right (op : ArithOp) {f : ℝ → ℝ} (hf : OneFlopForm f) :
    TwoFlopForm (fun x ↦ op.eval (f x) x) := by
  rcases hf with ⟨d, hd⟩ | ⟨a, b, _, hab⟩ | hsq | ⟨c, _, hc⟩
  · cases op with
    | add => exact Or.inl ⟨0, 0, 1, d, fun x hx ↦ by simp [hd x hx]; ring⟩
    | sub => exact Or.inl ⟨0, 0, -1, d, fun x hx ↦ by simp [hd x hx]; ring⟩
    | mul => exact Or.inl ⟨0, 0, d, 0, fun x hx ↦ by simp [hd x hx]⟩
    | div => exact Or.inr (Or.inr (Or.inr ⟨0, d, 1, 0, one_ne_zero, Or.inl rfl,
        fun x hx ↦ by simp [hd x hx]⟩))
  · cases op with
    | add => exact Or.inl ⟨0, 0, a + 1, b, fun x hx ↦ by simp [hab x hx]; ring⟩
    | sub => exact Or.inl ⟨0, 0, a - 1, b, fun x hx ↦ by simp [hab x hx]; ring⟩
    | mul => exact Or.inl ⟨0, a, b, 0, fun x hx ↦ by simp [hab x hx]; ring⟩
    | div => exact Or.inr (Or.inr (Or.inr ⟨a, b, 1, 0, one_ne_zero, Or.inr (Or.inr rfl),
        fun x hx ↦ by simp [hab x hx]⟩))
  · cases op with
    | add => exact Or.inl ⟨0, 1, 1, 0, fun x hx ↦ by simp [hsq x hx]; ring⟩
    | sub => exact Or.inl ⟨0, 1, -1, 0, fun x hx ↦ by simp [hsq x hx]; ring⟩
    | mul => exact Or.inl ⟨1, 0, 0, 0, fun x hx ↦ by simp [hsq x hx]; ring⟩
    | div => exact Or.inl ⟨0, 0, 1, 0, fun x hx ↦ by
        simp only [ArithOp.eval_div, hsq x hx]; field_simp [hx.ne']; ring⟩
  · cases op with
    | add =>
        exact Or.inr (Or.inr (Or.inl ⟨1, c, one_ne_zero, fun x hx ↦ by simp [hc x hx]; ring⟩))
    | sub =>
        exact Or.inr (Or.inr (Or.inl ⟨-1, c, by norm_num, fun x hx ↦ by simp [hc x hx]; ring⟩))
    | mul => exact Or.inl ⟨0, 0, 0, c, fun x hx ↦ by
        simp only [ArithOp.eval_mul, hc x hx]; field_simp [hx.ne']; ring⟩
    | div =>
        exact Or.inr (Or.inl ⟨c, fun x hx ↦ by simp only [ArithOp.eval_div, hc x hx, div_div]⟩)

private lemma twoFlopForm_op_const_left (op : ArithOp) (k : ℝ) {g : ℝ → ℝ}
    (hg : OneFlopForm g) : TwoFlopForm (fun x ↦ op.eval k (g x)) := by
  cases op with
  | add => simpa [ArithOp.eval_add, add_comm] using twoFlopForm_op_const_right .add hg k
  | mul => simpa [ArithOp.eval_mul, mul_comm] using twoFlopForm_op_const_right .mul hg k
  | sub =>
      rcases hg with ⟨d, hd⟩ | ⟨a, b, _, hab⟩ | hsq | ⟨c, _, hc⟩
      · exact Or.inl ⟨0, 0, 0, k - d, fun x hx ↦ by simp [hd x hx]⟩
      · exact Or.inl ⟨0, 0, -a, k - b, fun x hx ↦ by simp [hab x hx]; ring⟩
      · exact Or.inl ⟨0, -1, 0, k, fun x hx ↦ by simp [hsq x hx]; ring⟩
      · exact Or.inr (Or.inr (Or.inr ⟨k, -c, 1, 0, one_ne_zero, Or.inr (Or.inr rfl),
          fun x hx ↦ by simp only [ArithOp.eval_sub, hc x hx]; field_simp [hx.ne']; ring⟩))
  | div =>
      rcases hg with ⟨d, hd⟩ | ⟨a, b, ha, hab⟩ | hsq | ⟨c, hc0, hc⟩
      · exact Or.inl ⟨0, 0, 0, k / d, fun x hx ↦ by simp [hd x hx]⟩
      · exact Or.inr (Or.inr (Or.inr ⟨0, k, a, b, ha, Or.inl rfl,
          fun x hx ↦ by simp [hab x hx]⟩))
      · exact Or.inr (Or.inl ⟨k, fun x hx ↦ by simp [hsq x hx]⟩)
      · exact Or.inl ⟨0, 0, k / c, 0, fun x hx ↦ by
          simp only [ArithOp.eval_div, hc x hx]; field_simp [hx.ne', hc0]; ring⟩

private lemma twoFlopForm_op_var_left (op : ArithOp) {g : ℝ → ℝ} (hg : OneFlopForm g) :
    TwoFlopForm (fun x ↦ op.eval x (g x)) := by
  cases op with
  | add => simpa [ArithOp.eval_add, add_comm] using twoFlopForm_op_var_right .add hg
  | mul => simpa [ArithOp.eval_mul, mul_comm] using twoFlopForm_op_var_right .mul hg
  | sub =>
      rcases hg with ⟨d, hd⟩ | ⟨a, b, _, hab⟩ | hsq | ⟨c, _, hc⟩
      · exact Or.inl ⟨0, 0, 1, -d, fun x hx ↦ by simp [hd x hx]; ring⟩
      · exact Or.inl ⟨0, 0, 1 - a, -b, fun x hx ↦ by simp [hab x hx]; ring⟩
      · exact Or.inl ⟨0, -1, 1, 0, fun x hx ↦ by simp [hsq x hx]; ring⟩
      · exact Or.inr (Or.inr (Or.inl ⟨1, -c, one_ne_zero, fun x hx ↦ by simp [hc x hx]; ring⟩))
  | div =>
      rcases hg with ⟨d, hd⟩ | ⟨a, b, ha, hab⟩ | hsq | ⟨c, hc0, hc⟩
      · exact Or.inl ⟨0, 0, d⁻¹, 0, fun x hx ↦ by simp [hd x hx]; ring⟩
      · exact Or.inr (Or.inr (Or.inr ⟨1, 0, a, b, ha, Or.inr (Or.inl rfl),
          fun x hx ↦ by simp [hab x hx]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨0, 1, 1, 0, one_ne_zero, Or.inl rfl,
          fun x hx ↦ by simp only [ArithOp.eval_div, hsq x hx]; field_simp [hx.ne']; ring⟩))
      · exact Or.inl ⟨0, c⁻¹, 0, 0, fun x hx ↦ by
          simp only [ArithOp.eval_div, hc x hx]; field_simp [hx.ne', hc0]; ring⟩

private lemma twoFlopForm_of_flops_le_two {e : Expr1} (h : e.flops ≤ 2) : TwoFlopForm e.eval := by
  by_cases hle1 : e.flops ≤ 1
  · exact twoFlopForm_of_oneFlopForm (oneFlopForm_of_flops_le_one hle1)
  · cases e with
    | var => simp at hle1
    | const => simp at hle1
    | bin op l r =>
        have hfl : l.flops + r.flops = 1 := by simp at h hle1; omega
        rcases Nat.eq_zero_or_pos l.flops with hl0 | _
        · have hgr := oneFlopForm_of_flops_le_one (by omega : r.flops ≤ 1)
          cases l with
          | var => exact twoFlopForm_congr (fun x _ ↦ by simp) (twoFlopForm_op_var_left op hgr)
          | const k =>
              exact twoFlopForm_congr (fun x _ ↦ by simp) (twoFlopForm_op_const_left op k hgr)
          | bin => simp at hl0
        · have hr0 : r.flops = 0 := by omega
          have hfl' := oneFlopForm_of_flops_le_one (by omega : l.flops ≤ 1)
          cases r with
          | var => exact twoFlopForm_congr (fun x _ ↦ by simp) (twoFlopForm_op_var_right op hfl')
          | const k =>
              exact twoFlopForm_congr (fun x _ ↦ by simp) (twoFlopForm_op_const_right op hfl' k)
          | bin => simp at hr0

private lemma poly2_of_noDiv_flops_le_one {e : Expr1} (h : e.flops ≤ 1)
    (hdiv : e.hasDiv = false) :
    ∃ b c d : ℝ, AgreePos e.eval (fun x ↦ b * x ^ 2 + c * x + d) := by
  cases e with
  | var => exact ⟨0, 1, 0, fun x _ ↦ by simp⟩
  | const k => exact ⟨0, 0, k, fun x _ ↦ by simp⟩
  | bin op l r =>
      simp only [Expr1.hasDiv_bin, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hdiv
      have hl0 : l.flops = 0 := by simp at h; omega
      have hr0 : r.flops = 0 := by simp at h; omega
      cases l with
      | bin => simp at hl0
      | var =>
          cases r with
          | bin => simp at hr0
          | var =>
              cases op with
              | div => exact absurd rfl hdiv.1.1
              | add => exact ⟨0, 2, 0, fun x _ ↦ by simp; ring⟩
              | sub => exact ⟨0, 0, 0, fun x _ ↦ by simp⟩
              | mul => exact ⟨1, 0, 0, fun x _ ↦ by simp; ring⟩
          | const k =>
              cases op with
              | div => exact absurd rfl hdiv.1.1
              | add => exact ⟨0, 1, k, fun x _ ↦ by simp⟩
              | sub => exact ⟨0, 1, -k, fun x _ ↦ by simp; ring⟩
              | mul => exact ⟨0, k, 0, fun x _ ↦ by simp; ring⟩
      | const k =>
          cases r with
          | bin => simp at hr0
          | var =>
              cases op with
              | div => exact absurd rfl hdiv.1.1
              | add => exact ⟨0, 1, k, fun x _ ↦ by simp; ring⟩
              | sub => exact ⟨0, -1, k, fun x _ ↦ by simp; ring⟩
              | mul => exact ⟨0, k, 0, fun x _ ↦ by simp⟩
          | const m => exact ⟨0, 0, op.eval k m, fun x _ ↦ by simp⟩

private lemma poly3_of_noDiv_flops_le_two {e : Expr1} (h : e.flops ≤ 2)
    (hdiv : e.hasDiv = false) :
    ∃ a b c d : ℝ, AgreePos e.eval (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) := by
  by_cases hle1 : e.flops ≤ 1
  · rcases poly2_of_noDiv_flops_le_one hle1 hdiv with ⟨b, c, d, h2⟩
    exact ⟨0, b, c, d, fun x hx ↦ by rw [h2 x hx]; ring⟩
  · cases e with
    | var => simp at hle1
    | const => simp at hle1
    | bin op l r =>
        simp only [Expr1.hasDiv_bin, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hdiv
        rcases hdiv with ⟨⟨hop, hldiv⟩, hrdiv⟩
        have hfl : l.flops + r.flops = 1 := by simp at h hle1; omega
        rcases poly2_of_noDiv_flops_le_one (by omega) hldiv with ⟨b₁, c₁, d₁, hl⟩
        rcases poly2_of_noDiv_flops_le_one (by omega) hrdiv with ⟨b₂, c₂, d₂, hr⟩
        cases op with
        | div => exact absurd rfl hop
        | add => exact ⟨0, b₁ + b₂, c₁ + c₂, d₁ + d₂,
            fun x hx ↦ by simp [hl x hx, hr x hx]; ring⟩
        | sub => exact ⟨0, b₁ - b₂, c₁ - c₂, d₁ - d₂,
            fun x hx ↦ by simp [hl x hx, hr x hx]; ring⟩
        | mul =>
            rcases Nat.eq_zero_or_pos l.flops with hl0 | _
            · cases l with
              | bin => simp at hl0
              | const k => exact ⟨0, k * b₂, k * c₂, k * d₂, fun x hx ↦ by simp [hr x hx]; ring⟩
              | var => exact ⟨b₂, c₂, d₂, 0, fun x hx ↦ by simp [hr x hx]; ring⟩
            · have hr0 : r.flops = 0 := by omega
              cases r with
              | bin => simp at hr0
              | const k => exact ⟨0, b₁ * k, c₁ * k, d₁ * k, fun x hx ↦ by simp [hl x hx]; ring⟩
              | var => exact ⟨b₁, c₁, d₁, 0, fun x hx ↦ by simp [hl x hx]; ring⟩

end AlgebraicClassification

section AsymptoticElimination

private lemma poly_leading_zero {k : ℕ} (hk0 : k ≠ 0) {a L : ℝ} {r : ℝ → ℝ}
    (hlim : Tendsto (fun x : ℝ ↦ a * x ^ k + r x) atTop (𝓝 L))
    (hr : Tendsto (fun x : ℝ ↦ r x / x ^ k) atTop (𝓝 0)) : a = 0 := by
  have hk : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk0)
  have hprod : Tendsto (fun x : ℝ ↦ (a * x ^ k + r x) * (1 / x ^ k)) atTop (𝓝 (L * 0)) :=
    hlim.mul hk
  rw [mul_zero] at hprod
  have hsum : Tendsto (fun x : ℝ ↦ a + r x / x ^ k) atTop (𝓝 (a + 0)) :=
    tendsto_const_nhds.add hr
  rw [add_zero] at hsum
  have heq : Tendsto (fun x : ℝ ↦ (a * x ^ k + r x) * (1 / x ^ k)) atTop (𝓝 a) := by
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxk : x ^ k ≠ 0 := pow_ne_zero k (by linarith)
    field_simp [hxk]
  exact tendsto_nhds_unique heq hprod

private lemma poly3_const_of_tendsto_atTop {f : ℝ → ℝ} {a b c d L : ℝ}
    (hf : AgreePos f (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d))
    (hat : Tendsto f atTop (𝓝 L)) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = L := by
  have hat' : Tendsto (fun x : ℝ ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) atTop (𝓝 L) :=
    hat.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx; exact hf x (by linarith))
  have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have h3 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have ha : a = 0 := by
    refine poly_leading_zero (k := 3) (by norm_num)
      (hat'.congr (fun x ↦ by ring)) (r := fun x ↦ b * x ^ 2 + c * x + d) ?_
    have hlim : Tendsto (fun x : ℝ ↦ b * (1 / x) + c * (1 / x ^ 2) + d * (1 / x ^ 3))
        atTop (𝓝 (b * 0 + c * 0 + d * 0)) :=
      ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)).add (tendsto_const_nhds.mul h3)
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    field_simp [(by linarith : x ≠ 0)]
  subst ha
  have hb : b = 0 := by
    refine poly_leading_zero (k := 2) (by norm_num)
      (hat'.congr (fun x ↦ by ring)) (r := fun x ↦ c * x + d) ?_
    have hlim : Tendsto (fun x : ℝ ↦ c * (1 / x) + d * (1 / x ^ 2)) atTop (𝓝 (c * 0 + d * 0)) :=
      (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    field_simp [(by linarith : x ≠ 0)]
  subst hb
  have hc : c = 0 := by
    refine poly_leading_zero (k := 1) (by norm_num)
      (hat'.congr (fun x ↦ by ring)) (r := fun _ ↦ d) ?_
    have hdx : Tendsto (fun x : ℝ ↦ d / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [pow_one] using hdx
  subst hc
  exact ⟨rfl, rfl, rfl, tendsto_nhds_unique tendsto_const_nhds (hat'.congr (fun x ↦ by ring))⟩

private lemma not_tendsto_atTop_nhds_of_laurent {f : ℝ → ℝ} {a c L : ℝ} (ha : a ≠ 0)
    (hf : AgreePos f (fun x ↦ a * x + c / x)) : ¬ Tendsto f atTop (𝓝 L) := by
  intro hat
  have hat' : Tendsto (fun x : ℝ ↦ a * x ^ 1 + c / x) atTop (𝓝 L) := by
    refine hat.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [pow_one]
    exact hf x (by linarith)
  have h2 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have hr : Tendsto (fun x : ℝ ↦ (c / x) / x ^ 1) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ c * (1 / x ^ 2)) atTop (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul h2
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    field_simp [(by linarith : x ≠ 0)]
  exact ha (poly_leading_zero (k := 1) one_ne_zero hat' hr)

private lemma tendsto_atTop_mobius (a b c d : ℝ) (hc : c ≠ 0) :
    Tendsto (fun x : ℝ ↦ (a * x + b) / (c * x + d)) atTop (𝓝 (a / c)) := by
  have hnum : Tendsto (fun x : ℝ ↦ a + b / x) atTop (𝓝 (a + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hden : Tendsto (fun x : ℝ ↦ c + d / x) atTop (𝓝 (c + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at hnum hden
  refine (hnum.div hden hc).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  change (a + b / x) / (c + d / x) = (a * x + b) / (c * x + d)
  field_simp [(by linarith : x ≠ 0)]

private lemma oneFlopForm_tendsto_atTop {f : ℝ → ℝ} (hf : OneFlopForm f) {L : ℝ}
    (hat : Tendsto f atTop (𝓝 L)) :
    (AgreePos f (fun _ ↦ L)) ∨ (L = 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ AgreePos f (fun x ↦ c / x)) := by
  rcases hf with ⟨d, hd⟩ | ⟨a, b, ha, hab⟩ | hsq | ⟨c, hc0, hc⟩
  · have hc' := poly3_const_of_tendsto_atTop (a := 0) (b := 0) (c := 0) (d := d)
      (fun x hx ↦ by rw [hd x hx]; ring) hat
    exact Or.inl (fun x hx ↦ by rw [hd x hx, hc'.2.2.2])
  · have hc' := poly3_const_of_tendsto_atTop (a := 0) (b := 0) (c := a) (d := b)
      (fun x hx ↦ by rw [hab x hx]; ring) hat
    exact absurd hc'.2.2.1 ha
  · have hc' := poly3_const_of_tendsto_atTop (a := 0) (b := 1) (c := 0) (d := 0)
      (fun x hx ↦ by rw [hsq x hx]; ring) hat
    norm_num at hc'
  · have hat0 : Tendsto (fun x : ℝ ↦ c / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hatL : Tendsto (fun x : ℝ ↦ c / x) atTop (𝓝 L) := by
      refine hat.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact hc x (by linarith)
    exact Or.inr ⟨(tendsto_nhds_unique hat0 hatL).symm, c, hc0, hc⟩

private lemma expr1_eq_div_add_of_flops_le_two
    {e : Expr1} {y : ℝ} (hflops : e.flops ≤ 2) (hy : 0 < y)
    (hpos : (∀ x > 0, 0 ≤ e.eval x) ∨ Tendsto e.eval (𝓝[>] 0) (𝓝 0))
    (hmid : e.eval y = (2 : ℝ)⁻¹)
    (hatTop : Tendsto e.eval atTop (𝓝 1)) :
    e.flops = 2 ∧ ∀ x > 0, e.eval x = x / (x + y) := by
  have ht := twoFlopForm_of_flops_le_two hflops
  have hfl2 : e.flops = 2 := by
    by_contra hne
    rcases oneFlopForm_tendsto_atTop (oneFlopForm_of_flops_le_one (by omega)) hatTop with
      h1 | ⟨h01, _⟩
    · have : (1 : ℝ) = (2 : ℝ)⁻¹ := (h1 y hy).symm.trans hmid
      norm_num at this
    · norm_num at h01
  refine ⟨hfl2, ?_⟩
  rcases ht with ⟨a, b, c, d, hpoly⟩ | ⟨c, hinv⟩ | ⟨a, c, ha, hlaur⟩ |
      ⟨a, b, c, d, hc, hzero, hmob⟩
  · rcases poly3_const_of_tendsto_atTop hpoly hatTop with ⟨rfl, rfl, rfl, rfl⟩
    have : (1 : ℝ) = (2 : ℝ)⁻¹ := by have := (hpoly y hy).symm.trans hmid; simp at this
    norm_num at this
  · have hat0 : Tendsto (fun x : ℝ ↦ c / (x * x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).congr (fun x ↦ sq x))
    have hat1 : Tendsto (fun x : ℝ ↦ c / (x * x)) atTop (𝓝 1) :=
      hatTop.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
                        exact hinv x (by linarith))
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hat0 hat1
    norm_num at h01
  · exact absurd hatTop (not_tendsto_atTop_nhds_of_laurent ha hlaur)
  · have hat_1 : Tendsto (fun x : ℝ ↦ (a * x + b) / (c * x + d)) atTop (𝓝 1) :=
      hatTop.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
                        exact hmob x (by linarith))
    have hac : a = c :=
      (div_eq_one_iff_eq hc).mp (tendsto_nhds_unique (tendsto_atTop_mobius a b c d hc) hat_1)
    subst hac
    rcases hzero with h0 | h0 | h0
    · exact absurd h0 hc
    · subst h0
      have hymob : (a * y + 0) / (a * y + d) = (2 : ℝ)⁻¹ := (hmob y hy).symm.trans hmid
      have hden_ne : a * y + d ≠ 0 := fun h ↦ by rw [h, div_zero] at hymob; norm_num at hymob
      have hd_eq : d = a * y := by have := (div_eq_iff hden_ne).mp hymob; linarith
      subst hd_eq
      intro x hx
      rw [hmob x hx]
      field_simp [hc, (by linarith : x + y ≠ 0)]; ring
    · subst h0
      have hymob : (a * y + b) / (a * y + 0) = (2 : ℝ)⁻¹ := (hmob y hy).symm.trans hmid
      have hb_eq : b = -(a * y / 2) := by
        have := (div_eq_iff (mul_ne_zero hc hy.ne')).mp (by simpa using hymob); linarith
      have heval_eq : ∀ x > 0, e.eval x = 1 - y / (2 * x) := by
        intro x hx; rw [hmob x hx, hb_eq]; field_simp [hc, hx.ne']; ring
      rcases hpos with hnonneg | htend0
      · have hq := hnonneg (y / 4) (by linarith)
        rw [heval_eq (y / 4) (by linarith)] at hq
        have : 1 - y / (2 * (y / 4)) = -1 := by field_simp [hy.ne']; ring
        linarith
      · have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
          continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
        have hp1 : Tendsto (fun x : ℝ ↦ x * e.eval x) (𝓝[>] 0) (𝓝 (0 * 0)) := hid.mul htend0
        rw [mul_zero] at hp1
        have hp2 : Tendsto (fun x : ℝ ↦ x - y / 2) (𝓝[>] 0) (𝓝 (0 - y / 2)) :=
          hid.sub tendsto_const_nhds
        rw [zero_sub] at hp2
        have hp2' : Tendsto (fun x : ℝ ↦ x * e.eval x) (𝓝[>] 0) (𝓝 (-(y / 2))) := by
          refine hp2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          rw [heval_eq x hx]; field_simp [hx.ne']
        have h0eq : (0 : ℝ) = -(y / 2) := tendsto_nhds_unique hp1 hp2'
        linarith

private lemma expr1_eq_div_add_symm_of_flops_le_two
    {e : Expr1} {x : ℝ} (hflops : e.flops ≤ 2) (hx : 0 < x)
    (htend_zero : Tendsto e.eval (𝓝[>] 0) (𝓝 1))
    (hmid : e.eval x = (2 : ℝ)⁻¹)
    (hatTop : Tendsto e.eval atTop (𝓝 0)) :
    e.flops = 2 ∧ ∀ y > 0, e.eval y = x / (x + y) := by
  have ht := twoFlopForm_of_flops_le_two hflops
  have hid : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hfl2 : e.flops = 2 := by
    by_contra hne
    rcases oneFlopForm_tendsto_atTop (oneFlopForm_of_flops_le_one (by omega)) hatTop with
      h0 | ⟨_, c, hc0, hc⟩
    · have : (0 : ℝ) = (2 : ℝ)⁻¹ := (h0 x hx).symm.trans hmid
      norm_num at this
    · have hp1 : Tendsto (fun y : ℝ ↦ y * e.eval y) (𝓝[>] 0) (𝓝 (0 * 1)) := hid.mul htend_zero
      rw [zero_mul] at hp1
      have hp2 : Tendsto (fun y : ℝ ↦ y * e.eval y) (𝓝[>] 0) (𝓝 c) :=
        tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
                                      rw [hc y hy]; field_simp [hy.ne'])
      exact hc0 (tendsto_nhds_unique hp1 hp2).symm
  refine ⟨hfl2, ?_⟩
  rcases ht with ⟨a, b, c, d, hpoly⟩ | ⟨c, hinv⟩ | ⟨a, c, ha, hlaur⟩ |
      ⟨a, b, c, d, hc, _, hmob⟩
  · rcases poly3_const_of_tendsto_atTop hpoly hatTop with ⟨rfl, rfl, rfl, rfl⟩
    have : (0 : ℝ) = (2 : ℝ)⁻¹ := by have := (hpoly x hx).symm.trans hmid; simp at this
    norm_num at this
  · have hc_eq : c = x ^ 2 / 2 := by
      have := (div_eq_iff (mul_ne_zero hx.ne' hx.ne')).mp ((hinv x hx).symm.trans hmid); linarith
    have hp1 : Tendsto (fun y : ℝ ↦ (y * y) * e.eval y) (𝓝[>] 0) (𝓝 ((0 * 0) * 1)) :=
      (hid.mul hid).mul htend_zero
    simp only [mul_zero, zero_mul] at hp1
    have hp2 : Tendsto (fun y : ℝ ↦ (y * y) * e.eval y) (𝓝[>] 0) (𝓝 c) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
                                    rw [hinv y hy]; field_simp [hy.ne'])
    have hc0 : c = 0 := (tendsto_nhds_unique hp1 hp2).symm
    nlinarith [sq_pos_of_pos hx]
  · exact absurd hatTop (not_tendsto_atTop_nhds_of_laurent ha hlaur)
  · have hat_0 : Tendsto (fun y : ℝ ↦ (a * y + b) / (c * y + d)) atTop (𝓝 0) :=
      hatTop.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
                        exact hmob y (by linarith))
    have hac0 : a / c = 0 := tendsto_nhds_unique (tendsto_atTop_mobius a b c d hc) hat_0
    have ha0 : a = 0 := (div_eq_zero_iff.mp hac0).resolve_right hc
    subst ha0
    by_cases hd0 : d = 0
    · subst hd0
      have hxx : (0 * x + b) / (c * x + 0) = (2 : ℝ)⁻¹ := (hmob x hx).symm.trans hmid
      have hbc : b / c = x / 2 := by
        have h1 : b = 2⁻¹ * (c * x) := (div_eq_iff (mul_ne_zero hc hx.ne')).mp (by simpa using hxx)
        rw [h1]; field_simp [hc]
      have hp1 : Tendsto (fun y : ℝ ↦ y * e.eval y) (𝓝[>] 0) (𝓝 (0 * 1)) := hid.mul htend_zero
      rw [zero_mul] at hp1
      have hp2 : Tendsto (fun y : ℝ ↦ y * e.eval y) (𝓝[>] 0) (𝓝 (b / c)) :=
        tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
                                      rw [hmob y hy]; field_simp [hc, hy.ne']; ring)
      have hbc0 : b / c = 0 := (tendsto_nhds_unique hp1 hp2).symm
      linarith
    · have hcont : ContinuousAt (fun y : ℝ ↦ (0 * y + b) / (c * y + d)) 0 :=
        ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
          ((continuousAt_const.mul continuousAt_id).add continuousAt_const) (by simpa using hd0)
      have ht0_bd : Tendsto (fun y : ℝ ↦ (0 * y + b) / (c * y + d)) (𝓝[>] 0) (𝓝 (b / d)) := by
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have ht0_1 : Tendsto (fun y : ℝ ↦ (0 * y + b) / (c * y + d)) (𝓝[>] 0) (𝓝 1) :=
        htend_zero.congr' (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
                              exact hmob y hy)
      have hbd : b = d := (div_eq_one_iff_eq hd0).mp (tendsto_nhds_unique ht0_bd ht0_1)
      subst hbd
      have hxx : (0 * x + b) / (c * x + b) = (2 : ℝ)⁻¹ := (hmob x hx).symm.trans hmid
      have hden_ne : c * x + b ≠ 0 := fun h ↦ by rw [h, div_zero] at hxx; norm_num at hxx
      have hb_eq : b = c * x := by
        have := (div_eq_iff hden_ne).mp (by simpa using hxx); linarith
      subst hb_eq
      intro y hy
      rw [hmob y hy]
      field_simp [hc, (by linarith : x + y ≠ 0)]; ring

end AsymptoticElimination

section MainSimplicityTheorems

/-- Any one-variable expression `e : Expr1` with `e.flops ≤ 1` satisfying criterion (4)
(`e.eval x → 1` as `x → ∞`) must evaluate identically to `1` on `(0, ∞)`. -/
theorem eval_eq_one_of_flops_le_one_of_tendsto_atTop {e : Expr1} (hflops : e.flops ≤ 1)
    (hatTop : Tendsto e.eval atTop (𝓝 1)) :
    ∀ x > 0, e.eval x = 1 := by
  rcases oneFlopForm_tendsto_atTop (oneFlopForm_of_flops_le_one hflops) hatTop with h1 | ⟨h01, _⟩
  · exact h1
  · norm_num at h01

/-- Any `≤ 2`-flop one-variable expression without division that tends to `1` as `x → ∞` is
identically `1` on `(0, ∞)`. -/
theorem eval_eq_one_of_not_hasDiv_of_flops_le_two_1 {e : Expr1} (hflops : e.flops ≤ 2)
    (hdiv : e.hasDiv = false) (hatTop : Tendsto e.eval atTop (𝓝 1)) :
    ∀ x > 0, e.eval x = 1 := by
  rcases poly3_of_noDiv_flops_le_two hflops hdiv with ⟨a, b, c, d, hpoly⟩
  rcases poly3_const_of_tendsto_atTop hpoly hatTop with ⟨rfl, rfl, rfl, rfl⟩
  intro x hx; rw [hpoly x hx]; ring

/-- Section 3.5 impossibility: no one-variable expression `Expr1` with at most `1` flop satisfies
the one-variable simplicity criteria. -/
theorem not_satisfiesSimplicityCriteria1_of_flops_le_one {e : Expr1} (hflops : e.flops ≤ 1) :
    ¬ SatisfiesSimplicityCriteria1 e.eval := by
  intro hsat
  rw [satisfiesSimplicityCriteria1_iff] at hsat
  have h1 := eval_eq_one_of_flops_le_one_of_tendsto_atTop hflops hsat.2.2.2 1 one_pos
  linarith [hsat.2.1]

/-- Section 3.5 uniqueness: any `Expr1` with at most `2` flops satisfying the one-variable
simplicity criteria uses `2` flops and equals `x ↦ x / (1 + x)` on `(0, ∞)`. -/
theorem eval_eq_div_one_add_of_flops_le_two {e : Expr1} (hflops : e.flops ≤ 2)
    (hsat : SatisfiesSimplicityCriteria1 e.eval) :
    e.flops = 2 ∧ ∀ x > 0, e.eval x = x / (1 + x) := by
  rw [satisfiesSimplicityCriteria1_iff] at hsat
  have hcore := expr1_eq_div_add_of_flops_le_two hflops one_pos
    (Or.inl fun x hx ↦ (hsat.1 x hx).1) hsat.2.1 hsat.2.2.2
  exact ⟨hcore.1, fun x hx ↦ by rw [hcore.2 x hx, add_comm]⟩

/-- Evaluating any optimal `≤ 2`-flop `Expr1` at `x / y` recovers `btProb ![x, y] 0 1`. -/
theorem eval_div_eq_btProb_of_flops_le_two {e : Expr1} (hflops : e.flops ≤ 2)
    (hsat : SatisfiesSimplicityCriteria1 e.eval) :
    ∀ x > 0, ∀ y > 0, e.eval (x / y) = btProb ![x, y] 0 1 := by
  have heq := (eval_eq_div_one_add_of_flops_le_two hflops hsat).2
  intro x hx y hy
  rw [heq (x / y) (div_pos hx hy), ← btExpr1_eval, btExpr1_eval_div_eq_btProb hx hy]

/-- Any two-variable expression `e : Expr2` with `e.flops ≤ 1` satisfying criterion (5)
(`e.eval x y → 1` as `x → ∞`) must evaluate identically to `1` on `(0, ∞) × (0, ∞)`. -/
theorem eval_eq_one_of_flops_le_one_of_crit_five {e : Expr2} (hflops : e.flops ≤ 1)
    (h5 : ∀ y > 0, Tendsto (fun x ↦ e.eval x y) atTop (𝓝 1)) :
    ∀ x > 0, ∀ y > 0, e.eval x y = 1 := by
  intro x hx y hy
  have ht : Tendsto (e.substY y).eval atTop (𝓝 1) :=
    (h5 y hy).congr (fun z ↦ (Expr2.eval_substY y e z).symm)
  have h := eval_eq_one_of_flops_le_one_of_tendsto_atTop
    (e := e.substY y) (by simpa using hflops) ht x hx
  rwa [Expr2.eval_substY] at h

/-- Any `≤ 2`-flop two-variable expression without division that satisfies criterion (5) is
identically `1` on `(0, ∞) × (0, ∞)`. -/
theorem eval_eq_one_of_not_hasDiv_of_flops_le_two_2 {e : Expr2} (hflops : e.flops ≤ 2)
    (hdiv : e.hasDiv = false) (h5 : ∀ y > 0, Tendsto (fun x ↦ e.eval x y) atTop (𝓝 1)) :
    ∀ x > 0, ∀ y > 0, e.eval x y = 1 := by
  intro x hx y hy
  have ht : Tendsto (e.substY y).eval atTop (𝓝 1) :=
    (h5 y hy).congr (fun z ↦ (Expr2.eval_substY y e z).symm)
  have h := eval_eq_one_of_not_hasDiv_of_flops_le_two_1
    (e := e.substY y) (by simpa using hflops) (by simpa using hdiv) ht x hx
  rwa [Expr2.eval_substY] at h

/-- Section 3.4 impossibility: no two-variable expression `Expr2` with at most `1` flop
satisfies the six two-variable simplicity criteria. -/
theorem not_satisfiesSimplicityCriteria2_of_flops_le_one {e : Expr2} (hflops : e.flops ≤ 1) :
    ¬ SatisfiesSimplicityCriteria2 e.eval := by
  intro hsat
  rw [satisfiesSimplicityCriteria2_iff] at hsat
  have h1 := eval_eq_one_of_flops_le_one_of_crit_five hflops hsat.2.2.2.2.1 1 one_pos 1 one_pos
  linarith [hsat.2.1 1 one_pos]

/-- Subset uniqueness (criteria 1, 2, 5): range `[0, 1]`, diagonal `2⁻¹`, and `x → ∞` limit `1`
already force `e.flops = 2` and `e.eval x y = x / (x + y)` on `(0, ∞) × (0, ∞)`. -/
theorem eval_eq_bt_of_flops_le_two_of_crit_one_two_five {e : Expr2} (hflops : e.flops ≤ 2)
    (h1 : ∀ x > 0, ∀ y > 0, e.eval x y ∈ Set.Icc (0 : ℝ) 1)
    (h2 : ∀ x > 0, e.eval x x = (2 : ℝ)⁻¹)
    (h5 : ∀ y > 0, Tendsto (fun x ↦ e.eval x y) atTop (𝓝 1)) :
    e.flops = 2 ∧ ∀ x > 0, ∀ y > 0, e.eval x y = x / (x + y) := by
  have hy_res : ∀ y > 0, e.flops = 2 ∧ ∀ x > 0, e.eval x y = x / (x + y) := by
    intro y hy
    have hty : Tendsto (e.substY y).eval atTop (𝓝 1) :=
      (h5 y hy).congr (fun z ↦ (Expr2.eval_substY y e z).symm)
    have hr := expr1_eq_div_add_of_flops_le_two (e := e.substY y)
      (by simpa using hflops) hy (Or.inl fun z hz ↦ by simpa using (h1 z hz y hy).1)
      (by simpa using h2 y hy) hty
    exact ⟨by simpa using hr.1, fun x hx ↦ by simpa using hr.2 x hx⟩
  exact ⟨(hy_res 1 one_pos).1, fun x hx y hy ↦ (hy_res y hy).2 x hx⟩

/-- Subset uniqueness (criteria 2, 3, 5): diagonal `2⁻¹`, `x → 0⁺` limit `0`, and `x → ∞`
limit `1` already force `e.flops = 2` and `e.eval x y = x / (x + y)` on `(0, ∞) × (0, ∞)`. -/
theorem eval_eq_bt_of_flops_le_two_of_crit_two_three_five {e : Expr2} (hflops : e.flops ≤ 2)
    (h2 : ∀ x > 0, e.eval x x = (2 : ℝ)⁻¹)
    (h3 : ∀ y > 0, Tendsto (fun x ↦ e.eval x y) (𝓝[>] 0) (𝓝 0))
    (h5 : ∀ y > 0, Tendsto (fun x ↦ e.eval x y) atTop (𝓝 1)) :
    e.flops = 2 ∧ ∀ x > 0, ∀ y > 0, e.eval x y = x / (x + y) := by
  have hy_res : ∀ y > 0, e.flops = 2 ∧ ∀ x > 0, e.eval x y = x / (x + y) := by
    intro y hy
    have ht3y : Tendsto (e.substY y).eval (𝓝[>] 0) (𝓝 0) :=
      (h3 y hy).congr (fun z ↦ (Expr2.eval_substY y e z).symm)
    have ht5y : Tendsto (e.substY y).eval atTop (𝓝 1) :=
      (h5 y hy).congr (fun z ↦ (Expr2.eval_substY y e z).symm)
    have hr := expr1_eq_div_add_of_flops_le_two (e := e.substY y)
      (by simpa using hflops) hy (Or.inr ht3y) (by simpa using h2 y hy) ht5y
    exact ⟨by simpa using hr.1, fun x hx ↦ by simpa using hr.2 x hx⟩
  exact ⟨(hy_res 1 one_pos).1, fun x hx y hy ↦ (hy_res y hy).2 x hx⟩

/-- Subset uniqueness (criteria 2, 4, 6): diagonal `2⁻¹`, `y → 0⁺` limit `1`, and `y → ∞`
limit `0` already force `e.flops = 2` and `e.eval x y = x / (x + y)` on `(0, ∞) × (0, ∞)`. -/
theorem eval_eq_bt_of_flops_le_two_of_crit_two_four_six {e : Expr2} (hflops : e.flops ≤ 2)
    (h2 : ∀ x > 0, e.eval x x = (2 : ℝ)⁻¹)
    (h4 : ∀ x > 0, Tendsto (fun y ↦ e.eval x y) (𝓝[>] 0) (𝓝 1))
    (h6 : ∀ x > 0, Tendsto (fun y ↦ e.eval x y) atTop (𝓝 0)) :
    e.flops = 2 ∧ ∀ x > 0, ∀ y > 0, e.eval x y = x / (x + y) := by
  have hx_res : ∀ x > 0, e.flops = 2 ∧ ∀ y > 0, e.eval x y = x / (x + y) := by
    intro x hx
    have ht4x : Tendsto (e.substX x).eval (𝓝[>] 0) (𝓝 1) :=
      (h4 x hx).congr (fun z ↦ (Expr2.eval_substX x e z).symm)
    have ht6x : Tendsto (e.substX x).eval atTop (𝓝 0) :=
      (h6 x hx).congr (fun z ↦ (Expr2.eval_substX x e z).symm)
    have hr := expr1_eq_div_add_symm_of_flops_le_two (e := e.substX x)
      (by simpa using hflops) hx ht4x (by simpa using h2 x hx) ht6x
    exact ⟨by simpa using hr.1, fun y hy ↦ by simpa using hr.2 y hy⟩
  exact ⟨(hx_res 1 one_pos).1, fun x hx y hy ↦ (hx_res x hx).2 y hy⟩

/-- Subset uniqueness without criterion (4): criteria (1), (2), (3), (5), and (6) already force
`e.flops = 2` and `e.eval x y = x / (x + y)` on `(0, ∞) × (0, ∞)`. -/
theorem eval_eq_bt_of_flops_le_two_without_four {e : Expr2} (hflops : e.flops ≤ 2)
    (hsat :
      (∀ x > 0, ∀ y > 0, e.eval x y ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x > 0, e.eval x x = (2 : ℝ)⁻¹) ∧
        (∀ y > 0, Tendsto (fun x ↦ e.eval x y) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ y > 0, Tendsto (fun x ↦ e.eval x y) atTop (𝓝 1)) ∧
        (∀ x > 0, Tendsto (fun y ↦ e.eval x y) atTop (𝓝 0))) :
    e.flops = 2 ∧ ∀ x > 0, ∀ y > 0, e.eval x y = x / (x + y) :=
  eval_eq_bt_of_flops_le_two_of_crit_one_two_five hflops hsat.1 hsat.2.1 hsat.2.2.2.1


/-- Section 3.4 uniqueness: any two-variable expression `Expr2` with at most `2` flops
satisfying the six simplicity criteria uses `2` flops and equals `x / (x + y)` on
`(0, ∞) × (0, ∞)`. -/
theorem eval_eq_bt_of_flops_le_two {e : Expr2} (hflops : e.flops ≤ 2)
    (hsat : SatisfiesSimplicityCriteria2 e.eval) :
    e.flops = 2 ∧ ∀ x > 0, ∀ y > 0, e.eval x y = x / (x + y) := by
  rw [satisfiesSimplicityCriteria2_iff] at hsat
  exact eval_eq_bt_of_flops_le_two_of_crit_one_two_five hflops hsat.1 hsat.2.1 hsat.2.2.2.2.1

/-- Any optimal `≤ 2`-flop two-variable expression evaluates on `(0, ∞) × (0, ∞)` to the
Bradley–Terry pairwise choice probability `btProb ![x, y] 0 1`. -/
theorem eval_eq_btProb_of_flops_le_two {e : Expr2} (hflops : e.flops ≤ 2)
    (hsat : SatisfiesSimplicityCriteria2 e.eval) :
    ∀ x > 0, ∀ y > 0, e.eval x y = btProb ![x, y] 0 1 := by
  have heq := (eval_eq_bt_of_flops_le_two hflops hsat).2
  intro x hx y hy
  rw [heq x hx y hy, btProb_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

end MainSimplicityTheorems

end Papers.arxiv_2312_13619
