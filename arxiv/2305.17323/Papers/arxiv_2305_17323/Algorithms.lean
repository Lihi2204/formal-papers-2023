/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Danlin Li, "Some
   primal-dual theory for subgradient methods for strongly convex optimization",
   arXiv:2305.17323, https://arxiv.org/abs/2305.17323, DOI:
   https://doi.org/10.1007/s10107-025-02201-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.QuadraticAggregation

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Strong

/-!
# Switching Proximal Subgradient and Lagrangian Dual Averaging (`arXiv:2305.17323`)

Formalizes switching primal proximal subgradient (`eq:super-primal-method`), linearized quadratic
dual models (`lem:Mk-minimization`), dual averaging (`eq:super-dual-method`), relaxed objective
`h_y`, and switching residuals `δ_k` in Grimmer–Li (*Some Primal-Dual Theory for Subgradient
Methods for Strongly Convex Optimization*).

## Main declarations
- **Switching rule**: `IsConstraintsFeasible`, `IsSwitchingMap`, `defaultSwitch`.
- **Primal (`eq:super-primal-method`)**: `proximalMap_zero_fun`, `primalStep`, `primalIter`,
  `primalSubgrad`, `eq_proximalMap_iff_mem_subdifferential`,
  `eq_proximalMap_toNNReal_iff_mem_subdifferential`, `eq_proximalMap_toNNReal_iff_isMinOn`
  (`eq:proximal-equivalence`).
- **Dual (`lem:Mk-minimization`, `eq:super-dual-method`)**: `standard_quadratic_isMinOn_iff`,
  `standard_quadratic_eq`, `sum_quadAnchor_eq`, `dualComponentModel`, `dualFunModel`,
  `dualLinearizedRegModel`, `dualQuadModel`, `dualRegTerm`, `dualModel`, `dualRealModel`,
  `dualStep`, `dualState`, `dualIter`, `dualRegSubgrad`, `dualSubgrad`,
  `dualIter_succ_eq_formula`, `dualIter_succ_mem_argmin`, `quadAnchor` minimizations.
- **Problem basics & residuals**: `strongConvexOn_add_inner_add_sq_le_of_mem_subdifferential`,
  `IsConstrainedOpt`, `relaxedObj`, `relaxedObj_coe_le`, `switchGap`,
  `switchGap_nonneg_of_opt`, `le_switchGap_of_opt`.
- **Witnesses**: `exists_isSwitchingMap_and_not_isSwitchingMap`,
  `exists_primalIter_eq_dualIter_witness`, `exists_not_bddBelow_dualFunModel_of_zero_curv`.

## Source correspondence
Sections 1–2 of `super-results.tex` (`(eq:super-problem)`,
`(eq:proximal-equivalence)`, `(eq:super-primal-method)`, `(eq:super-dual-method)`,
`lem:Mk-minimization`, `lem:standard-quadratic`, `lem:quad-calc`, `(eq:dual-iterates-formula)`,
`(eq:delta_k-definition)`).

## Formalization notes
None.
-/

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace
namespace Papers.arxiv_2305_17323

open Optimization

/-! ### 1. Constraint feasibility and switching rule -/
section SwitchingRule
variable {m : ℕ} {H : Type*}

/-- Feasibility of `x : H` for all `m` constraints `f j.succ x ≤ 0` (`0` indexes objective). -/
def IsConstraintsFeasible (f : Fin (m + 1) → H → ℝ) (x : H) : Prop := ∀ j : Fin m, f j.succ x ≤ 0

/-- Definitional unfolding of `IsConstraintsFeasible`. -/
theorem isConstraintsFeasible_def (f : Fin (m + 1) → H → ℝ) (x : H) :
    IsConstraintsFeasible f x = (∀ j : Fin m, f j.succ x ≤ 0) := rfl

/-- Characterization of `IsConstraintsFeasible` over nonzero indices. -/
@[simp, grind =] theorem isConstraintsFeasible_iff {f : Fin (m + 1) → H → ℝ} {x : H} :
    IsConstraintsFeasible f x ↔ ∀ i : Fin (m + 1), i ≠ 0 → f i x ≤ 0 :=
  ⟨fun h i hi ↦ by obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi; exact h j,
    fun h j ↦ h j.succ (Fin.succ_ne_zero j)⟩

/-- Unconstrained problems (`m = 0`) are vacuously feasible at every point. -/
theorem isConstraintsFeasible_zero (f : Fin 1 → H → ℝ) (x : H) :
    IsConstraintsFeasible f x := fun j ↦ j.elim0

/-- A valid switching rule `s : H → Fin (m + 1)` certifies feasibility via `s x = 0` and selects
a strictly violated constraint `0 < f (s x) x` otherwise. -/
def IsSwitchingMap (f : Fin (m + 1) → H → ℝ) (s : H → Fin (m + 1)) : Prop :=
  (∀ x, s x = 0 ↔ IsConstraintsFeasible f x) ∧ (∀ x, s x ≠ 0 → 0 < f (s x) x)

/-- Definitional unfolding of `IsSwitchingMap`. -/
theorem isSwitchingMap_def (f : Fin (m + 1) → H → ℝ) (s : H → Fin (m + 1)) : IsSwitchingMap f s =
    ((∀ x, s x = 0 ↔ IsConstraintsFeasible f x) ∧ (∀ x, s x ≠ 0 → 0 < f (s x) x)) := rfl

/-- Logical characterization of `IsSwitchingMap`. -/
@[simp, grind =] theorem isSwitchingMap_iff {f : Fin (m + 1) → H → ℝ} {s : H → Fin (m + 1)} :
    IsSwitchingMap f s ↔
      (∀ x, s x = 0 ↔ IsConstraintsFeasible f x) ∧ (∀ x, s x ≠ 0 → 0 < f (s x) x) := Iff.rfl

/-- Under `IsSwitchingMap f s`, `s x = 0` iff `x` satisfies all constraints. -/
theorem IsSwitchingMap.eq_zero_iff {f : Fin (m + 1) → H → ℝ} {s : H → Fin (m + 1)}
    (hs : IsSwitchingMap f s) (x : H) : s x = 0 ↔ IsConstraintsFeasible f x := hs.1 x

/-- Under `IsSwitchingMap f s`, `s x ≠ 0` implies `0 < f (s x) x`. -/
theorem IsSwitchingMap.apply_pos_of_ne_zero {f : Fin (m + 1) → H → ℝ} {s : H → Fin (m + 1)}
    (hs : IsSwitchingMap f s) {x : H} (hx : s x ≠ 0) : 0 < f (s x) x := hs.2 x hx

/-- Under `IsSwitchingMap f s`, `s x ≠ 0` iff `x` violates at least one constraint. -/
theorem IsSwitchingMap.ne_zero_iff {f : Fin (m + 1) → H → ℝ} {s : H → Fin (m + 1)}
    (hs : IsSwitchingMap f s) (x : H) :
    s x ≠ 0 ↔ ¬ IsConstraintsFeasible f x := (hs.eq_zero_iff x).not

/-- For unconstrained problems (`m = 0`), every `s : H → Fin 1` is a valid switching map. -/
theorem isSwitchingMap_zero (f : Fin 1 → H → ℝ) (s : H → Fin 1) : IsSwitchingMap f s :=
  ⟨fun x ↦ by simp [Fin.eq_zero (s x)], fun x hx ↦ False.elim (hx (Fin.eq_zero (s x)))⟩

/-- Canonical deterministic switching rule using `Fin.find` on `0 < f j.succ x`. -/
def defaultSwitch (f : Fin (m + 1) → H → ℝ) (x : H) : Fin (m + 1) :=
  @dite (Fin (m + 1)) (∃ j : Fin m, 0 < f j.succ x) (Classical.propDecidable _)
    (fun h ↦ (@Fin.find m (fun j : Fin m ↦ 0 < f j.succ x) (Classical.decPred _) h).succ)
    (fun _ ↦ 0)

/-- Definitional unfolding of `defaultSwitch`. -/
theorem defaultSwitch_def (f : Fin (m + 1) → H → ℝ) (x : H) : defaultSwitch f x =
    @dite (Fin (m + 1)) (∃ j : Fin m, 0 < f j.succ x) (Classical.propDecidable _)
      (fun h ↦ (@Fin.find m (fun j : Fin m ↦ 0 < f j.succ x) (Classical.decPred _) h).succ)
      (fun _ ↦ 0) := rfl

/-- `defaultSwitch f x = 0` iff `x` satisfies all constraints. -/
@[simp, grind =] theorem defaultSwitch_eq_zero_iff (f : Fin (m + 1) → H → ℝ) (x : H) :
    defaultSwitch f x = 0 ↔ IsConstraintsFeasible f x := by
  classical
  rw [defaultSwitch_def]; by_cases h : ∃ j : Fin m, 0 < f j.succ x
  · simp only [h, ↓reduceDIte, Fin.succ_ne_zero, false_iff, isConstraintsFeasible_def]
    push Not; exact h
  · simp only [h, ↓reduceDIte, true_iff, isConstraintsFeasible_def]
    exact fun j ↦ by by_contra! hgt; exact h ⟨j, hgt⟩

/-- The canonical switching rule `defaultSwitch f` satisfies `IsSwitchingMap f`. -/
theorem isSwitchingMap_defaultSwitch (f : Fin (m + 1) → H → ℝ) :
    IsSwitchingMap f (defaultSwitch f) := by
  refine ⟨defaultSwitch_eq_zero_iff f, fun x hx ↦ ?_⟩
  classical
  rw [defaultSwitch_def] at hx ⊢; by_cases h : ∃ j : Fin m, 0 < f j.succ x
  · simp only [h, ↓reduceDIte]; exact Fin.find_spec h
  · simp [h] at hx
end SwitchingRule

/-! ### 2. Primal switching proximal subgradient method and proximal optimality -/
section PrimalMethod

/-- The proximal operator of the zero regularizer `0 : H → EReal` is the identity map. -/
theorem proximalMap_zero_fun {H : Type*} [NormedAddCommGroup H] (τ : ℝ≥0) (x : H) :
    TauCeti.proximalMap (0 : H → EReal) τ x = x := by
  have hmem : TauCeti.moreauYosidaResolvent (0 : H → EReal) τ x = {x} := by
    ext y; rw [TauCeti.mem_moreauYosidaResolvent_iff]; simp only [Pi.zero_apply, zero_add,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hy ↦ by subst hy; exact ⟨edist_ne_top _ _, fun _ _ ↦ by
      simpa using EReal.coe_ennreal_nonneg _⟩⟩
    have hx := h x (edist_ne_top x x)
    rw [edist_self, zero_pow two_ne_zero, ENNReal.zero_div, EReal.coe_ennreal_le_coe_ennreal_iff,
      le_zero_iff, ENNReal.div_eq_zero_iff] at hx
    rcases hx with hsq | htop
    · rw [sq, mul_eq_zero, or_self, edist_eq_zero] at hsq; exact hsq.symm
    · exact False.elim (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top htop)
  have hp := TauCeti.proximalMap_mem_of_nonempty (hmem ▸ Set.singleton_nonempty x)
  rwa [hmem, Set.mem_singleton_iff] at hp

section PrimalDefs

variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (r : H → EReal) (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1))

/-- One step of the switching proximal subgradient method `(eq:super-primal-method)`. -/
def primalStep (α : ℝ) (x : H) (ξ : Ω) : H := if s x = 0 then
  TauCeti.proximalMap r (Real.toNNReal α) (x - α • g 0 x ξ) else x - α • g (s x) x ξ

/-- Definitional unfolding of `primalStep`. -/
theorem primalStep_def (α : ℝ) (x : H) (ξ : Ω) : primalStep r g s α x ξ = if s x = 0 then
    TauCeti.proximalMap r (Real.toNNReal α) (x - α • g 0 x ξ) else x - α • g (s x) x ξ := rfl

/-- Evaluation of `primalStep` at a feasible switch `s x = 0`. -/
theorem primalStep_of_eq_zero {r : H → EReal} {g : Fin (m + 1) → H → Ω → H}
    {s : H → Fin (m + 1)} {α : ℝ} {x : H} (hx : s x = 0) (ξ : Ω) : primalStep r g s α x ξ =
      TauCeti.proximalMap r (Real.toNNReal α) (x - α • g 0 x ξ) := by simp [primalStep_def, hx]

/-- Evaluation of `primalStep` at an infeasible switch `s x ≠ 0`. -/
theorem primalStep_of_ne_zero {r : H → EReal} {g : Fin (m + 1) → H → Ω → H}
    {s : H → Fin (m + 1)} {α : ℝ} {x : H} (hx : s x ≠ 0) (ξ : Ω) :
    primalStep r g s α x ξ = x - α • g (s x) x ξ := by simp [primalStep_def, hx]

/-- Without regularization (`r = 0`), `primalStep` reduces to `x - α • g (s x) x ξ`. -/
@[simp, grind =] theorem primalStep_zero_reg (α : ℝ) (x : H) (ξ : Ω) :
    primalStep (0 : H → EReal) g s α x ξ = x - α • g (s x) x ξ := by
  by_cases hx : s x = 0 <;> simp [primalStep_def, hx, proximalMap_zero_fun]

/-- When `m = 0`, `primalStep` always takes the proximal objective step. -/
@[simp, grind =] theorem primalStep_unconstrained (r : H → EReal) (g : Fin 1 → H → Ω → H)
    (s : H → Fin 1) (α : ℝ) (x : H) (ξ : Ω) : primalStep r g s α x ξ =
      TauCeti.proximalMap r (Real.toNNReal α) (x - α • g 0 x ξ) := by
  simp [primalStep_def, Fin.eq_zero (s x)]

/-- Iterate sequence `{x_k}` of the primal method `(eq:super-primal-method)`. -/
def primalIter (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) : ℕ → H
  | 0 => x₀
  | k + 1 => primalStep r g s (α k) (primalIter α x₀ ξ k) (ξ k)

/-- Definitional unfolding of `primalIter`. -/
theorem primalIter_def (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) (k : ℕ) : primalIter r g s α x₀ ξ k =
    Nat.casesOn k x₀ (fun j ↦ primalStep r g s (α j) (primalIter r g s α x₀ ξ j) (ξ j)) := by
  cases k <;> rfl

/-- Initial iterate of `primalIter`. -/
@[simp, grind =] theorem primalIter_zero (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) :
    primalIter r g s α x₀ ξ 0 = x₀ := rfl

/-- Step recurrence of `primalIter`. -/
@[simp, grind =] theorem primalIter_succ (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) (k : ℕ) :
    primalIter r g s α x₀ ξ (k + 1) =
      primalStep r g s (α k) (primalIter r g s α x₀ ξ k) (ξ k) := rfl

/-- Effective primal step direction `ḡ_k` at step `k`. -/
def primalSubgrad (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) (k : ℕ) : H :=
  let xk := primalIter r g s α x₀ ξ k
  if s xk = 0 then (α k)⁻¹ • (xk - primalIter r g s α x₀ ξ (k + 1)) else g (s xk) xk (ξ k)

/-- Definitional unfolding of `primalSubgrad`. -/
theorem primalSubgrad_def (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) (k : ℕ) : primalSubgrad r g s α x₀ ξ k =
    let xk := primalIter r g s α x₀ ξ k
    if s xk = 0 then (α k)⁻¹ • (xk - primalIter r g s α x₀ ξ (k + 1)) else g (s xk) xk (ξ k) := rfl

/-- Evaluation of `primalSubgrad` when `s (x_k) = 0`. -/
theorem primalSubgrad_of_eq_zero {r : H → EReal} {g : Fin (m + 1) → H → Ω → H}
    {s : H → Fin (m + 1)} {α : ℕ → ℝ} {x₀ : H} {ξ : ℕ → Ω} {k : ℕ}
    (hk : s (primalIter r g s α x₀ ξ k) = 0) : primalSubgrad r g s α x₀ ξ k =
      (α k)⁻¹ • (primalIter r g s α x₀ ξ k - primalIter r g s α x₀ ξ (k + 1)) := by
  simp [primalSubgrad_def, hk]

/-- Evaluation of `primalSubgrad` when `s (x_k) ≠ 0`. -/
theorem primalSubgrad_of_ne_zero {r : H → EReal} {g : Fin (m + 1) → H → Ω → H}
    {s : H → Fin (m + 1)} {α : ℕ → ℝ} {x₀ : H} {ξ : ℕ → Ω} {k : ℕ}
    (hk : s (primalIter r g s α x₀ ξ k) ≠ 0) : primalSubgrad r g s α x₀ ξ k =
      g (s (primalIter r g s α x₀ ξ k)) (primalIter r g s α x₀ ξ k) (ξ k) := by
  simp [primalSubgrad_def, hk]

/-- For `r = 0` and `α k ≠ 0`, `primalSubgrad` reduces to `g (s (x_k)) (x_k) (ξ k)`. -/
theorem primalSubgrad_zero_reg (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ} (hα : α k ≠ 0) :
    primalSubgrad (0 : H → EReal) g s α x₀ ξ k = g (s (primalIter (0 : H → EReal) g s α x₀ ξ k))
      (primalIter (0 : H → EReal) g s α x₀ ξ k) (ξ k) := by
  by_cases hk : s (primalIter (0 : H → EReal) g s α x₀ ξ k) = 0
  · rw [primalSubgrad_of_eq_zero hk, primalIter_succ, primalStep_zero_reg, hk, sub_sub_cancel,
      smul_smul, inv_mul_cancel₀ hα, one_smul]
  · exact primalSubgrad_of_ne_zero hk

/-- Uniform primal step identity `x_{k+1} = x_k - α_k • ḡ_k` whenever `0 < α k`. -/
theorem primalIter_succ_eq_sub_smul_primalSubgrad (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hα : 0 < α k) : primalIter r g s α x₀ ξ (k + 1) =
      primalIter r g s α x₀ ξ k - α k • primalSubgrad r g s α x₀ ξ k := by
  by_cases hk : s (primalIter r g s α x₀ ξ k) = 0
  · rw [primalSubgrad_of_eq_zero hk, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]; abel
  · rw [primalSubgrad_of_ne_zero hk, primalIter_succ, primalStep_of_ne_zero hk]

/-- Telescoping closed form `x_k = x₀ - ∑ t < k, α_t • ḡ_t` whenever `∀ t < k, 0 < α t`. -/
theorem primalIter_eq_sub_sum_smul (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hα : ∀ t < k, 0 < α t) : primalIter r g s α x₀ ξ k =
      x₀ - ∑ t ∈ Finset.range k, α t • primalSubgrad r g s α x₀ ξ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [primalIter_succ_eq_sub_smul_primalSubgrad r g s α x₀ ξ (hα k (Nat.lt_succ_self k)),
      ih fun t ht ↦ hα t (Nat.lt_succ_of_lt ht), Finset.sum_range_succ]; abel

/-- Displacement telescoping form `x_k - x₀ = -∑ t < k, α_t • ḡ_t` when `∀ t < k, 0 < α t`. -/
theorem primalIter_sub_eq_neg_sum_smul (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hα : ∀ t < k, 0 < α t) : primalIter r g s α x₀ ξ k - x₀ =
      -∑ t ∈ Finset.range k, α t • primalSubgrad r g s α x₀ ξ t := by
  rw [primalIter_eq_sub_sum_smul r g s α x₀ ξ hα]; abel
end PrimalDefs

section HilbertProximal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Proximal subdifferential equivalence** `(eq:proximal-equivalence)`:
`p = proximalMap r τ x ↔ τ⁻¹ • (x - p) ∈ ∂r(p)` for `0 < τ`. -/
theorem eq_proximalMap_iff_mem_subdifferential {r : H → EReal} (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r)
    {τ : ℝ≥0} (hτ : 0 < τ) {x p : H} : p = TauCeti.proximalMap r τ x ↔
      ((τ : ℝ)⁻¹ • (x - p)) ∈ TauCeti.subdifferential (innerₗ H) r p :=
  (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hr hconv hlsc hτ).trans
    (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hr hconv hτ)

/-- Real-stepsize proximal subdifferential equivalence for `0 < α`. -/
theorem eq_proximalMap_toNNReal_iff_mem_subdifferential {r : H → EReal} (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r)
    {α : ℝ} (hα : 0 < α) {x p : H} : p = TauCeti.proximalMap r (Real.toNNReal α) x ↔
      (α⁻¹ • (x - p)) ∈ TauCeti.subdifferential (innerₗ H) r p := by
  simpa [Real.coe_toNNReal α hα.le] using
    eq_proximalMap_iff_mem_subdifferential hr hconv hlsc (Real.toNNReal_pos.2 hα) (x := x) (p := p)

/-- **Proximal operator `argmin` characterization** (`super-results.tex:13`): for `0 < α`,
`p = proximalMap r (Real.toNNReal α) x` iff `r p ≠ ⊥` and `p` globally minimizes
`z ↦ r z + ‖z - x‖ ^ 2 / (2 * α)`. -/
theorem eq_proximalMap_toNNReal_iff_isMinOn {r : H → EReal} (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r)
    {α : ℝ} (hα : 0 < α) {x p : H} :
    p = TauCeti.proximalMap r (Real.toNNReal α) x ↔
      r p ≠ ⊥ ∧ IsMinOn (fun z ↦ r z + ((‖z - x‖ ^ 2 / (2 * α) : ℝ) : EReal)) Set.univ p := by
  have hτ : 0 < Real.toNNReal α := Real.toNNReal_pos.2 hα
  have hpen : ∀ w : H,
      ((edist x w ^ 2 / (2 * (Real.toNNReal α : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
        ((‖w - x‖ ^ 2 / (2 * α) : ℝ) : EReal) := fun w ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x w, dist_eq_norm, norm_sub_rev,
      Real.coe_toNNReal α hα.le]
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hr hconv hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff, isMinOn_univ_iff]
  simp only [edist_ne_top, ne_eq, not_false_eq_true, forall_const, true_and, hpen, hr.ne_bot]

/-- Fixed-point identity: `n_y ∈ ∂r(y)` and `0 < α` imply `prox_{α, r}(y + α • n_y) = y`. -/
theorem proximalMap_fixedPoint_of_mem_subdifferential {r : H → EReal} (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r)
    {α : ℝ} (hα : 0 < α) {y n_y : H} (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y) :
    TauCeti.proximalMap r (Real.toNNReal α) (y + α • n_y) = y := by
  refine ((eq_proximalMap_toNNReal_iff_mem_subdifferential hr hconv hlsc hα).2 ?_).symm
  simpa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hα.ne'] using hn

/-- Fixed-point equivalence: `prox_{α, r}(y + α • n_y) = y ↔ n_y ∈ ∂r(y)` for `0 < α`. -/
theorem proximalMap_fixedPoint_iff_mem_subdifferential {r : H → EReal} (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r)
    {α : ℝ} (hα : 0 < α) (y n_y : H) : TauCeti.proximalMap r (Real.toNNReal α) (y + α • n_y) = y ↔
      n_y ∈ TauCeti.subdifferential (innerₗ H) r y := by
  rw [eq_comm, eq_proximalMap_toNNReal_iff_mem_subdifferential hr hconv hlsc hα]
  simp [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hα.ne']

/-- When `s (x_k) = 0` and `0 < α k`, `ḡ_k - g_0(x_k; ξ_k) ∈ ∂r(x_{k+1})`. -/
theorem primalSubgrad_sub_mem_subdifferential {m : ℕ} {Ω : Type*} {r : H → EReal}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1))
    (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ} (hα : 0 < α k)
    (hk : s (primalIter r g s α x₀ ξ k) = 0) :
    primalSubgrad r g s α x₀ ξ k - g 0 (primalIter r g s α x₀ ξ k) (ξ k) ∈
      TauCeti.subdifferential (innerₗ H) r (primalIter r g s α x₀ ξ (k + 1)) := by
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential hr hconv hlsc
    (Real.toNNReal_pos.2 hα) (primalIter r g s α x₀ ξ k -
      α k • g 0 (primalIter r g s α x₀ ξ k) (ξ k))
  rw [← show primalIter r g s α x₀ ξ (k + 1) = TauCeti.proximalMap r (Real.toNNReal (α k))
      (primalIter r g s α x₀ ξ k - α k • g 0 (primalIter r g s α x₀ ξ k) (ξ k)) by
        rw [primalIter_succ, primalStep_of_eq_zero hk], Real.coe_toNNReal (α k) hα.le] at hmem
  rwa [show (α k)⁻¹ • (primalIter r g s α x₀ ξ k - α k • g 0 (primalIter r g s α x₀ ξ k) (ξ k) -
      primalIter r g s α x₀ ξ (k + 1)) = primalSubgrad r g s α x₀ ξ k -
      g 0 (primalIter r g s α x₀ ξ k) (ξ k) by
    rw [primalSubgrad_of_eq_zero hk, show primalIter r g s α x₀ ξ k - α k • g 0
        (primalIter r g s α x₀ ξ k) (ξ k) - primalIter r g s α x₀ ξ (k + 1) = (primalIter r g s α
      x₀ ξ k - primalIter r g s α x₀ ξ (k + 1)) - α k • g 0 (primalIter r g s α x₀ ξ k) (ξ k) by
      abel, smul_sub, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]] at hmem

/-- When `s (x_k) = 0` and `0 < α k`, `r (x_{k+1}) ≠ ⊤`. -/
theorem apply_primalIter_succ_ne_top {m : ℕ} {Ω : Type*} {r : H → EReal}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1))
    (α : ℕ → ℝ) (x₀ : H) (ξ : ℕ → Ω) {k : ℕ} (hα : 0 < α k)
    (hk : s (primalIter r g s α x₀ ξ k) = 0) : r (primalIter r g s α x₀ ξ (k + 1)) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (primalSubgrad_sub_mem_subdifferential hr hconv hlsc g s α x₀ ξ hα hk)
end HilbertProximal
end PrimalMethod

/-! ### 3. Dual averaging models, minimization, and dual iterates -/

section DualModels
variable {m : ℕ} {H Ω : Type*}

section QuadraticModels
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Standard quadratic minimizer characterization (`lem:standard-quadratic`)**:
for `0 < b`, `z` globally minimizes `quadTilted c b d xHat` iff `z = xHat - b⁻¹ • d`. -/
theorem standard_quadratic_isMinOn_iff {c b : ℝ} (hb : 0 < b) (d xHat z : H) :
    IsMinOn (quadTilted c b d xHat) Set.univ z ↔ z = xHat - b⁻¹ • d :=
  Optimization.isMinOn_quadTilted_iff hb d xHat z

/-- **Standard quadratic canonical decomposition (`lem:standard-quadratic`)**:
for `0 < b`, `quadTilted c b d xHat z =
  sInf (Set.range _) + (b / 2) * ‖z - (xHat - b⁻¹ • d)‖ ^ 2`. -/
theorem standard_quadratic_eq {c b : ℝ} (hb : 0 < b) (d xHat z : H) :
    quadTilted c b d xHat z =
      sInf (Set.range (quadTilted c b d xHat)) + b / 2 * ‖z - (xHat - b⁻¹ • d)‖ ^ 2 :=
  Optimization.quadTilted_eq_sInf_add_half_norm_sq hb d xHat z

/-- **Two-quadratic aggregation identity (`lem:quad-calc`)**:
whenever `b₁ + b₂ ≠ 0`, `quadAnchor a₁ b₁ z₁ z + quadAnchor a₂ b₂ z₂ z` equals
`quadAnchor (a₁ + a₂ + b₁ * b₂ / (2 * (b₁ + b₂)) * ‖z₁ - z₂‖ ^ 2) (b₁ + b₂)
((b₁ / (b₁ + b₂)) • z₁ + (b₂ / (b₁ + b₂)) • z₂) z`. -/
theorem sum_quadAnchor_eq {a₁ b₁ a₂ b₂ : ℝ} (hb : b₁ + b₂ ≠ 0) (z₁ z₂ z : H) :
    quadAnchor a₁ b₁ z₁ z + quadAnchor a₂ b₂ z₂ z =
      quadAnchor (a₁ + a₂ + b₁ * b₂ / (2 * (b₁ + b₂)) * ‖z₁ - z₂‖ ^ 2) (b₁ + b₂)
        ((b₁ / (b₁ + b₂)) • z₁ + (b₂ / (b₁ + b₂)) • z₂) z :=
  Optimization.quadAnchor_add_quadAnchor hb z₁ z₂ z

end QuadraticModels

section DualRegTermDefs
variable (r : H → EReal) (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (y : ℕ → H)

/-- Extended-real regularizer term `U^{(k)}_{\mathrm{reg}}(z) = λ_k r(z)` when `s (y k) = 0`. -/
def dualRegTerm (k : ℕ) (z : H) : EReal := if s (y k) = 0 then ((lam k : ℝ) : EReal) * r z else 0

/-- Definitional unfolding of `dualRegTerm`. -/
theorem dualRegTerm_def (k : ℕ) (z : H) :
    dualRegTerm r s lam y k z = if s (y k) = 0 then ((lam k : ℝ) : EReal) * r z else 0 := rfl

/-- Evaluation of `dualRegTerm` at `r = 0`. -/
@[simp, grind =] theorem dualRegTerm_zero_reg (k : ℕ) (z : H) :
    dualRegTerm (0 : H → EReal) s lam y k z = 0 := by simp [dualRegTerm_def]
end DualRegTermDefs

section DualModelDefs
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H)
variable (r : H → EReal) (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (μ : ℝ) (y n : ℕ → H) (ξ : ℕ → Ω)

/-- Quadratic subgradient lower bound `f_{s(y_i)}(y_i) + ⟪g_i, z - y_i⟫ + (μ/2)‖z-y_i‖²`. -/
def dualComponentModel (i : ℕ) (z : H) : ℝ :=
  f (s (y i)) (y i) + ⟪g (s (y i)) (y i) (ξ i), z - y i⟫_ℝ + (μ / 2) * ‖z - y i‖ ^ 2

/-- Definitional unfolding of `dualComponentModel`. -/
theorem dualComponentModel_def (i : ℕ) (z : H) : dualComponentModel f g s μ y ξ i z =
    f (s (y i)) (y i) + ⟪g (s (y i)) (y i) (ξ i), z - y i⟫_ℝ + (μ / 2) * ‖z - y i‖ ^ 2 := rfl

/-- Evaluating `dualComponentModel` at `z = y i` returns `f (s (y i)) (y i)`. -/
@[simp, grind =] theorem dualComponentModel_self (i : ℕ) :
    dualComponentModel f g s μ y ξ i (y i) = f (s (y i)) (y i) := by simp [dualComponentModel_def]

/-- `dualComponentModel` expressed as `Optimization.quadMinorant`. -/
theorem dualComponentModel_eq_quadMinorant (i : ℕ) (z : H) : dualComponentModel f g s μ y ξ i z =
    quadMinorant (f (s (y i)) (y i)) μ (y i) (g (s (y i)) (y i) (ξ i)) z := rfl

/-- Completing the square for `dualComponentModel` when `μ ≠ 0`. -/
theorem dualComponentModel_eq_quadAnchor {μ : ℝ} (hμ : μ ≠ 0) (i : ℕ) (z : H) :
    dualComponentModel f g s μ y ξ i z = quadAnchor (f (s (y i)) (y i) -
      ‖g (s (y i)) (y i) (ξ i)‖ ^ 2 / (2 * μ)) μ (y i - μ⁻¹ • g (s (y i)) (y i) (ξ i)) z :=
  quadMinorant_eq_quadAnchor hμ (y i) (g (s (y i)) (y i) (ξ i)) z

/-- Unregularized weighted functional lower-bound aggregation `∑_{s=0}^m F^{(k)}_s(z)`. -/
def dualFunModel (k : ℕ) (z : H) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), lam i * dualComponentModel f g s μ y ξ i z

/-- Definitional unfolding of `dualFunModel`. -/
theorem dualFunModel_def (k : ℕ) (z : H) : dualFunModel f g s lam μ y ξ k z =
    ∑ i ∈ Finset.range (k + 1), lam i * dualComponentModel f g s μ y ξ i z := rfl

/-- Base-case evaluation `k = 0` of `dualFunModel`. -/
@[simp, grind =] theorem dualFunModel_zero (z : H) : dualFunModel f g s lam μ y ξ 0 z =
    lam 0 * dualComponentModel f g s μ y ξ 0 z := by simp [dualFunModel_def]

/-- Step recurrence of `dualFunModel`. -/
theorem dualFunModel_succ (k : ℕ) (z : H) : dualFunModel f g s lam μ y ξ (k + 1) z =
    dualFunModel f g s lam μ y ξ k z + lam (k + 1) * dualComponentModel f g s μ y ξ (k + 1) z := by
  simp [dualFunModel_def, Finset.sum_range_succ]

/-- Linearized regularizer aggregation `R^{(k-1)}(z)` over past feasible iterates `i < k`. -/
def dualLinearizedRegModel (k : ℕ) (z : H) : ℝ := ∑ i ∈ Finset.range k,
  if s (y i) = 0 then lam i * ((r (y (i + 1))).toReal + ⟪n (i + 1), z - y (i + 1)⟫_ℝ) else 0

/-- Definitional unfolding of `dualLinearizedRegModel`. -/
theorem dualLinearizedRegModel_def (k : ℕ) (z : H) : dualLinearizedRegModel r s lam y n k z =
    ∑ i ∈ Finset.range k, if s (y i) = 0 then
      lam i * ((r (y (i + 1))).toReal + ⟪n (i + 1), z - y (i + 1)⟫_ℝ) else 0 := rfl

/-- At `k = 0`, `dualLinearizedRegModel` vanishes (`R^{(-1)} = 0`). -/
@[simp, grind =] theorem dualLinearizedRegModel_zero (z : H) :
    dualLinearizedRegModel r s lam y n 0 z = 0 := by simp [dualLinearizedRegModel_def]

/-- Step recurrence of `dualLinearizedRegModel`. -/
theorem dualLinearizedRegModel_succ (k : ℕ) (z : H) :
    dualLinearizedRegModel r s lam y n (k + 1) z = dualLinearizedRegModel r s lam y n k z +
      if s (y k) = 0 then lam k * ((r (y (k + 1))).toReal + ⟪n (k + 1), z - y (k + 1)⟫_ℝ)
      else 0 := by simp [dualLinearizedRegModel_def, Finset.sum_range_succ]

/-- When `r = 0` and `n = 0`, `dualLinearizedRegModel` vanishes identically. -/
@[simp, grind =] theorem dualLinearizedRegModel_zero_reg (k : ℕ) (z : H) :
    dualLinearizedRegModel (0 : H → EReal) s lam y 0 k z = 0 := by
  simp [dualLinearizedRegModel_def]

/-- Linearized quadratic dual aggregation `M^{(k-1)}(z)` (`0 ↦ M^{(-1)} = 0`, `k+1 ↦ M^{(k)}`). -/
def dualQuadModel (k : ℕ) (z : H) : ℝ := (∑ i ∈ Finset.range k,
  lam i * dualComponentModel f g s μ y ξ i z) + dualLinearizedRegModel r s lam y n k z

/-- Definitional unfolding of `dualQuadModel`. -/
theorem dualQuadModel_def (k : ℕ) (z : H) : dualQuadModel f g r s lam μ y n ξ k z =
    (∑ i ∈ Finset.range k, lam i * dualComponentModel f g s μ y ξ i z) +
      dualLinearizedRegModel r s lam y n k z := rfl

/-- At `k = 0`, `dualQuadModel` vanishes (`M^{(-1)} = 0`). -/
@[simp, grind =] theorem dualQuadModel_zero (z : H) :
    dualQuadModel f g r s lam μ y n ξ 0 z = 0 := by simp [dualQuadModel_def]

/-- Step recurrence of `dualQuadModel` from `M^{(k-1)}` to `M^{(k)}`. -/
theorem dualQuadModel_succ (k : ℕ) (z : H) : dualQuadModel f g r s lam μ y n ξ (k + 1) z =
    dualQuadModel f g r s lam μ y n ξ k z + lam k * dualComponentModel f g s μ y ξ k z +
      if s (y k) = 0 then lam k * ((r (y (k + 1))).toReal + ⟪n (k + 1), z - y (k + 1)⟫_ℝ)
      else 0 := by
  simp only [dualQuadModel_def, Finset.sum_range_succ, dualLinearizedRegModel_succ]; ring

/-- `M^{(k)}(z)` splits into `dualFunModel ... k z` plus `dualLinearizedRegModel ... (k + 1) z`. -/
theorem dualQuadModel_succ_eq_dualFunModel_add (k : ℕ) (z : H) :
    dualQuadModel f g r s lam μ y n ξ (k + 1) z =
      dualFunModel f g s lam μ y ξ k z + dualLinearizedRegModel r s lam y n (k + 1) z := rfl

/-- When `r = 0` and `n = 0`, `dualQuadModel ... (k + 1)` equals `dualFunModel ... k`. -/
@[simp, grind =] theorem dualQuadModel_succ_zero_reg (k : ℕ) (z : H) :
    dualQuadModel f g (0 : H → EReal) s lam μ y 0 ξ (k + 1) z =
      dualFunModel f g s lam μ y ξ k z := by simp [dualQuadModel_succ_eq_dualFunModel_add]

/-- Step-`k` dual subproblem objective `M^{(k-1)}(z) + U^{(k)}(z)` in `(eq:super-dual-method)`. -/
def dualModel (k : ℕ) (z : H) : EReal := ((dualQuadModel f g r s lam μ y n ξ k z +
  lam k * dualComponentModel f g s μ y ξ k z : ℝ) : EReal) + dualRegTerm r s lam y k z

/-- Definitional unfolding of `dualModel`. -/
theorem dualModel_def (k : ℕ) (z : H) : dualModel f g r s lam μ y n ξ k z =
    ((dualQuadModel f g r s lam μ y n ξ k z +
      lam k * dualComponentModel f g s μ y ξ k z : ℝ) : EReal) + dualRegTerm r s lam y k z := rfl

/-- Real-valued form of `dualModel` on the effective domain of `r`. -/
def dualRealModel (k : ℕ) (z : H) : ℝ :=
  dualQuadModel f g r s lam μ y n ξ k z + lam k * dualComponentModel f g s μ y ξ k z +
    if s (y k) = 0 then lam k * (r z).toReal else 0

/-- Definitional unfolding of `dualRealModel`. -/
theorem dualRealModel_def (k : ℕ) (z : H) : dualRealModel f g r s lam μ y n ξ k z =
    dualQuadModel f g r s lam μ y n ξ k z + lam k * dualComponentModel f g s μ y ξ k z +
      if s (y k) = 0 then lam k * (r z).toReal else 0 := rfl

/-- Coercion from `dualRealModel` to `dualModel` off `⊤`. -/
theorem dualModel_eq_coe_of_ne_top (k : ℕ) {z : H} (hbot : r z ≠ ⊥) (htop : s (y k) ≠ 0 ∨ r z ≠ ⊤) :
    dualModel f g r s lam μ y n ξ k z = (dualRealModel f g r s lam μ y n ξ k z : EReal) := by
  rw [dualModel_def, dualRealModel_def, dualRegTerm_def]; by_cases hk : s (y k) = 0
  · simp only [hk, ↓reduceIte, EReal.coe_add, EReal.coe_mul]
    rw [EReal.coe_toReal (htop.resolve_left (not_not.2 hk)) hbot]
  · simp [hk]

/-- **Minimality decomposition (`lem:Mk-minimization`) for `dualQuadModel`**. -/
theorem dualQuadModel_add_reg_eq_quadAnchor_of_grad_eq_zero (β : ℝ) (N : ℕ) (y₀ zStar z : H)
    (hz : (∑ i ∈ Finset.range N, (lam i • (if s (y i) = 0 then g 0 (y i) (ξ i) + n (i + 1)
        else g (s (y i)) (y i) (ξ i)) + (lam i * μ) • (zStar - y i))) + β • (zStar - y₀) = 0) :
    dualQuadModel f g r s lam μ y n ξ N z + (β / 2) * ‖z - y₀‖ ^ 2 =
      quadAnchor (dualQuadModel f g r s lam μ y n ξ N zStar + (β / 2) * ‖zStar - y₀‖ ^ 2)
        (μ * (∑ i ∈ Finset.range N, lam i) + β) zStar z := by
  let idx := ((Finset.range N).disjSum (Finset.range N)).disjSum ({()} : Finset Unit)
  let c : (ℕ ⊕ ℕ) ⊕ Unit → ℝ := Sum.elim (Sum.elim (fun i ↦ lam i * f (s (y i)) (y i))
      (fun i ↦ if s (y i) = 0 then lam i * (r (y (i + 1))).toReal else 0)) (fun _ ↦ 0)
  let κ : (ℕ ⊕ ℕ) ⊕ Unit → ℝ := Sum.elim (Sum.elim (fun i ↦ lam i * μ) (fun _ ↦ 0)) (fun _ ↦ β)
  let pt : (ℕ ⊕ ℕ) ⊕ Unit → H := Sum.elim (Sum.elim y (fun i ↦ y (i + 1))) (fun _ ↦ y₀)
  let vec : (ℕ ⊕ ℕ) ⊕ Unit → H := Sum.elim (Sum.elim (fun i ↦ lam i • g (s (y i)) (y i) (ξ i))
      (fun i ↦ if s (y i) = 0 then lam i • n (i + 1) else 0)) (fun _ ↦ 0)
  have hsum : ∀ w : H, dualQuadModel f g r s lam μ y n ξ N w + (β / 2) * ‖w - y₀‖ ^ 2 =
      ∑ p ∈ idx, quadMinorant (c p) (κ p) (pt p) (vec p) w := fun w ↦ by
    simp only [idx, c, κ, pt, vec, Finset.sum_disjSum, Finset.sum_singleton, Sum.elim_inl,
      Sum.elim_inr, dualQuadModel_def, dualLinearizedRegModel_def]
    rw [Finset.sum_congr rfl (fun i _ ↦ by
      rw [dualComponentModel_eq_quadMinorant, mul_quadMinorant]),
      Finset.sum_congr rfl (fun i _ ↦ show (if s (y i) = 0 then lam i * ((r (y (i + 1))).toReal +
        ⟪n (i + 1), w - y (i + 1)⟫_ℝ) else 0) = quadMinorant (if s (y i) = 0 then lam i *
          (r (y (i + 1))).toReal else 0) 0 (y (i + 1)) (if s (y i) = 0 then lam i • n (i + 1) else
            0) w by split_ifs <;> simp [quadMinorant_def, real_inner_smul_left, mul_add])]
    simp [quadMinorant_def]
  have hgrad : ∑ p ∈ idx, (vec p + κ p • (zStar - pt p)) = 0 := by
    simp only [idx, vec, κ, pt, Finset.sum_disjSum, Finset.sum_singleton, Sum.elim_inl,
      Sum.elim_inr, zero_smul, add_zero, zero_add, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun i _ ↦ show lam i • g (s (y i)) (y i) (ξ i) +
        (lam i * μ) • (zStar - y i) + (if s (y i) = 0 then lam i • n (i + 1) else 0) =
        lam i • (if s (y i) = 0 then g 0 (y i) (ξ i) + n (i + 1) else g (s (y i)) (y i) (ξ i)) +
          (lam i * μ) • (zStar - y i) by
      by_cases hi : s (y i) = 0 <;> simp only [hi, ↓reduceIte, smul_add, add_zero]; abel]; exact hz
  rw [hsum z, sum_quadMinorant_eq_quadAnchor_of_grad_eq_zero idx c κ pt vec hgrad z, ← hsum zStar,
    show ∑ p ∈ idx, κ p = μ * (∑ i ∈ Finset.range N, lam i) + β by
      simp only [idx, κ, Finset.sum_disjSum, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_const_zero, add_zero, ← Finset.sum_mul]; ring]

/-- Closed-form stationary center `zStar` for `dualQuadModel ... N z + (β / 2) * ‖z - y₀‖ ^ 2`. -/
theorem dualQuadModel_add_reg_grad_eq_zero_iff (β : ℝ) (N : ℕ) (y₀ zStar : H)
    (hW : μ * (∑ i ∈ Finset.range N, lam i) + β ≠ 0) :
    ((∑ i ∈ Finset.range N, (lam i • (if s (y i) = 0 then g 0 (y i) (ξ i) + n (i + 1)
        else g (s (y i)) (y i) (ξ i)) + (lam i * μ) • (zStar - y i))) + β • (zStar - y₀) = 0) ↔
      zStar = (μ * (∑ i ∈ Finset.range N, lam i) + β)⁻¹ • ((∑ i ∈ Finset.range N, ((μ * lam i) •
        y i - lam i • (if s (y i) = 0 then g 0 (y i) (ξ i) + n (i + 1) else g (s (y i)) (y i)
          (ξ i)))) + β • y₀) := by
  rw [show (∑ i ∈ Finset.range N, (lam i • (if s (y i) = 0 then g 0 (y i) (ξ i) + n (i + 1) else
      g (s (y i)) (y i) (ξ i)) + (lam i * μ) • (zStar - y i))) + β • (zStar - y₀) = (μ *
        (∑ i ∈ Finset.range N, lam i) + β) • zStar - ((∑ i ∈ Finset.range N, ((μ * lam i) • y i -
          lam i • (if s (y i) = 0 then g 0 (y i) (ξ i) + n (i + 1) else g (s (y i)) (y i)
            (ξ i)))) + β • y₀) by
    simp only [smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, add_smul,
      show ∑ i ∈ Finset.range N, (lam i * μ) • zStar = (μ * ∑ i ∈ Finset.range N, lam i) • zStar
        by rw [← Finset.sum_smul, ← Finset.sum_mul]; congr 1; ring,
      Finset.sum_congr rfl fun i _ ↦ show (lam i * μ) • y i = (μ * lam i) • y i by
        rw [mul_comm]]; abel, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_smul, mul_inv_cancel₀ hW, one_smul]⟩
  apply smul_right_injective H hW; dsimp only; rw [smul_smul, mul_inv_cancel₀ hW, one_smul, h]

/-- **Completing the square (`lem:Mk-minimization`) for `dualFunModel`**. -/
theorem dualFunModel_add_reg_eq_quadAnchor (βbar : ℝ) (k : ℕ) (z : H)
    (hW : μ * (∑ i ∈ Finset.range (k + 1), lam i) + βbar ≠ 0) :
    let W : ℝ := μ * (∑ i ∈ Finset.range (k + 1), lam i) + βbar
    let zStar : H := W⁻¹ • ((∑ i ∈ Finset.range (k + 1),
      ((μ * lam i) • y i - lam i • g (s (y i)) (y i) (ξ i))) + βbar • y 0)
    dualFunModel f g s lam μ y ξ k z + (βbar / 2) * ‖z - y 0‖ ^ 2 =
      quadAnchor (dualFunModel f g s lam μ y ξ k zStar + (βbar / 2) * ‖zStar - y 0‖ ^ 2)
        W zStar z := by
  dsimp only; set zStar := (μ * (∑ i ∈ Finset.range (k + 1), lam i) + βbar)⁻¹ • ((∑ i ∈
    Finset.range (k + 1), ((μ * lam i) • y i - lam i • g (s (y i)) (y i) (ξ i))) + βbar • y 0)
  have hz_grad : (∑ i ∈ Finset.range (k + 1), (lam i • (if s (y i) = 0 then g 0 (y i) (ξ i) +
      (0 : ℕ → H) (i + 1) else g (s (y i)) (y i) (ξ i)) + (lam i * μ) • (zStar - y i))) +
      βbar • (zStar - y 0) = 0 := by
    rw [dualQuadModel_add_reg_grad_eq_zero_iff g s lam μ y (0 : ℕ → H) ξ βbar (k + 1) (y 0) zStar
      hW, ← Finset.sum_congr rfl fun i _ ↦ show (μ * lam i) • y i - lam i • g (s (y i)) (y i)
        (ξ i) = (μ * lam i) • y i - lam i • (if s (y i) = 0 then g 0 (y i) (ξ i) +
          (0 : ℕ → H) (i + 1) else g (s (y i)) (y i) (ξ i)) by by_cases hi : s (y i) = 0 <;>
        simp [hi]]
  simpa only [dualQuadModel_succ_zero_reg] using dualQuadModel_add_reg_eq_quadAnchor_of_grad_eq_zero
    f g (0 : H → EReal) s lam μ y 0 ξ βbar (k + 1) (y 0) zStar z hz_grad

/-- Global minimization characterization of `dualFunModel ... k z + (βbar / 2) * ‖z - y 0‖ ^ 2`. -/
theorem isMinOn_dualFunModel_add_reg (βbar : ℝ) (k : ℕ)
    (hW : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + βbar) :
    let W : ℝ := μ * (∑ i ∈ Finset.range (k + 1), lam i) + βbar
    let zStar : H := W⁻¹ • ((∑ i ∈ Finset.range (k + 1),
      ((μ * lam i) • y i - lam i • g (s (y i)) (y i) (ξ i))) + βbar • y 0)
    IsMinOn (fun z ↦ dualFunModel f g s lam μ y ξ k z + (βbar / 2) * ‖z - y 0‖ ^ 2)
      Set.univ zStar := by
  dsimp only; rw [show (fun z ↦ dualFunModel f g s lam μ y ξ k z + (βbar / 2) * ‖z - y 0‖ ^ 2) =
    quadAnchor _ (μ * (∑ i ∈ Finset.range (k + 1), lam i) + βbar) _ from
    funext fun z ↦ dualFunModel_add_reg_eq_quadAnchor f g s lam μ y ξ βbar k z hW.ne']
  exact isMinOn_quadAnchor_self hW.le _

/-- **`lem:Mk-minimization` for `dualFunModel` (`βbar = 0`)**. -/
theorem dualFunModel_eq_sInf_add_half_mul_norm_sq (k : ℕ) (z : H)
    (hW : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i)) :
    let W : ℝ := μ * (∑ i ∈ Finset.range (k + 1), lam i)
    let zStar : H := W⁻¹ •
      ∑ i ∈ Finset.range (k + 1), ((μ * lam i) • y i - lam i • g (s (y i)) (y i) (ξ i))
    dualFunModel f g s lam μ y ξ k z =
      sInf (Set.range (dualFunModel f g s lam μ y ξ k)) + (W / 2) * ‖z - zStar‖ ^ 2 := by
  dsimp only; have hW' : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + 0 := by simpa using hW
  set W := μ * (∑ i ∈ Finset.range (k + 1), lam i); set zStar := W⁻¹ • ∑ i ∈ Finset.range (k + 1),
    ((μ * lam i) • y i - lam i • g (s (y i)) (y i) (ξ i))
  rw [(funext fun w ↦ by simpa [W, zStar] using (dualFunModel_add_reg_eq_quadAnchor f g s lam μ y
    ξ 0 k w hW'.ne') : dualFunModel f g s lam μ y ξ k = quadAnchor (dualFunModel f g s lam μ y ξ k
      zStar) W zStar), sInf_range_quadAnchor hW.le, quadAnchor_def]

/-- **`lem:Mk-minimization` for `dualQuadModel` (`M^{(k)}`)**. -/
theorem dualQuadModel_succ_add_reg_eq_quadAnchor (β : ℝ) (k : ℕ) (y₀ z : H)
    (hW : μ * (∑ i ∈ Finset.range (k + 1), lam i) + β ≠ 0) :
    let W : ℝ := μ * (∑ i ∈ Finset.range (k + 1), lam i) + β
    let zStar : H := W⁻¹ • ((∑ i ∈ Finset.range (k + 1), ((μ * lam i) • y i - lam i •
      (if s (y i) = 0 then g 0 (y i) (ξ i) + n (i + 1) else g (s (y i)) (y i) (ξ i)))) + β • y₀)
    dualQuadModel f g r s lam μ y n ξ (k + 1) z + (β / 2) * ‖z - y₀‖ ^ 2 =
      quadAnchor (dualQuadModel f g r s lam μ y n ξ (k + 1) zStar + (β / 2) * ‖zStar - y₀‖ ^ 2)
        W zStar z := by
  dsimp only; exact dualQuadModel_add_reg_eq_quadAnchor_of_grad_eq_zero f g r s lam μ y n ξ β
    (k + 1) y₀ _ z ((dualQuadModel_add_reg_grad_eq_zero_iff g s lam μ y n ξ β (k + 1) y₀ _ hW).2
      rfl)

/-- Unique global minimization equivalence for `dualQuadModel ... (k+1) z + (β/2)*‖z - y₀‖²`. -/
theorem isMinOn_dualQuadModel_succ_add_reg_iff (β : ℝ) (k : ℕ) (y₀ z : H)
    (hW : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + β) :
    IsMinOn (fun w ↦ dualQuadModel f g r s lam μ y n ξ (k + 1) w + (β / 2) * ‖w - y₀‖ ^ 2)
        Set.univ z ↔ z = (μ * (∑ i ∈ Finset.range (k + 1), lam i) + β)⁻¹ •
      ((∑ i ∈ Finset.range (k + 1), ((μ * lam i) • y i - lam i • (if s (y i) = 0 then
        g 0 (y i) (ξ i) + n (i + 1) else g (s (y i)) (y i) (ξ i)))) + β • y₀) := by
  rw [show (fun w ↦ dualQuadModel f g r s lam μ y n ξ (k + 1) w + (β / 2) * ‖w - y₀‖ ^ 2) =
    quadAnchor _ (μ * (∑ i ∈ Finset.range (k + 1), lam i) + β) _ from funext fun w ↦
      dualQuadModel_succ_add_reg_eq_quadAnchor f g r s lam μ y n ξ β k y₀ w hW.ne']
  exact isMinOn_quadAnchor_iff hW _ z

/-- **`lem:Mk-minimization` for `M^{(k)}` (`β = 0`)**. -/
theorem dualQuadModel_succ_eq_sInf_add_half_mul_norm_sq (k : ℕ) (z : H)
    (hW : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i)) :
    let W : ℝ := μ * (∑ i ∈ Finset.range (k + 1), lam i)
    let zStar : H := W⁻¹ • ∑ i ∈ Finset.range (k + 1), ((μ * lam i) • y i - lam i •
      (if s (y i) = 0 then g 0 (y i) (ξ i) + n (i + 1) else g (s (y i)) (y i) (ξ i)))
    dualQuadModel f g r s lam μ y n ξ (k + 1) z =
      sInf (Set.range (dualQuadModel f g r s lam μ y n ξ (k + 1))) + (W / 2) * ‖z - zStar‖ ^ 2 := by
  dsimp only; have hW' : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + 0 := by simpa using hW
  set W := μ * (∑ i ∈ Finset.range (k + 1), lam i); set zStar := W⁻¹ • ∑ i ∈ Finset.range (k + 1),
    ((μ * lam i) • y i - lam i • (if s (y i) = 0 then g 0 (y i) (ξ i) + n (i + 1) else
      g (s (y i)) (y i) (ξ i)))
  rw [(funext fun w ↦ by simpa [W, zStar] using (dualQuadModel_succ_add_reg_eq_quadAnchor f g r s
    lam μ y n ξ 0 k 0 w hW'.ne') : dualQuadModel f g r s lam μ y n ξ (k + 1) = quadAnchor
      (dualQuadModel f g r s lam μ y n ξ (k + 1) zStar) W zStar), sInf_range_quadAnchor hW.le,
    quadAnchor_def]
end DualModelDefs
end DualModels

section DualAlgorithm
variable {m : ℕ} {H Ω : Type*}
section DualIterDefs
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1))
variable (lam β : ℕ → ℝ) (μ : ℝ) (y₀ : H) (ξ : ℕ → Ω)

/-- State transition `(y_k, S_k, n_k) ↦ (y_{k+1}, S_{k+1}, n_{k+1})` in `(eq:super-dual-method)`. -/
def dualStep (k : ℕ) (st : H × H × H) : H × H × H :=
  let y := st.1; let S := st.2.1; let W := μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k
  let zHat := W⁻¹ • (S + (μ * lam k) • y + β k • y₀ - lam k • g (s y) y (ξ k))
  let yNext := if s y = 0 then TauCeti.proximalMap r (Real.toNNReal (lam k / W)) zHat else zHat
  let nNext := if s y = 0 then (W / lam k) • (zHat - yNext) else 0
  (yNext, S + (μ * lam k) • y - lam k • (if s y = 0 then g 0 y (ξ k) + nNext else g (s y) y (ξ k)),
    nNext)

/-- Definitional unfolding of `dualStep`. -/
theorem dualStep_def (k : ℕ) (st : H × H × H) : dualStep g r s lam β μ y₀ ξ k st =
    let y := st.1; let S := st.2.1; let W := μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k
    let zHat := W⁻¹ • (S + (μ * lam k) • y + β k • y₀ - lam k • g (s y) y (ξ k))
    let yNext := if s y = 0 then TauCeti.proximalMap r (Real.toNNReal (lam k / W)) zHat else zHat
    let nNext := if s y = 0 then (W / lam k) • (zHat - yNext) else 0
    (yNext, S + (μ * lam k) • y - lam k • (if s y = 0 then g 0 y (ξ k) + nNext else
      g (s y) y (ξ k)), nNext) := rfl

/-- State sequence `(y_k, S_k, n_k)` of the Lagrangian proximal dual averaging method. -/
def dualState : ℕ → H × H × H
  | 0 => (y₀, 0, 0)
  | k + 1 => dualStep g r s lam β μ y₀ ξ k (dualState k)

/-- Definitional unfolding of `dualState`. -/
theorem dualState_def (k : ℕ) : dualState g r s lam β μ y₀ ξ k = Nat.casesOn k (y₀, 0, 0)
    (fun j ↦ dualStep g r s lam β μ y₀ ξ j (dualState g r s lam β μ y₀ ξ j)) := by cases k <;> rfl

/-- Initial state of `dualState`. -/
@[simp, grind =] theorem dualState_zero : dualState g r s lam β μ y₀ ξ 0 = (y₀, 0, 0) := rfl

/-- Step recurrence of `dualState`. -/
@[simp, grind =] theorem dualState_succ (k : ℕ) : dualState g r s lam β μ y₀ ξ (k + 1) =
    dualStep g r s lam β μ y₀ ξ k (dualState g r s lam β μ y₀ ξ k) := rfl

/-- Dual averaging iterate sequence `{y_k}` generated by `(eq:super-dual-method)`. -/
def dualIter (k : ℕ) : H := (dualState g r s lam β μ y₀ ξ k).1

/-- Definitional unfolding of `dualIter`. -/
theorem dualIter_def (k : ℕ) : dualIter g r s lam β μ y₀ ξ k =
    (dualState g r s lam β μ y₀ ξ k).1 := rfl

/-- Initial iterate `y_0 = y₀` of `dualIter`. -/
@[simp, grind =] theorem dualIter_zero : dualIter g r s lam β μ y₀ ξ 0 = y₀ := rfl

/-- Implicit regularizer subgradient `n_k` (`n_0 = 0`, `n_{k+1} ∈ ∂r(y_{k+1})`). -/
def dualRegSubgrad (k : ℕ) : H := (dualState g r s lam β μ y₀ ξ k).2.2

/-- Definitional unfolding of `dualRegSubgrad`. -/
theorem dualRegSubgrad_def (k : ℕ) :
    dualRegSubgrad g r s lam β μ y₀ ξ k = (dualState g r s lam β μ y₀ ξ k).2.2 := rfl

/-- Initial value `dualRegSubgrad ... 0 = 0`. -/
@[simp, grind =] theorem dualRegSubgrad_zero : dualRegSubgrad g r s lam β μ y₀ ξ 0 = 0 := rfl

/-- Effective dual subgradient `ḡ_k` at step `k`. -/
def dualSubgrad (k : ℕ) : H := let yk := dualIter g r s lam β μ y₀ ξ k
  if s yk = 0 then g 0 yk (ξ k) + dualRegSubgrad g r s lam β μ y₀ ξ (k + 1) else g (s yk) yk (ξ k)

/-- Definitional unfolding of `dualSubgrad`. -/
theorem dualSubgrad_def (k : ℕ) : dualSubgrad g r s lam β μ y₀ ξ k =
    let yk := dualIter g r s lam β μ y₀ ξ k
    if s yk = 0 then g 0 yk (ξ k) + dualRegSubgrad g r s lam β μ y₀ ξ (k + 1)
    else g (s yk) yk (ξ k) := rfl

/-- Evaluation of `dualSubgrad` when `s (y_k) = 0`. -/
theorem dualSubgrad_of_eq_zero {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {lam β : ℕ → ℝ} {μ : ℝ} {y₀ : H} {ξ : ℕ → Ω} {k : ℕ}
    (hk : s (dualIter g r s lam β μ y₀ ξ k) = 0) : dualSubgrad g r s lam β μ y₀ ξ k =
      g 0 (dualIter g r s lam β μ y₀ ξ k) (ξ k) + dualRegSubgrad g r s lam β μ y₀ ξ (k + 1) := by
  simp [dualSubgrad_def, hk]

/-- Evaluation of `dualSubgrad` when `s (y_k) ≠ 0`. -/
theorem dualSubgrad_of_ne_zero {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {lam β : ℕ → ℝ} {μ : ℝ} {y₀ : H} {ξ : ℕ → Ω} {k : ℕ}
    (hk : s (dualIter g r s lam β μ y₀ ξ k) ≠ 0) : dualSubgrad g r s lam β μ y₀ ξ k =
      g (s (dualIter g r s lam β μ y₀ ξ k)) (dualIter g r s lam β μ y₀ ξ k) (ξ k) := by
  simp [dualSubgrad_def, hk]

/-- Without regularization (`r = 0`), `dualRegSubgrad` vanishes everywhere. -/
@[simp, grind =] theorem dualRegSubgrad_zero_reg (k : ℕ) : dualRegSubgrad g (0 : H → EReal) s lam β
    μ y₀ ξ k = 0 := by
  cases k <;> simp [dualRegSubgrad_def, dualState_succ, dualStep_def, proximalMap_zero_fun]

/-- Without regularization (`r = 0`), `dualSubgrad` reduces to `g (s (y_k)) (y_k) (ξ k)`. -/
@[simp, grind =] theorem dualSubgrad_zero_reg (k : ℕ) :
    dualSubgrad g (0 : H → EReal) s lam β μ y₀ ξ k = g (s (dualIter g (0 : H → EReal) s lam β μ y₀
      ξ k)) (dualIter g (0 : H → EReal) s lam β μ y₀ ξ k) (ξ k) := by
  by_cases hk : s (dualIter g (0 : H → EReal) s lam β μ y₀ ξ k) = 0 <;>
    simp [dualSubgrad_def, hk]

/-- Running accumulator invariant: `(dualState ... k).2.1 = ∑ i < k, ((μ*λ_i)•y_i - λ_i•ḡ_i)`. -/
theorem dualState_sum_invariant (k : ℕ) :
    (dualState g r s lam β μ y₀ ξ k).2.1 = ∑ i ∈ Finset.range k,
      ((μ * lam i) • dualIter g r s lam β μ y₀ ξ i - lam i • dualSubgrad g r s lam β μ y₀ ξ i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, dualState_succ]; dsimp only [dualStep, dualIter_def,
      dualSubgrad_def, dualRegSubgrad_def]; rw [dualState_succ]; dsimp only [dualStep]
    by_cases hk : s (dualState g r s lam β μ y₀ ξ k).1 = 0 <;> simp only [hk, ↓reduceIte] <;> abel

private noncomputable def dualZHat (k : ℕ) : H :=
  (μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k)⁻¹ • ((dualState g r s lam β μ y₀ ξ k).2.1 +
    (μ * lam k) • (dualState g r s lam β μ y₀ ξ k).1 + β k • y₀ -
    lam k • g (s (dualState g r s lam β μ y₀ ξ k).1) (dualState g r s lam β μ y₀ ξ k).1 (ξ k))

private lemma dualIter_succ_eq_of_eq_zero {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {lam β : ℕ → ℝ} {μ : ℝ} {y₀ : H} {ξ : ℕ → Ω} {k : ℕ}
    (hk : s (dualIter g r s lam β μ y₀ ξ k) = 0) : dualIter g r s lam β μ y₀ ξ (k + 1) =
      TauCeti.proximalMap r (Real.toNNReal (lam k / (μ * (∑ i ∈ Finset.range (k + 1), lam i) +
        β k))) (dualZHat g r s lam β μ y₀ ξ k) := by
  rw [dualIter_def, dualState_succ]; dsimp only [dualStep, dualZHat]
  have hk' : s (dualState g r s lam β μ y₀ ξ k).1 = 0 := hk; simp only [hk', ↓reduceIte]

private lemma dualRegSubgrad_succ_eq_of_eq_zero {g : Fin (m + 1) → H → Ω → H} {r : H → EReal}
    {s : H → Fin (m + 1)} {lam β : ℕ → ℝ} {μ : ℝ} {y₀ : H} {ξ : ℕ → Ω} {k : ℕ}
    (hk : s (dualIter g r s lam β μ y₀ ξ k) = 0) : dualRegSubgrad g r s lam β μ y₀ ξ (k + 1) =
      ((μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k) / lam k) •
        (dualZHat g r s lam β μ y₀ ξ k - dualIter g r s lam β μ y₀ ξ (k + 1)) := by
  rw [dualIter_succ_eq_of_eq_zero hk, dualRegSubgrad_def, dualState_succ]
  dsimp only [dualStep, dualZHat]; have hk' : s (dualState g r s lam β μ y₀ ξ k).1 = 0 := hk
  simp only [hk', ↓reduceIte]

private lemma dualZHat_eq (k : ℕ) :
    dualZHat g r s lam β μ y₀ ξ k = (μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k)⁻¹ •
      ((∑ i ∈ Finset.range (k + 1), (μ * lam i) • dualIter g r s lam β μ y₀ ξ i) + β k • y₀ -
        (∑ i ∈ Finset.range k, lam i • dualSubgrad g r s lam β μ y₀ ξ i) -
        lam k • g (s (dualIter g r s lam β μ y₀ ξ k)) (dualIter g r s lam β μ y₀ ξ k) (ξ k)) := by
  rw [dualZHat, dualState_sum_invariant]; congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_range_succ, dualIter_def]; abel

/-- **Dual iterates optimality equation `(eq:dual-iterates-formula)`**. -/
theorem dualIter_succ_eq_formula {k : ℕ}
    (hW : μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k ≠ 0)
    (hlam : s (dualIter g r s lam β μ y₀ ξ k) = 0 → lam k ≠ 0) :
    (μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k) •
        (dualIter g r s lam β μ y₀ ξ (k + 1) - y₀) =
      μ • (∑ i ∈ Finset.range (k + 1), lam i • (dualIter g r s lam β μ y₀ ξ i - y₀)) -
        ∑ i ∈ Finset.range (k + 1), lam i • dualSubgrad g r s lam β μ y₀ ξ i := by
  set W := μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k
  have hWz : W • dualZHat g r s lam β μ y₀ ξ k = (∑ i ∈ Finset.range (k + 1), (μ * lam i) •
      dualIter g r s lam β μ y₀ ξ i) + β k • y₀ - (∑ i ∈ Finset.range k, lam i •
      dualSubgrad g r s lam β μ y₀ ξ i) - lam k • g (s (dualIter g r s lam β μ y₀ ξ k))
        (dualIter g r s lam β μ y₀ ξ k) (ξ k) := by
    rw [dualZHat_eq, smul_smul, mul_inv_cancel₀ hW, one_smul]
  have hWy : W • dualIter g r s lam β μ y₀ ξ (k + 1) = (∑ i ∈ Finset.range (k + 1), (μ * lam i) •
      dualIter g r s lam β μ y₀ ξ i) + β k • y₀ - ∑ i ∈ Finset.range (k + 1), lam i •
      dualSubgrad g r s lam β μ y₀ ξ i := by
    by_cases hk : s (dualIter g r s lam β μ y₀ ξ k) = 0
    · have hn := congrArg (lam k • ·) (dualRegSubgrad_succ_eq_of_eq_zero hk)
      rw [smul_smul, mul_div_cancel₀ _ (hlam hk), smul_sub] at hn
      rw [show W • dualIter g r s lam β μ y₀ ξ (k + 1) = W • dualZHat g r s lam β μ y₀ ξ k -
          lam k • dualRegSubgrad g r s lam β μ y₀ ξ (k + 1) by rw [hn]; abel, hWz,
        Finset.sum_range_succ (fun i ↦ lam i • dualSubgrad g r s lam β μ y₀ ξ i) k,
        dualSubgrad_of_eq_zero hk, hk, smul_add]; abel
    · have hyn : dualIter g r s lam β μ y₀ ξ (k + 1) = dualZHat g r s lam β μ y₀ ξ k := by
        rw [dualIter_def, dualState_succ]; dsimp only [dualStep, dualZHat]
        have hk' : s (dualState g r s lam β μ y₀ ξ k).1 ≠ 0 := hk; simp only [hk', ↓reduceIte]
      rw [hyn, hWz, Finset.sum_range_succ (fun i ↦ lam i • dualSubgrad g r s lam β μ y₀ ξ i) k,
        dualSubgrad_of_ne_zero hk]; abel
  rw [smul_sub, hWy, show W • y₀ = (∑ i ∈ Finset.range (k + 1), (μ * lam i) • y₀) + β k • y₀ by
      simp only [W, add_smul, ← Finset.sum_smul, ← Finset.mul_sum],
    ← show (∑ i ∈ Finset.range (k + 1), (μ * lam i) • dualIter g r s lam β μ y₀ ξ i) -
        (∑ i ∈ Finset.range (k + 1), (μ * lam i) • y₀) = μ • (∑ i ∈ Finset.range (k + 1),
          lam i • (dualIter g r s lam β μ y₀ ξ i - y₀)) by
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_sub, mul_smul]]; abel
end DualIterDefs

section DualAlgorithmHilbert
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Dual subgradient optimality (`lem:Mk-minimization`)**: `n_{k+1} ∈ ∂r(y_{k+1})`. -/
theorem dualRegSubgrad_mem_subdifferential [CompleteSpace H] {r : H → EReal}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1))
    (lam β : ℕ → ℝ) (μ : ℝ) (y₀ : H) (ξ : ℕ → Ω) {k : ℕ} (hlam : 0 < lam k)
    (hW : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k)
    (hk : s (dualIter g r s lam β μ y₀ ξ k) = 0) : dualRegSubgrad g r s lam β μ y₀ ξ (k + 1) ∈
      TauCeti.subdifferential (innerₗ H) r (dualIter g r s lam β μ y₀ ξ (k + 1)) := by
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential hr hconv hlsc
    (Real.toNNReal_pos.2 (div_pos hlam hW)) (dualZHat g r s lam β μ y₀ ξ k)
  rw [Real.coe_toNNReal _ (div_pos hlam hW).le, ← dualIter_succ_eq_of_eq_zero hk, inv_div] at hmem
  rwa [dualRegSubgrad_succ_eq_of_eq_zero hk]

/-- When `s (y_k) = 0`, `0 < λ_k`, and `0 < μ * ∑_{i ≤ k} λ_i + β_k`, `r (y_{k+1}) ≠ ⊤`. -/
theorem apply_dualIter_succ_ne_top [CompleteSpace H] {r : H → EReal}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1))
    (lam β : ℕ → ℝ) (μ : ℝ) (y₀ : H) (ξ : ℕ → Ω) {k : ℕ} (hlam : 0 < lam k)
    (hW : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k)
    (hk : s (dualIter g r s lam β μ y₀ ξ k) = 0) : r (dualIter g r s lam β μ y₀ ξ (k + 1)) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (dualRegSubgrad_mem_subdifferential hr hconv hlsc g s lam β μ y₀ ξ hlam hW hk)

private lemma dualQuadModel_step_add_reg_eq_quadAnchor (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (lam β : ℕ → ℝ)
    (μ : ℝ) (y₀ : H) (ξ : ℕ → Ω) (k : ℕ) (z : H)
    (hW : μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k ≠ 0) :
    let y := dualIter g r s lam β μ y₀ ξ; let n := dualRegSubgrad g r s lam β μ y₀ ξ
    let zHat := dualZHat g r s lam β μ y₀ ξ k
    dualQuadModel f g r s lam μ y n ξ k z + lam k * dualComponentModel f g s μ y ξ k z +
      (β k / 2) * ‖z - y₀‖ ^ 2 = quadAnchor (dualQuadModel f g r s lam μ y n ξ k zHat +
        lam k * dualComponentModel f g s μ y ξ k zHat + (β k / 2) * ‖zHat - y₀‖ ^ 2)
        (μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k) zHat z := by
  dsimp only; set y := dualIter g r s lam β μ y₀ ξ; set n := dualRegSubgrad g r s lam β μ y₀ ξ
  set n' : ℕ → H := fun i ↦ if i = k + 1 then 0 else n i; set zHat := dualZHat g r s lam β μ y₀ ξ k
  set c_k : ℝ := if s (y k) = 0 then lam k * (r (y (k + 1))).toReal else 0
  have hQ : ∀ w : H, dualQuadModel f g r s lam μ y n ξ k w +
      lam k * dualComponentModel f g s μ y ξ k w =
      dualQuadModel f g r s lam μ y n' ξ (k + 1) w - c_k := fun w ↦ by
    rw [dualQuadModel_succ, dualQuadModel_def, dualQuadModel_def,
      show dualLinearizedRegModel r s lam y n k w = dualLinearizedRegModel r s lam y n' k w from
        Finset.sum_congr rfl fun i hi ↦ by simp [n', (Finset.mem_range.1 hi).ne]]
    by_cases hsk : s (y k) = 0 <;> simp [n', c_k, hsk]
  have hz_grad : (∑ i ∈ Finset.range (k + 1), (lam i • (if s (y i) = 0 then g 0 (y i) (ξ i) +
      n' (i + 1) else g (s (y i)) (y i) (ξ i)) + (lam i * μ) • (zHat - y i))) +
      β k • (zHat - y₀) = 0 := by
    rw [dualQuadModel_add_reg_grad_eq_zero_iff g s lam μ y n' ξ (β k) (k + 1) y₀ zHat hW]
    change dualZHat g r s lam β μ y₀ ξ k = _; rw [dualZHat_eq]; congr 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i hi ↦ show lam i • (if s (y i) = 0 then g 0 (y i) (ξ i) +
        n' (i + 1) else g (s (y i)) (y i) (ξ i)) = lam i • dualSubgrad g r s lam β μ y₀ ξ i by
        by_cases hsi : s (y i) = 0 <;> simp [n', (Finset.mem_range.1 hi).ne, hsi,
          dualSubgrad_def, y, n]]
    dsimp only [y]; by_cases hsk : s (dualIter g r s lam β μ y₀ ξ k) = 0 <;>
      simp only [n', hsk, ↓reduceIte, add_zero] <;> abel
  have hanch := dualQuadModel_add_reg_eq_quadAnchor_of_grad_eq_zero f g r s lam μ y n' ξ (β k)
    (k + 1) y₀ zHat z hz_grad
  rw [hQ z, hQ zHat]; simp only [quadAnchor_def] at hanch ⊢; linarith

/-- **Dual subproblem global optimality (`eq:super-dual-method`)**. -/
theorem dualIter_succ_mem_argmin [CompleteSpace H] {r : H → EReal}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H)
    (s : H → Fin (m + 1)) (lam β : ℕ → ℝ) (μ : ℝ) (y₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hlam : 0 < lam k) (hW : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k) (z : H) :
    let y := dualIter g r s lam β μ y₀ ξ; let n := dualRegSubgrad g r s lam β μ y₀ ξ
    dualModel f g r s lam μ y n ξ k (y (k + 1)) +
        ((β k / 2 * ‖y (k + 1) - y₀‖ ^ 2 : ℝ) : EReal) ≤
      dualModel f g r s lam μ y n ξ k z + ((β k / 2 * ‖z - y₀‖ ^ 2 : ℝ) : EReal) := by
  dsimp only; set y := dualIter g r s lam β μ y₀ ξ; set n := dualRegSubgrad g r s lam β μ y₀ ξ
  set W := μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k; set zHat := dualZHat g r s lam β μ y₀ ξ k
  have hQz := dualQuadModel_step_add_reg_eq_quadAnchor f g r s lam β μ y₀ ξ k z hW.ne'
  have hQy := dualQuadModel_step_add_reg_eq_quadAnchor f g r s lam β μ y₀ ξ k (y (k + 1)) hW.ne'
  by_cases hk : s (y k) = 0
  · rcases eq_or_ne (r z) ⊤ with hz_top | hz_top
    · conv_rhs => rw [dualModel_def, show dualRegTerm r s lam y k z = ⊤ by
        simp [dualRegTerm_def, hk, hz_top, EReal.coe_mul_top_of_pos hlam], EReal.coe_add_top,
        EReal.top_add_coe]
      exact le_top
    · have hy_top := apply_dualIter_succ_ne_top hr hconv hlsc g s lam β μ y₀ ξ hlam hW hk
      have hτ : 0 < Real.toNNReal (lam k / W) := Real.toNNReal_pos.2 (div_pos hlam hW)
      have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ
        (show y (k + 1) ∈ TauCeti.moreauYosidaResolvent r (Real.toNNReal (lam k / W)) zHat by
          simpa only [show y (k + 1) = TauCeti.proximalMap r (Real.toNNReal (lam k / W)) zHat from
            dualIter_succ_eq_of_eq_zero hk] using
            TauCeti.proximalMap_mem_moreauYosidaResolvent hr hconv hlsc hτ zHat) z
      rw [Real.coe_toNNReal _ (div_pos hlam hW).le, dist_eq_norm, dist_eq_norm,
        norm_sub_rev zHat (y (k + 1)), norm_sub_rev zHat z, ← EReal.coe_toReal hy_top (hr.ne_bot _),
        ← EReal.coe_toReal hz_top (hr.ne_bot z), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin hlam.le
      have hdiv : ∀ u : H, lam k * ((r u).toReal + ‖u - zHat‖ ^ 2 / (2 * (lam k / W))) =
          lam k * (r u).toReal + (W / 2) * ‖u - zHat‖ ^ 2 := fun u ↦ by
        field_simp [hlam.ne', hW.ne']
      rw [hdiv (y (k + 1)), hdiv z] at hmul
      rw [dualModel_eq_coe_of_ne_top f g r s lam μ y n ξ k (hr.ne_bot _) (Or.inr hy_top),
        dualModel_eq_coe_of_ne_top f g r s lam μ y n ξ k (hr.ne_bot _) (Or.inr hz_top),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, dualRealModel_def,
        dualRealModel_def]
      simp only [hk, ↓reduceIte]; simp only [quadAnchor_def] at hQy hQz; linarith
  · rw [dualModel_eq_coe_of_ne_top f g r s lam μ y n ξ k (hr.ne_bot _) (Or.inl hk),
      dualModel_eq_coe_of_ne_top f g r s lam μ y n ξ k (hr.ne_bot _) (Or.inl hk), ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff, dualRealModel_def, dualRealModel_def]
    simp only [hk, ↓reduceIte, add_zero]; rw [hQy, hQz]
    have hyn : dualIter g r s lam β μ y₀ ξ (k + 1) = dualZHat g r s lam β μ y₀ ξ k := by
      rw [dualIter_def, dualState_succ]; dsimp only [dualStep, dualZHat]
      have hk' : s (dualState g r s lam β μ y₀ ξ k).1 ≠ 0 := hk; simp only [hk', ↓reduceIte]
    change quadAnchor _ W zHat (dualIter g r s lam β μ y₀ ξ (k + 1)) ≤ quadAnchor _ W zHat z
    rw [hyn, quadAnchor_self]; exact le_quadAnchor hW.le zHat z

/-- **Lemma 1 (`lem:Mk-minimization`) for `dualIter`**:
`y_{k+1}` uniquely minimizes `dualQuadModel ... (k + 1) z + (β k / 2) * ‖z - y₀‖²`. -/
theorem isMinOn_dualQuadModel_succ_add_reg_iff_eq_dualIter_succ (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1))
    (lam β : ℕ → ℝ) (μ : ℝ) (y₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hW : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k)
    (hlam : s (dualIter g r s lam β μ y₀ ξ k) = 0 → lam k ≠ 0) (z : H) :
    let y := dualIter g r s lam β μ y₀ ξ; let n := dualRegSubgrad g r s lam β μ y₀ ξ
    IsMinOn (fun w ↦ dualQuadModel f g r s lam μ y n ξ (k + 1) w + (β k / 2) * ‖w - y₀‖ ^ 2)
      Set.univ z ↔ z = y (k + 1) := by
  dsimp only; set y := dualIter g r s lam β μ y₀ ξ; set n := dualRegSubgrad g r s lam β μ y₀ ξ
  have hz_grad : (∑ i ∈ Finset.range (k + 1), (lam i • (if s (y i) = 0 then g 0 (y i) (ξ i) +
      n (i + 1) else g (s (y i)) (y i) (ξ i)) + (lam i * μ) • (y (k + 1) - y i))) +
      β k • (y (k + 1) - y₀) = 0 := by
    have hsplit : (∑ i ∈ Finset.range (k + 1), (lam i * μ) • (y (k + 1) - y i)) = (μ * ∑ i ∈
        Finset.range (k + 1), lam i) • (y (k + 1) - y₀) - μ • ∑ i ∈ Finset.range (k + 1),
          lam i • (y i - y₀) := by
      rw [Finset.sum_congr rfl (fun i _ ↦ show (lam i * μ) • (y (k + 1) - y i) =
          (lam i * μ) • (y (k + 1) - y₀) - (lam i * μ) • (y i - y₀) by rw [← smul_sub,
            show (y (k + 1) - y₀) - (y i - y₀) = y (k + 1) - y i by abel]),
        Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_mul, mul_comm _ μ, Finset.smul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, mul_smul]
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ ↦ show lam i • (if s (y i) = 0 then
        g 0 (y i) (ξ i) + n (i + 1) else g (s (y i)) (y i) (ξ i)) =
        lam i • dualSubgrad g r s lam β μ y₀ ξ i by
          by_cases hsi : s (y i) = 0 <;> simp [hsi, dualSubgrad_def, y, n]),
      hsplit, show (∑ i ∈ Finset.range (k + 1), lam i • dualSubgrad g r s lam β μ y₀ ξ i) +
        ((μ * ∑ i ∈ Finset.range (k + 1), lam i) • (y (k + 1) - y₀) - μ •
          ∑ i ∈ Finset.range (k + 1), lam i • (y i - y₀)) + β k • (y (k + 1) - y₀) =
        (μ * ∑ i ∈ Finset.range (k + 1), lam i + β k) • (y (k + 1) - y₀) - μ •
          ∑ i ∈ Finset.range (k + 1), lam i • (y i - y₀) +
          ∑ i ∈ Finset.range (k + 1), lam i • dualSubgrad g r s lam β μ y₀ ξ i by
        rw [add_smul]; abel]
    change (μ * ∑ i ∈ Finset.range (k + 1), lam i + β k) •
        (dualIter g r s lam β μ y₀ ξ (k + 1) - y₀) - _ + _ = 0
    rw [dualIter_succ_eq_formula g r s lam β μ y₀ ξ hW.ne' hlam]; abel
  rw [funext fun w ↦ dualQuadModel_add_reg_eq_quadAnchor_of_grad_eq_zero f g r s lam μ y n ξ (β k)
    (k + 1) y₀ (y (k + 1)) w hz_grad]
  exact isMinOn_quadAnchor_iff hW (y (k + 1)) z

/-- Canonical `quadAnchor` form of `M^{(k)}(z) + (β_k / 2) * ‖z - y₀‖ ^ 2` at `y_{k+1}`. -/
theorem dualQuadModel_succ_add_reg_eq_quadAnchor_dualIter (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1))
    (lam β : ℕ → ℝ) (μ : ℝ) (y₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hW : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k)
    (hlam : s (dualIter g r s lam β μ y₀ ξ k) = 0 → lam k ≠ 0) (z : H) :
    let y := dualIter g r s lam β μ y₀ ξ; let n := dualRegSubgrad g r s lam β μ y₀ ξ
    dualQuadModel f g r s lam μ y n ξ (k + 1) z + (β k / 2) * ‖z - y₀‖ ^ 2 =
      quadAnchor (dualQuadModel f g r s lam μ y n ξ (k + 1) (y (k + 1)) +
        (β k / 2) * ‖y (k + 1) - y₀‖ ^ 2) (μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k)
        (y (k + 1)) z := by
  dsimp only; set y := dualIter g r s lam β μ y₀ ξ; set n := dualRegSubgrad g r s lam β μ y₀ ξ
  have hy := (isMinOn_dualQuadModel_succ_add_reg_iff_eq_dualIter_succ f g r s lam β μ y₀ ξ hW
    hlam (y (k + 1))).2 rfl
  rw [isMinOn_dualQuadModel_succ_add_reg_iff f g r s lam μ y n ξ (β k) k y₀ (y (k + 1)) hW] at hy
  rw [dualQuadModel_succ_add_reg_eq_quadAnchor f g r s lam μ y n ξ (β k) k y₀ z hW.ne', ← hy]

/-- **`lem:Mk-minimization` (`β_k = 0`)**:
`M^{(k)}(z) = sInf (Set.range M^{(k)}) + ((μ * ∑_{i ≤ k} λ_i) / 2) * ‖z - y_{k+1}‖ ^ 2`. -/
theorem dualQuadModel_succ_eq_sInf_add_half_mul_norm_sq_dualIter (f : Fin (m + 1) → H → ℝ)
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1))
    (lam β : ℕ → ℝ) (μ : ℝ) (y₀ : H) (ξ : ℕ → Ω) {k : ℕ}
    (hβ : β k = 0) (hW : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i))
    (hlam : s (dualIter g r s lam β μ y₀ ξ k) = 0 → lam k ≠ 0) (z : H) :
    let y := dualIter g r s lam β μ y₀ ξ; let n := dualRegSubgrad g r s lam β μ y₀ ξ
    dualQuadModel f g r s lam μ y n ξ (k + 1) z =
      sInf (Set.range (dualQuadModel f g r s lam μ y n ξ (k + 1))) +
        ((μ * (∑ i ∈ Finset.range (k + 1), lam i)) / 2) * ‖z - y (k + 1)‖ ^ 2 := by
  dsimp only; have hW' : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k := by simpa [hβ] using hW
  rw [(funext fun w ↦ by simpa [hβ] using (dualQuadModel_succ_add_reg_eq_quadAnchor_dualIter f g r s
    lam β μ y₀ ξ hW' hlam w) : dualQuadModel f g r s lam μ (dualIter g r s lam β μ y₀ ξ)
      (dualRegSubgrad g r s lam β μ y₀ ξ) ξ (k + 1) = quadAnchor (dualQuadModel f g r s lam μ
        (dualIter g r s lam β μ y₀ ξ) (dualRegSubgrad g r s lam β μ y₀ ξ) ξ (k + 1)
          (dualIter g r s lam β μ y₀ ξ (k + 1))) (μ * (∑ i ∈ Finset.range (k + 1), lam i))
        (dualIter g r s lam β μ y₀ ξ (k + 1))), sInf_range_quadAnchor hW.le, quadAnchor_def]
end DualAlgorithmHilbert
end DualAlgorithm

/-! ### 4. Strong convexity bound, `IsConstrainedOpt`, `relaxedObj`, and `switchGap` -/
section ProblemBasics

/-- First-order paraboloid lower bound for an `m`-strongly convex real function with `v ∈ ∂f(x)`. -/
theorem strongConvexOn_add_inner_add_sq_le_of_mem_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → ℝ} {m : ℝ}
    (hf : StrongConvexOn Set.univ m f) {x v : H}
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) (z : H) :
    f x + ⟪v, z - x⟫_ℝ + m / 2 * ‖z - x‖ ^ 2 ≤ f z := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f x + ⟪v, z - x⟫_ℝ + (1 - t) * (m / 2 * ‖z - x‖ ^ 2) ≤
      f z := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb := hf.2 (mem_univ x) (mem_univ z) (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).1 hv ((1 - t) • x + t • z)
    rw [innerₗ_apply_apply, show ((1 - t) • x + t • z) - x = t • (z - x) by module,
      real_inner_smul_left, real_inner_comm] at hsub
    simp only [smul_eq_mul, norm_sub_rev x z] at hcomb
    exact le_of_mul_le_mul_left (by nlinarith) ht.1
  simpa using le_of_tendsto (show Tendsto (fun t : ℝ ↦ f x + ⟪v, z - x⟫_ℝ + (1 - t) * (m / 2 *
    ‖z - x‖ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 (f x + ⟪v, z - x⟫_ℝ + (1 - 0) * (m / 2 * ‖z - x‖ ^ 2))) from
      (by fun_prop : Continuous _).continuousWithinAt) hev

variable {m : ℕ} {H : Type*}

/-- Predicate expressing that `xOpt` is a finite-valued global minimizer of
`(eq:super-problem)`. -/
def IsConstrainedOpt (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (xOpt : H) : Prop :=
  IsConstraintsFeasible f xOpt ∧ r xOpt ≠ ⊥ ∧ r xOpt ≠ ⊤ ∧
    ∀ x : H, IsConstraintsFeasible f x → ((f 0 xOpt : ℝ) : EReal) + r xOpt ≤ (f 0 x : EReal) + r x

/-- Definitional unfolding of `IsConstrainedOpt`. -/
theorem isConstrainedOpt_def (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (xOpt : H) :
    IsConstrainedOpt f r xOpt = (IsConstraintsFeasible f xOpt ∧ r xOpt ≠ ⊥ ∧ r xOpt ≠ ⊤ ∧
      ∀ x : H, IsConstraintsFeasible f x →
        ((f 0 xOpt : ℝ) : EReal) + r xOpt ≤ (f 0 x : EReal) + r x) := rfl

/-- Logical characterization of `IsConstrainedOpt`. -/
@[simp, grind =] theorem isConstrainedOpt_iff {f : Fin (m + 1) → H → ℝ} {r : H → EReal}
    {xOpt : H} : IsConstrainedOpt f r xOpt ↔ IsConstraintsFeasible f xOpt ∧ r xOpt ≠ ⊥ ∧
      r xOpt ≠ ⊤ ∧ ∀ x : H, IsConstraintsFeasible f x →
        ((f 0 xOpt : ℝ) : EReal) + r xOpt ≤ (f 0 x : EReal) + r x := Iff.rfl

/-- An optimal point `xOpt` is constraint-feasible. -/
theorem IsConstrainedOpt.feasible {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {xOpt : H}
    (h : IsConstrainedOpt f r xOpt) : IsConstraintsFeasible f xOpt := h.1

/-- An optimal point `xOpt` has `r xOpt ≠ ⊥`. -/
theorem IsConstrainedOpt.apply_ne_bot {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {xOpt : H}
    (h : IsConstrainedOpt f r xOpt) : r xOpt ≠ ⊥ := h.2.1

/-- An optimal point `xOpt` has `r xOpt ≠ ⊤`. -/
theorem IsConstrainedOpt.apply_ne_top {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {xOpt : H}
    (h : IsConstrainedOpt f r xOpt) : r xOpt ≠ ⊤ := h.2.2.1

/-- Optimality inequality at every constraint-feasible point `x`. -/
theorem IsConstrainedOpt.apply_le {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {xOpt : H}
    (h : IsConstrainedOpt f r xOpt) {x : H} (hx : IsConstraintsFeasible f x) :
    ((f 0 xOpt : ℝ) : EReal) + r xOpt ≤ (f 0 x : EReal) + r x := h.2.2.2 x hx

section InnerProductGaps
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Linearized-regularizer objective lower bound `h_y(x) = f₀ x + (r y).toReal + ⟪n_y, x - y⟫`. -/
def relaxedObj (f₀ : H → ℝ) (r : H → EReal) (y n_y x : H) : ℝ :=
  f₀ x + (r y).toReal + ⟪n_y, x - y⟫_ℝ

/-- Definitional unfolding of `relaxedObj`. -/
theorem relaxedObj_def (f₀ : H → ℝ) (r : H → EReal) (y n_y x : H) :
    relaxedObj f₀ r y n_y x = f₀ x + (r y).toReal + ⟪n_y, x - y⟫_ℝ := rfl

/-- Evaluating `relaxedObj` at `x = y` returns `f₀ y + (r y).toReal`. -/
@[simp, grind =] theorem relaxedObj_self (f₀ : H → ℝ) (r : H → EReal) (y n_y : H) :
    relaxedObj f₀ r y n_y y = f₀ y + (r y).toReal := by simp [relaxedObj_def]

/-- Without regularization (`r = 0`, `n_y = 0`), `relaxedObj` reduces to `f₀ x`. -/
@[simp, grind =] theorem relaxedObj_zero_reg (f₀ : H → ℝ) (y x : H) :
    relaxedObj f₀ (0 : H → EReal) y 0 x = f₀ x := by simp [relaxedObj_def]

/-- Difference `relaxedObj f₀ r y n_y x - relaxedObj f₀ r y n_y y`. -/
theorem relaxedObj_sub_self (f₀ : H → ℝ) (r : H → EReal) (y n_y x : H) :
    relaxedObj f₀ r y n_y x - relaxedObj f₀ r y n_y y = f₀ x - f₀ y + ⟪n_y, x - y⟫_ℝ := by
  simp [relaxedObj_def]; ring

/-- When `n_y ∈ ∂r(y)`, `((relaxedObj f₀ r y n_y x : ℝ) : EReal) ≤ (f₀ x : EReal) + r x`. -/
theorem relaxedObj_coe_le {f₀ : H → ℝ} {r : H → EReal} {y n_y : H}
    (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y) (x : H) :
    ((relaxedObj f₀ r y n_y x : ℝ) : EReal) ≤ (f₀ x : EReal) + r x := by
  have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hn x
  rw [innerₗ_apply_apply, real_inner_comm] at hsub
  have hry_eq : ((r y).toReal : EReal) = r y := EReal.coe_toReal
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hn)
    (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hn)
  rw [relaxedObj_def, EReal.coe_add, EReal.coe_add, hry_eq, add_assoc]
  exact add_le_add_right hsub (f₀ x : EReal)

/-- When `n_y ∈ ∂r(y)` and `r x ≠ ⊤`, `relaxedObj f₀ r y n_y x ≤ f₀ x + (r x).toReal`. -/
theorem relaxedObj_le_add_toReal {f₀ : H → ℝ} {r : H → EReal} {y n_y x : H}
    (hn : n_y ∈ TauCeti.subdifferential (innerₗ H) r y) (hx : r x ≠ ⊤) :
    relaxedObj f₀ r y n_y x ≤ f₀ x + (r x).toReal := by
  have hcoe := relaxedObj_coe_le (f₀ := f₀) hn x
  have hrx : ((r x).toReal : EReal) = r x :=
    EReal.coe_toReal hx (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hn x)
  rw [← hrx, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcoe; exact hcoe

/-- Switching residual `δ_k(y)` from `(eq:delta_k-definition)` at index `idx : Fin (m + 1)`. -/
def switchGap (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (y n_y : H)
    (idx : Fin (m + 1)) (x : H) : ℝ :=
  if idx = 0 then relaxedObj (f 0) r y n_y x - relaxedObj (f 0) r y n_y y else f idx x - f idx y

/-- Definitional unfolding of `switchGap`. -/
theorem switchGap_def (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (y n_y : H)
    (idx : Fin (m + 1)) (x : H) : switchGap f r y n_y idx x = if idx = 0 then
      relaxedObj (f 0) r y n_y x - relaxedObj (f 0) r y n_y y else f idx x - f idx y := rfl

/-- Evaluation of `switchGap` at `idx = 0`. -/
@[simp, grind =] theorem switchGap_zero (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (y n_y x : H) :
    switchGap f r y n_y 0 x = relaxedObj (f 0) r y n_y x - relaxedObj (f 0) r y n_y y := by
  simp [switchGap_def]

/-- Evaluation of `switchGap` at `idx ≠ 0`. -/
@[simp, grind =] theorem switchGap_of_ne_zero (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (y n_y : H)
    {idx : Fin (m + 1)} (hidx : idx ≠ 0) (x : H) :
    switchGap f r y n_y idx x = f idx x - f idx y := by simp [switchGap_def, hidx]

/-- Evaluating `switchGap` at `x = y` returns `0`. -/
@[simp, grind =] theorem switchGap_self (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (y n_y : H)
    (idx : Fin (m + 1)) : switchGap f r y n_y idx y = 0 := by by_cases h : idx = 0 <;> simp [h]

/-- Nonnegativity of `switchGap` at an optimal reference pair `(xOpt, nOpt)`. -/
theorem switchGap_nonneg_of_opt {f : Fin (m + 1) → H → ℝ} {r : H → EReal}
    {xOpt nOpt x : H} {idx : Fin (m + 1)} (hopt : IsConstrainedOpt f r xOpt)
    (hmin : ∀ z : H, IsConstraintsFeasible f z →
      relaxedObj (f 0) r xOpt nOpt xOpt ≤ relaxedObj (f 0) r xOpt nOpt z)
    (hfeas : idx = 0 → IsConstraintsFeasible f x) (hviol : idx ≠ 0 → 0 < f idx x) :
    0 ≤ switchGap f r xOpt nOpt idx x := by
  by_cases h0 : idx = 0
  · subst h0; rw [switchGap_zero]; exact sub_nonneg.2 (hmin x (hfeas rfl))
  · rw [switchGap_of_ne_zero _ _ _ _ h0]
    linarith [hviol h0, isConstraintsFeasible_iff.1 hopt.feasible idx h0]

/-- Piecewise lower bound on `switchGap` at an optimal reference pair `(xOpt, nOpt)`
(`super-results.tex:154–158`). -/
theorem le_switchGap_of_opt {f : Fin (m + 1) → H → ℝ} {r : H → EReal}
    {xOpt nOpt x : H} {idx : Fin (m + 1)} (hopt : IsConstrainedOpt f r xOpt) :
    (if idx = 0 then relaxedObj (f 0) r xOpt nOpt x - (f 0 xOpt + (r xOpt).toReal)
      else f idx x) ≤ switchGap f r xOpt nOpt idx x := by
  by_cases h0 : idx = 0
  · subst h0; simp [switchGap_zero, relaxedObj_self]
  · simp only [h0, ↓reduceIte, switchGap_of_ne_zero _ _ _ _ h0]
    linarith [isConstraintsFeasible_iff.1 hopt.feasible idx h0]

/-- At an infeasible switch `idx ≠ 0`, `0 < switchGap f r xOpt nOpt idx x + f idx xOpt`. -/
theorem switchGap_add_apply_pos_of_ne_zero {f : Fin (m + 1) → H → ℝ} (r : H → EReal)
    (xOpt nOpt : H) {idx : Fin (m + 1)} (hidx : idx ≠ 0) {x : H} (hx : 0 < f idx x) :
    0 < switchGap f r xOpt nOpt idx x + f idx xOpt := by
  rw [switchGap_of_ne_zero f r xOpt nOpt hidx, sub_add_cancel]; exact hx

/-- At `idx ≠ 0` with `0 < f idx x`, a Slater margin `τSL` gives `τSL < switchGap ...`. -/
theorem slater_lt_switchGap_of_ne_zero {f : Fin (m + 1) → H → ℝ} (r : H → EReal) {xSL : H}
    {τSL : ℝ} (hsl : ∀ j : Fin m, f j.succ xSL ≤ -τSL) (nSL : H) {idx : Fin (m + 1)}
    (hidx : idx ≠ 0) {x : H} (hx : 0 < f idx x) : τSL < switchGap f r xSL nSL idx x := by
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hidx; rw [switchGap_of_ne_zero f r xSL nSL hidx, ← hj]
  rw [← hj] at hx; linarith [hx, hsl j]
end InnerProductGaps
end ProblemBasics

/-! ### 5. Structural, base-case, and boundary witnesses -/
section Witnesses

/-- **Positive and negative witness for `IsSwitchingMap`** on `[Nontrivial H]`. -/
theorem exists_isSwitchingMap_and_not_isSwitchingMap {H : Type*} [Nontrivial H] :
    ∃ f : Fin 2 → H → ℝ, (∃ s : H → Fin 2, IsSwitchingMap f s ∧ s ≠ 0 ∧ ∃ x, s x = 0) ∧
      (∃ s' : H → Fin 2, ¬ IsSwitchingMap f s') := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne H
  let f : Fin 2 → H → ℝ := fun i x ↦ if i = 0 then 0 else if x = x₀ then 1 else -1
  refine ⟨f, ⟨defaultSwitch f, isSwitchingMap_defaultSwitch f, fun h0 ↦ ?_, x₁, ?_⟩,
    ⟨fun _ ↦ 0, fun hs ↦ ?_⟩⟩
  · have hle := ((defaultSwitch_eq_zero_iff f x₀).1 (congrFun h0 x₀)) 0
    simp only [f, ↓reduceIte, Fin.isValue, Fin.succ_zero_eq_one, one_ne_zero] at hle; linarith
  · rw [defaultSwitch_eq_zero_iff]; intro j; fin_cases j; simp [f, hne.symm]
  · have hle := ((hs.eq_zero_iff x₀).1 rfl) 0
    simp only [f, ↓reduceIte, Fin.isValue, Fin.succ_zero_eq_one, one_ne_zero] at hle; linarith

/-- **Concrete primal–dual agreement witness** on `ℝ` (`m = 0`, `r = 0`, `μ = 1`, `λ_k = 1`,
`β_k = 1`, `α_k = 1 / (k + 2)`, `x₀ = 2`) with `x_k = y_k = 2 / (k + 1)`. -/
theorem exists_primalIter_eq_dualIter_witness :
    let g : Fin 1 → ℝ → Unit → ℝ := fun _ x _ ↦ x; let s : ℝ → Fin 1 := fun _ ↦ 0
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2); let lam : ℕ → ℝ := fun _ ↦ 1
    let β : ℕ → ℝ := fun _ ↦ 1
    (∀ k : ℕ, primalIter (0 : ℝ → EReal) g s α 2 (fun _ ↦ ()) k =
        dualIter g (0 : ℝ → EReal) s lam β 1 2 (fun _ ↦ ()) k ∧
      primalIter (0 : ℝ → EReal) g s α 2 (fun _ ↦ ()) k = 2 / ((k : ℝ) + 1)) ∧
    primalIter (0 : ℝ → EReal) g s α 2 (fun _ ↦ ()) 1 = 1 ∧
    primalIter (0 : ℝ → EReal) g s α 2 (fun _ ↦ ()) 2 = 2 / 3 := by
  dsimp only; set g : Fin 1 → ℝ → Unit → ℝ := fun _ x _ ↦ x; set s : ℝ → Fin 1 := fun _ ↦ 0
  set α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2); set lam : ℕ → ℝ := fun _ ↦ 1
  set β : ℕ → ℝ := fun _ ↦ 1
  have hprimal : ∀ k : ℕ, primalIter (0 : ℝ → EReal) g s α 2 (fun _ ↦ ()) k = 2 / ((k : ℝ) + 1) :=
    fun k ↦ by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [primalIter_succ, primalStep_zero_reg, ih]; simp only [g, s, α, smul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 2 ≠ 0)]; ring
  have hdual : ∀ k : ℕ, dualIter g (0 : ℝ → EReal) s lam β 1 2 (fun _ ↦ ()) k = 2 / ((k : ℝ) + 1) :=
    fun k ↦ by
      have hS : ∀ n, (dualState g (0 : ℝ → EReal) s lam β 1 2 (fun _ ↦ ()) n).2.1 = 0 := fun n ↦
        by rw [dualState_sum_invariant]; exact Finset.sum_eq_zero fun i _ ↦ by simp [g, lam]
      induction k with
      | zero => norm_num
      | succ k _ =>
        rw [dualIter_def, dualState_succ]; dsimp only [dualStep]; rw [hS k, proximalMap_zero_fun]
        simp only [lam, β, g, s, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          one_mul, zero_add, smul_eq_mul, Nat.cast_add, Nat.cast_one, ite_self]
        field_simp [(by positivity : ((k : ℝ) + 1 + 1) ≠ 0)]; ring
  exact ⟨fun k ↦ ⟨(hprimal k).trans (hdual k).symm, hprimal k⟩, (hprimal 1).trans (by norm_num),
    (hprimal 2).trans (by norm_num)⟩

/-- **Boundary witness for `μ = 0`**: when curvature vanishes and the subgradient is nonzero,
`dualFunModel` is unbounded below on any nontrivial real inner product space `H`. -/
theorem exists_not_bddBelow_dualFunModel_of_zero_curv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (f : Fin 1 → H → ℝ) (g : Fin 1 → H → Unit → H) (s : H → Fin 1) (lam : ℕ → ℝ)
      (y : ℕ → H) (ξ : ℕ → Unit), ¬ BddBelow (Set.range (dualFunModel f g s lam 0 y ξ 0)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨fun _ x ↦ ⟪v, x⟫_ℝ, fun _ _ _ ↦ v, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ (), ?_⟩
  rintro ⟨B, hB⟩; have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  have hle := hB ⟨((- |B| - 1) / ‖v‖ ^ 2) • v, rfl⟩
  simp only [dualFunModel_zero, dualComponentModel_def, one_mul, inner_zero_right, zero_div,
    zero_mul, add_zero, sub_zero, zero_add, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hle
  rw [div_mul_cancel₀ _ hvpos.ne'] at hle; linarith [neg_abs_le B]
end Witnesses
end Papers.arxiv_2305_17323
end
end
