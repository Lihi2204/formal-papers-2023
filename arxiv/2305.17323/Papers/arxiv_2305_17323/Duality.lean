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

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2305_17323.Algorithms

import Mathlib.Probability.Independence.Integration

/-!
# Lagrangian Duality, Gap Functions, and Product-Measure Conditioning (`arXiv:2305.17323`)

Formalizes constrained optimum value `constrainedOptVal`, the Lagrangian minimax characterization
`iInf_iSup_lagrangian_eq_constrainedOptVal`, dual weights and implicit Lagrange multipliers
(`totalDualWeight`, `feasibleDualWeight`, `activeDualWeight`, `lagrangianMultiplier`), normalized
and unnormalized primal/dual gaps (`unnormPrimalVal`, `primalGap`, `dualGap`), deterministic weak
duality for `dualQuadModel`, and a reusable `Measure.infinitePi` prefix-independence and tower
expectation API yielding stochastic weak duality `unnormDualGap_nonneg_of_infinitePi`.

## Main declarations
- **Constrained optimum & Lagrangian minimax**: `constrainedOptVal`, `constrainedOptVal_def`,
  `constrainedOptVal_le`, `le_constrainedOptVal`, `constrainedOptVal_eq_of_isConstrainedOpt`,
  `constrainedOptVal_toReal_eq_of_isConstrainedOpt`, `lagrangian`, `lagrangian_def`,
  `lagrangian_zero`, `lagrangian_le_of_feasible`, `iSup_lagrangian_eq_of_feasible`,
  `iSup_lagrangian_eq_top_of_infeasible`, `iInf_iSup_lagrangian_eq_constrainedOptVal`.
- **Weights, multipliers, primal & dual gaps**: `totalDualWeight`, `totalDualWeight_def`,
  `totalDualWeight_zero`, `totalDualWeight_succ`, `totalDualWeight_nonneg`,
  `totalDualWeight_pos`, `feasibleDualWeight`, `feasibleDualWeight_def`, `feasibleDualWeight_zero`,
  `feasibleDualWeight_succ`, `feasibleDualWeight_nonneg`, `feasibleDualWeight_le_totalDualWeight`,
  `activeDualWeight`, `activeDualWeight_def`, `activeDualWeight_zero`, `activeDualWeight_succ`,
  `activeDualWeight_zero_idx`, `sum_activeDualWeight_eq_totalDualWeight`,
  `activeDualWeight_nonneg`, `lagrangianMultiplier`, `lagrangianMultiplier_def`,
  `lagrangianMultiplier_nonneg`, `feasibleDualWeight_mul_lagrangianMultiplier`,
  `unnormPrimalVal`, `unnormPrimalVal_def`, `unnormPrimalVal_zero`, `unnormPrimalVal_succ`,
  `unnormPrimalVal_sub_eq_sum_switchGap`, `primalGap`, `primalGap_def`,
  `feasibleDualWeight_mul_primalGap`, `primalGap_nonneg_of_opt`, `dualGap`, `dualGap_def`,
  `feasibleDualWeight_mul_dualGap`, `sInf_range_dualQuadModel_div_eq`, `primalGap_add_dualGap_eq`,
  `primalGap_le_and_dualGap_le_of_add_le`.
- **Deterministic weak duality**: `bddBelow_range_dualQuadModel`,
  `dualQuadModel_apply_le_of_subdifferential`, `dualQuadModel_div_feasibleDualWeight_le_lagrangian`,
  `sInf_range_dualQuadModel_le_of_subdifferential`, `dualGap_nonneg_of_subdifferential`.
- **Product-measure conditioning & stochastic weak duality**: `prefixProj`, `prefixProj_def`,
  `prefixProj_apply`, `measurable_prefixProj`, `indepFun_prefixProj_eval`,
  `indepFun_eval_of_eqOn_lt`, `map_prod_eq_of_eqOn_lt`, `lintegral_comp_eval_eq_of_eqOn_lt`,
  `integrable_comp_eval_of_eqOn_lt`, `integral_comp_eval_eq_of_eqOn_lt`,
  `integrable_integral_comp_eval_of_eqOn_lt`, `primalIter_eq_of_eqOn_lt`,
  `dualState_eq_of_eqOn_lt`, `dualIter_eq_of_eqOn_lt`, `dualRegSubgrad_eq_of_eqOn_lt`,
  `measurable_primalIter`, `measurable_dualState`, `measurable_dualIter`,
  `measurable_dualRegSubgrad`, `measurable_dualQuadModel_eval`,
  `measurable_sInf_range_dualQuadModel`, `unnormDualGap_nonneg_of_infinitePi`.
- **Witnesses**: `exists_dualGap_eq_zero_and_pos_witness`,
  `exists_primalGap_eq_zero_and_pos_witness`.

## Source correspondence
Sections 1–2 of `super-results.tex` (`(eq:super-problem)`,
Lagrangian minimax formulation, `(eq:primalgap-definition)`, `(eq:dualgap-definition)`, and
tower-expectation conditioning over i.i.d. `ξ_k`).

## Formalization notes
None.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace
namespace Papers.arxiv_2305_17323

open Optimization

/-! ### 1. Constrained optimum value and Lagrangian minimax -/
section ConstrainedOpt
variable {m : ℕ} {H : Type*}

/-- Extended-real optimal value `p⋆` of the constrained composite problem. -/
def constrainedOptVal (f : Fin (m + 1) → H → ℝ) (r : H → EReal) : EReal :=
  sInf {v | ∃ x, IsConstraintsFeasible f x ∧ v = (f 0 x : EReal) + r x}

/-- Definitional unfolding of `constrainedOptVal`. -/
theorem constrainedOptVal_def (f : Fin (m + 1) → H → ℝ) (r : H → EReal) : constrainedOptVal f r =
    sInf {v | ∃ x, IsConstraintsFeasible f x ∧ v = (f 0 x : EReal) + r x} := rfl

/-- `constrainedOptVal f r` is bounded above by `(f 0 x : EReal) + r x` at every
constraint-feasible point `x`. -/
theorem constrainedOptVal_le {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {x : H}
    (hx : IsConstraintsFeasible f x) : constrainedOptVal f r ≤ (f 0 x : EReal) + r x :=
  sInf_le ⟨x, hx, rfl⟩

/-- Any lower bound `v` on `(f 0 x : EReal) + r x` over all constraint-feasible points `x` lies
below `constrainedOptVal f r`. -/
theorem le_constrainedOptVal {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {v : EReal}
    (hv : ∀ x, IsConstraintsFeasible f x → v ≤ (f 0 x : EReal) + r x) :
    v ≤ constrainedOptVal f r :=
  le_sInf fun _ ⟨x, hx, h⟩ ↦ h ▸ hv x hx

/-- If `xOpt` satisfies `IsConstrainedOpt f r xOpt`, then `constrainedOptVal f r`
equals `(f 0 xOpt : EReal) + r xOpt`. -/
theorem constrainedOptVal_eq_of_isConstrainedOpt {f : Fin (m + 1) → H → ℝ} {r : H → EReal}
    {xOpt : H} (hopt : IsConstrainedOpt f r xOpt) :
    constrainedOptVal f r = (f 0 xOpt : EReal) + r xOpt :=
  le_antisymm (constrainedOptVal_le hopt.feasible)
    (le_constrainedOptVal fun _ hx ↦ hopt.apply_le hx)

/-- Real-valued optimal value `(constrainedOptVal f r).toReal = f 0 xOpt + (r xOpt).toReal`
whenever `IsConstrainedOpt f r xOpt`. -/
theorem constrainedOptVal_toReal_eq_of_isConstrainedOpt {f : Fin (m + 1) → H → ℝ}
    {r : H → EReal} {xOpt : H} (hopt : IsConstrainedOpt f r xOpt) :
    (constrainedOptVal f r).toReal = f 0 xOpt + (r xOpt).toReal := by
  rw [constrainedOptVal_eq_of_isConstrainedOpt hopt,
    EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hopt.apply_ne_top hopt.apply_ne_bot,
    EReal.toReal_coe]

/-- Lagrangian `L(x, u) = f₀(x) + ∑_{j=1}^m u_j f_j(x) + r(x)` with dual multipliers
`u : Fin m → ℝ`. -/
def lagrangian (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (x : H) (u : Fin m → ℝ) : EReal :=
  ((f 0 x + ∑ j : Fin m, u j * f j.succ x : ℝ) : EReal) + r x

/-- Definitional unfolding of `lagrangian`. -/
theorem lagrangian_def (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (x : H) (u : Fin m → ℝ) :
    lagrangian f r x u = ((f 0 x + ∑ j : Fin m, u j * f j.succ x : ℝ) : EReal) + r x := rfl

/-- Evaluating `lagrangian` at zero multipliers `u = 0` gives
`(f 0 x : EReal) + r x`. -/
@[simp, grind =] theorem lagrangian_zero (f : Fin (m + 1) → H → ℝ) (r : H → EReal) (x : H) :
    lagrangian f r x 0 = (f 0 x : EReal) + r x := by
  simp [lagrangian_def]

/-- At a constraint-feasible point `x` and nonnegative multipliers `u`,
`lagrangian f r x u ≤ (f 0 x : EReal) + r x`. -/
theorem lagrangian_le_of_feasible {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {x : H}
    (hx : IsConstraintsFeasible f x) {u : Fin m → ℝ} (hu : ∀ j, 0 ≤ u j) :
    lagrangian f r x u ≤ (f 0 x : EReal) + r x := by
  rw [lagrangian_def]
  have hsum : ∑ j : Fin m, u j * f j.succ x ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hu j) (hx j)
  exact add_le_add (EReal.coe_le_coe_iff.2 (by linarith)) le_rfl

/-- At a constraint-feasible point `x`, taking the supremum over nonnegative dual multipliers
`u : Fin m → ℝ≥0` recovers `(f 0 x : EReal) + r x`. -/
theorem iSup_lagrangian_eq_of_feasible {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {x : H}
    (hx : IsConstraintsFeasible f x) :
    (⨆ u : Fin m → ℝ≥0, lagrangian f r x (fun j ↦ (u j : ℝ))) = (f 0 x : EReal) + r x :=
  le_antisymm (iSup_le fun u ↦ lagrangian_le_of_feasible hx fun j ↦ (u j).2)
    (le_iSup_of_le (0 : Fin m → ℝ≥0)
      (by rw [show (fun j : Fin m ↦ ((0 : Fin m → ℝ≥0) j : ℝ)) = 0 from rfl, lagrangian_zero]))

/-- At an infeasible point `x` with `r x ≠ ⊥`, the dual supremum of `lagrangian`
over `u : Fin m → ℝ≥0` equals `⊤`. -/
theorem iSup_lagrangian_eq_top_of_infeasible {f : Fin (m + 1) → H → ℝ} {r : H → EReal} {x : H}
    (hx : ¬ IsConstraintsFeasible f x) (hr : r x ≠ ⊥) :
    (⨆ u : Fin m → ℝ≥0, lagrangian f r x (fun j ↦ (u j : ℝ))) = ⊤ := by
  classical
  rw [isConstraintsFeasible_def] at hx; push Not at hx
  obtain ⟨j₀, hj₀⟩ := hx
  rcases eq_or_ne (r x) ⊤ with htop | htop
  · refine top_unique (le_iSup_of_le (0 : Fin m → ℝ≥0) ?_)
    rw [show (fun j : Fin m ↦ ((0 : Fin m → ℝ≥0) j : ℝ)) = 0 from rfl, lagrangian_zero, htop]
    simp
  · refine top_unique (le_of_forall_lt fun c hc ↦ ?_)
    induction c using EReal.rec with
    | bot =>
      have h0 : (⊥ : EReal) < lagrangian f r x (fun j ↦ ((0 : Fin m → ℝ≥0) j : ℝ)) := by
        rw [show (fun j : Fin m ↦ ((0 : Fin m → ℝ≥0) j : ℝ)) = 0 from rfl, lagrangian_zero,
          ← EReal.coe_toReal htop hr, ← EReal.coe_add]
        exact (EReal.coe_ne_bot _).bot_lt
      exact lt_of_lt_of_le h0
        (le_iSup (fun v : Fin m → ℝ≥0 ↦ lagrangian f r x (fun j ↦ (v j : ℝ))) (0 : Fin m → ℝ≥0))
    | top => exact False.elim (lt_irrefl ⊤ hc)
    | coe c =>
      let t : ℝ≥0 := Real.toNNReal ((c + 1 - f 0 x - (r x).toReal) / f j₀.succ x + 1)
      let u : Fin m → ℝ≥0 := fun j ↦ if j = j₀ then t else 0
      have hpos : (c + 1 - f 0 x - (r x).toReal) / f j₀.succ x < (t : ℝ) := by
        have hlt : (c + 1 - f 0 x - (r x).toReal) / f j₀.succ x <
            (c + 1 - f 0 x - (r x).toReal) / f j₀.succ x + 1 := lt_add_one _
        exact hlt.trans_le (Real.le_coe_toNNReal _)
      have hmul : c + 1 - f 0 x - (r x).toReal < (t : ℝ) * f j₀.succ x :=
        (div_lt_iff₀ hj₀).1 hpos
      have hval : lagrangian f r x (fun j ↦ (u j : ℝ)) =
          ((f 0 x + (t : ℝ) * f j₀.succ x + (r x).toReal : ℝ) : EReal) := by
        conv_lhs => rw [lagrangian_def, ← EReal.coe_toReal htop hr, ← EReal.coe_add]
        simp only [u, apply_ite NNReal.toReal, NNReal.coe_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hlt : (c : EReal) < lagrangian f r x (fun j ↦ (u j : ℝ)) := by
        rw [hval, EReal.coe_lt_coe_iff]; linarith
      exact lt_of_lt_of_le hlt
        (le_iSup (fun v : Fin m → ℝ≥0 ↦ lagrangian f r x (fun j ↦ (v j : ℝ))) u)

/-- **Lagrangian minimax theorem**: when `∀ x, r x ≠ ⊥`,
`⨅ x, ⨆ u : Fin m → ℝ≥0, lagrangian f r x (fun j ↦ (u j : ℝ)) = constrainedOptVal f r`. -/
theorem iInf_iSup_lagrangian_eq_constrainedOptVal (f : Fin (m + 1) → H → ℝ) {r : H → EReal}
    (hr : ∀ x, r x ≠ ⊥) :
    (⨅ x : H, ⨆ u : Fin m → ℝ≥0, lagrangian f r x (fun j ↦ (u j : ℝ))) = constrainedOptVal f r := by
  refine le_antisymm (le_constrainedOptVal fun x hx ↦ ?_) (le_iInf fun x ↦ ?_)
  · rw [← iSup_lagrangian_eq_of_feasible hx]
    exact iInf_le (fun y ↦ ⨆ u : Fin m → ℝ≥0, lagrangian f r y (fun j ↦ (u j : ℝ))) x
  · by_cases hx : IsConstraintsFeasible f x
    · rw [iSup_lagrangian_eq_of_feasible hx]; exact constrainedOptVal_le hx
    · rw [iSup_lagrangian_eq_top_of_infeasible hx (hr x)]; exact le_top
end ConstrainedOpt

/-! ### 2. Dual weights, multipliers, primal gap, and dual gap -/
section WeightsAndGaps
section WeightDefs
variable {m : ℕ} {H : Type*}

/-- Total dual weight `Λ_T = ∑ k < T, λ_k`. -/
def totalDualWeight (lam : ℕ → ℝ) (T : ℕ) : ℝ := ∑ k ∈ Finset.range T, lam k

/-- Definitional unfolding of `totalDualWeight`. -/
theorem totalDualWeight_def (lam : ℕ → ℝ) (T : ℕ) :
    totalDualWeight lam T = ∑ k ∈ Finset.range T, lam k := rfl

/-- At `T = 0`, `totalDualWeight` vanishes. -/
@[simp, grind =] theorem totalDualWeight_zero (lam : ℕ → ℝ) : totalDualWeight lam 0 = 0 := by
  simp [totalDualWeight_def]

/-- Step recurrence of `totalDualWeight`. -/
theorem totalDualWeight_succ (lam : ℕ → ℝ) (T : ℕ) :
    totalDualWeight lam (T + 1) = totalDualWeight lam T + lam T := by
  simp [totalDualWeight_def, Finset.sum_range_succ]

/-- Nonnegativity of `totalDualWeight` when `∀ k < T, 0 ≤ lam k`. -/
theorem totalDualWeight_nonneg {lam : ℕ → ℝ} {T : ℕ} (hlam : ∀ k < T, 0 ≤ lam k) :
    0 ≤ totalDualWeight lam T :=
  Finset.sum_nonneg fun k hk ↦ hlam k (Finset.mem_range.1 hk)

/-- Strict positivity of `totalDualWeight` when `0 < T` and `∀ k < T, 0 < lam k`. -/
theorem totalDualWeight_pos {lam : ℕ → ℝ} {T : ℕ} (hT : 0 < T) (hlam : ∀ k < T, 0 < lam k) :
    0 < totalDualWeight lam T :=
  Finset.sum_pos (fun k hk ↦ hlam k (Finset.mem_range.1 hk)) (Finset.nonempty_range_iff.2 hT.ne')

/-- Accumulated weight `∑_{k < T : s(y_k) = 0} λ_k` on feasible steps. -/
def feasibleDualWeight (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (y : ℕ → H) (T : ℕ) : ℝ :=
  ∑ k ∈ Finset.range T, if s (y k) = 0 then lam k else 0

/-- Definitional unfolding of `feasibleDualWeight`. -/
theorem feasibleDualWeight_def (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (y : ℕ → H) (T : ℕ) :
    feasibleDualWeight s lam y T = ∑ k ∈ Finset.range T, if s (y k) = 0 then lam k else 0 := rfl

/-- At `T = 0`, `feasibleDualWeight` vanishes. -/
@[simp, grind =] theorem feasibleDualWeight_zero (s : H → Fin (m + 1)) (lam : ℕ → ℝ)
    (y : ℕ → H) : feasibleDualWeight s lam y 0 = 0 := by simp [feasibleDualWeight_def]

/-- Step recurrence of `feasibleDualWeight`. -/
theorem feasibleDualWeight_succ (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (y : ℕ → H) (T : ℕ) :
    feasibleDualWeight s lam y (T + 1) =
      feasibleDualWeight s lam y T + if s (y T) = 0 then lam T else 0 := by
  simp [feasibleDualWeight_def, Finset.sum_range_succ]

/-- Nonnegativity of `feasibleDualWeight` when `∀ k < T, 0 ≤ lam k`. -/
theorem feasibleDualWeight_nonneg {s : H → Fin (m + 1)} {lam : ℕ → ℝ} {y : ℕ → H} {T : ℕ}
    (hlam : ∀ k < T, 0 ≤ lam k) : 0 ≤ feasibleDualWeight s lam y T :=
  Finset.sum_nonneg fun k hk ↦ by split_ifs <;> [exact hlam k (Finset.mem_range.1 hk); exact le_rfl]

/-- Upper bound `feasibleDualWeight s lam y T ≤ totalDualWeight lam T` when `∀ k < T, 0 ≤ lam k`. -/
theorem feasibleDualWeight_le_totalDualWeight {s : H → Fin (m + 1)} {lam : ℕ → ℝ} {y : ℕ → H}
    {T : ℕ} (hlam : ∀ k < T, 0 ≤ lam k) :
    feasibleDualWeight s lam y T ≤ totalDualWeight lam T :=
  Finset.sum_le_sum fun k hk ↦ by split_ifs <;> [exact le_rfl; exact hlam k (Finset.mem_range.1 hk)]

/-- Accumulated weight `∑_{k < T : s(y_k) = idx} λ_k` on steps selecting index `idx`. -/
def activeDualWeight (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (y : ℕ → H) (T : ℕ)
    (idx : Fin (m + 1)) : ℝ := ∑ k ∈ Finset.range T, if s (y k) = idx then lam k else 0

/-- Definitional unfolding of `activeDualWeight`. -/
theorem activeDualWeight_def (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (y : ℕ → H) (T : ℕ)
    (idx : Fin (m + 1)) : activeDualWeight s lam y T idx =
      ∑ k ∈ Finset.range T, if s (y k) = idx then lam k else 0 := rfl

/-- At `T = 0`, `activeDualWeight` vanishes. -/
@[simp, grind =] theorem activeDualWeight_zero (s : H → Fin (m + 1)) (lam : ℕ → ℝ)
    (y : ℕ → H) (idx : Fin (m + 1)) : activeDualWeight s lam y 0 idx = 0 := by
  simp [activeDualWeight_def]

/-- Step recurrence of `activeDualWeight`. -/
theorem activeDualWeight_succ (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (y : ℕ → H) (T : ℕ)
    (idx : Fin (m + 1)) : activeDualWeight s lam y (T + 1) idx =
      activeDualWeight s lam y T idx + if s (y T) = idx then lam T else 0 := by
  simp [activeDualWeight_def, Finset.sum_range_succ]

/-- `activeDualWeight` at index `0` equals `feasibleDualWeight`. -/
theorem activeDualWeight_zero_idx (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (y : ℕ → H) (T : ℕ) :
    activeDualWeight s lam y T 0 = feasibleDualWeight s lam y T := rfl

/-- Partition of total dual weight across all switching indices `idx : Fin (m + 1)`. -/
theorem sum_activeDualWeight_eq_totalDualWeight (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (y : ℕ → H)
    (T : ℕ) : (∑ idx : Fin (m + 1), activeDualWeight s lam y T idx) = totalDualWeight lam T := by
  simp only [activeDualWeight_def, totalDualWeight_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Nonnegativity of `activeDualWeight` when `∀ k < T, 0 ≤ lam k`. -/
theorem activeDualWeight_nonneg {s : H → Fin (m + 1)} {lam : ℕ → ℝ} {y : ℕ → H} {T : ℕ}
    (hlam : ∀ k < T, 0 ≤ lam k) (idx : Fin (m + 1)) : 0 ≤ activeDualWeight s lam y T idx :=
  Finset.sum_nonneg fun k hk ↦ by split_ifs <;> [exact hlam k (Finset.mem_range.1 hk); exact le_rfl]

/-- Implicit Lagrange multiplier
`u_j = (∑_{k < T : s(y_k) = j+1} λ_k) / (∑_{k < T : s(y_k) = 0} λ_k)` associated with the
`j`-th constraint. -/
def lagrangianMultiplier (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (y : ℕ → H) (T : ℕ)
    (j : Fin m) : ℝ := activeDualWeight s lam y T j.succ / feasibleDualWeight s lam y T

/-- Definitional unfolding of `lagrangianMultiplier`. -/
theorem lagrangianMultiplier_def (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (y : ℕ → H) (T : ℕ)
    (j : Fin m) : lagrangianMultiplier s lam y T j =
      activeDualWeight s lam y T j.succ / feasibleDualWeight s lam y T := rfl

/-- Nonnegativity of `lagrangianMultiplier` when `∀ k < T, 0 ≤ lam k`. -/
theorem lagrangianMultiplier_nonneg {s : H → Fin (m + 1)} {lam : ℕ → ℝ} {y : ℕ → H} {T : ℕ}
    (hlam : ∀ k < T, 0 ≤ lam k) (j : Fin m) : 0 ≤ lagrangianMultiplier s lam y T j :=
  div_nonneg (activeDualWeight_nonneg hlam j.succ) (feasibleDualWeight_nonneg hlam)

/-- Clearing the feasible-weight denominator in `lagrangianMultiplier` when
`feasibleDualWeight s lam y T ≠ 0`. -/
theorem feasibleDualWeight_mul_lagrangianMultiplier {s : H → Fin (m + 1)} {lam : ℕ → ℝ}
    {y : ℕ → H} {T : ℕ} (hfeas : feasibleDualWeight s lam y T ≠ 0) (j : Fin m) :
    feasibleDualWeight s lam y T * lagrangianMultiplier s lam y T j =
      activeDualWeight s lam y T j.succ := by
  rw [lagrangianMultiplier_def, mul_div_cancel₀ _ hfeas]
end WeightDefs

section GapDefs
variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unnormalized weighted feasible relaxed objective sum
`∑_{k < T : s(x_k) = 0} λ_k h_{xOpt}(x_k)`. -/
def unnormPrimalVal (f₀ : H → ℝ) (r : H → EReal) (s : H → Fin (m + 1)) (lam : ℕ → ℝ)
    (x : ℕ → H) (xOpt nOpt : H) (T : ℕ) : ℝ :=
  ∑ k ∈ Finset.range T, if s (x k) = 0 then lam k * relaxedObj f₀ r xOpt nOpt (x k) else 0

/-- Definitional unfolding of `unnormPrimalVal`. -/
theorem unnormPrimalVal_def (f₀ : H → ℝ) (r : H → EReal) (s : H → Fin (m + 1)) (lam : ℕ → ℝ)
    (x : ℕ → H) (xOpt nOpt : H) (T : ℕ) : unnormPrimalVal f₀ r s lam x xOpt nOpt T =
      ∑ k ∈ Finset.range T, if s (x k) = 0 then lam k * relaxedObj f₀ r xOpt nOpt (x k) else 0 :=
  rfl

/-- At `T = 0`, `unnormPrimalVal` vanishes. -/
@[simp, grind =] theorem unnormPrimalVal_zero (f₀ : H → ℝ) (r : H → EReal) (s : H → Fin (m + 1))
    (lam : ℕ → ℝ) (x : ℕ → H) (xOpt nOpt : H) : unnormPrimalVal f₀ r s lam x xOpt nOpt 0 = 0 := by
  simp [unnormPrimalVal_def]

/-- Step recurrence of `unnormPrimalVal`. -/
theorem unnormPrimalVal_succ (f₀ : H → ℝ) (r : H → EReal) (s : H → Fin (m + 1)) (lam : ℕ → ℝ)
    (x : ℕ → H) (xOpt nOpt : H) (T : ℕ) : unnormPrimalVal f₀ r s lam x xOpt nOpt (T + 1) =
      unnormPrimalVal f₀ r s lam x xOpt nOpt T +
        if s (x T) = 0 then lam T * relaxedObj f₀ r xOpt nOpt (x T) else 0 := by
  simp [unnormPrimalVal_def, Finset.sum_range_succ]

/-- Unnormalized primal gap expressed as the weighted sum of feasible `switchGap`
residuals. -/
theorem unnormPrimalVal_sub_eq_sum_switchGap (f : Fin (m + 1) → H → ℝ) (r : H → EReal)
    (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (x : ℕ → H) (xOpt nOpt : H) (T : ℕ) :
    unnormPrimalVal (f 0) r s lam x xOpt nOpt T -
        feasibleDualWeight s lam x T * (f 0 xOpt + (r xOpt).toReal) =
      ∑ k ∈ Finset.range T, if s (x k) = 0 then lam k * switchGap f r xOpt nOpt 0 (x k) else 0 := by
  rw [unnormPrimalVal_def, feasibleDualWeight_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : s (x k) = 0
  · simp only [hk, ↓reduceIte, switchGap_zero, relaxedObj_self]; ring
  · simp [hk]

/-- Normalized primal gap `(eq:primalgap-definition)` with respect to `(xOpt, nOpt)`. -/
def primalGap (f₀ : H → ℝ) (r : H → EReal) (s : H → Fin (m + 1)) (lam : ℕ → ℝ)
    (x : ℕ → H) (xOpt nOpt : H) (T : ℕ) : ℝ :=
  unnormPrimalVal f₀ r s lam x xOpt nOpt T / feasibleDualWeight s lam x T -
    (f₀ xOpt + (r xOpt).toReal)

/-- Definitional unfolding of `primalGap`. -/
theorem primalGap_def (f₀ : H → ℝ) (r : H → EReal) (s : H → Fin (m + 1)) (lam : ℕ → ℝ)
    (x : ℕ → H) (xOpt nOpt : H) (T : ℕ) : primalGap f₀ r s lam x xOpt nOpt T =
      unnormPrimalVal f₀ r s lam x xOpt nOpt T / feasibleDualWeight s lam x T -
        (f₀ xOpt + (r xOpt).toReal) := rfl

/-- Clearing the feasible-weight denominator in `primalGap` when
`feasibleDualWeight s lam x T ≠ 0`. -/
theorem feasibleDualWeight_mul_primalGap (f₀ : H → ℝ) (r : H → EReal) (s : H → Fin (m + 1))
    (lam : ℕ → ℝ) (x : ℕ → H) (xOpt nOpt : H) {T : ℕ} (hfeas : feasibleDualWeight s lam x T ≠ 0) :
    feasibleDualWeight s lam x T * primalGap f₀ r s lam x xOpt nOpt T =
      unnormPrimalVal f₀ r s lam x xOpt nOpt T -
        feasibleDualWeight s lam x T * (f₀ xOpt + (r xOpt).toReal) := by
  rw [primalGap_def, mul_sub, mul_div_cancel₀ _ hfeas]

/-- Nonnegativity of `primalGap` when `xOpt` minimizes `relaxedObj (f 0) r xOpt nOpt`
over feasible points, `s` is a valid switching map for `f`, `0 ≤ lam k`, and
`0 < feasibleDualWeight s lam x T`. -/
theorem primalGap_nonneg_of_opt {f : Fin (m + 1) → H → ℝ} {r : H → EReal}
    {s : H → Fin (m + 1)} (hs : IsSwitchingMap f s) {lam : ℕ → ℝ} {x : ℕ → H}
    {xOpt nOpt : H} {T : ℕ} (hlam : ∀ k < T, 0 ≤ lam k)
    (hmin : ∀ z : H, IsConstraintsFeasible f z →
      relaxedObj (f 0) r xOpt nOpt xOpt ≤ relaxedObj (f 0) r xOpt nOpt z)
    (hfeas : 0 < feasibleDualWeight s lam x T) :
    0 ≤ primalGap (f 0) r s lam x xOpt nOpt T := by
  refine nonneg_of_mul_nonneg_right ?_ hfeas
  rw [feasibleDualWeight_mul_primalGap (f 0) r s lam x xOpt nOpt hfeas.ne',
    unnormPrimalVal_sub_eq_sum_switchGap]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  by_cases hsk : s (x k) = 0
  · simp only [hsk, ↓reduceIte, switchGap_zero]
    exact mul_nonneg (hlam k (Finset.mem_range.1 hk))
      (sub_nonneg.2 (hmin (x k) ((hs.eq_zero_iff (x k)).1 hsk)))
  · simp [hsk]

/-- Normalized dual gap `(eq:dualgap-definition)` from `dualQuadModel ... T`. -/
def dualGap (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H) (r : H → EReal)
    (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (μ : ℝ) (y n : ℕ → H) (ξ : ℕ → Ω) (xOpt : H)
    (T : ℕ) : ℝ :=
  f 0 xOpt + (r xOpt).toReal -
    sInf (Set.range (dualQuadModel f g r s lam μ y n ξ T)) / feasibleDualWeight s lam y T

/-- Definitional unfolding of `dualGap`. -/
theorem dualGap_def (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H) (r : H → EReal)
    (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (μ : ℝ) (y n : ℕ → H) (ξ : ℕ → Ω) (xOpt : H)
    (T : ℕ) : dualGap f g r s lam μ y n ξ xOpt T = f 0 xOpt + (r xOpt).toReal -
      sInf (Set.range (dualQuadModel f g r s lam μ y n ξ T)) / feasibleDualWeight s lam y T := rfl

/-- Clearing the feasible-weight denominator in `dualGap` when
`feasibleDualWeight s lam y T ≠ 0`. -/
theorem feasibleDualWeight_mul_dualGap (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H)
    (r : H → EReal) (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (μ : ℝ) (y n : ℕ → H) (ξ : ℕ → Ω)
    (xOpt : H) {T : ℕ} (hfeas : feasibleDualWeight s lam y T ≠ 0) :
    feasibleDualWeight s lam y T * dualGap f g r s lam μ y n ξ xOpt T =
      feasibleDualWeight s lam y T * (f 0 xOpt + (r xOpt).toReal) -
        sInf (Set.range (dualQuadModel f g r s lam μ y n ξ T)) := by
  rw [dualGap_def, mul_sub, mul_div_cancel₀ _ hfeas]

/-- Scaling invariance of `sInf` for `(eq:dualgap-definition)` (`super-results.tex:309`) when
`0 ≤ feasibleDualWeight s lam y T`. -/
theorem sInf_range_dualQuadModel_div_eq (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H)
    (r : H → EReal) (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (μ : ℝ) (y n : ℕ → H) (ξ : ℕ → Ω)
    {T : ℕ} (hfeas : 0 ≤ feasibleDualWeight s lam y T) :
    sInf (Set.range (fun z ↦
      dualQuadModel f g r s lam μ y n ξ T z / feasibleDualWeight s lam y T)) =
      sInf (Set.range (dualQuadModel f g r s lam μ y n ξ T)) / feasibleDualWeight s lam y T := by
  have hsmul := Real.sInf_smul_of_nonneg (inv_nonneg.2 hfeas)
    (Set.range (dualQuadModel f g r s lam μ y n ξ T))
  rw [Set.smul_set_range] at hsmul
  simpa only [smul_eq_mul, inv_mul_eq_div] using hsmul

/-- Cancellation of `f 0 xOpt + (r xOpt).toReal` in the computable primal-dual gap
`primalGap + dualGap` (`super-intro.tex:53, 63`, `super-numerics.tex:25`). -/
theorem primalGap_add_dualGap_eq (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H)
    (r : H → EReal) (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (μ : ℝ) (x n : ℕ → H)
    (ξ : ℕ → Ω) (xOpt nOpt : H) (T : ℕ) :
    primalGap (f 0) r s lam x xOpt nOpt T + dualGap f g r s lam μ x n ξ xOpt T =
      (unnormPrimalVal (f 0) r s lam x xOpt nOpt T -
        sInf (Set.range (dualQuadModel f g r s lam μ x n ξ T))) /
        feasibleDualWeight s lam x T := by
  rw [primalGap_def, dualGap_def]
  ring

/-- Computable primal-dual stopping certificate (`super-intro.tex:53, 63`, `super-numerics.tex:25`):
when `0 ≤ primalGap` and `0 ≤ dualGap`, `primalGap + dualGap ≤ ε` certifies `ε`-accuracy for
both primal and dual gaps simultaneously. -/
theorem primalGap_le_and_dualGap_le_of_add_le {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {lam : ℕ → ℝ} {μ : ℝ}
    {x n : ℕ → H} {ξ : ℕ → Ω} {xOpt nOpt : H} {T : ℕ} {ε : ℝ}
    (hp : 0 ≤ primalGap (f 0) r s lam x xOpt nOpt T)
    (hd : 0 ≤ dualGap f g r s lam μ x n ξ xOpt T)
    (hle : primalGap (f 0) r s lam x xOpt nOpt T + dualGap f g r s lam μ x n ξ xOpt T ≤ ε) :
    primalGap (f 0) r s lam x xOpt nOpt T ≤ ε ∧ dualGap f g r s lam μ x n ξ xOpt T ≤ ε :=
  ⟨by linarith, by linarith⟩
end GapDefs
end WeightsAndGaps

/-! ### 3. Deterministic weak duality for `dualQuadModel` -/
section DeterministicWeakDuality
variable {m : ℕ} {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `dualQuadModel ... T` is bounded below whenever `T = 0` or
`0 < μ * totalDualWeight lam T`. -/
theorem bddBelow_range_dualQuadModel (f : Fin (m + 1) → H → ℝ) (g : Fin (m + 1) → H → Ω → H)
    (r : H → EReal) (s : H → Fin (m + 1)) (lam : ℕ → ℝ) (μ : ℝ) (y n : ℕ → H) (ξ : ℕ → Ω)
    {T : ℕ} (hW : 0 < T → 0 < μ * totalDualWeight lam T) :
    BddBelow (Set.range (dualQuadModel f g r s lam μ y n ξ T)) := by
  cases T with
  | zero =>
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [dualQuadModel_zero]
  | succ k =>
    have hWpos : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) := by
      simpa only [totalDualWeight_def] using hW (Nat.succ_pos k)
    refine ⟨sInf (Set.range (dualQuadModel f g r s lam μ y n ξ (k + 1))), ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [dualQuadModel_succ_eq_sInf_add_half_mul_norm_sq f g r s lam μ y n ξ k z hWpos]
    have hsq : 0 ≤ (μ * (∑ i ∈ Finset.range (k + 1), lam i)) / 2 * ‖z - (μ * (∑ i ∈ Finset.range
        (k + 1), lam i))⁻¹ • ∑ i ∈ Finset.range (k + 1), ((μ * lam i) • y i - lam i •
          (if s (y i) = 0 then g 0 (y i) (ξ i) + n (i + 1) else g (s (y i)) (y i) (ξ i)))‖ ^ 2 :=
      mul_nonneg (div_nonneg hWpos.le (by norm_num)) (sq_nonneg _)
    linarith

/-- Pointwise Lagrangian upper bound for `dualQuadModel` under strong convexity and
subgradient containment. -/
theorem dualQuadModel_apply_le_of_subdifferential {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {lam : ℕ → ℝ} {μ : ℝ}
    {y n : ℕ → H} {ξ : ℕ → Ω} {T : ℕ}
    (hf : ∀ idx : Fin (m + 1), StrongConvexOn Set.univ μ (f idx))
    (hlam : ∀ i < T, 0 ≤ lam i)
    (hg : ∀ i < T, g (s (y i)) (y i) (ξ i) ∈
      TauCeti.subdifferential (innerₗ H) (fun w ↦ (f (s (y i)) w : EReal)) (y i))
    (hn : ∀ i < T, s (y i) = 0 → n (i + 1) ∈ TauCeti.subdifferential (innerₗ H) r (y (i + 1)))
    {z : H} (hz : r z ≠ ⊤) :
    dualQuadModel f g r s lam μ y n ξ T z ≤
      feasibleDualWeight s lam y T * (f 0 z + (r z).toReal) +
        ∑ j : Fin m, activeDualWeight s lam y T j.succ * f j.succ z := by
  rw [dualQuadModel_def, dualLinearizedRegModel_def]
  have hcomp : ∑ i ∈ Finset.range T, lam i * dualComponentModel f g s μ y ξ i z ≤
      ∑ i ∈ Finset.range T, lam i * f (s (y i)) z := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiT := Finset.mem_range.1 hi
    have hle := strongConvexOn_add_inner_add_sq_le_of_mem_subdifferential
      (hf (s (y i))) (hg i hiT) z
    rw [← dualComponentModel_def] at hle
    exact mul_le_mul_of_nonneg_left hle (hlam i hiT)
  have hreg : (∑ i ∈ Finset.range T, if s (y i) = 0 then
        lam i * ((r (y (i + 1))).toReal + ⟪n (i + 1), z - y (i + 1)⟫_ℝ) else 0) ≤
      feasibleDualWeight s lam y T * (r z).toReal := by
    rw [feasibleDualWeight_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiT := Finset.mem_range.1 hi
    by_cases hsi : s (y i) = 0
    · simp only [hsi, ↓reduceIte]
      have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hn i hiT hsi) hz
      rw [innerₗ_apply_apply, real_inner_comm] at hle
      exact mul_le_mul_of_nonneg_left hle (hlam i hiT)
    · simp [hsi]
  have hsplit : (∑ i ∈ Finset.range T, lam i * f (s (y i)) z) =
      feasibleDualWeight s lam y T * f 0 z +
        ∑ j : Fin m, activeDualWeight s lam y T j.succ * f j.succ z := by
    have hidx : ∀ i : ℕ, lam i * f (s (y i)) z =
        ∑ idx : Fin (m + 1), if s (y i) = idx then lam i * f idx z else 0 := fun i ↦ by
      simp
    rw [Finset.sum_congr rfl (fun i _ ↦ hidx i), Finset.sum_comm, Fin.sum_univ_succ]
    simp only [feasibleDualWeight_def, activeDualWeight_def, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        split_ifs <;> simp
  linarith

/-- Normalized Lagrangian upper bound relating `dualQuadModel`,
`lagrangianMultiplier`, and `lagrangian` when
`0 < feasibleDualWeight s lam y T` and `r z` is finite. -/
theorem dualQuadModel_div_feasibleDualWeight_le_lagrangian {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {lam : ℕ → ℝ} {μ : ℝ}
    {y n : ℕ → H} {ξ : ℕ → Ω} {T : ℕ}
    (hf : ∀ idx : Fin (m + 1), StrongConvexOn Set.univ μ (f idx))
    (hlam : ∀ i < T, 0 ≤ lam i)
    (hg : ∀ i < T, g (s (y i)) (y i) (ξ i) ∈
      TauCeti.subdifferential (innerₗ H) (fun w ↦ (f (s (y i)) w : EReal)) (y i))
    (hn : ∀ i < T, s (y i) = 0 → n (i + 1) ∈ TauCeti.subdifferential (innerₗ H) r (y (i + 1)))
    (hfeas_w : 0 < feasibleDualWeight s lam y T) {z : H} (hz_bot : r z ≠ ⊥) (hz_top : r z ≠ ⊤) :
    ((dualQuadModel f g r s lam μ y n ξ T z / feasibleDualWeight s lam y T : ℝ) : EReal) ≤
      lagrangian f r z (lagrangianMultiplier s lam y T) := by
  have hle := dualQuadModel_apply_le_of_subdifferential hf hlam hg hn hz_top
  have hdiv : dualQuadModel f g r s lam μ y n ξ T z / feasibleDualWeight s lam y T ≤
      f 0 z + ∑ j : Fin m, lagrangianMultiplier s lam y T j * f j.succ z + (r z).toReal := by
    rw [div_le_iff₀ hfeas_w]
    calc
      dualQuadModel f g r s lam μ y n ξ T z
          ≤ feasibleDualWeight s lam y T * (f 0 z + (r z).toReal) +
              ∑ j : Fin m, activeDualWeight s lam y T j.succ * f j.succ z := hle
      _ = (f 0 z + ∑ j : Fin m, lagrangianMultiplier s lam y T j * f j.succ z + (r z).toReal) *
            feasibleDualWeight s lam y T := by
          rw [add_mul, add_mul, Finset.sum_mul]
          have hsum : ∑ j : Fin m,
              lagrangianMultiplier s lam y T j * f j.succ z * feasibleDualWeight s lam y T =
              ∑ j : Fin m, activeDualWeight s lam y T j.succ * f j.succ z := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_assoc, mul_comm (f j.succ z), ← mul_assoc,
              mul_comm (lagrangianMultiplier s lam y T j),
              feasibleDualWeight_mul_lagrangianMultiplier hfeas_w.ne' j]
          rw [hsum]; ring
  rw [lagrangian_def, ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hdiv

/-- Deterministic weak duality bound on `sInf (Set.range (dualQuadModel ... T))` at any
constraint-feasible point `z` with `r z ≠ ⊤`. -/
theorem sInf_range_dualQuadModel_le_of_subdifferential {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {lam : ℕ → ℝ} {μ : ℝ}
    {y n : ℕ → H} {ξ : ℕ → Ω} {T : ℕ}
    (hf : ∀ idx : Fin (m + 1), StrongConvexOn Set.univ μ (f idx))
    (hlam : ∀ i < T, 0 ≤ lam i) (hW : 0 < T → 0 < μ * totalDualWeight lam T)
    (hg : ∀ i < T, g (s (y i)) (y i) (ξ i) ∈
      TauCeti.subdifferential (innerₗ H) (fun w ↦ (f (s (y i)) w : EReal)) (y i))
    (hn : ∀ i < T, s (y i) = 0 → n (i + 1) ∈ TauCeti.subdifferential (innerₗ H) r (y (i + 1)))
    {z : H} (hz_feas : IsConstraintsFeasible f z) (hz_top : r z ≠ ⊤) :
    sInf (Set.range (dualQuadModel f g r s lam μ y n ξ T)) ≤
      feasibleDualWeight s lam y T * (f 0 z + (r z).toReal) := by
  have hbdd := bddBelow_range_dualQuadModel f g r s lam μ y n ξ hW
  have hle := (csInf_le hbdd ⟨z, rfl⟩).trans
    (dualQuadModel_apply_le_of_subdifferential hf hlam hg hn hz_top)
  have hcon : ∑ j : Fin m, activeDualWeight s lam y T j.succ * f j.succ z ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (activeDualWeight_nonneg hlam j.succ) (hz_feas j)
  linarith

/-- Nonnegativity of `dualGap` under strong convexity, subgradient containment,
constraint feasibility of `xOpt` with `r xOpt ≠ ⊤`, `0 < μ`, and `0 < feasibleDualWeight`. -/
theorem dualGap_nonneg_of_subdifferential {f : Fin (m + 1) → H → ℝ}
    {g : Fin (m + 1) → H → Ω → H} {r : H → EReal} {s : H → Fin (m + 1)} {lam : ℕ → ℝ} {μ : ℝ}
    {y n : ℕ → H} {ξ : ℕ → Ω} {xOpt : H} {T : ℕ}
    (hf : ∀ idx : Fin (m + 1), StrongConvexOn Set.univ μ (f idx))
    (hlam : ∀ i < T, 0 ≤ lam i) (hμ : 0 < μ)
    (hg : ∀ i < T, g (s (y i)) (y i) (ξ i) ∈
      TauCeti.subdifferential (innerₗ H) (fun w ↦ (f (s (y i)) w : EReal)) (y i))
    (hn : ∀ i < T, s (y i) = 0 → n (i + 1) ∈ TauCeti.subdifferential (innerₗ H) r (y (i + 1)))
    (hxOpt_feas : IsConstraintsFeasible f xOpt) (hxOpt_top : r xOpt ≠ ⊤)
    (hfeas_w : 0 < feasibleDualWeight s lam y T) :
    0 ≤ dualGap f g r s lam μ y n ξ xOpt T := by
  have hW : 0 < T → 0 < μ * totalDualWeight lam T := fun _ ↦
    mul_pos hμ (hfeas_w.trans_le (feasibleDualWeight_le_totalDualWeight hlam))
  refine nonneg_of_mul_nonneg_right ?_ hfeas_w
  rw [feasibleDualWeight_mul_dualGap f g r s lam μ y n ξ xOpt hfeas_w.ne']
  linarith [sInf_range_dualQuadModel_le_of_subdifferential hf hlam hW hg hn hxOpt_feas hxOpt_top]
end DeterministicWeakDuality

/-! ### 4. Product-measure prefix independence, measurability, and stochastic weak duality -/
section InfinitePiConditioning

/-- Prefix projection sending `ω : ℕ → Ω` to its initial segment on `Fin k`. -/
def prefixProj {Ω : Type*} (k : ℕ) (ω : ℕ → Ω) : Fin k → Ω := fun i ↦ ω i.1

/-- Definitional unfolding of `prefixProj`. -/
theorem prefixProj_def {Ω : Type*} (k : ℕ) (ω : ℕ → Ω) :
    prefixProj k ω = fun i ↦ ω i.1 := rfl

/-- Coordinate evaluation of `prefixProj`. -/
@[simp, grind =] theorem prefixProj_apply {Ω : Type*} (k : ℕ) (ω : ℕ → Ω) (i : Fin k) :
    prefixProj k ω i = ω i.1 := rfl

/-- Measurability of `prefixProj`. -/
theorem measurable_prefixProj {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) :
    Measurable (prefixProj (Ω := Ω) k) := by
  rw [show (prefixProj (Ω := Ω) k) = fun ω (i : Fin k) ↦ ω i.1 from rfl]
  exact Measurable.of_eval fun i ↦ measurable_pi_apply i.1

/-- Under the i.i.d. product measure `Measure.infinitePi (fun _ : ℕ ↦ μ₀)`, the prefix
`prefixProj k` is independent of the `k`-th coordinate `ω ↦ ω k`. -/
theorem indepFun_prefixProj_eval {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω)
    [IsProbabilityMeasure μ₀] (k : ℕ) :
    prefixProj k ⟂ᵢ[Measure.infinitePi (fun _ : ℕ ↦ μ₀)] (fun ω ↦ ω k) := by
  have hIndep : iIndepFun (fun i (ω : ℕ → Ω) ↦ ω i) (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : Ω) ↦ x) (fun _ ↦ measurable_id)
  have hfin := hIndep.indepFun_finset (Finset.range k) {k} (by simp)
    (fun i ↦ measurable_pi_apply i)
  have hφ : Measurable (fun v : ↥(Finset.range k) → Ω ↦
      fun i : Fin k ↦ v ⟨i.1, Finset.mem_range.2 i.2⟩) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hψ : Measurable (fun v : ↥({k} : Finset ℕ) → Ω ↦ v ⟨k, Finset.mem_singleton_self k⟩) :=
    measurable_pi_apply _
  exact hfin.comp hφ hψ

/-- Any measurable map `X : (ℕ → Ω) → β` depending only on coordinates `< k` is independent of
`ω ↦ ω k` under `Measure.infinitePi (fun _ : ℕ ↦ μ₀)`. -/
theorem indepFun_eval_of_eqOn_lt {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀] {X : (ℕ → Ω) → β} (hX : Measurable X) (k : ℕ)
    (hdep : ∀ ω₁ ω₂, (∀ i < k, ω₁ i = ω₂ i) → X ω₁ = X ω₂) :
    X ⟂ᵢ[Measure.infinitePi (fun _ : ℕ ↦ μ₀)] (fun ω ↦ ω k) := by
  let ω₀ : Ω := (MeasureTheory.nonempty_of_isProbabilityMeasure μ₀).some
  let pad : (Fin k → Ω) → (ℕ → Ω) := fun v i ↦ if hi : i < k then v ⟨i, hi⟩ else ω₀
  have hpad : Measurable pad := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i < k
    · simpa [pad, hi] using measurable_pi_apply (⟨i, hi⟩ : Fin k)
    · simp [pad, hi]
  have hfac : X = (X ∘ pad) ∘ prefixProj k := by
    ext ω
    refine hdep ω (pad (prefixProj k ω)) fun i hi ↦ ?_
    simp [pad, hi, prefixProj_def]
  rw [hfac]
  exact (indepFun_prefixProj_eval μ₀ k).comp (hX.comp hpad) measurable_id

/-- Joint pushforward factorization for a `< k`-adapted measurable map `X` and `ω ↦ ω k` under
`Measure.infinitePi (fun _ : ℕ ↦ μ₀)`. -/
theorem map_prod_eq_of_eqOn_lt {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀] {X : (ℕ → Ω) → β} (hX : Measurable X) (k : ℕ)
    (hdep : ∀ ω₁ ω₂, (∀ i < k, ω₁ i = ω₂ i) → X ω₁ = X ω₂) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ₀)).map (fun ω ↦ (X ω, ω k)) =
      ((Measure.infinitePi (fun _ : ℕ ↦ μ₀)).map X).prod μ₀ := by
  have hind := indepFun_eval_of_eqOn_lt μ₀ hX k hdep
  rw [hind.map_prod_eq_prod_map_map hX.aemeasurable (measurable_pi_apply k).aemeasurable,
    Measure.infinitePi_map_eval]

/-- Tonelli tower identity on `Measure.infinitePi (fun _ : ℕ ↦ μ₀)` for `ℝ≥0∞`-valued
observables `Φ (X ω) (ω k)` when `X` depends only on `< k`. -/
theorem lintegral_comp_eval_eq_of_eqOn_lt {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀] {X : (ℕ → Ω) → β} (hX : Measurable X) (k : ℕ)
    (hdep : ∀ ω₁ ω₂, (∀ i < k, ω₁ i = ω₂ i) → X ω₁ = X ω₂) {Φ : β → Ω → ℝ≥0∞}
    (hΦ : Measurable (Function.uncurry Φ)) :
    (∫⁻ ω, Φ (X ω) (ω k) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ₀))) =
      ∫⁻ ω, (∫⁻ ξ, Φ (X ω) ξ ∂μ₀) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hpair : Measurable (fun ω ↦ (X ω, ω k)) := hX.prodMk (measurable_pi_apply k)
  calc
    ∫⁻ ω, Φ (X ω) (ω k) ∂P
        = ∫⁻ p : β × Ω, Φ p.1 p.2 ∂(P.map (fun ω ↦ (X ω, ω k))) :=
          (lintegral_map hΦ hpair).symm
    _ = ∫⁻ p : β × Ω, Φ p.1 p.2 ∂((P.map X).prod μ₀) := by
          rw [map_prod_eq_of_eqOn_lt μ₀ hX k hdep]
    _ = ∫⁻ b, (∫⁻ ξ, Φ b ξ ∂μ₀) ∂(P.map X) :=
          lintegral_prod _ hΦ.aemeasurable
    _ = ∫⁻ ω, (∫⁻ ξ, Φ (X ω) ξ ∂μ₀) ∂P :=
          lintegral_map hΦ.lintegral_prod_right' hX

/-- Product-measure integrability criterion for `ω ↦ Φ (X ω) (ω k)` when `X` depends only on
`< k`. -/
theorem integrable_comp_eval_of_eqOn_lt {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀] {X : (ℕ → Ω) → β} (hX : Measurable X) (k : ℕ)
    (hdep : ∀ ω₁ ω₂, (∀ i < k, ω₁ i = ω₂ i) → X ω₁ = X ω₂) {Φ : β → Ω → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) (hΦ_int : ∀ ω, Integrable (Φ (X ω)) μ₀)
    (hΦ_norm : Integrable (fun ω ↦ ∫ ξ, ‖Φ (X ω) ξ‖ ∂μ₀)
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀))) :
    Integrable (fun ω ↦ Φ (X ω) (ω k)) (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  refine ⟨(hΦ.comp (hX.prodMk (measurable_pi_apply k))).aestronglyMeasurable, ?_⟩
  have hton := lintegral_comp_eval_eq_of_eqOn_lt μ₀ hX k hdep (Φ := fun b ξ ↦ ‖Φ b ξ‖ₑ)
    hΦ.eNorm
  have hfin := hΦ_norm.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin ⊢
  rw [hton]
  have hcongr : (fun ω ↦ ∫⁻ ξ, ‖Φ (X ω) ξ‖ₑ ∂μ₀) = fun ω ↦ ‖∫ ξ, ‖Φ (X ω) ξ‖ ∂μ₀‖ₑ := by
    ext ω
    exact (eNorm_integral_norm_eq_lintegral_eNorm (hΦ_int ω)).symm
  rw [hcongr]
  exact hfin

/-- Integrability of the conditional expectation `ω ↦ ∫ ξ, Φ (X ω) ξ ∂μ₀` when
`ω ↦ Φ (X ω) (ω k)` is integrable and `X` depends only on `< k`. -/
theorem integrable_integral_comp_eval_of_eqOn_lt {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀] {X : (ℕ → Ω) → β}
    (hX : Measurable X) (k : ℕ) (hdep : ∀ ω₁ ω₂, (∀ i < k, ω₁ i = ω₂ i) → X ω₁ = X ω₂)
    {Φ : β → Ω → ℝ} (hΦ : Measurable (Function.uncurry Φ))
    (h_int : Integrable (fun ω ↦ Φ (X ω) (ω k)) (Measure.infinitePi (fun _ : ℕ ↦ μ₀))) :
    Integrable (fun ω ↦ ∫ ξ, Φ (X ω) ξ ∂μ₀) (Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hpair : Measurable (fun ω ↦ (X ω, ω k)) := hX.prodMk (measurable_pi_apply k)
  have hprod_int : Integrable (Function.uncurry Φ) ((P.map X).prod μ₀) := by
    rw [← map_prod_eq_of_eqOn_lt μ₀ hX k hdep]
    exact (integrable_map_measure hΦ.stronglyMeasurable.aestronglyMeasurable
      hpair.aemeasurable).2 h_int
  have hmarg : Integrable (fun b ↦ ∫ ξ, Φ b ξ ∂μ₀) (P.map X) := hprod_int.integral_prod_left
  exact (integrable_map_measure hmarg.aestronglyMeasurable hX.aemeasurable).1 hmarg

/-- Fubini tower identity on `Measure.infinitePi (fun _ : ℕ ↦ μ₀)` for `ℝ`-valued observables
`Φ (X ω) (ω k)` when `X` depends only on `< k`. -/
theorem integral_comp_eval_eq_of_eqOn_lt {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀] {X : (ℕ → Ω) → β} (hX : Measurable X) (k : ℕ)
    (hdep : ∀ ω₁ ω₂, (∀ i < k, ω₁ i = ω₂ i) → X ω₁ = X ω₂) {Φ : β → Ω → ℝ}
    (hΦ : Measurable (Function.uncurry Φ))
    (h_int : Integrable (fun ω ↦ Φ (X ω) (ω k)) (Measure.infinitePi (fun _ : ℕ ↦ μ₀))) :
    (∫ ω, Φ (X ω) (ω k) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ₀))) =
      ∫ ω, (∫ ξ, Φ (X ω) ξ ∂μ₀) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hpair : Measurable (fun ω ↦ (X ω, ω k)) := hX.prodMk (measurable_pi_apply k)
  have hprod_int : Integrable (Function.uncurry Φ) ((P.map X).prod μ₀) := by
    rw [← map_prod_eq_of_eqOn_lt μ₀ hX k hdep]
    exact (integrable_map_measure hΦ.stronglyMeasurable.aestronglyMeasurable
      hpair.aemeasurable).2 h_int
  have hmarg : Integrable (fun b ↦ ∫ ξ, Φ b ξ ∂μ₀) (P.map X) := hprod_int.integral_prod_left
  calc
    ∫ ω, Φ (X ω) (ω k) ∂P
        = ∫ p : β × Ω, Φ p.1 p.2 ∂(P.map (fun ω ↦ (X ω, ω k))) :=
          (integral_map hpair.aemeasurable hΦ.stronglyMeasurable.aestronglyMeasurable).symm
    _ = ∫ p : β × Ω, Φ p.1 p.2 ∂((P.map X).prod μ₀) := by
          rw [map_prod_eq_of_eqOn_lt μ₀ hX k hdep]
    _ = ∫ b, (∫ ξ, Φ b ξ ∂μ₀) ∂(P.map X) :=
          integral_prod _ hprod_int
    _ = ∫ ω, (∫ ξ, Φ (X ω) ξ ∂μ₀) ∂P :=
          integral_map hX.aemeasurable hmarg.aestronglyMeasurable

section IterMeasurability
variable {m : ℕ} {H Ω : Type*}

private lemma measurable_eval_switch {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {idx : α → Fin (m + 1)} (hidx : Measurable idx) {F : Fin (m + 1) → α → γ}
    (hF : ∀ i, Measurable (F i)) : Measurable (fun a ↦ F (idx a) a) := by
  intro s hs
  have hpre : (fun a ↦ F (idx a) a) ⁻¹' s =
      ⋃ i : Fin (m + 1), {a | idx a = i} ∩ (F i) ⁻¹' s := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨idx a, rfl, h⟩, fun ⟨i, hi, ha⟩ ↦ hi ▸ ha⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (hidx (MeasurableSet.singleton i)).inter ((hF i) hs)

/-- `primalIter ... ξ k` depends only on the prefix `ξ 0, ..., ξ (k - 1)`. -/
theorem primalIter_eq_of_eqOn_lt [NormedAddCommGroup H] [NormedSpace ℝ H]
    (r : H → EReal) (g : Fin (m + 1) → H → Ω → H) (s : H → Fin (m + 1)) (α : ℕ → ℝ) (x₀ : H)
    {ξ₁ ξ₂ : ℕ → Ω} (k : ℕ) (hξ : ∀ i < k, ξ₁ i = ξ₂ i) :
    primalIter r g s α x₀ ξ₁ k = primalIter r g s α x₀ ξ₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [primalIter_succ, primalIter_succ,
      ih fun i hi ↦ hξ i (Nat.lt_succ_of_lt hi), hξ k (Nat.lt_succ_self k)]

/-- `dualState ... ξ k` depends only on the prefix `ξ 0, ..., ξ (k - 1)`. -/
theorem dualState_eq_of_eqOn_lt [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (lam β : ℕ → ℝ) (μ : ℝ)
    (y₀ : H) {ξ₁ ξ₂ : ℕ → Ω} (k : ℕ) (hξ : ∀ i < k, ξ₁ i = ξ₂ i) :
    dualState g r s lam β μ y₀ ξ₁ k = dualState g r s lam β μ y₀ ξ₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dualState_succ, dualState_succ, ih fun i hi ↦ hξ i (Nat.lt_succ_of_lt hi),
      dualStep_def, dualStep_def, hξ k (Nat.lt_succ_self k)]

/-- `dualIter ... ξ k` depends only on the prefix `ξ 0, ..., ξ (k - 1)`. -/
theorem dualIter_eq_of_eqOn_lt [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (lam β : ℕ → ℝ) (μ : ℝ)
    (y₀ : H) {ξ₁ ξ₂ : ℕ → Ω} (k : ℕ) (hξ : ∀ i < k, ξ₁ i = ξ₂ i) :
    dualIter g r s lam β μ y₀ ξ₁ k = dualIter g r s lam β μ y₀ ξ₂ k := by
  rw [dualIter_def, dualIter_def, dualState_eq_of_eqOn_lt g r s lam β μ y₀ k hξ]

/-- `dualRegSubgrad ... ξ k` depends only on the prefix `ξ 0, ..., ξ (k - 1)`. -/
theorem dualRegSubgrad_eq_of_eqOn_lt [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : Fin (m + 1) → H → Ω → H) (r : H → EReal) (s : H → Fin (m + 1)) (lam β : ℕ → ℝ) (μ : ℝ)
    (y₀ : H) {ξ₁ ξ₂ : ℕ → Ω} (k : ℕ) (hξ : ∀ i < k, ξ₁ i = ξ₂ i) :
    dualRegSubgrad g r s lam β μ y₀ ξ₁ k = dualRegSubgrad g r s lam β μ y₀ ξ₂ k := by
  rw [dualRegSubgrad_def, dualRegSubgrad_def, dualState_eq_of_eqOn_lt g r s lam β μ y₀ k hξ]

section HilbertMeasurability
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω]

private lemma measurable_proximalMap_of_pos [CompleteSpace H] {r : H → EReal}
    (hr : TauCeti.IsProper r) (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous r) {τ : ℝ≥0} (hτ : 0 < τ) :
    Measurable (TauCeti.proximalMap r τ) :=
  (TauCeti.lipschitzWith_proximalMap hr hconv hlsc hτ).continuous.measurable

section SecondCountableHilbert
variable [SecondCountableTopology H]

/-- Measurability of `ω ↦ primalIter r g s α x₀ ω k` on `ℕ → Ω`. -/
theorem measurable_primalIter [CompleteSpace H] {r : H → EReal} (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r)
    {g : Fin (m + 1) → H → Ω → H} (hg : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2))
    {s : H → Fin (m + 1)} (hs : Measurable s) {α : ℕ → ℝ} (hα : ∀ k, 0 < α k)
    (x₀ : H) (k : ℕ) : Measurable (fun ω : ℕ → Ω ↦ primalIter r g s α x₀ ω k) := by
  induction k with
  | zero => simp [measurable_const]
  | succ k ih =>
    simp_rw [primalIter_succ, primalStep_def]
    have h0 : Measurable (fun ω : ℕ → Ω ↦
        primalIter r g s α x₀ ω k - α k • g 0 (primalIter r g s α x₀ ω k) (ω k)) :=
      ih.sub (((hg 0).comp (ih.prodMk (measurable_pi_apply k))).const_smul (α k))
    have hprox : Measurable (fun ω : ℕ → Ω ↦ TauCeti.proximalMap r (Real.toNNReal (α k))
        (primalIter r g s α x₀ ω k - α k • g 0 (primalIter r g s α x₀ ω k) (ω k))) :=
      (measurable_proximalMap_of_pos hr hconv hlsc (Real.toNNReal_pos.2 (hα k))).comp h0
    have hsw : Measurable (fun ω : ℕ → Ω ↦
        g (s (primalIter r g s α x₀ ω k)) (primalIter r g s α x₀ ω k) (ω k)) :=
      measurable_eval_switch (hs.comp ih) fun i ↦ (hg i).comp (ih.prodMk (measurable_pi_apply k))
    have helse : Measurable (fun ω : ℕ → Ω ↦ primalIter r g s α x₀ ω k -
        α k • g (s (primalIter r g s α x₀ ω k)) (primalIter r g s α x₀ ω k) (ω k)) :=
      ih.sub (hsw.const_smul (α k))
    exact Measurable.ite ((hs.comp ih) (MeasurableSet.singleton 0)) hprox helse

/-- Measurability of `ω ↦ dualState g r s lam β μ y₀ ω k` on `ℕ → Ω`. -/
theorem measurable_dualState [CompleteSpace H] {g : Fin (m + 1) → H → Ω → H}
    (hg : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2)) {r : H → EReal} (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r)
    {s : H → Fin (m + 1)} (hs : Measurable s) {lam β : ℕ → ℝ} {μ : ℝ}
    (hlam : ∀ k, 0 < lam k) (hW : ∀ k, 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k)
    (y₀ : H) (k : ℕ) : Measurable (fun ω : ℕ → Ω ↦ dualState g r s lam β μ y₀ ω k) := by
  induction k with
  | zero => simp [measurable_const]
  | succ k ih =>
    simp_rw [dualState_succ, dualStep_def]
    have hy : Measurable (fun ω : ℕ → Ω ↦ (dualState g r s lam β μ y₀ ω k).1) := ih.fst
    have hS : Measurable (fun ω : ℕ → Ω ↦ (dualState g r s lam β μ y₀ ω k).2.1) := ih.snd.fst
    let W : ℝ := μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k
    have hgsw : Measurable (fun ω : ℕ → Ω ↦
        g (s (dualState g r s lam β μ y₀ ω k).1) (dualState g r s lam β μ y₀ ω k).1 (ω k)) :=
      measurable_eval_switch (hs.comp hy) fun i ↦ (hg i).comp (hy.prodMk (measurable_pi_apply k))
    have hg0 : Measurable (fun ω : ℕ → Ω ↦ g 0 (dualState g r s lam β μ y₀ ω k).1 (ω k)) :=
      (hg 0).comp (hy.prodMk (measurable_pi_apply k))
    let zHat : (ℕ → Ω) → H := fun ω ↦ W⁻¹ • ((dualState g r s lam β μ y₀ ω k).2.1 +
      (μ * lam k) • (dualState g r s lam β μ y₀ ω k).1 + β k • y₀ -
      lam k • g (s (dualState g r s lam β μ y₀ ω k).1) (dualState g r s lam β μ y₀ ω k).1 (ω k))
    have hzHat : Measurable zHat :=
      (((hS.add (hy.const_smul (μ * lam k))).add measurable_const).sub
        (hgsw.const_smul (lam k))).const_smul W⁻¹
    have hprox : Measurable (fun ω ↦ TauCeti.proximalMap r (Real.toNNReal (lam k / W)) (zHat ω)) :=
      (measurable_proximalMap_of_pos hr hconv hlsc
        (Real.toNNReal_pos.2 (div_pos (hlam k) (hW k)))).comp hzHat
    have hset : MeasurableSet {ω : ℕ → Ω | s (dualState g r s lam β μ y₀ ω k).1 = 0} :=
      (hs.comp hy) (MeasurableSet.singleton 0)
    let yNext : (ℕ → Ω) → H := fun ω ↦
      if s (dualState g r s lam β μ y₀ ω k).1 = 0 then
        TauCeti.proximalMap r (Real.toNNReal (lam k / W)) (zHat ω)
      else zHat ω
    have hyNext : Measurable yNext := Measurable.ite hset hprox hzHat
    let nNext : (ℕ → Ω) → H := fun ω ↦
      if s (dualState g r s lam β μ y₀ ω k).1 = 0 then (W / lam k) • (zHat ω - yNext ω) else 0
    have hnNext : Measurable nNext :=
      Measurable.ite hset ((hzHat.sub hyNext).const_smul (W / lam k)) measurable_const
    let grad : (ℕ → Ω) → H := fun ω ↦
      if s (dualState g r s lam β μ y₀ ω k).1 = 0 then
        g 0 (dualState g r s lam β μ y₀ ω k).1 (ω k) + nNext ω
      else g (s (dualState g r s lam β μ y₀ ω k).1) (dualState g r s lam β μ y₀ ω k).1 (ω k)
    have hgrad : Measurable grad := Measurable.ite hset (hg0.add hnNext) hgsw
    have hSNext : Measurable (fun ω ↦
        (dualState g r s lam β μ y₀ ω k).2.1 +
          (μ * lam k) • (dualState g r s lam β μ y₀ ω k).1 - lam k • grad ω) :=
      (hS.add (hy.const_smul (μ * lam k))).sub (hgrad.const_smul (lam k))
    exact hyNext.prodMk (hSNext.prodMk hnNext)

/-- Measurability of `ω ↦ dualIter g r s lam β μ y₀ ω k` on `ℕ → Ω`. -/
theorem measurable_dualIter [CompleteSpace H] {g : Fin (m + 1) → H → Ω → H}
    (hg : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2)) {r : H → EReal} (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r)
    {s : H → Fin (m + 1)} (hs : Measurable s) {lam β : ℕ → ℝ} {μ : ℝ}
    (hlam : ∀ k, 0 < lam k) (hW : ∀ k, 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k)
    (y₀ : H) (k : ℕ) : Measurable (fun ω : ℕ → Ω ↦ dualIter g r s lam β μ y₀ ω k) := by
  simp_rw [dualIter_def]
  exact (measurable_dualState hg hr hconv hlsc hs hlam hW y₀ k).fst

/-- Measurability of `ω ↦ dualRegSubgrad g r s lam β μ y₀ ω k` on `ℕ → Ω`. -/
theorem measurable_dualRegSubgrad [CompleteSpace H] {g : Fin (m + 1) → H → Ω → H}
    (hg : ∀ i, Measurable (fun p : H × Ω ↦ g i p.1 p.2)) {r : H → EReal} (hr : TauCeti.IsProper r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hlsc : LowerSemicontinuous r)
    {s : H → Fin (m + 1)} (hs : Measurable s) {lam β : ℕ → ℝ} {μ : ℝ}
    (hlam : ∀ k, 0 < lam k) (hW : ∀ k, 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) + β k)
    (y₀ : H) (k : ℕ) : Measurable (fun ω : ℕ → Ω ↦ dualRegSubgrad g r s lam β μ y₀ ω k) := by
  simp_rw [dualRegSubgrad_def]
  exact (measurable_dualState hg hr hconv hlsc hs hlam hW y₀ k).snd.snd

/-- Measurability of `ω ↦ dualQuadModel f g r s lam μ (y ω) (n ω) ω T z` on `ℕ → Ω`. -/
theorem measurable_dualQuadModel_eval {f : Fin (m + 1) → H → ℝ}
    (hf : ∀ idx, Measurable (f idx)) {g : Fin (m + 1) → H → Ω → H}
    (hg : ∀ idx, Measurable (fun p : H × Ω ↦ g idx p.1 p.2)) {r : H → EReal} (hr : Measurable r)
    {s : H → Fin (m + 1)} (hs : Measurable s) (lam : ℕ → ℝ) (μ : ℝ)
    {y n : (ℕ → Ω) → ℕ → H} (hy : ∀ i, Measurable (fun ω ↦ y ω i))
    (hn : ∀ i, Measurable (fun ω ↦ n ω i)) (T : ℕ) (z : H) :
    Measurable (fun ω : ℕ → Ω ↦ dualQuadModel f g r s lam μ (y ω) (n ω) ω T z) := by
  simp_rw [dualQuadModel_def, dualLinearizedRegModel_def, dualComponentModel_def]
  refine (Finset.measurable_sum _ fun i _ ↦ ?_).add (Finset.measurable_sum _ fun i _ ↦ ?_)
  · have hfi : Measurable (fun ω : ℕ → Ω ↦ f (s (y ω i)) (y ω i)) :=
      measurable_eval_switch (hs.comp (hy i)) fun idx ↦ (hf idx).comp (hy i)
    have hgi : Measurable (fun ω : ℕ → Ω ↦ g (s (y ω i)) (y ω i) (ω i)) :=
      measurable_eval_switch (hs.comp (hy i)) fun idx ↦
        (hg idx).comp ((hy i).prodMk (measurable_pi_apply i))
    have hdiff : Measurable (fun ω : ℕ → Ω ↦ z - y ω i) := measurable_const.sub (hy i)
    have hinn : Measurable (fun ω : ℕ → Ω ↦ ⟪g (s (y ω i)) (y ω i) (ω i), z - y ω i⟫_ℝ) :=
      continuous_inner.measurable2 hgi hdiff
    have hsq : Measurable (fun ω : ℕ → Ω ↦ (μ / 2) * ‖z - y ω i‖ ^ 2) :=
      ((hdiff.norm.pow_const 2).const_mul (μ / 2))
    exact ((hfi.add hinn).add hsq).const_mul (lam i)
  · have hset : MeasurableSet {ω : ℕ → Ω | s (y ω i) = 0} :=
      (hs.comp (hy i)) (MeasurableSet.singleton 0)
    have hrt : Measurable (fun ω : ℕ → Ω ↦ (r (y ω (i + 1))).toReal) :=
      hr.ereal_toReal.comp (hy (i + 1))
    have hinn : Measurable (fun ω : ℕ → Ω ↦ ⟪n ω (i + 1), z - y ω (i + 1)⟫_ℝ) :=
      continuous_inner.measurable2 (hn (i + 1)) (measurable_const.sub (hy (i + 1)))
    exact Measurable.ite hset ((hrt.add hinn).const_mul (lam i)) measurable_const

/-- Measurability of `ω ↦ sInf (Set.range (dualQuadModel f g r s lam μ (y ω) (n ω) ω T))` when
`0 < T → 0 < μ * totalDualWeight lam T`. -/
theorem measurable_sInf_range_dualQuadModel {f : Fin (m + 1) → H → ℝ}
    (hf : ∀ idx, Measurable (f idx)) {g : Fin (m + 1) → H → Ω → H}
    (hg : ∀ idx, Measurable (fun p : H × Ω ↦ g idx p.1 p.2)) {r : H → EReal} (hr : Measurable r)
    {s : H → Fin (m + 1)} (hs : Measurable s) {lam : ℕ → ℝ} {μ : ℝ} {y n : (ℕ → Ω) → ℕ → H}
    (hy : ∀ i, Measurable (fun ω ↦ y ω i)) (hn : ∀ i, Measurable (fun ω ↦ n ω i)) (T : ℕ)
    (hW : 0 < T → 0 < μ * totalDualWeight lam T) :
    Measurable (fun ω : ℕ → Ω ↦
      sInf (Set.range (dualQuadModel f g r s lam μ (y ω) (n ω) ω T))) := by
  rcases T with _ | k
  · have hzero : (fun ω : ℕ → Ω ↦ sInf (Set.range (dualQuadModel f g r s lam μ (y ω) (n ω) ω 0))) =
        fun _ ↦ (0 : ℝ) := by
      ext ω
      rw [show dualQuadModel f g r s lam μ (y ω) (n ω) ω 0 = fun _ ↦ (0 : ℝ) from
        funext fun z ↦ dualQuadModel_zero f g r s lam μ (y ω) (n ω) ω z,
        Set.range_const, csInf_singleton]
    rw [hzero]
    exact measurable_const
  · have hWpos : 0 < μ * (∑ i ∈ Finset.range (k + 1), lam i) := by
      simpa only [totalDualWeight_def] using hW (Nat.succ_pos k)
    let W := μ * (∑ i ∈ Finset.range (k + 1), lam i)
    let zStar : (ℕ → Ω) → H := fun ω ↦ W⁻¹ • ∑ i ∈ Finset.range (k + 1),
      ((μ * lam i) • y ω i - lam i • (if s (y ω i) = 0 then g 0 (y ω i) (ω i) + n ω (i + 1)
        else g (s (y ω i)) (y ω i) (ω i)))
    have hsInf : (fun ω : ℕ → Ω ↦ sInf (Set.range (dualQuadModel f g r s lam μ (y ω) (n ω) ω
        (k + 1)))) = fun ω ↦ dualQuadModel f g r s lam μ (y ω) (n ω) ω (k + 1) 0 -
        (W / 2) * ‖0 - zStar ω‖ ^ 2 := by
      ext ω
      linarith [dualQuadModel_succ_eq_sInf_add_half_mul_norm_sq f g r s lam μ (y ω) (n ω) ω k 0
        hWpos]
    rw [hsInf]
    have hzStar : Measurable zStar := by
      refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_smul W⁻¹
      have hg0 : Measurable (fun ω : ℕ → Ω ↦ g 0 (y ω i) (ω i)) :=
        (hg 0).comp ((hy i).prodMk (measurable_pi_apply i))
      have hgsw : Measurable (fun ω : ℕ → Ω ↦ g (s (y ω i)) (y ω i) (ω i)) :=
        measurable_eval_switch (hs.comp (hy i)) fun idx ↦
          (hg idx).comp ((hy i).prodMk (measurable_pi_apply i))
      have hite : Measurable (fun ω : ℕ → Ω ↦
          if s (y ω i) = 0 then g 0 (y ω i) (ω i) + n ω (i + 1) else g (s (y ω i)) (y ω i) (ω i)) :=
        Measurable.ite ((hs.comp (hy i)) (MeasurableSet.singleton 0)) (hg0.add (hn (i + 1))) hgsw
      exact ((hy i).const_smul (μ * lam i)).sub (hite.const_smul (lam i))
    exact (measurable_dualQuadModel_eval hf hg hr hs lam μ hy hn (k + 1) 0).sub
      (((measurable_const.sub hzStar).norm.pow_const 2).const_mul (W / 2))

/-- **Stochastic weak duality** under `P = Measure.infinitePi (fun _ : ℕ ↦ μ₀)`: if stochastic
subgradients are unbiased (`∫ ξ, g idx x ξ ∂μ₀ ∈ ∂(f idx)(x)`), `f idx` are `μ`-strongly convex,
`y · i` is `< i`-adapted and measurable, `n ω (i + 1) ∈ ∂r(y ω (i + 1))` when `s (y ω i) = 0`,
`xOpt` is constraint-feasible with `r xOpt ≠ ⊤`, and the model infimum and component terms are
integrable, then
`0 ≤ ∫ ω, (feasibleDualWeight s lam (y ω) T * (f 0 xOpt + (r xOpt).toReal) -
  sInf (Set.range (dualQuadModel f g r s lam μ (y ω) (n ω) ω T))) ∂P`. -/
theorem unnormDualGap_nonneg_of_infinitePi [CompleteSpace H] {μ₀ : Measure Ω}
    [IsProbabilityMeasure μ₀] {f : Fin (m + 1) → H → ℝ} {g : Fin (m + 1) → H → Ω → H}
    {r : H → EReal} {s : H → Fin (m + 1)} {lam : ℕ → ℝ} {μ : ℝ} {y n : (ℕ → Ω) → ℕ → H}
    {xOpt : H} {T : ℕ}
    (hf_sc : ∀ idx : Fin (m + 1), StrongConvexOn Set.univ μ (f idx))
    (hs : Measurable s) (hg_meas : ∀ idx, Measurable (fun p : H × Ω ↦ g idx p.1 p.2))
    (hg_int : ∀ idx x, Integrable (g idx x) μ₀)
    (hg_sub : ∀ idx x,
      (∫ ξ, g idx x ξ ∂μ₀) ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (f idx w : EReal)) x)
    (hlam : ∀ i < T, 0 ≤ lam i) (hW : 0 < T → 0 < μ * totalDualWeight lam T)
    (hy_meas : ∀ i < T, Measurable (fun ω ↦ y ω i))
    (hy_dep : ∀ ω₁ ω₂, ∀ i < T, (∀ j < i, ω₁ j = ω₂ j) → y ω₁ i = y ω₂ i)
    (hn : ∀ ω, ∀ i < T,
      s (y ω i) = 0 → n ω (i + 1) ∈ TauCeti.subdifferential (innerₗ H) r (y ω (i + 1)))
    (hxOpt_feas : IsConstraintsFeasible f xOpt) (hxOpt_top : r xOpt ≠ ⊤)
    (hInt_inf : Integrable (fun ω ↦ sInf (Set.range (dualQuadModel f g r s lam μ (y ω) (n ω) ω T)))
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀)))
    (hInt_comp : ∀ i < T, Integrable (fun ω ↦ lam i * dualComponentModel f g s μ (y ω) ω i xOpt)
      (Measure.infinitePi (fun _ : ℕ ↦ μ₀))) :
    0 ≤ ∫ ω, (feasibleDualWeight s lam (y ω) T * (f 0 xOpt + (r xOpt).toReal) -
      sInf (Set.range (dualQuadModel f g r s lam μ (y ω) (n ω) ω T)))
      ∂(Measure.infinitePi (fun _ : ℕ ↦ μ₀)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hf_meas : ∀ idx, Measurable (f idx) := fun idx ↦ by
    refine LowerSemicontinuous.measurable ?_
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro c
    have hpre : (f idx) ⁻¹' Set.Ioi c =
        ⋃ x : H, {z : H | c < f idx x + ⟪∫ ξ, g idx x ξ ∂μ₀, z - x⟫_ℝ} := by
      ext z; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun hz ↦ ⟨z, by simpa using hz⟩, fun ⟨x, hx⟩ ↦ ?_⟩
      have hle := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (f idx)).1 (hg_sub idx x) z
      rw [innerₗ_apply_apply, real_inner_comm] at hle
      exact hx.trans_le hle
    rw [hpre]
    exact isOpen_iUnion fun x ↦ isOpen_lt continuous_const
      (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const)))
  have hfeas_meas : Measurable (fun ω : ℕ → Ω ↦ feasibleDualWeight s lam (y ω) T) := by
    simp_rw [feasibleDualWeight_def]
    refine Finset.measurable_sum _ fun i hi ↦ Measurable.ite ?_ measurable_const measurable_const
    exact (hs.comp (hy_meas i (Finset.mem_range.1 hi))) (MeasurableSet.singleton 0)
  have hfeas_int : Integrable (fun ω ↦ feasibleDualWeight s lam (y ω) T) P :=
    Integrable.of_bound hfeas_meas.aestronglyMeasurable (totalDualWeight lam T)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (feasibleDualWeight_nonneg hlam)]
        exact feasibleDualWeight_le_totalDualWeight hlam)
  have hW_int : Integrable (fun ω ↦ feasibleDualWeight s lam (y ω) T *
      (f 0 xOpt + (r xOpt).toReal)) P := hfeas_int.mul_const _
  have hr_int : Integrable (fun ω ↦ feasibleDualWeight s lam (y ω) T * (r xOpt).toReal) P :=
    hfeas_int.mul_const _
  have hsum_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range T,
      lam i * dualComponentModel f g s μ (y ω) ω i xOpt) P :=
    integrable_finsetSum _ fun i hi ↦ hInt_comp i (Finset.mem_range.1 hi)
  have hU_int : Integrable (fun ω ↦ (∑ i ∈ Finset.range T,
      lam i * dualComponentModel f g s μ (y ω) ω i xOpt) +
      feasibleDualWeight s lam (y ω) T * (r xOpt).toReal) P := hsum_int.add hr_int
  have hSU : ∀ ω, sInf (Set.range (dualQuadModel f g r s lam μ (y ω) (n ω) ω T)) ≤
      (∑ i ∈ Finset.range T, lam i * dualComponentModel f g s μ (y ω) ω i xOpt) +
        feasibleDualWeight s lam (y ω) T * (r xOpt).toReal := fun ω ↦ by
    have hbdd := bddBelow_range_dualQuadModel f g r s lam μ (y ω) (n ω) ω hW
    refine (csInf_le hbdd ⟨xOpt, rfl⟩).trans ?_
    rw [dualQuadModel_def, dualLinearizedRegModel_def]
    refine add_le_add_right ?_ _
    rw [feasibleDualWeight_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiT := Finset.mem_range.1 hi
    by_cases hsi : s (y ω i) = 0
    · simp only [hsi, ↓reduceIte]
      have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
        (hn ω i hiT hsi) hxOpt_top
      rw [innerₗ_apply_apply, real_inner_comm] at hle
      exact mul_le_mul_of_nonneg_left hle (hlam i hiT)
    · simp [hsi]
  have hcomp_bound : ∀ i ∈ Finset.range T,
      (∫ ω, lam i * dualComponentModel f g s μ (y ω) ω i xOpt ∂P) ≤
        ∫ ω, (if s (y ω i) = 0 then lam i * f 0 xOpt else 0) ∂P := fun i hi ↦ by
    have hiT := Finset.mem_range.1 hi
    let Φ : H → Ω → ℝ := fun z ξ ↦
      lam i * (f (s z) z + ⟪g (s z) z ξ, xOpt - z⟫_ℝ + (μ / 2) * ‖xOpt - z‖ ^ 2)
    have hΦ_meas : Measurable (Function.uncurry Φ) := by
      have hf0 : Measurable (fun p : H × Ω ↦ f (s p.1) p.1) :=
        measurable_eval_switch (hs.comp measurable_fst) fun idx ↦ (hf_meas idx).comp measurable_fst
      have hg0 : Measurable (fun p : H × Ω ↦ g (s p.1) p.1 p.2) :=
        measurable_eval_switch (hs.comp measurable_fst) fun idx ↦ hg_meas idx
      have hdiff : Measurable (fun p : H × Ω ↦ xOpt - p.1) := measurable_const.sub measurable_fst
      have hinn : Measurable (fun p : H × Ω ↦ ⟪g (s p.1) p.1 p.2, xOpt - p.1⟫_ℝ) :=
        continuous_inner.measurable2 hg0 hdiff
      have hsq : Measurable (fun p : H × Ω ↦ (μ / 2) * ‖xOpt - p.1‖ ^ 2) :=
        (hdiff.norm.pow_const 2).const_mul (μ / 2)
      exact ((hf0.add hinn).add hsq).const_mul (lam i)
    have hΦ_eq : ∀ ω, Φ (y ω i) (ω i) = lam i * dualComponentModel f g s μ (y ω) ω i xOpt :=
      fun ω ↦ by simp only [Φ, dualComponentModel_def]
    have h_int_Φ : Integrable (fun ω ↦ Φ (y ω i) (ω i)) P := by
      simpa only [hΦ_eq] using hInt_comp i hiT
    have htower := integral_comp_eval_eq_of_eqOn_lt μ₀ (hy_meas i hiT) i
      (fun ω₁ ω₂ h ↦ hy_dep ω₁ ω₂ i hiT h) hΦ_meas h_int_Φ
    have hinner_int := integrable_integral_comp_eval_of_eqOn_lt μ₀ (hy_meas i hiT) i
      (fun ω₁ ω₂ h ↦ hy_dep ω₁ ω₂ i hiT h) hΦ_meas h_int_Φ
    have hterm_meas : Measurable (fun ω : ℕ → Ω ↦ if s (y ω i) = 0 then lam i * f 0 xOpt else 0) :=
      Measurable.ite ((hs.comp (hy_meas i hiT)) (MeasurableSet.singleton 0))
        measurable_const measurable_const
    have hterm_int : Integrable (fun ω ↦ if s (y ω i) = 0 then lam i * f 0 xOpt else 0) P :=
      Integrable.of_bound hterm_meas.aestronglyMeasurable |lam i * f 0 xOpt|
        (Eventually.of_forall fun ω ↦ by split_ifs <;> simp [abs_nonneg, mul_nonneg])
    have hpw : ∀ ω, (∫ ξ, Φ (y ω i) ξ ∂μ₀) ≤ if s (y ω i) = 0 then lam i * f 0 xOpt else 0 := by
      intro ω
      have hint_g : Integrable (fun ξ ↦ ⟪g (s (y ω i)) (y ω i) ξ, xOpt - y ω i⟫_ℝ) μ₀ := by
        have hcomp := (innerSL ℝ (xOpt - y ω i)).integrable_comp (hg_int (s (y ω i)) (y ω i))
        exact hcomp.congr (Eventually.of_forall fun ξ ↦ by
          dsimp only; rw [innerSL_apply_apply, real_inner_comm])
      have hcomm : ∫ ξ, ⟪g (s (y ω i)) (y ω i) ξ, xOpt - y ω i⟫_ℝ ∂μ₀ =
          ⟪∫ ξ, g (s (y ω i)) (y ω i) ξ ∂μ₀, xOpt - y ω i⟫_ℝ := by
        have hc := (innerSL ℝ (xOpt - y ω i)).integral_comp_comm (hg_int (s (y ω i)) (y ω i))
        simpa only [innerSL_apply_apply, real_inner_comm] using hc
      have heval : ∫ ξ, Φ (y ω i) ξ ∂μ₀ = lam i * (f (s (y ω i)) (y ω i) +
          ⟪∫ ξ, g (s (y ω i)) (y ω i) ξ ∂μ₀, xOpt - y ω i⟫_ℝ +
          (μ / 2) * ‖xOpt - y ω i‖ ^ 2) := by
        simp only [Φ, integral_const_mul]
        congr 1
        have ha : ∫ ξ, (f (s (y ω i)) (y ω i) + ⟪g (s (y ω i)) (y ω i) ξ, xOpt - y ω i⟫_ℝ +
            (μ / 2) * ‖xOpt - y ω i‖ ^ 2) ∂μ₀ =
            (∫ ξ, (f (s (y ω i)) (y ω i) + ⟪g (s (y ω i)) (y ω i) ξ, xOpt - y ω i⟫_ℝ) ∂μ₀) +
              ∫ _ : Ω, (μ / 2) * ‖xOpt - y ω i‖ ^ 2 ∂μ₀ :=
          integral_add ((integrable_const _).add hint_g) (integrable_const _)
        have hb : ∫ ξ, (f (s (y ω i)) (y ω i) + ⟪g (s (y ω i)) (y ω i) ξ, xOpt - y ω i⟫_ℝ) ∂μ₀ =
            (∫ _ : Ω, f (s (y ω i)) (y ω i) ∂μ₀) +
              ∫ ξ, ⟪g (s (y ω i)) (y ω i) ξ, xOpt - y ω i⟫_ℝ ∂μ₀ :=
          integral_add (integrable_const _) hint_g
        rw [ha, hb, integral_const, integral_const, probReal_univ, one_smul, one_smul, hcomm]
      have hsc := strongConvexOn_add_inner_add_sq_le_of_mem_subdifferential (hf_sc (s (y ω i)))
        (hg_sub (s (y ω i)) (y ω i)) xOpt
      have hmul : ∫ ξ, Φ (y ω i) ξ ∂μ₀ ≤ lam i * f (s (y ω i)) xOpt := by
        rw [heval]
        exact mul_le_mul_of_nonneg_left hsc (hlam i hiT)
      refine hmul.trans ?_
      by_cases hsi : s (y ω i) = 0
      · simp [hsi]
      · simp only [hsi, ↓reduceIte]
        exact mul_nonpos_of_nonneg_of_nonpos (hlam i hiT)
          (isConstraintsFeasible_iff.1 hxOpt_feas (s (y ω i)) hsi)
    calc
      ∫ ω, lam i * dualComponentModel f g s μ (y ω) ω i xOpt ∂P
          = ∫ ω, Φ (y ω i) (ω i) ∂P :=
            integral_congr_ae (Eventually.of_forall fun ω ↦ (hΦ_eq ω).symm)
      _ = ∫ ω, (∫ ξ, Φ (y ω i) ξ ∂μ₀) ∂P := htower
      _ ≤ ∫ ω, (if s (y ω i) = 0 then lam i * f 0 xOpt else 0) ∂P :=
          integral_mono hinner_int hterm_int hpw
  have hRHS_int : ∀ i ∈ Finset.range T,
      Integrable (fun ω ↦ if s (y ω i) = 0 then lam i * f 0 xOpt else 0) P := fun i hi ↦
    Integrable.of_bound (Measurable.ite ((hs.comp (hy_meas i (Finset.mem_range.1 hi)))
      (MeasurableSet.singleton 0)) measurable_const measurable_const).aestronglyMeasurable
      |lam i * f 0 xOpt|
      (Eventually.of_forall fun ω ↦ by split_ifs <;> simp [abs_nonneg, mul_nonneg])
  have hchain : ∫ ω, sInf (Set.range (dualQuadModel f g r s lam μ (y ω) (n ω) ω T)) ∂P ≤
      ∫ ω, feasibleDualWeight s lam (y ω) T * (f 0 xOpt + (r xOpt).toReal) ∂P := by
    calc
      ∫ ω, sInf (Set.range (dualQuadModel f g r s lam μ (y ω) (n ω) ω T)) ∂P
          ≤ ∫ ω, ((∑ i ∈ Finset.range T, lam i * dualComponentModel f g s μ (y ω) ω i xOpt) +
              feasibleDualWeight s lam (y ω) T * (r xOpt).toReal) ∂P :=
            integral_mono hInt_inf hU_int hSU
      _ = (∑ i ∈ Finset.range T, ∫ ω, lam i * dualComponentModel f g s μ (y ω) ω i xOpt ∂P) +
            ∫ ω, feasibleDualWeight s lam (y ω) T * (r xOpt).toReal ∂P := by
          rw [integral_add hsum_int hr_int,
            integral_finsetSum _ fun i hi ↦ hInt_comp i (Finset.mem_range.1 hi)]
      _ ≤ (∑ i ∈ Finset.range T, ∫ ω, (if s (y ω i) = 0 then lam i * f 0 xOpt else 0) ∂P) +
            ∫ ω, feasibleDualWeight s lam (y ω) T * (r xOpt).toReal ∂P :=
          add_le_add (Finset.sum_le_sum hcomp_bound) le_rfl
      _ = ∫ ω, ((∑ i ∈ Finset.range T, if s (y ω i) = 0 then lam i * f 0 xOpt else 0) +
              feasibleDualWeight s lam (y ω) T * (r xOpt).toReal) ∂P := by
          rw [← integral_finsetSum _ hRHS_int,
            ← integral_add (integrable_finsetSum _ hRHS_int) hr_int]
      _ = ∫ ω, feasibleDualWeight s lam (y ω) T * (f 0 xOpt + (r xOpt).toReal) ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          rw [feasibleDualWeight_def, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
  rw [integral_sub hW_int hInt_inf]
  linarith
end SecondCountableHilbert
end HilbertMeasurability
end IterMeasurability
end InfinitePiConditioning

/-! ### 5. Non-vacuity and strictness witnesses -/
section Witnesses
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **`[Nontrivial H]` witness for weak duality equality and strict positivity of `dualGap`**:
for `f 0 x = ‖x‖ ^ 2`, `g 0 x () = 2 • x ∈ ∂(f 0)(x)`, `μ = 1`, `r = 0`, `xOpt = 0`, `T = 1`,
both `dualGap = 0` (at `y = 0`) and `0 < dualGap` (at `y = v ≠ 0`) occur. -/
theorem exists_dualGap_eq_zero_and_pos_witness [Nontrivial H] :
    let f : Fin 1 → H → ℝ := fun _ x ↦ ‖x‖ ^ 2
    let g : Fin 1 → H → Unit → H := fun _ x _ ↦ (2 : ℝ) • x
    let s : H → Fin 1 := fun _ ↦ 0
    let lam : ℕ → ℝ := fun _ ↦ 1
    let ξ : ℕ → Unit := fun _ ↦ ()
    StrongConvexOn Set.univ 1 (f 0) ∧
      (∀ x, g 0 x () ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (f 0 w : EReal)) x) ∧
      IsConstrainedOpt f 0 0 ∧
      (∃ y₀ : ℕ → H, 0 < feasibleDualWeight s lam y₀ 1 ∧
        dualGap f g 0 s lam 1 y₀ 0 ξ 0 1 = 0) ∧
      (∃ y₁ : ℕ → H, 0 < feasibleDualWeight s lam y₁ 1 ∧
        0 < dualGap f g 0 s lam 1 y₁ 0 ξ 0 1) := by
  dsimp only
  set f : Fin 1 → H → ℝ := fun _ x ↦ ‖x‖ ^ 2
  set g : Fin 1 → H → Unit → H := fun _ x _ ↦ (2 : ℝ) • x
  set s : H → Fin 1 := fun _ ↦ 0
  set lam : ℕ → ℝ := fun _ ↦ 1
  set ξ : ℕ → Unit := fun _ ↦ ()
  have hquad : f 0 = quadAnchor (0 : ℝ) 2 (0 : H) := by
    ext x; simp [f, quadAnchor_def]
  have hf_sc : StrongConvexOn Set.univ 1 (f 0) := by
    rw [hquad]; exact (strongConvexOn_quadAnchor 0 2 0).mono (by norm_num)
  have hg_sub : ∀ x, g 0 x () ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (f 0 w : EReal)) x := by
    intro x
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm]
    have hsq : ‖z - x‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪x, z⟫_ℝ + ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real z x, real_inner_comm]
    have hnn : 0 ≤ ‖z - x‖ ^ 2 := sq_nonneg _
    simp only [f] at *; linarith
  have hopt : IsConstrainedOpt f 0 0 := by
    rw [isConstrainedOpt_def]
    refine ⟨isConstraintsFeasible_zero f 0, by simp, by simp, fun x _ ↦ ?_⟩
    simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      EReal.coe_zero, Pi.zero_apply, add_zero, EReal.coe_nonneg]
    exact sq_nonneg _
  have hw : ∀ y : ℕ → H, feasibleDualWeight s lam y 1 = 1 := fun y ↦ by
    simp [feasibleDualWeight_def, s, lam]
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  refine ⟨hf_sc, hg_sub, hopt, ⟨fun _ ↦ 0, by rw [hw]; norm_num, ?_⟩,
      ⟨fun _ ↦ v, by rw [hw]; norm_num, ?_⟩⟩
  · have hM : dualQuadModel f g (0 : H → EReal) s lam 1 (fun _ ↦ 0) 0 ξ 1 =
        quadAnchor (0 : ℝ) 1 (0 : H) := by
      ext z
      simp [dualQuadModel_succ_zero_reg, dualFunModel_zero, dualComponentModel_def,
        quadAnchor_def, f, g, s, lam]
    rw [dualGap_def, hw, hM, sInf_range_quadAnchor zero_le_one]
    simp [f]
  · have hM : dualQuadModel f g (0 : H → EReal) s lam 1 (fun _ ↦ v) 0 ξ 1 =
        quadAnchor (-(‖v‖ ^ 2)) 1 (-v) := by
      ext z
      simp only [dualQuadModel_succ_zero_reg, dualFunModel_zero, dualComponentModel_def,
        quadAnchor_def, f, g, s, lam, one_mul, real_inner_smul_left, sub_neg_eq_add]
      have hid1 : ‖z - v‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real z v
      have hid2 : ‖z + v‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, v⟫_ℝ + ‖v‖ ^ 2 := norm_add_sq_real z v
      have hid3 : ⟪v, z - v⟫_ℝ = ⟪z, v⟫_ℝ - ‖v‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
      linarith
    rw [dualGap_def, hw, hM, sInf_range_quadAnchor zero_le_one]
    simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Pi.zero_apply, EReal.toReal_zero, add_zero, zero_sub, div_one, neg_neg]
    exact hvpos

/-- **`[Nontrivial H]` witness for `primalGap = 0` and strict positivity `0 < primalGap`**:
for `f 0 x = ‖x‖ ^ 2`, `r = 0`, `xOpt = 0`, `T = 1`, both `primalGap = 0` (at `x = 0`) and
`0 < primalGap` (at `x = v ≠ 0`) occur. -/
theorem exists_primalGap_eq_zero_and_pos_witness [Nontrivial H] :
    let f : Fin 1 → H → ℝ := fun _ x ↦ ‖x‖ ^ 2
    let s : H → Fin 1 := fun _ ↦ 0
    let lam : ℕ → ℝ := fun _ ↦ 1
    IsConstrainedOpt f 0 0 ∧
      (∃ x₀ : ℕ → H, 0 < feasibleDualWeight s lam x₀ 1 ∧
        primalGap (f 0) 0 s lam x₀ 0 0 1 = 0) ∧
      (∃ x₁ : ℕ → H, 0 < feasibleDualWeight s lam x₁ 1 ∧
        0 < primalGap (f 0) 0 s lam x₁ 0 0 1) := by
  dsimp only
  set f : Fin 1 → H → ℝ := fun _ x ↦ ‖x‖ ^ 2
  set s : H → Fin 1 := fun _ ↦ 0
  set lam : ℕ → ℝ := fun _ ↦ 1
  have hopt : IsConstrainedOpt f 0 0 := by
    rw [isConstrainedOpt_def]
    refine ⟨isConstraintsFeasible_zero f 0, by simp, by simp, fun x _ ↦ ?_⟩
    simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      EReal.coe_zero, Pi.zero_apply, add_zero, EReal.coe_nonneg]
    exact sq_nonneg _
  have hw : ∀ x : ℕ → H, feasibleDualWeight s lam x 1 = 1 := fun x ↦ by
    simp [feasibleDualWeight_def, s, lam]
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  refine ⟨hopt, ⟨fun _ ↦ 0, by rw [hw]; norm_num, ?_⟩, ⟨fun _ ↦ v, by rw [hw]; norm_num, ?_⟩⟩
  · simp [primalGap_def, unnormPrimalVal_def, hw, s, lam]
  · simp only [primalGap_def, unnormPrimalVal_def, relaxedObj_def, hw, s, lam, Finset.range_one,
      Finset.sum_singleton, ↓reduceIte, Pi.zero_apply, EReal.toReal_zero, inner_zero_left,
      add_zero, one_mul, div_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero]
    exact hvpos
end Witnesses
end Papers.arxiv_2305_17323
end
end
