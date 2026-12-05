module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Adelhütte, Frauke Liers, "Gamma
   counterparts for robust nonlinear combinatorial and discrete optimization",
   arXiv:2304.01688 (v1), https://arxiv.org/abs/2304.01688v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01688.ObjectiveReformulation

import Mathlib.Tactic.FinCases
import TauCeti.Data.EReal.Operations

/-!
# Deadline Uncertainties in Piecewise-Linear Optimization under $\Gamma$-Uncertainty

Formalization of Example `\label{Ex:UncertainBounds}` (`\label{Prob:PiecewiseLinearFirstStep}`, and
`\label{Prob:SubProbVRPRec}`) from Section 4 of `arXiv:2304.01688v1`
(`Non_Linear_Objective_Functions_OR.tex`, lines 2127--2211):

- `Papers.arxiv_2304_01688.deadlineTheta`, `Papers.arxiv_2304_01688.deadlineFirstStep`,
  `Papers.arxiv_2304_01688.gammaCounterpart_deadline_eq_firstStep`.
- `Papers.arxiv_2304_01688.deadline_eq_case1`, `Papers.arxiv_2304_01688.deadline_eq_case2`,
  `Papers.arxiv_2304_01688.deadlineTheta_eq_zero_of_le`.
- `Papers.arxiv_2304_01688.deadlineCompiledCounterpart`,
  `Papers.arxiv_2304_01688.erratum_deadline_subprob_swap_counterexample`,
  `Papers.arxiv_2304_01688.deadlineRepairedSet`,
  `Papers.arxiv_2304_01688.deadlineRepairedObj`,
  `Papers.arxiv_2304_01688.deadlineRepairedCounterpart`,
  `Papers.arxiv_2304_01688.gammaCounterpart_deadline_eq_repaired`,
  `Papers.arxiv_2304_01688.sInf_gammaCounterpart_deadline_eq_repaired`,
  `Papers.arxiv_2304_01688.fin2_deadline_witness`.

## Formalization Notes

- **Deadline subproblem constraint swap (`Non_Linear_Objective_Functions_OR.tex`, lines
  2191--2203)**: `\eqref{Prob:SubProbVRPNOTRec}` pairs the Case (i) objective (`Γ Δb_k`) with the
  Case (ii) constraint `x_k ∈ [bBar_k - Δb_k, bBar_k]`, while `\eqref{Prob:SubProbVRPRec}` pairs
  the Case (ii) objective (`Γ (x_k - bBar_k + Δb_k)`) with the Case (i) constraint `x_k ≥ bBar_k`
  (also printed `b_k`), producing strictly larger values (`20 > 19` in
  `erratum_deadline_subprob_swap_counterexample`). Swapping the constraints back yields exact
  equivalence (`gammaCounterpart_deadline_eq_repaired`,
  `sInf_gammaCounterpart_deadline_eq_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2304_01688

open PaperLib

/-! ### Private `EReal` helpers -/

section Helpers

private lemma coe_min_ereal (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

private lemma coe_finset_sum_ereal {γ : Type*} (s : Finset γ) (g : γ → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, EReal.coe_add, ih]

private lemma coe_max_ereal (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

end Helpers

/-! ### Section 3: Deadline uncertainties -/

section DeadlineUncertainty

/-- Deadline threshold $\theta^k(x) := \max\{0, x_k - \overline{b}_k + \Delta b_k\} -
\max\{0, x_k - \overline{b}_k\}$ for `k = some j` and `0` for `k = none`. -/
def deadlineTheta {ι : Type*} (bBar Δb : ι → ℝ) (k : Option ι) (x : ι → ℝ) : ℝ :=
  Option.elim k (0 : ℝ) (fun j ↦ max 0 (x j - bBar j + Δb j) - max 0 (x j - bBar j))

lemma deadlineTheta_def {ι : Type*} (bBar Δb : ι → ℝ) (k : Option ι) (x : ι → ℝ) :
    deadlineTheta bBar Δb k x =
      Option.elim k (0 : ℝ) (fun j ↦ max 0 (x j - bBar j + Δb j) - max 0 (x j - bBar j)) := rfl

@[grind =]
lemma deadlineTheta_apply {ι : Type*} (bBar Δb : ι → ℝ) (k : Option ι) (x : ι → ℝ) :
    deadlineTheta bBar Δb k x =
      Option.elim k (0 : ℝ) (fun j ↦ max 0 (x j - bBar j + Δb j) - max 0 (x j - bBar j)) := rfl

@[simp, grind =]
lemma deadlineTheta_none {ι : Type*} (bBar Δb : ι → ℝ) (x : ι → ℝ) :
    deadlineTheta bBar Δb none x = 0 := rfl

@[simp, grind =]
lemma deadlineTheta_some {ι : Type*} (bBar Δb : ι → ℝ) (j : ι) (x : ι → ℝ) :
    deadlineTheta bBar Δb (some j) x = max 0 (x j - bBar j + Δb j) - max 0 (x j - bBar j) := rfl

/-- First-step piecewise-linear dual-variable-eliminated $\Gamma$-counterpart
`\eqref{Prob:PiecewiseLinearFirstStep}` in `EReal`. -/
noncomputable def deadlineFirstStep {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) (Γ : ℕ) : EReal :=
  ⨅ k : Option ι, ⨅ x ∈ X,
    (((Γ : ℝ) * deadlineTheta bBar Δb k x +
      ∑ i : ι, max (max 0 (x i - bBar i))
        (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb k x) : ℝ) : EReal)

lemma deadlineFirstStep_def {ι : Type*} [Fintype ι] (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) :
    deadlineFirstStep X bBar Δb = fun (Γ : ℕ) ↦
      ⨅ k : Option ι, ⨅ x ∈ X,
        (((Γ : ℝ) * deadlineTheta bBar Δb k x +
          ∑ i : ι, max (max 0 (x i - bBar i))
            (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb k x) : ℝ) : EReal) := rfl

@[grind =]
lemma deadlineFirstStep_apply {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) (Γ : ℕ) :
    deadlineFirstStep X bBar Δb Γ =
      ⨅ k : Option ι, ⨅ x ∈ X,
        (((Γ : ℝ) * deadlineTheta bBar Δb k x +
          ∑ i : ι, max (max 0 (x i - bBar i))
            (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb k x) : ℝ) : EReal) := rfl

@[simp, grind =]
lemma deadlineFirstStep_empty {ι : Type*} [Fintype ι] (bBar Δb : ι → ℝ) (Γ : ℕ) :
    deadlineFirstStep (∅ : Set (ι → ℝ)) bBar Δb Γ = ⊤ := by simp [deadlineFirstStep_apply]

private lemma gammaDeviation_deadline_eq {ι : Type*} (bBar Δb : ι → ℝ)
    (hΔb : ∀ i, 0 ≤ Δb i) (x : ι → ℝ) (i : ι) :
    gammaDeviation (fun (y : ι → ℝ) (u : ℝ) ↦ max 0 (y i - u))
        (Set.Icc (bBar i - Δb i) (bBar i)) (bBar i) x =
      ((deadlineTheta bBar Δb (some i) x : ℝ) : EReal) := by
  have hmem : bBar i - Δb i ∈ Set.Icc (bBar i - Δb i) (bBar i) :=
    ⟨le_rfl, sub_le_self _ (hΔb i)⟩
  have hsup : gammaTermSup (fun (y : ι → ℝ) (u : ℝ) ↦ max 0 (y i - u))
      (Set.Icc (bBar i - Δb i) (bBar i)) x = ((max 0 (x i - bBar i + Δb i) : ℝ) : EReal) := by
    refine le_antisymm (by rw [gammaTermSup_apply]; exact iSup₂_le fun u hu ↦
        EReal.coe_le_coe_iff.mpr (max_le_max_left 0 (by linarith [hu.1]))) ?_
    have hle := le_gammaTermSup (fun (y : ι → ℝ) (u : ℝ) ↦ max 0 (y i - u)) hmem x
    simpa [sub_sub_eq_add_sub, add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using hle
  rw [gammaDeviation_apply, hsup, ← EReal.coe_sub, deadlineTheta_some]

/-- **First-step deadline equivalence (`\label{Prob:PiecewiseLinearFirstStep}`, L2133--2138)**:
for `1 ≤ Γ` and `∀ i, 0 ≤ Δb i`, `gammaCounterpart` equals `deadlineFirstStep` in `EReal`. -/
theorem gammaCounterpart_deadline_eq_firstStep {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (bBar : ι → ℝ) {Δb : ι → ℝ} (hΔb : ∀ i, 0 ≤ Δb i) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart X (fun i (x : ι → ℝ) u ↦ max 0 (x i - u))
        (fun i ↦ Set.Icc (bBar i - Δb i) (bBar i)) bBar Γ =
      deadlineFirstStep X bBar Δb Γ := by
  have huBar : ∀ i, bBar i ∈ Set.Icc (bBar i - Δb i) (bBar i) :=
    fun i ↦ ⟨sub_le_self _ (hΔb i), le_rfl⟩
  rw [gammaCounterpart_eq_noFenchelCounterpart X _ _ bBar huBar hΓ, noFenchelCounterpart_apply,
    deadlineFirstStep_apply]
  refine iInf_congr fun k ↦ ?_
  rw [noFenchelSubObj_apply]
  refine iInf_congr fun x ↦ iInf_congr fun _ ↦ ?_
  have hdev : ∀ i : ι, gammaDeviation (fun (y : ι → ℝ) u ↦ max 0 (y i - u))
      (Set.Icc (bBar i - Δb i) (bBar i)) (bBar i) x =
      ((deadlineTheta bBar Δb (some i) x : ℝ) : EReal) :=
    fun i ↦ gammaDeviation_deadline_eq bBar Δb hΔb x i
  have hθ : Option.elim k (0 : EReal) (fun j ↦ gammaDeviation (fun (y : ι → ℝ) u ↦ max 0 (y j - u))
      (Set.Icc (bBar j - Δb j) (bBar j)) (bBar j) x) =
      ((deadlineTheta bBar Δb k x : ℝ) : EReal) := by
    cases k with | none => rfl | some j => exact hdev j
  rw [hθ]; simp_rw [hdev]; rw [← EReal.coe_natCast, ← EReal.coe_mul]
  have hsum : (∑ i : ι, (((max 0 (x i - bBar i) : ℝ) : EReal) +
      max 0 (((deadlineTheta bBar Δb (some i) x : ℝ) : EReal) -
        ((deadlineTheta bBar Δb k x : ℝ) : EReal)))) =
      ((∑ i : ι, max (max 0 (x i - bBar i))
        (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb k x) : ℝ) : EReal) := by
    rw [coe_finset_sum_ereal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← EReal.coe_sub, ← EReal.coe_zero, ← coe_max_ereal, ← EReal.coe_add, deadlineTheta_some]
    congr 1
    rw [add_max, add_zero]
    congr 1
    ring
  rw [hsum, ← EReal.coe_add]

/-- **Deadline Case (i) (`\label{Eq:Case1}`, L2177--2180)**: when `0 ≤ Δb k` and `bBar k ≤ x k`,
`deadlineTheta bBar Δb (some k) x = Δb k` and the piecewise-linear inner term simplifies to
`max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - Δb k)`. -/
theorem deadline_eq_case1 {ι : Type*} {bBar Δb : ι → ℝ} {k : ι} {x : ι → ℝ}
    (hΔk : 0 ≤ Δb k) (hk : bBar k ≤ x k) (i : ι) :
    deadlineTheta bBar Δb (some k) x = Δb k ∧
      max (max 0 (x i - bBar i))
          (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb (some k) x) =
        max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - Δb k) := by
  have hθ : deadlineTheta bBar Δb (some k) x = Δb k := by
    rw [deadlineTheta_some, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  refine ⟨hθ, ?_⟩
  rw [hθ]
  have h1 : max 0 (x i - bBar i + Δb i) - Δb k = max (-Δb k) (x i - bBar i + Δb i - Δb k) := by
    rw [← max_sub_sub_right, zero_sub]
  rw [h1]
  rcases le_or_gt (x i - bBar i + Δb i - Δb k) (-Δb k) with hle | hgt
  · rw [max_eq_left hle, max_eq_left (by linarith [le_max_left (0 : ℝ) (x i - bBar i)]),
      max_eq_left (hle.trans (by linarith [le_max_left (0 : ℝ) (x i - bBar i)]))]
  · rw [max_eq_right hgt.le]

/-- **Deadline Case (ii) (`\label{Eq:Case2}`, L2181--2187)**: when `x k ∈ [bBar k - Δb k, bBar k]`,
`deadlineTheta bBar Δb (some k) x = x k - bBar k + Δb k` and the piecewise-linear inner term
simplifies to `max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - x k + bBar k - Δb k)`. -/
theorem deadline_eq_case2 {ι : Type*} {bBar Δb : ι → ℝ} {k : ι} {x : ι → ℝ}
    (hk : x k ∈ Set.Icc (bBar k - Δb k) (bBar k)) (i : ι) :
    deadlineTheta bBar Δb (some k) x = x k - bBar k + Δb k ∧
      max (max 0 (x i - bBar i))
          (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb (some k) x) =
        max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - x k + bBar k - Δb k) := by
  have ht_nonneg : 0 ≤ x k - bBar k + Δb k := by linarith [hk.1]
  have hθ : deadlineTheta bBar Δb (some k) x = x k - bBar k + Δb k := by
    rw [deadlineTheta_some, max_eq_right ht_nonneg, max_eq_left (by linarith [hk.2]), sub_zero]
  refine ⟨hθ, ?_⟩
  rw [hθ]
  have h1 : max 0 (x i - bBar i + Δb i) - (x k - bBar k + Δb k) =
      max (-(x k - bBar k + Δb k)) (x i - bBar i + Δb i - x k + bBar k - Δb k) := by
    rw [← max_sub_sub_right, zero_sub]
    congr 1; ring
  rw [h1]
  rcases le_or_gt (x i - bBar i + Δb i - x k + bBar k - Δb k) (-(x k - bBar k + Δb k)) with
      hle | hgt
  · rw [max_eq_left hle, max_eq_left (by linarith [le_max_left (0 : ℝ) (x i - bBar i)]),
      max_eq_left (hle.trans (by linarith [le_max_left (0 : ℝ) (x i - bBar i)]))]
  · rw [max_eq_right hgt.le]

/-- **Deadline Case (iii) (L2188)**: when `0 ≤ Δb k` and `x k ≤ bBar k - Δb k`,
`deadlineTheta bBar Δb (some k) x = 0`. -/
theorem deadlineTheta_eq_zero_of_le {ι : Type*} {bBar Δb : ι → ℝ} {k : ι} {x : ι → ℝ}
    (hΔk : 0 ≤ Δb k) (hk : x k ≤ bBar k - Δb k) :
    deadlineTheta bBar Δb (some k) x = 0 := by
  rw [deadlineTheta_some, max_eq_left (by linarith), max_eq_left (by linarith), sub_zero]

/-- Compiled deadline reformulation (`\eqref{Prob:SubProbVRPNOTRec}`, `\eqref{Prob:SubProbVRPRec}`,
lines 2191--2203) using the printed swapped constraints on `Option (ι ⊕ ι)`. -/
noncomputable def deadlineCompiledCounterpart {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) (Γ : ℕ) : EReal :=
  ⨅ idx : Option (ι ⊕ ι), match idx with
    | none => ⨅ x ∈ X, (((∑ i : ι, max 0 (x i - bBar i + Δb i) : ℝ) : EReal))
    | some (Sum.inl k) => ⨅ x ∈ {x ∈ X | x k ∈ Set.Icc (bBar k - Δb k) (bBar k)},
        (((∑ i : ι, max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - Δb k)) +
          (Γ : ℝ) * Δb k : ℝ) : EReal)
    | some (Sum.inr k) => ⨅ x ∈ {x ∈ X | bBar k ≤ x k},
        (((∑ i : ι, max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - x k + bBar k - Δb k)) +
          (Γ : ℝ) * (x k - bBar k + Δb k) : ℝ) : EReal)

lemma deadlineCompiledCounterpart_def {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) :
    deadlineCompiledCounterpart X bBar Δb = fun (Γ : ℕ) ↦
      ⨅ idx : Option (ι ⊕ ι), match idx with
        | none => ⨅ x ∈ X, (((∑ i : ι, max 0 (x i - bBar i + Δb i) : ℝ) : EReal))
        | some (Sum.inl k) => ⨅ x ∈ {x ∈ X | x k ∈ Set.Icc (bBar k - Δb k) (bBar k)},
            (((∑ i : ι, max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - Δb k)) +
              (Γ : ℝ) * Δb k : ℝ) : EReal)
        | some (Sum.inr k) => ⨅ x ∈ {x ∈ X | bBar k ≤ x k},
            (((∑ i : ι, max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - x k + bBar k - Δb k)) +
              (Γ : ℝ) * (x k - bBar k + Δb k) : ℝ) : EReal) := rfl

@[grind =]
lemma deadlineCompiledCounterpart_apply {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) (Γ : ℕ) :
    deadlineCompiledCounterpart X bBar Δb Γ =
      ⨅ idx : Option (ι ⊕ ι), match idx with
        | none => ⨅ x ∈ X, (((∑ i : ι, max 0 (x i - bBar i + Δb i) : ℝ) : EReal))
        | some (Sum.inl k) => ⨅ x ∈ {x ∈ X | x k ∈ Set.Icc (bBar k - Δb k) (bBar k)},
            (((∑ i : ι, max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - Δb k)) +
              (Γ : ℝ) * Δb k : ℝ) : EReal)
        | some (Sum.inr k) => ⨅ x ∈ {x ∈ X | bBar k ≤ x k},
            (((∑ i : ι, max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - x k + bBar k - Δb k)) +
              (Γ : ℝ) * (x k - bBar k + Δb k) : ℝ) : EReal) := rfl

/-- **Counterexample (`Non_Linear_Objective_Functions_OR.tex`, L2191--2203)**: because the
printed constraints `x_k ∈ [bBar_k - Δb_k, bBar_k]` and `x_k ≥ bBar_k` are swapped between
`\eqref{Prob:SubProbVRPNOTRec}` and `\eqref{Prob:SubProbVRPRec}`, on `Fin 2`, `Γ = 1`,
`X = {![10, 10]}`, `bBar = ![1, 1]`, `Δb = ![1, 1]`, the true `gammaCounterpart` is `19` whereas
`deadlineCompiledCounterpart` equals `20 > 19`. -/
theorem erratum_deadline_subprob_swap_counterexample :
    let X : Set (Fin 2 → ℝ) := {![10, 10]}
    let bBar : Fin 2 → ℝ := ![1, 1]
    let Δb : Fin 2 → ℝ := ![1, 1]
    gammaCounterpart X (fun i (x : Fin 2 → ℝ) u ↦ max 0 (x i - u))
        (fun i ↦ Set.Icc (bBar i - Δb i) (bBar i)) bBar 1 = 19 ∧
      deadlineCompiledCounterpart X bBar Δb 1 = 20 := by
  intro X bBar Δb
  have hΔb : ∀ i : Fin 2, 0 ≤ Δb i := fun i ↦ by fin_cases i <;> norm_num [Δb]
  have hgamma : gammaCounterpart X (fun i (x : Fin 2 → ℝ) u ↦ max 0 (x i - u))
      (fun i ↦ Set.Icc (bBar i - Δb i) (bBar i)) bBar 1 = 19 := by
    rw [gammaCounterpart_deadline_eq_firstStep X bBar hΔb (le_refl 1), deadlineFirstStep_apply]
    have h0 : (⨅ x ∈ X, ((((1 : ℕ) : ℝ) * deadlineTheta bBar Δb none x +
        ∑ i : Fin 2, max (max 0 (x i - bBar i))
          (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb none x) : ℝ) : EReal)) = 20 := by
      rw [iInf_singleton]
      exact congrArg Real.toEReal (by simp [Fin.sum_univ_two, bBar, Δb]; norm_num)
    have h1 : ∀ k : Fin 2, (⨅ x ∈ X, ((((1 : ℕ) : ℝ) * deadlineTheta bBar Δb (some k) x +
        ∑ i : Fin 2, max (max 0 (x i - bBar i))
          (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb (some k) x) : ℝ) : EReal)) = 19 :=
      fun k ↦ by
        rw [iInf_singleton]
        exact congrArg Real.toEReal (by fin_cases k <;>
          (simp [Fin.sum_univ_two, deadlineTheta_some, bBar, Δb]; norm_num))
    refine le_antisymm ((iInf_le _ (some 0)).trans (h1 0).le) (le_iInf fun k ↦ ?_)
    cases k with
    | none => exact h0.symm.le.trans' (EReal.coe_le_coe_iff.mpr (by norm_num))
    | some j => exact (h1 j).symm.le
  have hcomp : deadlineCompiledCounterpart X bBar Δb 1 = 20 := by
    rw [deadlineCompiledCounterpart_apply]
    have hnone : (⨅ x ∈ X, (((∑ i : Fin 2, max 0 (x i - bBar i + Δb i) : ℝ) : EReal))) = 20 := by
      rw [iInf_singleton]
      exact congrArg Real.toEReal (by simp [Fin.sum_univ_two, bBar, Δb]; norm_num)
    have hinl : ∀ k : Fin 2, {x ∈ X | x k ∈ Set.Icc (bBar k - Δb k) (bBar k)} = ∅ := fun k ↦ by
      ext x
      simp only [X, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hk⟩
      have hk2 := hk.2
      fin_cases k <;> norm_num [bBar, Δb] at hk2
    have hinr : ∀ k : Fin 2, (⨅ x ∈ {x ∈ X | bBar k ≤ x k},
        (((∑ i : Fin 2, max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - x k + bBar k - Δb k)) +
          ((1 : ℕ) : ℝ) * (x k - bBar k + Δb k) : ℝ) : EReal)) = 28 := fun k ↦ by
      have hset : {x ∈ X | bBar k ≤ x k} = X := by
        ext x; constructor
        · exact fun h ↦ h.1
        · rintro rfl; refine ⟨rfl, ?_⟩; fin_cases k <;> norm_num [bBar]
      rw [hset, iInf_singleton]
      exact congrArg Real.toEReal (by fin_cases k <;> (simp [Fin.sum_univ_two, bBar, Δb]; norm_num))
    refine le_antisymm ((iInf_le _ none).trans hnone.le) (le_iInf fun idx ↦ ?_)
    rcases idx with _ | (k | k)
    · exact hnone.symm.le
    · dsimp only; rw [hinl k, iInf_emptyset]; exact le_top
    · exact (hinr k).symm.le.trans' (EReal.coe_le_coe_iff.mpr (by norm_num))
  exact ⟨hgamma, hcomp⟩

/-- Repaired feasible partition set for the `2m + 1` deadline subproblems indexed by
`Option (ι ⊕ ι)`: `none` on `X`, `some (Sum.inl k)` with `x k ∈ [bBar k - Δb k, bBar k]`, and
`some (Sum.inr k)` with `bBar k ≤ x k`. -/
def deadlineRepairedSet {ι : Type*} (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) :
    Option (ι ⊕ ι) → Set (ι → ℝ)
  | none => X
  | some (Sum.inl k) => {x ∈ X | x k ∈ Set.Icc (bBar k - Δb k) (bBar k)}
  | some (Sum.inr k) => {x ∈ X | bBar k ≤ x k}

@[simp, grind =]
lemma deadlineRepairedSet_none {ι : Type*} (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) :
    deadlineRepairedSet X bBar Δb none = X := rfl

@[simp, grind =]
lemma deadlineRepairedSet_inl {ι : Type*} (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) (k : ι) :
    deadlineRepairedSet X bBar Δb (some (Sum.inl k)) =
      {x ∈ X | x k ∈ Set.Icc (bBar k - Δb k) (bBar k)} := rfl

@[simp, grind =]
lemma deadlineRepairedSet_inr {ι : Type*} (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) (k : ι) :
    deadlineRepairedSet X bBar Δb (some (Sum.inr k)) = {x ∈ X | bBar k ≤ x k} := rfl

/-- Repaired subproblem objective for the `2m + 1` deadline subproblems indexed by
`Option (ι ⊕ ι)`. -/
def deadlineRepairedObj {ι : Type*} [Fintype ι] (bBar Δb : ι → ℝ) (Γ : ℕ) :
    Option (ι ⊕ ι) → (ι → ℝ) → ℝ
  | none => fun x ↦ ∑ i : ι, max 0 (x i - bBar i + Δb i)
  | some (Sum.inl k) => fun x ↦
      (∑ i : ι, max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - x k + bBar k - Δb k)) +
        (Γ : ℝ) * (x k - bBar k + Δb k)
  | some (Sum.inr k) => fun x ↦
      (∑ i : ι, max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - Δb k)) + (Γ : ℝ) * Δb k

@[simp, grind =]
lemma deadlineRepairedObj_none {ι : Type*} [Fintype ι] (bBar Δb : ι → ℝ) (Γ : ℕ)
    (x : ι → ℝ) :
    deadlineRepairedObj bBar Δb Γ none x = ∑ i : ι, max 0 (x i - bBar i + Δb i) := rfl

@[simp, grind =]
lemma deadlineRepairedObj_inl {ι : Type*} [Fintype ι] (bBar Δb : ι → ℝ) (Γ : ℕ) (k : ι)
    (x : ι → ℝ) :
    deadlineRepairedObj bBar Δb Γ (some (Sum.inl k)) x =
      (∑ i : ι, max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - x k + bBar k - Δb k)) +
        (Γ : ℝ) * (x k - bBar k + Δb k) := rfl

@[simp, grind =]
lemma deadlineRepairedObj_inr {ι : Type*} [Fintype ι] (bBar Δb : ι → ℝ) (Γ : ℕ) (k : ι)
    (x : ι → ℝ) :
    deadlineRepairedObj bBar Δb Γ (some (Sum.inr k)) x =
      (∑ i : ι, max (max 0 (x i - bBar i)) (x i - bBar i + Δb i - Δb k)) + (Γ : ℝ) * Δb k := rfl

/-- Repaired `2m + 1` deadline $\Gamma$-counterpart optimal value in `EReal`. -/
noncomputable def deadlineRepairedCounterpart {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) (Γ : ℕ) : EReal :=
  ⨅ idx : Option (ι ⊕ ι), ⨅ x ∈ deadlineRepairedSet X bBar Δb idx,
    ((deadlineRepairedObj bBar Δb Γ idx x : ℝ) : EReal)

lemma deadlineRepairedCounterpart_def {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) :
    deadlineRepairedCounterpart X bBar Δb = fun (Γ : ℕ) ↦
      ⨅ idx : Option (ι ⊕ ι), ⨅ x ∈ deadlineRepairedSet X bBar Δb idx,
        ((deadlineRepairedObj bBar Δb Γ idx x : ℝ) : EReal) := rfl

@[grind =]
lemma deadlineRepairedCounterpart_apply {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) (Γ : ℕ) :
    deadlineRepairedCounterpart X bBar Δb Γ =
      ⨅ idx : Option (ι ⊕ ι), ⨅ x ∈ deadlineRepairedSet X bBar Δb idx,
        ((deadlineRepairedObj bBar Δb Γ idx x : ℝ) : EReal) := rfl

private lemma deadline_firstStep_none_eq {ι : Type*} [Fintype ι]
    (bBar Δb : ι → ℝ) (hΔb : ∀ i, 0 ≤ Δb i) (Γ : ℕ) (x : ι → ℝ) :
    (Γ : ℝ) * deadlineTheta bBar Δb none x +
        ∑ i : ι, max (max 0 (x i - bBar i))
          (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb none x) =
      deadlineRepairedObj bBar Δb Γ none x := by
  rw [deadlineTheta_none, mul_zero, zero_add, deadlineRepairedObj_none]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_zero, max_eq_right]
  exact max_le_max_left 0 (by linarith [hΔb i])

private lemma deadline_firstStep_some_eq_inl {ι : Type*} [Fintype ι]
    (bBar Δb : ι → ℝ) (Γ : ℕ) {k : ι} {x : ι → ℝ}
    (hk : x k ∈ Set.Icc (bBar k - Δb k) (bBar k)) :
    (Γ : ℝ) * deadlineTheta bBar Δb (some k) x +
        ∑ i : ι, max (max 0 (x i - bBar i))
          (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb (some k) x) =
      deadlineRepairedObj bBar Δb Γ (some (Sum.inl k)) x := by
  have hθ := (deadline_eq_case2 hk k).1
  rw [hθ, deadlineRepairedObj_inl, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    have h2 := (deadline_eq_case2 hk i).2
    rwa [hθ] at h2

private lemma deadline_firstStep_some_eq_inr {ι : Type*} [Fintype ι]
    (bBar Δb : ι → ℝ) (hΔb : ∀ i, 0 ≤ Δb i) (Γ : ℕ) {k : ι} {x : ι → ℝ}
    (hk : bBar k ≤ x k) :
    (Γ : ℝ) * deadlineTheta bBar Δb (some k) x +
        ∑ i : ι, max (max 0 (x i - bBar i))
          (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb (some k) x) =
      deadlineRepairedObj bBar Δb Γ (some (Sum.inr k)) x := by
  have hθ := (deadline_eq_case1 (hΔb k) hk k).1
  rw [hθ, deadlineRepairedObj_inr, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    have h2 := (deadline_eq_case1 (hΔb k) hk i).2
    rwa [hθ] at h2

/-- **Repaired `2m + 1` deadline $\Gamma$-counterpart equivalence**: for `1 ≤ Γ` and
`∀ i, 0 ≤ Δb i`, `gammaCounterpart` equals `deadlineRepairedCounterpart` in `EReal`. -/
theorem gammaCounterpart_deadline_eq_repaired {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (bBar : ι → ℝ) {Δb : ι → ℝ} (hΔb : ∀ i, 0 ≤ Δb i) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart X (fun i (x : ι → ℝ) u ↦ max 0 (x i - u))
        (fun i ↦ Set.Icc (bBar i - Δb i) (bBar i)) bBar Γ =
      deadlineRepairedCounterpart X bBar Δb Γ := by
  rw [gammaCounterpart_deadline_eq_firstStep X bBar hΔb hΓ, deadlineFirstStep_apply,
    deadlineRepairedCounterpart_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun idx ↦ le_iInf₂ fun x hx ↦ ?_
    rcases idx with _ | (k | k)
    · rw [← deadline_firstStep_none_eq bBar Δb hΔb Γ x]
      exact (iInf_le _ none).trans (iInf₂_le x hx)
    · obtain ⟨hxX, hxk⟩ := hx
      rw [← deadline_firstStep_some_eq_inl bBar Δb Γ hxk]
      exact (iInf_le _ (some k)).trans (iInf₂_le x hxX)
    · obtain ⟨hxX, hxk⟩ := hx
      rw [← deadline_firstStep_some_eq_inr bBar Δb hΔb Γ hxk]
      exact (iInf_le _ (some k)).trans (iInf₂_le x hxX)
  · refine le_iInf fun k ↦ le_iInf₂ fun x hx ↦ ?_
    cases k with
    | none =>
      rw [deadline_firstStep_none_eq bBar Δb hΔb Γ x]
      exact (iInf_le _ none).trans (iInf₂_le x hx)
    | some j =>
      rcases le_or_gt (bBar j) (x j) with hge | hlt
      · rw [deadline_firstStep_some_eq_inr bBar Δb hΔb Γ hge]
        exact (iInf_le _ (some (Sum.inr j))).trans (iInf₂_le x ⟨hx, hge⟩)
      · rcases le_or_gt (bBar j - Δb j) (x j) with hge2 | hlt2
        · rw [deadline_firstStep_some_eq_inl bBar Δb Γ ⟨hge2, hlt.le⟩]
          exact (iInf_le _ (some (Sum.inl j))).trans (iInf₂_le x ⟨hx, ⟨hge2, hlt.le⟩⟩)
        · have hzero : deadlineTheta bBar Δb (some j) x = 0 :=
            deadlineTheta_eq_zero_of_le (hΔb j) hlt2.le
          rw [hzero, show (Γ : ℝ) * 0 + ∑ i : ι, max (max 0 (x i - bBar i))
              (max 0 (x i - bBar i + Δb i) - 0) =
              (Γ : ℝ) * deadlineTheta bBar Δb none x + ∑ i : ι, max (max 0 (x i - bBar i))
                (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb none x) by simp,
            deadline_firstStep_none_eq bBar Δb hΔb Γ x]
          exact (iInf_le _ none).trans (iInf₂_le x hx)

/-- Real-valued `sInf` corollary of `gammaCounterpart_deadline_eq_repaired` restricting to nonempty
partition cells `{idx : Option (ι ⊕ ι) // (deadlineRepairedSet X bBar Δb idx).Nonempty}` so every
real-valued `sInf` is taken over a nonempty, lower-bounded image set. -/
theorem sInf_gammaCounterpart_deadline_eq_repaired {ι : Type*} [Fintype ι]
    {X : Set (ι → ℝ)} (hXne : X.Nonempty) (bBar : ι → ℝ) {Δb : ι → ℝ} (hΔb : ∀ i, 0 ≤ Δb i)
    (Γ : ℕ) :
    sInf ((fun x : ι → ℝ ↦ (∑ i : ι, max 0 (x i - bBar i)) +
        Optimization.discreteBudgetMax Γ
          (fun i ↦ max 0 (x i - bBar i + Δb i) - max 0 (x i - bBar i))) '' X) =
      ⨅ idx : {idx : Option (ι ⊕ ι) // (deadlineRepairedSet X bBar Δb idx).Nonempty},
        sInf (deadlineRepairedObj bBar Δb Γ idx.1 '' deadlineRepairedSet X bBar Δb idx.1) := by
  let U : ι → Set ℝ := fun i ↦ Set.Icc (bBar i - Δb i) (bBar i)
  have huBar : ∀ i, bBar i ∈ U i := fun i ↦ ⟨sub_le_self _ (hΔb i), le_rfl⟩
  have hU_bdd : ∀ (x : ι → ℝ), ∀ i : ι,
      BddAbove ((fun u : ℝ ↦ max 0 (x i - u)) '' U i) := fun x i ↦
    ⟨max 0 (x i - bBar i + Δb i), by
      rintro _ ⟨u, hu, rfl⟩; exact max_le_max_left 0 (by linarith [hu.1])⟩
  have hsSup_eq : ∀ (x : ι → ℝ) (i : ι),
      sSup ((fun u : ℝ ↦ max 0 (x i - u)) '' U i) - max 0 (x i - bBar i) =
        deadlineTheta bBar Δb (some i) x := fun x i ↦ by
    have hgt : IsGreatest ((fun u : ℝ ↦ max 0 (x i - u)) '' U i) (max 0 (x i - bBar i + Δb i)) :=
      ⟨⟨bBar i - Δb i, ⟨le_rfl, sub_le_self _ (hΔb i)⟩, congrArg (max 0) (by ring)⟩,
        by rintro _ ⟨u, hu, rfl⟩; exact max_le_max_left 0 (by linarith [hu.1])⟩
    rw [hgt.csSup_eq, deadlineTheta_some]
  let g₀ : (ι → ℝ) → ℝ := fun x ↦ (∑ i : ι, max 0 (x i - bBar i)) +
    Optimization.discreteBudgetMax Γ (fun i ↦ max 0 (x i - bBar i + Δb i) - max 0 (x i - bBar i))
  let g_nf : (ι → ℝ) → ℝ := fun x ↦ (∑ i : ι, max 0 (x i - bBar i)) +
    Optimization.discreteBudgetMax Γ
      (fun i ↦ sSup ((fun u : ℝ ↦ max 0 (x i - u)) '' U i) - max 0 (x i - bBar i))
  have hset_eq : g_nf '' X = g₀ '' X := by
    ext r; refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
      dsimp [g_nf, g₀] <;> congr 2 <;> ext i
    · exact ((hsSup_eq x i).trans (deadlineTheta_some bBar Δb i x)).symm
    · exact (hsSup_eq x i).trans (deadlineTheta_some bBar Δb i x)
  have hbdd : BddBelow (g₀ '' X) := ⟨0, by
    rintro _ ⟨x, _, rfl⟩
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ le_max_left 0 _)
      (le_trans ?_ (Optimization.sum_le_discreteBudgetMax (Γ := Γ) (S := ∅) (by simp)))
    simp⟩
  have hnf := sInf_gammaCounterpart_eq_iInf_noFenchel hXne
    (fun i (x : ι → ℝ) u ↦ max 0 (x i - u)) U bBar huBar (fun x _ i ↦ hU_bdd x i) Γ
    (hset_eq ▸ hbdd)
  rw [hset_eq] at hnf
  let g_k : Option ι → (ι → ℝ) → ℝ := fun k x ↦
    (Γ : ℝ) * deadlineTheta bBar Δb k x +
      ∑ i : ι, max (max 0 (x i - bBar i))
        (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb k x)
  have hnf_eq : (⨅ k : Option ι, sInf ((fun x ↦
      (Γ : ℝ) * Option.elim k 0 (fun j ↦ sSup ((fun u : ℝ ↦ max 0 (x j - u)) '' U j) -
        max 0 (x j - bBar j)) + ∑ i : ι, (max 0 (x i - bBar i) +
        max 0 ((sSup ((fun u : ℝ ↦ max 0 (x i - u)) '' U i) - max 0 (x i - bBar i)) -
          Option.elim k 0 (fun j ↦ sSup ((fun u : ℝ ↦ max 0 (x j - u)) '' U j) -
            max 0 (x j - bBar j))))) '' X)) =
      ⨅ k : Option ι, sInf (g_k k '' X) := by
    refine iInf_congr fun k ↦ congrArg sInf ?_
    have hpt : ∀ x : ι → ℝ,
        (Γ : ℝ) * Option.elim k 0 (fun j ↦ sSup ((fun u : ℝ ↦ max 0 (x j - u)) '' U j) -
          max 0 (x j - bBar j)) + ∑ i : ι, (max 0 (x i - bBar i) +
          max 0 ((sSup ((fun u : ℝ ↦ max 0 (x i - u)) '' U i) - max 0 (x i - bBar i)) -
            Option.elim k 0 (fun j ↦ sSup ((fun u : ℝ ↦ max 0 (x j - u)) '' U j) -
              max 0 (x j - bBar j)))) = g_k k x := fun x ↦ by
      have hθ : Option.elim k 0 (fun j ↦ sSup ((fun u : ℝ ↦ max 0 (x j - u)) '' U j) -
          max 0 (x j - bBar j)) = deadlineTheta bBar Δb k x := by
        cases k with | none => rfl | some j => exact hsSup_eq x j
      dsimp [g_k]; rw [hθ]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsSup_eq x i, deadlineTheta_some, add_max, add_zero]
      congr 1; ring
    ext r; refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by simp [hpt x]⟩
  rw [hnf, hnf_eq]
  have hgk_nonneg : ∀ (k : Option ι) (x : ι → ℝ), 0 ≤ g_k k x := fun k x ↦ by
    dsimp [g_k]
    refine add_nonneg (mul_nonneg (Nat.cast_nonneg Γ) ?_)
      (Finset.sum_nonneg fun i _ ↦ le_trans (le_max_left 0 _) (le_max_left _ _))
    cases k with
    | none => simp
    | some j => rw [deadlineTheta_some, sub_nonneg]; exact max_le_max_left 0 (by linarith [hΔb j])
  have hrep_nonneg : ∀ (idx : {idx : Option (ι ⊕ ι) //
      (deadlineRepairedSet X bBar Δb idx).Nonempty}),
      ∀ x ∈ deadlineRepairedSet X bBar Δb idx.1, 0 ≤ deadlineRepairedObj bBar Δb Γ idx.1 x := by
    rintro ⟨idx, _⟩ x hx
    rcases idx with _ | (k | k)
    · exact Finset.sum_nonneg fun i _ ↦ le_max_left 0 _
    · exact add_nonneg (Finset.sum_nonneg fun i _ ↦ le_trans (le_max_left 0 _) (le_max_left _ _))
        (mul_nonneg (Nat.cast_nonneg Γ) (by linarith [hx.2.1]))
    · exact add_nonneg (Finset.sum_nonneg fun i _ ↦ le_trans (le_max_left 0 _) (le_max_left _ _))
        (mul_nonneg (Nat.cast_nonneg Γ) (hΔb k))
  have hnonempty : Nonempty
      {idx : Option (ι ⊕ ι) // (deadlineRepairedSet X bBar Δb idx).Nonempty} := ⟨⟨none, hXne⟩⟩
  have hbdd_k : ∀ k : Option ι, BddBelow (g_k k '' X) := fun k ↦
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hgk_nonneg k x⟩
  have hbdd_idx : ∀ idx : {idx : Option (ι ⊕ ι) // (deadlineRepairedSet X bBar Δb idx).Nonempty},
      BddBelow (deadlineRepairedObj bBar Δb Γ idx.1 '' deadlineRepairedSet X bBar Δb idx.1) :=
    fun idx ↦ ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hrep_nonneg idx x hx⟩
  have hbdd_range_k : BddBelow (Set.range fun k : Option ι ↦ sInf (g_k k '' X)) :=
    Set.Finite.bddBelow (Set.finite_range _)
  have hbdd_range_idx : BddBelow (Set.range fun
      idx : {idx : Option (ι ⊕ ι) // (deadlineRepairedSet X bBar Δb idx).Nonempty} ↦
      sInf (deadlineRepairedObj bBar Δb Γ idx.1 '' deadlineRepairedSet X bBar Δb idx.1)) :=
    Set.Finite.bddBelow (Set.finite_range _)
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun ⟨idx, hidx_ne⟩ ↦ le_csInf (Set.Nonempty.image _ hidx_ne) ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases idx with _ | (k | k)
    · rw [← deadline_firstStep_none_eq bBar Δb hΔb Γ x]
      exact (ciInf_le hbdd_range_k none).trans (csInf_le (hbdd_k none) ⟨x, hx, rfl⟩)
    · rw [← deadline_firstStep_some_eq_inl bBar Δb Γ hx.2]
      exact (ciInf_le hbdd_range_k (some k)).trans (csInf_le (hbdd_k (some k)) ⟨x, hx.1, rfl⟩)
    · rw [← deadline_firstStep_some_eq_inr bBar Δb hΔb Γ hx.2]
      exact (ciInf_le hbdd_range_k (some k)).trans (csInf_le (hbdd_k (some k)) ⟨x, hx.1, rfl⟩)
  · refine le_ciInf fun k ↦ le_csInf (Set.Nonempty.image _ hXne) ?_
    rintro _ ⟨x, hx, rfl⟩
    cases k with
    | none =>
      rw [show g_k none x = deadlineRepairedObj bBar Δb Γ none x from
        deadline_firstStep_none_eq bBar Δb hΔb Γ x]
      exact (ciInf_le hbdd_range_idx ⟨none, hXne⟩).trans
        (csInf_le (hbdd_idx ⟨none, hXne⟩) ⟨x, hx, rfl⟩)
    | some j =>
      rcases le_or_gt (bBar j) (x j) with hge | hlt
      · have hne_cell : (deadlineRepairedSet X bBar Δb (some (Sum.inr j))).Nonempty :=
          ⟨x, hx, hge⟩
        rw [show g_k (some j) x = deadlineRepairedObj bBar Δb Γ (some (Sum.inr j)) x from
          deadline_firstStep_some_eq_inr bBar Δb hΔb Γ hge]
        exact (ciInf_le hbdd_range_idx ⟨some (Sum.inr j), hne_cell⟩).trans
          (csInf_le (hbdd_idx ⟨some (Sum.inr j), hne_cell⟩) ⟨x, ⟨hx, hge⟩, rfl⟩)
      · rcases le_or_gt (bBar j - Δb j) (x j) with hge2 | hlt2
        · have hne_cell : (deadlineRepairedSet X bBar Δb (some (Sum.inl j))).Nonempty :=
            ⟨x, hx, ⟨hge2, hlt.le⟩⟩
          rw [show g_k (some j) x = deadlineRepairedObj bBar Δb Γ (some (Sum.inl j)) x from
            deadline_firstStep_some_eq_inl bBar Δb Γ ⟨hge2, hlt.le⟩]
          exact (ciInf_le hbdd_range_idx ⟨some (Sum.inl j), hne_cell⟩).trans
            (csInf_le (hbdd_idx ⟨some (Sum.inl j), hne_cell⟩) ⟨x, ⟨hx, ⟨hge2, hlt.le⟩⟩, rfl⟩)
        · have hzero : deadlineTheta bBar Δb (some j) x = 0 :=
            deadlineTheta_eq_zero_of_le (hΔb j) hlt2.le
          have heq : g_k (some j) x = deadlineRepairedObj bBar Δb Γ none x := by
            change (Γ : ℝ) * deadlineTheta bBar Δb (some j) x + ∑ i : ι, max (max 0 (x i - bBar i))
              (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb (some j) x) = _
            rw [hzero, ← deadlineTheta_none bBar Δb x]
            exact deadline_firstStep_none_eq bBar Δb hΔb Γ x
          rw [heq]
          exact (ciInf_le hbdd_range_idx ⟨none, hXne⟩).trans
            (csInf_le (hbdd_idx ⟨none, hXne⟩) ⟨x, hx, rfl⟩)

/-- Non-vacuity witness on `Fin 2` at budget `Γ = 1` for deadline uncertainty: with
`X = {![3, 0], ![0, 4]}`, `bBar = ![2, 2]`, and `Δb = ![3, 1]`, nominally `![3, 0]` has strictly
smaller cost (`1 < 2`) and the two points exercise all three cases (`bBar 0 ≤ 3`,
`0 ≤ bBar 1 - Δb 1`, `0 ∈ [bBar 0 - Δb 0, bBar 0]`, `bBar 1 ≤ 4`), whereas under `Γ = 1` robustness
`![0, 4]` attains optimal value `3` across `gammaCounterpart`, `deadlineFirstStep`, and
`deadlineRepairedCounterpart`. -/
theorem fin2_deadline_witness :
    let X : Set (Fin 2 → ℝ) := {![3, 0], ![0, 4]}
    let bBar : Fin 2 → ℝ := ![2, 2]
    let Δb : Fin 2 → ℝ := ![3, 1]
    (∀ i : Fin 2, 0 ≤ Δb i) ∧
      (∑ i : Fin 2, max 0 ((![3, 0] : Fin 2 → ℝ) i - bBar i)) = 1 ∧
      (∑ i : Fin 2, max 0 ((![0, 4] : Fin 2 → ℝ) i - bBar i)) = 2 ∧
      gammaCounterpart X (fun i (x : Fin 2 → ℝ) u ↦ max 0 (x i - u))
        (fun i ↦ Set.Icc (bBar i - Δb i) (bBar i)) bBar 1 = 3 ∧
      deadlineFirstStep X bBar Δb 1 = 3 ∧
      deadlineRepairedCounterpart X bBar Δb 1 = 3 := by
  intro X bBar Δb
  have hΔb : ∀ i : Fin 2, 0 ≤ Δb i := fun i ↦ by fin_cases i <;> norm_num [Δb]
  have hnom1 : (∑ i : Fin 2, max 0 ((![3, 0] : Fin 2 → ℝ) i - bBar i)) = 1 := by
    rw [Fin.sum_univ_two]; norm_num [bBar]
  have hnom2 : (∑ i : Fin 2, max 0 ((![0, 4] : Fin 2 → ℝ) i - bBar i)) = 2 := by
    rw [Fin.sum_univ_two]; norm_num [bBar]
  have hfirst : deadlineFirstStep X bBar Δb 1 = 3 := by
    rw [deadlineFirstStep_apply]
    have hk : ∀ k : Option (Fin 2), (⨅ x ∈ X, ((((1 : ℕ) : ℝ) * deadlineTheta bBar Δb k x +
        ∑ i : Fin 2, max (max 0 (x i - bBar i))
          (max 0 (x i - bBar i + Δb i) - deadlineTheta bBar Δb k x) : ℝ) : EReal)) =
        if k = none then 4 else 3 := fun k ↦ by
      rw [iInf_pair]
      cases k with
      | none =>
        have ha : (((1 : ℕ) : ℝ) * deadlineTheta bBar Δb none ![3, 0] +
            ∑ i : Fin 2, max (max 0 ((![3, 0] : Fin 2 → ℝ) i - bBar i))
              (max 0 ((![3, 0] : Fin 2 → ℝ) i - bBar i + Δb i) -
                deadlineTheta bBar Δb none ![3, 0])) = 4 := by
          rw [Fin.sum_univ_two, deadlineTheta_none]; norm_num [bBar, Δb]
        have hb : (((1 : ℕ) : ℝ) * deadlineTheta bBar Δb none ![0, 4] +
            ∑ i : Fin 2, max (max 0 ((![0, 4] : Fin 2 → ℝ) i - bBar i))
              (max 0 ((![0, 4] : Fin 2 → ℝ) i - bBar i + Δb i) -
                deadlineTheta bBar Δb none ![0, 4])) = 4 := by
          rw [Fin.sum_univ_two, deadlineTheta_none]; norm_num [bBar, Δb]
        rw [ha, hb, min_self]
        exact congrArg Real.toEReal (by norm_num)
      | some j =>
        have ha : (((1 : ℕ) : ℝ) * deadlineTheta bBar Δb (some j) ![3, 0] +
            ∑ i : Fin 2, max (max 0 ((![3, 0] : Fin 2 → ℝ) i - bBar i))
              (max 0 ((![3, 0] : Fin 2 → ℝ) i - bBar i + Δb i) -
                deadlineTheta bBar Δb (some j) ![3, 0])) = 4 := by
          fin_cases j <;> (rw [Fin.sum_univ_two, deadlineTheta_some]; norm_num [bBar, Δb])
        have hb : (((1 : ℕ) : ℝ) * deadlineTheta bBar Δb (some j) ![0, 4] +
            ∑ i : Fin 2, max (max 0 ((![0, 4] : Fin 2 → ℝ) i - bBar i))
              (max 0 ((![0, 4] : Fin 2 → ℝ) i - bBar i + Δb i) -
                deadlineTheta bBar Δb (some j) ![0, 4])) = 3 := by
          fin_cases j <;> (rw [Fin.sum_univ_two, deadlineTheta_some]; norm_num [bBar, Δb])
        rw [ha, hb, ← coe_min_ereal]
        exact congrArg Real.toEReal (by norm_num)
    refine le_antisymm ((iInf_le _ (some 0)).trans (by rw [hk (some 0)]; simp)) (le_iInf fun k ↦ ?_)
    rw [hk k]
    split_ifs
    · exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · exact le_rfl
  have hgamma : gammaCounterpart X (fun i (x : Fin 2 → ℝ) u ↦ max 0 (x i - u))
      (fun i ↦ Set.Icc (bBar i - Δb i) (bBar i)) bBar 1 = 3 :=
    (gammaCounterpart_deadline_eq_firstStep X bBar hΔb (le_refl 1)).trans hfirst
  exact ⟨hΔb, hnom1, hnom2, hgamma, hfirst,
    (gammaCounterpart_deadline_eq_repaired X bBar hΔb (le_refl 1)).symm.trans hgamma⟩

end DeadlineUncertainty

end Papers.arxiv_2304_01688
