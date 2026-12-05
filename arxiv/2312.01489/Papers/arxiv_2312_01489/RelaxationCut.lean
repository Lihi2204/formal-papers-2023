module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiali Deng, Giovanni Pantuso, "Zonification and Pricing in Carsharing", arXiv:2312.01489v1,
https://arxiv.org/abs/2312.01489v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_01489.EfficiencyBounds

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.Linarith

/-!
# LP-Duality Existence, Adaptive Cut Frequency, and Non-Vacuity for Relaxation Cuts

Strong linear programming duality for Eq. (10), the adaptive cut generation frequency (11), and
concrete non-vacuity witnesses for Section 6.2 of Jiali Deng and Giovanni Pantuso, *Zonification and
Pricing in Carsharing* (`arXiv:2312.01489v1`).

## Main declarations

- `Papers.arxiv_2312_01489.exists_isAllocationDualFeasible_tight`: existence of dual optimal
  multipliers for the LP relaxation of Problem (9) attaining zero duality gap with Eq. (10), proved
  via `LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal`.
- `Papers.arxiv_2312_01489.relaxationCutFrequency`,
  `Papers.arxiv_2312_01489.relaxationCutFrequency_def`,
  `Papers.arxiv_2312_01489.relaxationCutFrequency_apply`,
  `Papers.arxiv_2312_01489.relaxationCutFrequency_bounds` (Eq. (11)).
- `Papers.arxiv_2312_01489.exists_nontrivial_relaxationCut`: concrete non-vacuity witness
  instantiating `IsAllocationLPRelaxFeasible`, `IsAllocationDualFeasible`,
  `allocationProfit_le_relaxationCutRHS`, and exact strong-duality tightness.

## Source correspondence

- Section 6.2 (Eq. (10), Eq. (11)):
  `Papers.arxiv_2312_01489.exists_isAllocationDualFeasible_tight`,
  `Papers.arxiv_2312_01489.relaxationCutFrequency`,
  `Papers.arxiv_2312_01489.relaxationCutFrequency_bounds`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2312_01489

section RelaxationDualExistence

variable {ι L R V : Type*} [Fintype R] [Fintype V]

/-- **LP relaxation strong duality for `\label{Relax_Cut}`**:
whenever the LP relaxation of `\label{eq:allocation}` admits an optimal solution `yStar`, strong
linear programming duality (`LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal`)
produces dual-feasible multipliers `(πA, πB, πC, πD, πE)` satisfying `IsAllocationDualFeasible`
with zero duality gap `relaxationCutRHS ... = allocationProfit rev accLevels yStar`. -/
theorem exists_isAllocationDualFeasible_tight
    {orig dest : R → ι} {rank : R → ℕ} {accLevels : R → Finset L}
    {rev : R → L → ℝ} {G : V → ι → ℝ} {alf : ι → ι → L → ℝ}
    {yStar : V → R → L → ℝ}
    (hyFeas : IsAllocationLPRelaxFeasible orig dest rank accLevels G alf yStar)
    (hyOpt : ∀ y, IsAllocationLPRelaxFeasible orig dest rank accLevels G alf y →
      allocationProfit rev accLevels y ≤ allocationProfit rev accLevels yStar) :
    ∃ (πA : R → ℝ) (πB : V → ℝ) (πC : R → L → ℝ) (πD : V → R → ℝ) (πE : V → R → L → ℝ),
      IsAllocationDualFeasible orig rank accLevels rev πA πB πC πD πE ∧
        relaxationCutRHS orig dest accLevels G alf πA πB πC πD πE =
          allocationProfit rev accLevels yStar := by
  classical
  let Idx := V × (r : R) × {l : L // l ∈ accLevels r}
  let Con :=
    R ⊕ V ⊕ ((r : R) × {l : L // l ∈ accLevels r}) ⊕ (R × V) ⊕
      (V × (r : R) × {l : L // l ∈ accLevels r})
  let toX : (V → R → L → ℝ) → Idx → ℝ := fun y p ↦ y p.1 p.2.1 p.2.2.1
  let fromX : (Idx → ℝ) → V → R → L → ℝ := fun x v r l ↦
    if hl : l ∈ accLevels r then x (v, ⟨r, ⟨l, hl⟩⟩) else 0
  let A : Matrix Con Idx ℝ := Matrix.of fun c col ↦
    let v := col.1
    let r := col.2.1
    let l := col.2.2.1
    match c with
    | .inl r₀ => if r = r₀ then -1 else 0
    | .inr (.inl v₀) => if v = v₀ then -1 else 0
    | .inr (.inr (.inl ⟨r₀, l₀⟩)) => if r = r₀ ∧ l = l₀.1 then -1 else 0
    | .inr (.inr (.inr (.inl (r₀, v₀)))) =>
      if v = v₀ ∧ (r = r₀ ∨ r ∈ priorityRequests orig rank r₀) then -1 else 0
    | .inr (.inr (.inr (.inr (v₀, ⟨r₀, l₀⟩)))) =>
      if (v = v₀ ∧ r = r₀ ∧ l = l₀.1) ∨
          (v = v₀ ∧ r ∈ priorityRequests orig rank r₀) ∨
          (v ≠ v₀ ∧ r = r₀ ∧ l = l₀.1)
      then 1 else 0
  let b : Con → ℝ := fun
    | .inl _ => -1
    | .inr (.inl _) => -1
    | .inr (.inr (.inl ⟨r₀, l₀⟩)) => -alf (orig r₀) (dest r₀) l₀.1
    | .inr (.inr (.inr (.inl (r₀, v₀)))) => -G v₀ (orig r₀)
    | .inr (.inr (.inr (.inr (v₀, ⟨r₀, l₀⟩)))) =>
      alf (orig r₀) (dest r₀) l₀.1 + G v₀ (orig r₀) - 1
  let cost : Idx → ℝ := fun p ↦ -rev p.2.1 p.2.2.1
  have hSwapSum : ∀ f : V → R → L → ℝ,
      ∑ p : Idx, f p.1 p.2.1 p.2.2.1 =
        ∑ v : V, ∑ r : R, ∑ l ∈ accLevels r, f v r l := by
    intro f
    calc ∑ p : Idx, f p.1 p.2.1 p.2.2.1
        = ∑ v : V, ∑ p : (r : R) × {l : L // l ∈ accLevels r}, f v p.1 p.2.1 :=
          Fintype.sum_prod_type _
      _ = ∑ v : V, ∑ r : R, ∑ l : {l : L // l ∈ accLevels r}, f v r l.1 :=
          Finset.sum_congr rfl fun v _ ↦ Fintype.sum_sigma _
      _ = ∑ v : V, ∑ r : R, ∑ l ∈ accLevels r, f v r l :=
          Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun r _ ↦
            Finset.sum_coe_sort (accLevels r) fun l ↦ f v r l
  have hObj_toX : ∀ y : V → R → L → ℝ, cost ⬝ᵥ toX y = -allocationProfit rev accLevels y := by
    intro y
    rw [allocationProfit_apply, dotProduct,
      hSwapSum (fun v r l ↦ (-rev r l) * y v r l), Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hObj_fromX : ∀ x : Idx → ℝ, cost ⬝ᵥ x = -allocationProfit rev accLevels (fromX x) := by
    intro x
    rw [← hObj_toX (fromX x)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [toX, fromX]
  have hFromSelf : ∀ (x : Idx → ℝ) v r l, ∀ hl : l ∈ accLevels r,
      fromX x v r l = x (v, ⟨r, ⟨l, hl⟩⟩) := by
    intro x v r l hl
    simp [fromX, hl]
  have hMulVec_eq : ∀ (x : Idx → ℝ) (y : V → R → L → ℝ),
      (∀ v r l, ∀ hl : l ∈ accLevels r, y v r l = x (v, ⟨r, ⟨l, hl⟩⟩)) →
      (∀ r₀, (A *ᵥ x) (.inl r₀) = -(∑ v : V, ∑ l ∈ accLevels r₀, y v r₀ l)) ∧
      (∀ v₀, (A *ᵥ x) (.inr (.inl v₀)) = -(∑ r : R, ∑ l ∈ accLevels r, y v₀ r l)) ∧
      (∀ r₀ l₀ (hl₀ : l₀ ∈ accLevels r₀),
        (A *ᵥ x) (.inr (.inr (.inl ⟨r₀, ⟨l₀, hl₀⟩⟩))) = -(∑ v : V, y v r₀ l₀)) ∧
      (∀ r₀ v₀, (A *ᵥ x) (.inr (.inr (.inr (.inl (r₀, v₀))))) =
        -((∑ l ∈ accLevels r₀, y v₀ r₀ l) +
          ∑ r₁ ∈ priorityRequests orig rank r₀, ∑ l₁ ∈ accLevels r₁, y v₀ r₁ l₁)) ∧
      (∀ v₀ r₀ l₀ (hl₀ : l₀ ∈ accLevels r₀),
        (A *ᵥ x) (.inr (.inr (.inr (.inr (v₀, ⟨r₀, ⟨l₀, hl₀⟩⟩))))) =
        y v₀ r₀ l₀ +
          (∑ r₁ ∈ priorityRequests orig rank r₀, ∑ l₁ ∈ accLevels r₁, y v₀ r₁ l₁) +
          ∑ v₁ ∈ Finset.univ.erase v₀, y v₁ r₀ l₀) := by
    intro x y hxy
    have hSumEq : ∀ c : Con, (A *ᵥ x) c =
        ∑ v : V, ∑ r : R, ∑ l ∈ accLevels r,
          (if hl : l ∈ accLevels r then A c (v, ⟨r, ⟨l, hl⟩⟩) * y v r l else 0) := by
      intro c
      change (∑ col : Idx, A c col * x col) = _
      rw [← hSwapSum (fun v r l ↦
        if hl : l ∈ accLevels r then A c (v, ⟨r, ⟨l, hl⟩⟩) * y v r l else 0)]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      simp [col.2.2.2, hxy col.1 col.2.1 col.2.2.1 col.2.2.2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r₀
      rw [hSumEq (.inl r₀), Finset.sum_comm]
      have hTerm : ∀ r : R,
          (∑ v : V, ∑ l ∈ accLevels r,
            (if hl : l ∈ accLevels r then A (.inl r₀) (v, ⟨r, ⟨l, hl⟩⟩) * y v r l else 0)) =
          if r = r₀ then -(∑ v : V, ∑ l ∈ accLevels r₀, y v r₀ l) else 0 := by
        intro r
        by_cases hr : r = r₀
        · subst hr
          rw [ite_eq_left rfl, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          simp [A, hl]
        · rw [ite_eq_right hr]
          exact Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun l hl ↦ by
            simp [A, hl, hr]
      rw [Finset.sum_congr rfl fun r _ ↦ hTerm r, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ r₀)]
    · intro v₀
      rw [hSumEq (.inr (.inl v₀))]
      have hTerm : ∀ v : V,
          (∑ r : R, ∑ l ∈ accLevels r,
            (if hl : l ∈ accLevels r then
              A (.inr (.inl v₀)) (v, ⟨r, ⟨l, hl⟩⟩) * y v r l
            else 0)) =
          if v = v₀ then -(∑ r : R, ∑ l ∈ accLevels r, y v₀ r l) else 0 := by
        intro v
        by_cases hv : v = v₀
        · subst hv
          rw [ite_eq_left rfl, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          simp [A, hl]
        · rw [ite_eq_right hv]
          exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun l hl ↦ by
            simp [A, hl, hv]
      rw [Finset.sum_congr rfl fun v _ ↦ hTerm v, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ v₀)]
    · intro r₀ l₀ hl₀
      rw [hSumEq (.inr (.inr (.inl ⟨r₀, ⟨l₀, hl₀⟩⟩))), Finset.sum_comm]
      have hTerm : ∀ r : R,
          (∑ v : V, ∑ l ∈ accLevels r,
            (if hl : l ∈ accLevels r then
              A (.inr (.inr (.inl ⟨r₀, ⟨l₀, hl₀⟩⟩))) (v, ⟨r, ⟨l, hl⟩⟩) * y v r l
            else 0)) =
          if r = r₀ then -(∑ v : V, y v r₀ l₀) else 0 := by
        intro r
        by_cases hr : r = r₀
        · subst hr
          rw [ite_eq_left rfl, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_eq_single l₀]
          · simp [A, hl₀]
          · intro l hl hne
            simp [A, hl, hne]
          · intro hNot; exact (hNot hl₀).elim
        · rw [ite_eq_right hr]
          exact Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun l hl ↦ by
            simp [A, hl, hr]
      rw [Finset.sum_congr rfl fun r _ ↦ hTerm r, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ r₀)]
    · intro r₀ v₀
      rw [hSumEq (.inr (.inr (.inr (.inl (r₀, v₀)))))]
      have hTermV : ∀ v : V,
          (∑ r : R, ∑ l ∈ accLevels r,
            (if hl : l ∈ accLevels r then
              A (.inr (.inr (.inr (.inl (r₀, v₀))))) (v, ⟨r, ⟨l, hl⟩⟩) * y v r l
            else 0)) =
          if v = v₀ then
            -((∑ l ∈ accLevels r₀, y v₀ r₀ l) +
              ∑ r₁ ∈ priorityRequests orig rank r₀, ∑ l₁ ∈ accLevels r₁, y v₀ r₁ l₁)
          else 0 := by
        intro v
        by_cases hv : v = v₀
        · subst hv
          rw [ite_eq_left rfl]
          have hSplit :
              (∑ r : R, ∑ l ∈ accLevels r,
                (if hl : l ∈ accLevels r then
                  A (.inr (.inr (.inr (.inl (r₀, v))))) (v, ⟨r, ⟨l, hl⟩⟩) * y v r l
                else 0)) =
              ∑ r : R,
                ((if r = r₀ then -(∑ l ∈ accLevels r₀, y v r₀ l) else 0) +
                  (if r ∈ priorityRequests orig rank r₀ then -(∑ l ∈ accLevels r, y v r l)
                  else 0)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hNotBoth : ¬ (r = r₀ ∧ r ∈ priorityRequests orig rank r₀) := by
              rintro ⟨rfl, hMem⟩
              exact Nat.lt_irrefl _ ((mem_priorityRequests_iff orig rank r r).mp hMem).2
            by_cases hr₀ : r = r₀
            · have hrP : r ∉ priorityRequests orig rank r₀ := fun hMem ↦ hNotBoth ⟨hr₀, hMem⟩
              rw [ite_eq_left hr₀, ite_eq_right hrP, add_zero]
              subst hr₀
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              simp [A, hl]
            · by_cases hrP : r ∈ priorityRequests orig rank r₀
              · rw [ite_eq_right hr₀, ite_eq_left hrP, zero_add, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun l hl ↦ ?_
                have hA : A (.inr (.inr (.inr (.inl (r₀, v))))) (v, ⟨r, ⟨l, hl⟩⟩) = -1 := by
                  simp only [A, Matrix.of_apply, true_and, hrP, or_true, ↓reduceIte]
                simp only [hl, ↓reduceDIte, hA]
                ring
              · rw [ite_eq_right hr₀, ite_eq_right hrP, add_zero]
                exact Finset.sum_eq_zero fun l hl ↦ by
                  have hA : A (.inr (.inr (.inr (.inl (r₀, v))))) (v, ⟨r, ⟨l, hl⟩⟩) = 0 := by
                    simp only [A, Matrix.of_apply, true_and, hr₀, hrP, or_self, ↓reduceIte]
                  simp only [hl, ↓reduceDIte, hA, zero_mul]
          rw [hSplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ r₀),
            ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_neg_distrib]
          ring
        · rw [ite_eq_right hv]
          exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun l hl ↦ by
            simp [A, hl, hv]
      rw [Finset.sum_congr rfl fun v _ ↦ hTermV v, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ v₀)]
    · intro v₀ r₀ l₀ hl₀
      rw [hSumEq (.inr (.inr (.inr (.inr (v₀, ⟨r₀, ⟨l₀, hl₀⟩⟩)))))]
      have hSplitV :
          (∑ v : V, ∑ r : R, ∑ l ∈ accLevels r,
            (if hl : l ∈ accLevels r then
              A (.inr (.inr (.inr (.inr (v₀, ⟨r₀, ⟨l₀, hl₀⟩⟩))))) (v, ⟨r, ⟨l, hl⟩⟩) * y v r l
            else 0)) =
          (∑ r : R, ∑ l ∈ accLevels r,
            (if hl : l ∈ accLevels r then
              A (.inr (.inr (.inr (.inr (v₀, ⟨r₀, ⟨l₀, hl₀⟩⟩))))) (v₀, ⟨r, ⟨l, hl⟩⟩) * y v₀ r l
            else 0)) +
          ∑ v ∈ Finset.univ.erase v₀, ∑ r : R, ∑ l ∈ accLevels r,
            (if hl : l ∈ accLevels r then
              A (.inr (.inr (.inr (.inr (v₀, ⟨r₀, ⟨l₀, hl₀⟩⟩))))) (v, ⟨r, ⟨l, hl⟩⟩) * y v r l
            else 0) :=
        (Finset.add_sum_erase Finset.univ (fun v ↦ ∑ r : R, ∑ l ∈ accLevels r,
          if hl : l ∈ accLevels r then
            A (.inr (.inr (.inr (.inr (v₀, ⟨r₀, ⟨l₀, hl₀⟩⟩))))) (v, ⟨r, ⟨l, hl⟩⟩) * y v r l
          else 0) (Finset.mem_univ v₀)).symm
      rw [hSplitV]
      have hFirst :
          (∑ r : R, ∑ l ∈ accLevels r,
            (if hl : l ∈ accLevels r then
              A (.inr (.inr (.inr (.inr (v₀, ⟨r₀, ⟨l₀, hl₀⟩⟩))))) (v₀, ⟨r, ⟨l, hl⟩⟩) * y v₀ r l
            else 0)) =
          y v₀ r₀ l₀ +
            ∑ r₁ ∈ priorityRequests orig rank r₀, ∑ l₁ ∈ accLevels r₁, y v₀ r₁ l₁ := by
        have hTermR : ∀ r : R,
            (∑ l ∈ accLevels r,
              (if hl : l ∈ accLevels r then
                A (.inr (.inr (.inr (.inr (v₀, ⟨r₀, ⟨l₀, hl₀⟩⟩))))) (v₀, ⟨r, ⟨l, hl⟩⟩) * y v₀ r l
              else 0)) =
            (if r = r₀ then y v₀ r₀ l₀ else 0) +
              (if r ∈ priorityRequests orig rank r₀ then ∑ l ∈ accLevels r, y v₀ r l else 0) := by
          intro r
          have hNotBoth : ¬ (r = r₀ ∧ r ∈ priorityRequests orig rank r₀) := by
            rintro ⟨rfl, hMem⟩
            exact Nat.lt_irrefl _ ((mem_priorityRequests_iff orig rank r r).mp hMem).2
          by_cases hr₀ : r = r₀
          · have hrP : r ∉ priorityRequests orig rank r₀ := fun hMem ↦ hNotBoth ⟨hr₀, hMem⟩
            rw [ite_eq_left hr₀, ite_eq_right hrP, add_zero]
            subst hr₀
            rw [Finset.sum_eq_single l₀]
            · simp [A, hl₀]
            · intro l hl hne
              simp [A, hl, hne]
            · intro hNot; exact (hNot hl₀).elim
          · by_cases hrP : r ∈ priorityRequests orig rank r₀
            · rw [ite_eq_right hr₀, ite_eq_left hrP, zero_add]
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              have hA : A (.inr (.inr (.inr (.inr (v₀, ⟨r₀, ⟨l₀, hl₀⟩⟩))))) (v₀, ⟨r, ⟨l, hl⟩⟩) =
                  1 := by
                simp only [A, Matrix.of_apply, true_and, hrP, or_true, true_or, ↓reduceIte]
              simp only [hl, ↓reduceDIte, hA, one_mul]
            · rw [ite_eq_right hr₀, ite_eq_right hrP, add_zero]
              exact Finset.sum_eq_zero fun l hl ↦ by
                have hA : A (.inr (.inr (.inr (.inr (v₀, ⟨r₀, ⟨l₀, hl₀⟩⟩))))) (v₀, ⟨r, ⟨l, hl⟩⟩) =
                    0 := by
                  simp only [A, Matrix.of_apply, true_and, hr₀, hrP, ne_eq, not_true_eq_false,
                    false_and, or_self, ↓reduceIte]
                simp only [hl, ↓reduceDIte, hA, zero_mul]
        rw [Finset.sum_congr rfl fun r _ ↦ hTermR r, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ r₀), ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hSecond :
          (∑ v ∈ Finset.univ.erase v₀, ∑ r : R, ∑ l ∈ accLevels r,
            (if hl : l ∈ accLevels r then
              A (.inr (.inr (.inr (.inr (v₀, ⟨r₀, ⟨l₀, hl₀⟩⟩))))) (v, ⟨r, ⟨l, hl⟩⟩) * y v r l
            else 0)) =
          ∑ v₁ ∈ Finset.univ.erase v₀, y v₁ r₀ l₀ := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hneV : v ≠ v₀ := (Finset.mem_erase.mp hv).1
        rw [Finset.sum_eq_single r₀]
        · rw [Finset.sum_eq_single l₀]
          · simp [A, hl₀, hneV]
          · intro l hl hneL
            simp [A, hl, hneV, hneL]
          · intro hNot; exact (hNot hl₀).elim
        · intro r _ hneR
          exact Finset.sum_eq_zero fun l hl ↦ by simp [A, hl, hneV, hneR]
        · intro hNot; exact (hNot (Finset.mem_univ r₀)).elim
      rw [hFirst, hSecond, add_assoc]
  have hPrimalOpt : LinearProgramming.IsIneqPrimalOptimal A b cost (toX yStar) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hM := hMulVec_eq (toX yStar) yStar fun _ _ _ _ ↦ rfl
      rintro (r₀ | v₀ | ⟨r₀, ⟨l₀, hl₀⟩⟩ | ⟨r₀, v₀⟩ | ⟨v₀, ⟨r₀, ⟨l₀, hl₀⟩⟩⟩)
      · rw [hM.1 r₀]; simp only [b]; linarith [hyFeas.2.1 r₀]
      · rw [hM.2.1 v₀]; simp only [b]; linarith [hyFeas.2.2.1 v₀]
      · rw [hM.2.2.1 r₀ l₀ hl₀]; simp only [b]; linarith [hyFeas.2.2.2.1 r₀ l₀ hl₀]
      · rw [hM.2.2.2.1 r₀ v₀]; simp only [b]; linarith [hyFeas.2.2.2.2.1 r₀ v₀]
      · rw [hM.2.2.2.2 v₀ r₀ l₀ hl₀]; simp only [b]; linarith [hyFeas.2.2.2.2.2 r₀ v₀ l₀ hl₀]
    · intro col; exact hyFeas.1 col.1 col.2.1 col.2.2.1 col.2.2.2
    · intro x hx
      have hM := hMulVec_eq x (fromX x) fun v r l hl ↦ hFromSelf x v r l hl
      have hFromFeas : IsAllocationLPRelaxFeasible orig dest rank accLevels G alf (fromX x) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v r l hl
          simpa [fromX, hl] using hx.nonneg (v, ⟨r, ⟨l, hl⟩⟩)
        · intro r₀
          have h := hx.le_mulVec (.inl r₀)
          rw [hM.1 r₀] at h
          simp only [b] at h
          linarith
        · intro v₀
          have h := hx.le_mulVec (.inr (.inl v₀))
          rw [hM.2.1 v₀] at h
          simp only [b] at h
          linarith
        · intro r₀ l₀ hl₀
          have h := hx.le_mulVec (.inr (.inr (.inl ⟨r₀, ⟨l₀, hl₀⟩⟩)))
          rw [hM.2.2.1 r₀ l₀ hl₀] at h
          simp only [b] at h
          linarith
        · intro r₀ v₀
          have h := hx.le_mulVec (.inr (.inr (.inr (.inl (r₀, v₀)))))
          rw [hM.2.2.2.1 r₀ v₀] at h
          simp only [b] at h
          linarith
        · intro r₀ v₀ l₀ hl₀
          have h := hx.le_mulVec (.inr (.inr (.inr (.inr (v₀, ⟨r₀, ⟨l₀, hl₀⟩⟩)))))
          rw [hM.2.2.2.2 v₀ r₀ l₀ hl₀] at h
          simp only [b] at h
          exact h
      rw [hObj_toX, hObj_fromX]
      exact neg_le_neg (hyOpt (fromX x) hFromFeas)
  obtain ⟨u, huOpt, hEq⟩ :=
    LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal hPrimalOpt
  have huFeas := huOpt.isIneqDualFeasible
  let πA : R → ℝ := fun r ↦ u (.inl r)
  let πB : V → ℝ := fun v ↦ u (.inr (.inl v))
  let πC : R → L → ℝ := fun r l ↦
    if hl : l ∈ accLevels r then u (.inr (.inr (.inl ⟨r, ⟨l, hl⟩⟩))) else 0
  let πD : V → R → ℝ := fun v r ↦ u (.inr (.inr (.inr (.inl (r, v)))))
  let πE : V → R → L → ℝ := fun v r l ↦
    if hl : l ∈ accLevels r then -u (.inr (.inr (.inr (.inr (v, ⟨r, ⟨l, hl⟩⟩))))) else 0
  refine ⟨πA, πB, πC, πD, πE, ?_, ?_⟩
  · refine ⟨fun r ↦ huFeas.nonneg (.inl r), fun v ↦ huFeas.nonneg (.inr (.inl v)),
      fun r l hl ↦ by simp only [πC, hl, ↓reduceDIte]; exact huFeas.nonneg _,
      fun v r ↦ huFeas.nonneg (.inr (.inr (.inr (.inl (r, v))))),
      fun v r l hl ↦ by
        simp only [πE, hl, ↓reduceDIte]
        exact neg_nonpos.mpr (huFeas.nonneg _),
      fun v r l hl ↦ ?_⟩
    have hDualLe := huFeas.le (v, ⟨r, ⟨l, hl⟩⟩)
    simp only [cost, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hDualLe
    have hSplitCon :
        (∑ c : Con, A c (v, ⟨r, ⟨l, hl⟩⟩) * u c) =
        (-πA r) + (-πB v) + (-πC r l) +
          (-πD v r - ∑ r₂ ∈ Finset.univ.filter (fun r₂ ↦ r ∈ priorityRequests orig rank r₂),
            πD v r₂) +
          (-πE v r l -
            (∑ r₂ ∈ Finset.univ.filter (fun r₂ ↦ r ∈ priorityRequests orig rank r₂),
              ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂) -
            ∑ v₂ ∈ Finset.univ.erase v, πE v₂ r l) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hC1 : (∑ r₀ : R, A (.inl r₀) (v, ⟨r, ⟨l, hl⟩⟩) * u (.inl r₀)) = -πA r := by
        have hTerm : ∀ r₀ : R, A (.inl r₀) (v, ⟨r, ⟨l, hl⟩⟩) * u (.inl r₀) =
            if r₀ = r then -πA r else 0 := by
          intro r₀
          by_cases hr₀ : r₀ = r
          · subst hr₀; simp [A, πA]
          · simp [A, Ne.symm hr₀, hr₀]
        rw [Finset.sum_congr rfl fun r₀ _ ↦ hTerm r₀, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ r)]
      have hC2 :
          (∑ v₀ : V, A (.inr (.inl v₀)) (v, ⟨r, ⟨l, hl⟩⟩) * u (.inr (.inl v₀))) = -πB v := by
        have hTerm : ∀ v₀ : V, A (.inr (.inl v₀)) (v, ⟨r, ⟨l, hl⟩⟩) * u (.inr (.inl v₀)) =
            if v₀ = v then -πB v else 0 := by
          intro v₀
          by_cases hv₀ : v₀ = v
          · subst hv₀; simp [A, πB]
          · simp [A, Ne.symm hv₀, hv₀]
        rw [Finset.sum_congr rfl fun v₀ _ ↦ hTerm v₀, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ v)]
      have hC3 :
          (∑ p : (r₀ : R) × {l₀ : L // l₀ ∈ accLevels r₀},
            A (.inr (.inr (.inl p))) (v, ⟨r, ⟨l, hl⟩⟩) * u (.inr (.inr (.inl p)))) =
          -πC r l := by
        rw [Fintype.sum_sigma]
        have hTerm : ∀ r₀ : R,
            (∑ l₀ : {l₀ : L // l₀ ∈ accLevels r₀},
              A (.inr (.inr (.inl ⟨r₀, l₀⟩))) (v, ⟨r, ⟨l, hl⟩⟩) *
                u (.inr (.inr (.inl ⟨r₀, l₀⟩)))) =
            if r₀ = r then -πC r l else 0 := by
          intro r₀
          by_cases hr₀ : r₀ = r
          · subst hr₀
            rw [ite_eq_left rfl, Finset.sum_eq_single ⟨l, hl⟩]
            · simp [A, πC, hl]
            · intro l₀ _ hne
              have hneVal : l ≠ l₀.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
              simp [A, hneVal]
            · intro hNot; exact (hNot (Finset.mem_univ _)).elim
          · rw [ite_eq_right hr₀]
            exact Finset.sum_eq_zero fun l₀ _ ↦ by simp [A, Ne.symm hr₀]
        rw [Finset.sum_congr rfl fun r₀ _ ↦ hTerm r₀, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ r)]
      have hC4 :
          (∑ p : R × V, A (.inr (.inr (.inr (.inl p)))) (v, ⟨r, ⟨l, hl⟩⟩) *
            u (.inr (.inr (.inr (.inl p))))) =
          -πD v r - ∑ r₂ ∈ Finset.univ.filter (fun r₂ ↦ r ∈ priorityRequests orig rank r₂),
            πD v r₂ := by
        rw [Fintype.sum_prod_type]
        have hTerm : ∀ r₀ : R,
            (∑ v₀ : V, A (.inr (.inr (.inr (.inl (r₀, v₀))))) (v, ⟨r, ⟨l, hl⟩⟩) *
              u (.inr (.inr (.inr (.inl (r₀, v₀)))))) =
            (if r₀ = r then -πD v r else 0) +
              (if r ∈ priorityRequests orig rank r₀ then -πD v r₀ else 0) := by
          intro r₀
          rw [Finset.sum_eq_single v]
          · have hNotBoth : ¬ (r = r₀ ∧ r ∈ priorityRequests orig rank r₀) := by
              rintro ⟨rfl, hMem⟩
              exact Nat.lt_irrefl _ ((mem_priorityRequests_iff orig rank r r).mp hMem).2
            by_cases hr₀ : r₀ = r
            · have hrP : r ∉ priorityRequests orig rank r₀ := fun hMem ↦ hNotBoth ⟨hr₀.symm, hMem⟩
              rw [ite_eq_left hr₀, ite_eq_right hrP, add_zero]
              subst hr₀
              simp [A, πD]
            · by_cases hrP : r ∈ priorityRequests orig rank r₀
              · rw [ite_eq_right hr₀, ite_eq_left hrP, zero_add]
                have hA : A (.inr (.inr (.inr (.inl (r₀, v))))) (v, ⟨r, ⟨l, hl⟩⟩) = -1 := by
                  simp only [A, Matrix.of_apply, true_and, hrP, or_true, ↓reduceIte]
                rw [hA]
                simp [πD]
              · rw [ite_eq_right hr₀, ite_eq_right hrP, add_zero]
                have hA : A (.inr (.inr (.inr (.inl (r₀, v))))) (v, ⟨r, ⟨l, hl⟩⟩) = 0 := by
                  simp only [A, Matrix.of_apply, true_and, Ne.symm hr₀, hrP, or_self, ↓reduceIte]
                rw [hA, zero_mul]
          · intro v₀ _ hne
            simp [A, Ne.symm hne]
          · intro hNot; exact (hNot (Finset.mem_univ v)).elim
        rw [Finset.sum_congr rfl fun r₀ _ ↦ hTerm r₀, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ r), ← Finset.sum_filter,
          Finset.sum_neg_distrib]
        ring
      have hC5 :
          (∑ p : V × (r₀ : R) × {l₀ : L // l₀ ∈ accLevels r₀},
            A (.inr (.inr (.inr (.inr p)))) (v, ⟨r, ⟨l, hl⟩⟩) *
              u (.inr (.inr (.inr (.inr p))))) =
          -πE v r l -
            (∑ r₂ ∈ Finset.univ.filter (fun r₂ ↦ r ∈ priorityRequests orig rank r₂),
              ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂) -
            ∑ v₂ ∈ Finset.univ.erase v, πE v₂ r l := by
        rw [Fintype.sum_prod_type]
        have hSplitV :
            (∑ v₀ : V, ∑ p : (r₀ : R) × {l₀ : L // l₀ ∈ accLevels r₀},
              A (.inr (.inr (.inr (.inr (v₀, p))))) (v, ⟨r, ⟨l, hl⟩⟩) *
                u (.inr (.inr (.inr (.inr (v₀, p)))))) =
            (∑ p : (r₀ : R) × {l₀ : L // l₀ ∈ accLevels r₀},
              A (.inr (.inr (.inr (.inr (v, p))))) (v, ⟨r, ⟨l, hl⟩⟩) *
                u (.inr (.inr (.inr (.inr (v, p)))))) +
            ∑ v₂ ∈ Finset.univ.erase v, ∑ p : (r₀ : R) × {l₀ : L // l₀ ∈ accLevels r₀},
              A (.inr (.inr (.inr (.inr (v₂, p))))) (v, ⟨r, ⟨l, hl⟩⟩) *
                u (.inr (.inr (.inr (.inr (v₂, p))))) :=
          (Finset.add_sum_erase Finset.univ (fun v₀ ↦
            ∑ p : (r₀ : R) × {l₀ : L // l₀ ∈ accLevels r₀},
              A (.inr (.inr (.inr (.inr (v₀, p))))) (v, ⟨r, ⟨l, hl⟩⟩) *
                u (.inr (.inr (.inr (.inr (v₀, p)))))) (Finset.mem_univ v)).symm
        rw [hSplitV]
        have hSameV :
            (∑ p : (r₀ : R) × {l₀ : L // l₀ ∈ accLevels r₀},
              A (.inr (.inr (.inr (.inr (v, p))))) (v, ⟨r, ⟨l, hl⟩⟩) *
                u (.inr (.inr (.inr (.inr (v, p)))))) =
            -πE v r l -
              ∑ r₂ ∈ Finset.univ.filter (fun r₂ ↦ r ∈ priorityRequests orig rank r₂),
                ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂ := by
          rw [Fintype.sum_sigma]
          have hTermR : ∀ r₀ : R,
              (∑ l₀ : {l₀ : L // l₀ ∈ accLevels r₀},
                A (.inr (.inr (.inr (.inr (v, ⟨r₀, l₀⟩))))) (v, ⟨r, ⟨l, hl⟩⟩) *
                  u (.inr (.inr (.inr (.inr (v, ⟨r₀, l₀⟩)))))) =
              (if r₀ = r then -πE v r l else 0) +
                (if r ∈ priorityRequests orig rank r₀ then
                  -(∑ l₂ ∈ accLevels r₀, πE v r₀ l₂)
                else 0) := by
            intro r₀
            have hNotBoth : ¬ (r = r₀ ∧ r ∈ priorityRequests orig rank r₀) := by
              rintro ⟨rfl, hMem⟩
              exact Nat.lt_irrefl _ ((mem_priorityRequests_iff orig rank r r).mp hMem).2
            by_cases hr₀ : r₀ = r
            · have hrP : r ∉ priorityRequests orig rank r₀ := fun hMem ↦ hNotBoth ⟨hr₀.symm, hMem⟩
              rw [ite_eq_left hr₀, ite_eq_right hrP, add_zero]
              rcases hr₀ with rfl
              rw [Finset.sum_eq_single ⟨l, hl⟩]
              · have hA : A (.inr (.inr (.inr (.inr (v, ⟨r₀, ⟨l, hl⟩⟩))))) (v, ⟨r₀, ⟨l, hl⟩⟩) =
                    1 := by
                  simp only [A, Matrix.of_apply, true_and, true_or, ↓reduceIte]
                rw [hA, one_mul]
                simp only [πE, hl, ↓reduceDIte, neg_neg]
              · intro l₀ _ hne
                have hneVal : l ≠ l₀.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
                have hA : A (.inr (.inr (.inr (.inr (v, ⟨r₀, l₀⟩))))) (v, ⟨r₀, ⟨l, hl⟩⟩) = 0 := by
                  simp only [A, Matrix.of_apply, true_and, hneVal, hrP, ne_eq, not_true_eq_false,
                    false_and, or_self, ↓reduceIte]
                rw [hA, zero_mul]
              · intro hNot; exact (hNot (Finset.mem_univ _)).elim
            · by_cases hrP : r ∈ priorityRequests orig rank r₀
              · rw [ite_eq_right hr₀, ite_eq_left hrP, zero_add]
                calc (∑ l₀ : {l₀ : L // l₀ ∈ accLevels r₀},
                        A (.inr (.inr (.inr (.inr (v, ⟨r₀, l₀⟩))))) (v, ⟨r, ⟨l, hl⟩⟩) *
                          u (.inr (.inr (.inr (.inr (v, ⟨r₀, l₀⟩))))))
                    = ∑ l₀ : {l₀ : L // l₀ ∈ accLevels r₀}, -πE v r₀ l₀.1 := by
                        refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
                        have hA : A (.inr (.inr (.inr (.inr (v, ⟨r₀, l₀⟩))))) (v, ⟨r, ⟨l, hl⟩⟩) =
                            1 := by
                          simp only [A, Matrix.of_apply, true_and, hrP, or_true, true_or,
                            ↓reduceIte]
                        rw [hA, one_mul]
                        simp only [πE, l₀.2, ↓reduceDIte, neg_neg]
                  _ = -(∑ l₂ ∈ accLevels r₀, πE v r₀ l₂) := by
                        rw [Finset.sum_neg_distrib,
                          Finset.sum_coe_sort (accLevels r₀) fun l₂ ↦ πE v r₀ l₂]
              · rw [ite_eq_right hr₀, ite_eq_right hrP, add_zero]
                exact Finset.sum_eq_zero fun l₀ _ ↦ by
                  have hA : A (.inr (.inr (.inr (.inr (v, ⟨r₀, l₀⟩))))) (v, ⟨r, ⟨l, hl⟩⟩) = 0 := by
                    simp only [A, Matrix.of_apply, true_and, Ne.symm hr₀, hrP, ne_eq,
                      not_true_eq_false, false_and, or_self, ↓reduceIte]
                  rw [hA, zero_mul]
          rw [Finset.sum_congr rfl fun r₀ _ ↦ hTermR r₀, Finset.sum_add_distrib, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ r), ← Finset.sum_filter,
            Finset.sum_neg_distrib]
          ring
        have hOtherV :
            (∑ v₂ ∈ Finset.univ.erase v, ∑ p : (r₀ : R) × {l₀ : L // l₀ ∈ accLevels r₀},
              A (.inr (.inr (.inr (.inr (v₂, p))))) (v, ⟨r, ⟨l, hl⟩⟩) *
                u (.inr (.inr (.inr (.inr (v₂, p)))))) =
            -∑ v₂ ∈ Finset.univ.erase v, πE v₂ r l := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v₂ hv₂ ↦ ?_
          have hneV : v ≠ v₂ := (Finset.mem_erase.mp hv₂).1.symm
          rw [Fintype.sum_sigma, Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single ⟨l, hl⟩]
            · simp [A, hneV, πE, hl]
            · intro l₀ _ hne
              have hneVal : l ≠ l₀.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
              simp [A, hneV, hneVal]
            · intro hNot; exact (hNot (Finset.mem_univ _)).elim
          · intro r₀ _ hneR
            exact Finset.sum_eq_zero fun l₀ _ ↦ by simp [A, hneV, Ne.symm hneR]
          · intro hNot; exact (hNot (Finset.mem_univ r)).elim
        rw [hSameV, hOtherV]
        ring
      rw [hC1, hC2, hC3, hC4, hC5]
      ring
    rw [hSplitCon] at hDualLe
    have hSumDNorm :
        (∑ r₂ ∈ (let _ := Classical.propDecidable;
            Finset.univ.filter (fun r₂ ↦ r ∈ priorityRequests orig rank r₂)), πD v r₂) =
        ∑ r₂ ∈ Finset.univ.filter (fun r₂ ↦ r ∈ priorityRequests orig rank r₂), πD v r₂ :=
      Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    have hSumENorm :
        (∑ r₂ ∈ (let _ := Classical.propDecidable;
            Finset.univ.filter (fun r₂ ↦ r ∈ priorityRequests orig rank r₂)),
          ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂) =
        ∑ r₂ ∈ Finset.univ.filter (fun r₂ ↦ r ∈ priorityRequests orig rank r₂),
          ∑ l₂ ∈ accLevels r₂, πE v r₂ l₂ :=
      Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    have hEraseNorm :
        (∑ v₂ ∈ (let _ := Classical.decEq V; Finset.univ.erase v), πE v₂ r l) =
        ∑ v₂ ∈ Finset.univ.erase v, πE v₂ r l :=
      Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    rw [hSumDNorm, hSumENorm, hEraseNorm]
    linarith
  · rw [relaxationCutRHS_apply]
    have hDualObj :
        b ⬝ᵥ u = -relaxationCutRHS orig dest accLevels G alf πA πB πC πD πE := by
      rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, relaxationCutRHS_apply]
      have hB1 : (∑ r : R, b (.inl r) * u (.inl r)) = -∑ r : R, πA r := by
        simp [b, πA, Finset.sum_neg_distrib]
      have hB2 : (∑ v : V, b (.inr (.inl v)) * u (.inr (.inl v))) = -∑ v : V, πB v := by
        simp [b, πB, Finset.sum_neg_distrib]
      have hB3 :
          (∑ p : (r : R) × {l : L // l ∈ accLevels r},
            b (.inr (.inr (.inl p))) * u (.inr (.inr (.inl p)))) =
          -∑ r : R, ∑ l ∈ accLevels r, alf (orig r) (dest r) l * πC r l := by
        rw [Fintype.sum_sigma, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_coe_sort (accLevels r) fun l ↦ alf (orig r) (dest r) l * πC r l,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [b, πC, l.2]
      have hB4 :
          (∑ p : R × V, b (.inr (.inr (.inr (.inl p)))) * u (.inr (.inr (.inr (.inl p))))) =
          -∑ r : R, ∑ v : V, G v (orig r) * πD v r := by
        rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [b, πD]
      have hB5 :
          (∑ p : V × (r : R) × {l : L // l ∈ accLevels r},
            b (.inr (.inr (.inr (.inr p)))) * u (.inr (.inr (.inr (.inr p))))) =
          -∑ v : V, ∑ r : R, ∑ l ∈ accLevels r,
            (alf (orig r) (dest r) l + G v (orig r) - 1) * πE v r l := by
        rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Fintype.sum_sigma, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_coe_sort (accLevels r) fun l ↦
            (alf (orig r) (dest r) l + G v (orig r) - 1) * πE v r l,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [b, πE, l.2]
      rw [hB1, hB2, hB3, hB4, hB5]
      ring
    rw [hDualObj, hObj_toX, relaxationCutRHS_apply] at hEq
    linarith

end RelaxationDualExistence

section AdaptiveFrequency

/-- Adaptive relaxation-cut generation frequency `\label{adaptive frequency}` from Section 6.2:
$$\sigma_n = \sigma_{\min} \left(1 + \frac{S_n - S_{\min}}{S_{\max} - S_{\min}}\right)
  \left(1 + \frac{K_n - K_{\min}}{K_{\max} - K_{\min}}\right) \gamma.$$ -/
noncomputable def relaxationCutFrequency (sigmaMin S_n S_min S_max K_n K_min K_max gamma : ℝ) : ℝ :=
  sigmaMin * (1 + (S_n - S_min) / (S_max - S_min)) *
    (1 + (K_n - K_min) / (K_max - K_min)) * gamma

lemma relaxationCutFrequency_def (sigmaMin S_n S_min S_max K_n K_min K_max gamma : ℝ) :
    relaxationCutFrequency sigmaMin S_n S_min S_max K_n K_min K_max gamma =
      sigmaMin * (1 + (S_n - S_min) / (S_max - S_min)) *
        (1 + (K_n - K_min) / (K_max - K_min)) * gamma := rfl

@[simp, grind =]
lemma relaxationCutFrequency_apply (sigmaMin S_n S_min S_max K_n K_min K_max gamma : ℝ) :
    relaxationCutFrequency sigmaMin S_n S_min S_max K_n K_min K_max gamma =
      sigmaMin * (1 + (S_n - S_min) / (S_max - S_min)) *
        (1 + (K_n - K_min) / (K_max - K_min)) * gamma := rfl

/-- When `S_min ≤ S_n ≤ S_max` (`S_min < S_max`) and `K_min ≤ K_n ≤ K_max` (`K_min < K_max`), and
`0 ≤ sigmaMin`, `0 ≤ gamma`, the adaptive cut frequency satisfies
`sigmaMin * gamma ≤ relaxationCutFrequency ... ≤ 4 * sigmaMin * gamma`. -/
theorem relaxationCutFrequency_bounds {sigmaMin S_n S_min S_max K_n K_min K_max gamma : ℝ}
    (hSig : 0 ≤ sigmaMin) (hGam : 0 ≤ gamma)
    (hS : S_min ≤ S_n) (hSU : S_n ≤ S_max) (hSLt : S_min < S_max)
    (hK : K_min ≤ K_n) (hKU : K_n ≤ K_max) (hKLt : K_min < K_max) :
    sigmaMin * gamma ≤ relaxationCutFrequency sigmaMin S_n S_min S_max K_n K_min K_max gamma ∧
      relaxationCutFrequency sigmaMin S_n S_min S_max K_n K_min K_max gamma ≤
        4 * sigmaMin * gamma := by
  have hSDen : 0 < S_max - S_min := sub_pos.mpr hSLt
  have hKDen : 0 < K_max - K_min := sub_pos.mpr hKLt
  have hSRatLo : 0 ≤ (S_n - S_min) / (S_max - S_min) := div_nonneg (sub_nonneg.mpr hS) hSDen.le
  have hSRatHi : (S_n - S_min) / (S_max - S_min) ≤ 1 :=
    (div_le_one hSDen).mpr (sub_le_sub_right hSU S_min)
  have hKRatLo : 0 ≤ (K_n - K_min) / (K_max - K_min) := div_nonneg (sub_nonneg.mpr hK) hKDen.le
  have hKRatHi : (K_n - K_min) / (K_max - K_min) ≤ 1 :=
    (div_le_one hKDen).mpr (sub_le_sub_right hKU K_min)
  have hSProdLo : 1 ≤ 1 + (S_n - S_min) / (S_max - S_min) := by linarith
  have hSProdHi : 1 + (S_n - S_min) / (S_max - S_min) ≤ 2 := by linarith
  have hKProdLo : 1 ≤ 1 + (K_n - K_min) / (K_max - K_min) := by linarith
  have hKProdHi : 1 + (K_n - K_min) / (K_max - K_min) ≤ 2 := by linarith
  have hMulLo : 1 ≤ (1 + (S_n - S_min) / (S_max - S_min)) *
      (1 + (K_n - K_min) / (K_max - K_min)) := by nlinarith
  have hMulHi : (1 + (S_n - S_min) / (S_max - S_min)) *
      (1 + (K_n - K_min) / (K_max - K_min)) ≤ 4 := by nlinarith
  rw [relaxationCutFrequency_apply]
  have hAssoc : sigmaMin * (1 + (S_n - S_min) / (S_max - S_min)) *
      (1 + (K_n - K_min) / (K_max - K_min)) * gamma =
      (sigmaMin * gamma) * ((1 + (S_n - S_min) / (S_max - S_min)) *
        (1 + (K_n - K_min) / (K_max - K_min))) := by ring
  rw [hAssoc]
  have hSGNonneg : 0 ≤ sigmaMin * gamma := mul_nonneg hSig hGam
  constructor
  · calc sigmaMin * gamma = (sigmaMin * gamma) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hMulLo hSGNonneg
  · calc _ ≤ (sigmaMin * gamma) * 4 := mul_le_mul_of_nonneg_left hMulHi hSGNonneg
      _ = 4 * sigmaMin * gamma := by ring

end AdaptiveFrequency

section Witnesses

/-- Non-vacuity witness instantiating `IsAllocationLPRelaxFeasible`,
`IsAllocationDualFeasible`, `allocationProfit_le_relaxationCutRHS`, and zero-gap strong duality
`exists_isAllocationDualFeasible_tight` on a 2-station, 1-vehicle, 2-request carsharing instance
where vehicle `0` sits at station `0` (`rev = 10` for request `0` and `rev = 3` for request `1`). -/
theorem exists_nontrivial_relaxationCut :
    let orig : Fin 2 → Fin 2 := fun _ ↦ 0
    let dest : Fin 2 → Fin 2 := fun r ↦ r
    let rank : Fin 2 → ℕ := fun r ↦ r.1
    let accLevels : Fin 2 → Finset (Fin 1) := fun _ ↦ {0}
    let rev : Fin 2 → Fin 1 → ℝ := fun r _ ↦ if r = 0 then 10 else 3
    let G : Fin 1 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
    let alf : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let yStar : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ r _ ↦ if r = 0 then 1 else 0
    IsAllocationLPRelaxFeasible orig dest rank accLevels G alf yStar ∧
      ∃ (πA : Fin 2 → ℝ) (πB : Fin 1 → ℝ) (πC : Fin 2 → Fin 1 → ℝ)
        (πD : Fin 1 → Fin 2 → ℝ) (πE : Fin 1 → Fin 2 → Fin 1 → ℝ),
        IsAllocationDualFeasible orig rank accLevels rev πA πB πC πD πE ∧
          relaxationCutRHS orig dest accLevels G alf πA πB πC πD πE = 10 := by
  intro orig dest rank accLevels rev G alf yStar
  have hP0 : priorityRequests orig rank (0 : Fin 2) = ∅ := by
    ext q; fin_cases q <;> simp [mem_priorityRequests_iff, orig, rank]
  have hP1 : priorityRequests orig rank (1 : Fin 2) = {0} := by
    ext q; fin_cases q <;> simp [mem_priorityRequests_iff, orig, rank]
  have hyFeas : IsAllocationLPRelaxFeasible orig dest rank accLevels G alf yStar := by
    refine ⟨fun v r l _ ↦ by dsimp [yStar]; split_ifs <;> norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> simp [accLevels, yStar]
    · intro v; fin_cases v; simp [accLevels, yStar]
    · intro r l hl; fin_cases r <;> simp [yStar, alf]
    · intro r v
      fin_cases r <;> fin_cases v
      · change (∑ l ∈ accLevels 0, yStar 0 0 l) +
            (∑ r₁ ∈ priorityRequests orig rank 0, ∑ l₁ ∈ accLevels r₁, yStar 0 r₁ l₁) ≤
            G 0 (orig 0)
        rw [hP0]; simp [accLevels, yStar, G, orig]
      · change (∑ l ∈ accLevels 1, yStar 0 1 l) +
            (∑ r₁ ∈ priorityRequests orig rank 1, ∑ l₁ ∈ accLevels r₁, yStar 0 r₁ l₁) ≤
            G 0 (orig 1)
        rw [hP1]; simp [accLevels, yStar, G, orig]
    · intro r v l hl
      fin_cases r <;> fin_cases v <;> fin_cases l
      · change alf (orig 0) (dest 0) 0 + G 0 (orig 0) - 1 ≤
            yStar 0 0 0 +
              (∑ r₁ ∈ priorityRequests orig rank 0, ∑ l₁ ∈ accLevels r₁, yStar 0 r₁ l₁) +
              (∑ v₁ ∈ let _ := Classical.decEq (Fin 1); Finset.univ.erase 0, yStar v₁ 0 0)
        rw [hP0]; simp [accLevels, yStar, G, orig, alf]
      · change alf (orig 1) (dest 1) 0 + G 0 (orig 1) - 1 ≤
            yStar 0 1 0 +
              (∑ r₁ ∈ priorityRequests orig rank 1, ∑ l₁ ∈ accLevels r₁, yStar 0 r₁ l₁) +
              (∑ v₁ ∈ let _ := Classical.decEq (Fin 1); Finset.univ.erase 0, yStar v₁ 1 0)
        rw [hP1]; simp [accLevels, yStar, G, orig, alf]
  have hyOpt : ∀ y, IsAllocationLPRelaxFeasible orig dest rank accLevels G alf y →
      allocationProfit rev accLevels y ≤ allocationProfit rev accLevels yStar := by
    intro y hy
    have hy0 : 0 ≤ y 0 0 0 := hy.1 0 0 0 (by simp [accLevels])
    have hy1 : 0 ≤ y 0 1 0 := hy.1 0 1 0 (by simp [accLevels])
    have hV : ∑ r : Fin 2, ∑ l ∈ accLevels r, y 0 r l ≤ 1 := hy.2.2.1 0
    have hVS : y 0 0 0 + y 0 1 0 ≤ 1 := by
      simpa [accLevels, Fin.sum_univ_two] using hV
    have hStar : allocationProfit rev accLevels yStar = 10 := by
      simp [allocationProfit_apply, accLevels, yStar, rev]
    have hVal : allocationProfit rev accLevels y = 10 * y 0 0 0 + 3 * y 0 1 0 := by
      simp [allocationProfit_apply, accLevels, rev, Fin.sum_univ_two]
    linarith
  obtain ⟨πA, πB, πC, πD, πE, hDual, hEq⟩ := exists_isAllocationDualFeasible_tight hyFeas hyOpt
  have hStar : allocationProfit rev accLevels yStar = 10 := by
    simp [allocationProfit_apply, accLevels, yStar, rev]
  exact ⟨hyFeas, πA, πB, πC, πD, πE, hDual, hEq.trans hStar⟩

end Witnesses

end Papers.arxiv_2312_01489
