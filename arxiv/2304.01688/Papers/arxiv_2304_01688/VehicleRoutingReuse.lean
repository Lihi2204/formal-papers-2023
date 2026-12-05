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

public import Papers.arxiv_2304_01688.VehicleRouting

import Mathlib.Tactic.FinCases
import TauCeti.Data.EReal.Operations

/-!
# Multi-`Γ` Subproblem Reuse and VRPGTW Non-Vacuity Witness

Multi-`Γ` subproblem reuse theorem (`Applications_OR.tex`, lines 42--45 of `arXiv:2304.01688v1`)
showing that across all `2 * |N| + 1` branches of `deadlineRepairedCounterpart`, only the `|N|`
programs `\eqref{Prob:SubProbVRPRec}` (`some (Sum.inl k)`, `x k ∈ [bBar k - Δb k, bBar k]`)
change optimal solutions with `Γ`, whereas the `k = 0` (`none`) and `|N|` Case (i)
`\eqref{Prob:SubProbVRPNOTRec}` (`some (Sum.inr k)`, `bBar k ≤ x k`) minimizers remain
invariant across every `Γ : ℕ`:

- `Papers.arxiv_2304_01688.card_deadlineSubproblems`,
  `Papers.arxiv_2304_01688.deadlineRepairedObj_none_indep`,
  `Papers.arxiv_2304_01688.isMinOn_deadlineRepairedObj_none_iff`,
  `Papers.arxiv_2304_01688.deadlineRepairedObj_inr_eq_add`,
  `Papers.arxiv_2304_01688.isMinOn_deadlineRepairedObj_inr_iff`,
  `Papers.arxiv_2304_01688.deadlineRepairedCounterpart_multiGamma_reuse`,
  `Papers.arxiv_2304_01688.fin2_vrp_repaired_and_multiGamma_witness`.

Builds on the repaired `\label{Const:VehR4}`, and deadline subproblem
formulations from `Papers.arxiv_2304_01688.VehicleRouting` and
`Papers.arxiv_2304_01688.DeadlineExamples`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01688

open PaperLib

/-! ### Section 1: Multi-`Γ` subproblem reuse (`Applications_OR.tex`, lines 42--45) -/

section MultiGammaReuse

/-- Cardinality of the deadline subproblem index set `Option (N ⊕ N)`: `2 * |N| + 1`. -/
theorem card_deadlineSubproblems (N : Type*) [Fintype N] :
    Fintype.card (Option (N ⊕ N)) = 2 * Fintype.card N + 1 := by
  simp only [Fintype.card_option, Fintype.card_sum]
  ring

/-- The `k = 0` (`none`) subproblem objective is completely independent of `Γ`. -/
@[simp]
theorem deadlineRepairedObj_none_indep {ι : Type*} [Fintype ι]
    (bBar Δb : ι → ℝ) (Γ₁ Γ₂ : ℕ) (x : ι → ℝ) :
    deadlineRepairedObj bBar Δb Γ₁ none x = deadlineRepairedObj bBar Δb Γ₂ none x := rfl

/-- Any minimizer of the `k = 0` (`none`) subproblem at `Γ₁` remains a minimizer at every `Γ₂`. -/
theorem isMinOn_deadlineRepairedObj_none_iff {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) (Γ₁ Γ₂ : ℕ) (x₀ : ι → ℝ) :
    IsMinOn (deadlineRepairedObj bBar Δb Γ₁ none) X x₀ ↔
      IsMinOn (deadlineRepairedObj bBar Δb Γ₂ none) X x₀ := Iff.rfl

/-- Changing `Γ₁` to `Γ₂` shifts the Case (i) (`some (Sum.inr k)`, `\eqref{Prob:SubProbVRPNOTRec}`
with `bBar k ≤ x k`) objective by the `x`-independent constant `(Γ₂ - Γ₁) * Δb k`. -/
theorem deadlineRepairedObj_inr_eq_add {ι : Type*} [Fintype ι]
    (bBar Δb : ι → ℝ) (Γ₁ Γ₂ : ℕ) (k : ι) (x : ι → ℝ) :
    deadlineRepairedObj bBar Δb Γ₂ (some (Sum.inr k)) x =
      deadlineRepairedObj bBar Δb Γ₁ (some (Sum.inr k)) x + ((Γ₂ : ℝ) - (Γ₁ : ℝ)) * Δb k := by
  rw [deadlineRepairedObj_inr, deadlineRepairedObj_inr]
  ring

/-- **Multi-`Γ` invariance of Case (i) optimal solutions (`Applications_OR.tex`, lines 42--45)**:
for every `k : ι`, `IsMinOn` on the Case (i) cell `deadlineRepairedSet X bBar Δb (some (Sum.inr k))`
is identical for all `Γ₁, Γ₂ : ℕ`, so an optimal solution solved once can be reused for all `Γ`. -/
theorem isMinOn_deadlineRepairedObj_inr_iff {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (bBar Δb : ι → ℝ) (Γ₁ Γ₂ : ℕ) (k : ι) (xStar : ι → ℝ) :
    IsMinOn (deadlineRepairedObj bBar Δb Γ₁ (some (Sum.inr k)))
        (deadlineRepairedSet X bBar Δb (some (Sum.inr k))) xStar ↔
      IsMinOn (deadlineRepairedObj bBar Δb Γ₂ (some (Sum.inr k)))
        (deadlineRepairedSet X bBar Δb (some (Sum.inr k))) xStar := by
  simp only [isMinOn_iff, deadlineRepairedObj_inr_eq_add bBar Δb Γ₁ Γ₂ k]
  constructor <;> intro h x hx <;> linarith [h x hx]

/-- **Multi-`Γ` subproblem reuse theorem (`Applications_OR.tex`, lines 42--45)**: given a
`none`-minimizer `x₀` on `X` and Case (i) minimizers `xInr k` on the nonempty Case (i) cells
(`bBar k ≤ x k`), for every budget `Γ : ℕ` only the `|ι|` Case (ii) subproblems
(`some (Sum.inl k)`, `\eqref{Prob:SubProbVRPRec}` on `[bBar k - Δb k, bBar k]`) depend on `Γ`
for their optimal solutions, while `none` and all Case (i) branches evaluate directly from `x₀`
and `xInr k`. -/
theorem deadlineRepairedCounterpart_multiGamma_reuse {ι : Type*} [Fintype ι]
    {X : Set (ι → ℝ)} (bBar Δb : ι → ℝ) {Γ₀ : ℕ}
    {x₀ : ι → ℝ} (hx₀_mem : x₀ ∈ X)
    (hx₀_min : IsMinOn (deadlineRepairedObj bBar Δb Γ₀ none) X x₀)
    (xInr : {k : ι // (deadlineRepairedSet X bBar Δb (some (Sum.inr k))).Nonempty} → ι → ℝ)
    (hxInr_mem : ∀ k, xInr k ∈ deadlineRepairedSet X bBar Δb (some (Sum.inr k.1)))
    (hxInr_min : ∀ k, IsMinOn (deadlineRepairedObj bBar Δb Γ₀ (some (Sum.inr k.1)))
      (deadlineRepairedSet X bBar Δb (some (Sum.inr k.1))) (xInr k))
    (Γ : ℕ) :
    deadlineRepairedCounterpart X bBar Δb Γ =
      min ((deadlineRepairedObj bBar Δb 0 none x₀ : ℝ) : EReal)
        (min (⨅ k : {k : ι // (deadlineRepairedSet X bBar Δb (some (Sum.inr k))).Nonempty},
            ((deadlineRepairedObj bBar Δb 0 (some (Sum.inr k.1)) (xInr k) +
              (Γ : ℝ) * Δb k.1 : ℝ) : EReal))
          (⨅ k : ι, ⨅ x ∈ deadlineRepairedSet X bBar Δb (some (Sum.inl k)),
            ((deadlineRepairedObj bBar Δb Γ (some (Sum.inl k)) x : ℝ) : EReal))) := by
  have hnone_inf : (⨅ x ∈ X, ((deadlineRepairedObj bBar Δb Γ none x : ℝ) : EReal)) =
      ((deadlineRepairedObj bBar Δb 0 none x₀ : ℝ) : EReal) := by
    have hmin_Γ := (isMinOn_deadlineRepairedObj_none_iff X bBar Δb Γ₀ 0 x₀).mp hx₀_min
    refine le_antisymm ?_ (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hmin_Γ hx))
    exact (iInf₂_le x₀ hx₀_mem).trans_eq rfl
  have hinr_inf : ∀ k : {k : ι // (deadlineRepairedSet X bBar Δb (some (Sum.inr k))).Nonempty},
      (⨅ x ∈ deadlineRepairedSet X bBar Δb (some (Sum.inr k.1)),
        ((deadlineRepairedObj bBar Δb Γ (some (Sum.inr k.1)) x : ℝ) : EReal)) =
      ((deadlineRepairedObj bBar Δb 0 (some (Sum.inr k.1)) (xInr k) +
        (Γ : ℝ) * Δb k.1 : ℝ) : EReal) := fun k ↦ by
    have hmin_Γ :=
      (isMinOn_deadlineRepairedObj_inr_iff X bBar Δb Γ₀ Γ k.1 (xInr k)).mp (hxInr_min k)
    have hshift : deadlineRepairedObj bBar Δb Γ (some (Sum.inr k.1)) (xInr k) =
        deadlineRepairedObj bBar Δb 0 (some (Sum.inr k.1)) (xInr k) + (Γ : ℝ) * Δb k.1 := by
      rw [deadlineRepairedObj_inr_eq_add bBar Δb 0 Γ k.1 (xInr k)]
      simp
    refine le_antisymm ?_ (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_)
    · rw [← hshift]; exact iInf₂_le (xInr k) (hxInr_mem k)
    · rw [← hshift]; exact hmin_Γ hx
  rw [deadlineRepairedCounterpart_apply]
  refine le_antisymm ?_ ?_
  · refine le_min ?_ (le_min ?_ ?_)
    · exact (iInf_le _ none).trans hnone_inf.le
    · refine le_iInf fun k ↦ ?_
      rw [← hinr_inf k]
      exact iInf_le _ (some (Sum.inr k.1))
    · refine le_iInf fun k ↦ iInf_le _ (some (Sum.inl k))
  · refine le_iInf fun idx ↦ ?_
    rcases idx with _ | (k | k)
    · refine min_le_of_left_le ?_
      change ((deadlineRepairedObj bBar Δb 0 none x₀ : ℝ) : EReal) ≤
        ⨅ x ∈ X, ((deadlineRepairedObj bBar Δb Γ none x : ℝ) : EReal)
      rw [hnone_inf]
    · exact min_le_of_right_le (min_le_of_right_le (iInf_le _ k))
    · by_cases hne : (deadlineRepairedSet X bBar Δb (some (Sum.inr k))).Nonempty
      · refine min_le_of_right_le (min_le_of_left_le ?_)
        refine (iInf_le _ ⟨k, hne⟩).trans ?_
        rw [← hinr_inf ⟨k, hne⟩]
      · simp only [deadlineRepairedSet_inr] at hne ⊢
        have hem : {x ∈ X | bBar k ≤ x k} = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        change _ ≤ ⨅ x ∈ {x ∈ X | bBar k ≤ x k}, _
        rw [hem, iInf_emptyset]
        exact le_top

end MultiGammaReuse

/-! ### Section 2: Concrete VRPGTW non-vacuity and multi-`Γ` witness on `N = Fin 2` -/

section NonVacuityWitness

/-- **Concrete VRPGTW non-vacuity and multi-`Γ` reuse witness on `N = Fin 2`**:
with positive service times `s = ![1, 1]`, travel times satisfying `t (c1) (c0) = 4` and `2`
otherwise, due dates `bBar = ![2, 2]`, and perturbations `Δb = ![1, 1]`:
1) `vrpCompiledFeasible` is empty (`Const:VehR4`), whereas `vrpRepairedFeasible` contains
   nontrivial single-vehicle tours (`K = 1`) and split two-vehicle routes (`K = 2`);
2) on `K = 1`, `(59f)` forces `3 ≤ T (c1)` or `5 ≤ T (c0)`, strictly separating nominal `Γ = 0`
   (`1`) from robust `Γ = 1` (`2`), while `![0, 3]` attains `deadlineRepairedCounterpart` and
   remains an `IsMinOn` minimizer on the Case (i) branch `some (Sum.inr 1)` for every `Γ : ℕ`. -/
theorem fin2_vrp_repaired_and_multiGamma_witness :
    let N := Fin 2
    let s : N → ℝ := ![1, 1]
    let t : VRPVertex N → VRPVertex N → ℝ := fun u v ↦
      if u = vrpCustomer 1 ∧ v = vrpCustomer 0 then 4 else if u = v then 0 else 2
    let bBar : N → ℝ := ![2, 2]
    let Δb : N → ℝ := ![1, 1]
    let xTour : Fin 1 → VRPVertex N → VRPVertex N → ℝ := fun _ u v ↦
      if (u = vrpStartDepot ∧ v = vrpCustomer 0) ∨
          (u = vrpCustomer 0 ∧ v = vrpCustomer 1) ∨
          (u = vrpCustomer 1 ∧ v = vrpEndDepot) then 1 else 0
    let TTour : VRPVertex N → ℝ :=
      vrpVertexElim 0 (fun i ↦ if i = 0 then 0 else 3) 5
    let xSplit : Fin 2 → VRPVertex N → VRPVertex N → ℝ := fun k u v ↦
      match k.val with
      | 0 => if (u = vrpStartDepot ∧ v = vrpCustomer 0) ∨
          (u = vrpCustomer 0 ∧ v = vrpEndDepot) then 1 else 0
      | _ => if (u = vrpStartDepot ∧ v = vrpCustomer 1) ∨
          (u = vrpCustomer 1 ∧ v = vrpEndDepot) then 1 else 0
    let TSplit : VRPVertex N → ℝ := vrpVertexElim 0 (fun _ ↦ 0) 2
    vrpCompiledFeasible (N := N) 1 s t = ∅ ∧
      (xTour, TTour) ∈ vrpRepairedFeasible 1 s t ∧
      (xSplit, TSplit) ∈ vrpRepairedFeasible 2 s t ∧
      vrpNominalCounterpart 1 s t bBar = 1 ∧
      vrpGammaCounterpart 1 s t bBar Δb 0 = 1 ∧
      vrpGammaCounterpart 1 s t bBar Δb 1 = 2 ∧
      deadlineRepairedCounterpart (vrpArrivalSet 1 s t) bBar Δb 1 = 2 ∧
      ∀ Γ : ℕ, IsMinOn (deadlineRepairedObj bBar Δb Γ (some (Sum.inr 1)))
        (deadlineRepairedSet (vrpArrivalSet 1 s t) bBar Δb (some (Sum.inr 1))) ![0, 3] := by
  intro N s t bBar Δb xTour TTour xSplit TSplit
  have hcomp : vrpCompiledFeasible (N := N) 1 s t = ∅ :=
    erratum_vrp_compiled_empty (le_refl 1) s t
  have hTour : (xTour, TTour) ∈ vrpRepairedFeasible 1 s t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;>
        (rw [Fin.sum_univ_one, vrpOutSum_vrpCustomer]; simp [xTour])
    · intro k
      fin_cases k
      rw [vrpOutSum_vrpStartDepot, Fin.sum_univ_two]
      simp [xTour]
    · intro k j
      fin_cases k; fin_cases j <;>
        (rw [vrpInSum_vrpCustomer, vrpOutSum_vrpCustomer]; simp [xTour])
    · intro k
      fin_cases k
      rw [vrpInSum_vrpEndDepot, Fin.sum_univ_two]
      simp [xTour]
    · intro k i j hij
      fin_cases k; fin_cases i <;> fin_cases j <;>
        simp [vrpCustomerDigraph_adj] at hij <;>
        simp [xTour, TTour, s, t]; norm_num
    · intro k u v _
      fin_cases k
      rcases vrpVertex_eq_or u with rfl | ⟨i, rfl⟩ | rfl <;>
        rcases vrpVertex_eq_or v with rfl | ⟨j, rfl⟩ | rfl
      all_goals try fin_cases i
      all_goals try fin_cases j
      all_goals simp [xTour, Optimization.isBinary_iff]
    · intro v
      rcases vrpVertex_eq_or v with rfl | ⟨i, rfl⟩ | rfl
      · simp [TTour]
      · fin_cases i <;> simp [TTour]
      · simp [TTour]
  have hSplit : (xSplit, TSplit) ∈ vrpRepairedFeasible 2 s t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;>
        (rw [Fin.sum_univ_two, vrpOutSum_vrpCustomer, vrpOutSum_vrpCustomer]; simp [xSplit])
    · intro k
      fin_cases k <;>
        (rw [vrpOutSum_vrpStartDepot, Fin.sum_univ_two]; simp [xSplit])
    · intro k j
      fin_cases k <;> fin_cases j <;>
        (rw [vrpInSum_vrpCustomer, vrpOutSum_vrpCustomer]; simp [xSplit])
    · intro k
      fin_cases k <;>
        (rw [vrpInSum_vrpEndDepot, Fin.sum_univ_two]; simp [xSplit])
    · intro k i j hij
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
        simp [vrpCustomerDigraph_adj] at hij <;>
        simp [xSplit, TSplit]
    · intro k u v _
      fin_cases k <;>
        (rcases vrpVertex_eq_or u with rfl | ⟨i, rfl⟩ | rfl <;>
          rcases vrpVertex_eq_or v with rfl | ⟨j, rfl⟩ | rfl)
      all_goals try fin_cases i
      all_goals try fin_cases j
      all_goals simp [xSplit, Optimization.isBinary_iff]
    · intro v
      rcases vrpVertex_eq_or v with rfl | ⟨i, rfl⟩ | rfl
      · simp [TSplit]
      · simp [TSplit]
      · simp [TSplit]
  have haTour : (![0, 3] : N → ℝ) ∈ vrpArrivalSet 1 s t := by
    refine ⟨(xTour, TTour), hTour, ?_⟩
    ext i; fin_cases i <;> simp [TTour]
  have hlow : ∀ p ∈ vrpRepairedFeasible 1 s t,
      3 ≤ p.2 (vrpCustomer 1) ∨ 5 ≤ p.2 (vrpCustomer 0) := by
    intro p hp
    have hT0 : 0 ≤ p.2 (vrpCustomer 0) := hp.2.2.2.2.2.2 (vrpCustomer 0)
    have hT1 : 0 ≤ p.2 (vrpCustomer 1) := hp.2.2.2.2.2.2 (vrpCustomer 1)
    have houtStart : p.1 0 vrpStartDepot vrpEndDepot +
        (p.1 0 vrpStartDepot (vrpCustomer 0) + p.1 0 vrpStartDepot (vrpCustomer 1)) = 1 := by
      have h := hp.2.1 0
      rw [vrpOutSum_vrpStartDepot, Fin.sum_univ_two] at h
      linarith
    have hbStartEnd : Optimization.IsBinary (p.1 0 vrpStartDepot vrpEndDepot) :=
      hp.2.2.2.2.2.1 0 vrpStartDepot vrpEndDepot vrpExtDigraph_adj_start_end
    have hbStart0 : Optimization.IsBinary (p.1 0 vrpStartDepot (vrpCustomer 0)) :=
      hp.2.2.2.2.2.1 0 vrpStartDepot (vrpCustomer 0) (vrpExtDigraph_adj_start_customer 0)
    have hb01 : Optimization.IsBinary (p.1 0 (vrpCustomer 0) (vrpCustomer 1)) :=
      hp.2.2.2.2.2.1 0 (vrpCustomer 0) (vrpCustomer 1)
        ((vrpExtDigraph_adj_customer_customer 0 1).mpr (by decide))
    have hin0 :
        p.1 0 vrpStartDepot (vrpCustomer 0) + p.1 0 (vrpCustomer 1) (vrpCustomer 0) = 1 := by
      have h := vrpRepairedFeasible_sum_in_customer hp 0
      rw [Fin.sum_univ_one, vrpInSum_vrpCustomer,
        show (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} by decide,
        Finset.sum_singleton] at h
      exact h
    have hin1 :
        p.1 0 vrpStartDepot (vrpCustomer 1) + p.1 0 (vrpCustomer 0) (vrpCustomer 1) = 1 := by
      have h := vrpRepairedFeasible_sum_in_customer hp 1
      rw [Fin.sum_univ_one, vrpInSum_vrpCustomer,
        show (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} by decide,
        Finset.sum_singleton] at h
      exact h
    rcases (Optimization.isBinary_iff _).mp hb01 with h01 | h01
    · have hs1 : p.1 0 vrpStartDepot (vrpCustomer 1) = 1 := by linarith
      have hs0 : p.1 0 vrpStartDepot (vrpCustomer 0) = 0 := by
        rcases (Optimization.isBinary_iff _).mp hbStart0 with h0 | h1
        · exact h0
        · exfalso; linarith [hbStartEnd.nonneg]
      have h10 : p.1 0 (vrpCustomer 1) (vrpCustomer 0) = 1 := by linarith
      have htime := hp.2.2.2.2.1 0 1 0 ((vrpCustomerDigraph_adj 1 0).mpr (by decide))
      rw [h10, one_mul] at htime
      have hs1' : s 1 = 1 := rfl
      have ht10 : t (vrpCustomer 1) (vrpCustomer 0) = 4 := by simp [t]
      rw [hs1', ht10] at htime
      exact Or.inr (by linarith)
    · have htime := hp.2.2.2.2.1 0 0 1 ((vrpCustomerDigraph_adj 0 1).mpr (by decide))
      rw [h01, one_mul] at htime
      have hs0' : s 0 = 1 := rfl
      have ht01 : t (vrpCustomer 0) (vrpCustomer 1) = 2 := by simp [t]
      rw [hs0', ht01] at htime
      exact Or.inl (by linarith)
  have hlowA : ∀ a ∈ vrpArrivalSet 1 s t, 3 ≤ a 1 ∨ 5 ≤ a 0 := by
    rintro a ⟨p, hp, rfl⟩
    exact hlow p hp
  have hΔb : ∀ i : N, 0 ≤ Δb i := fun i ↦ by fin_cases i <;> norm_num [Δb]
  have h1E : (1 : EReal) = ((1 : ℝ) : EReal) := rfl
  have h2E : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
  have hnom : vrpNominalCounterpart 1 s t bBar = 1 := by
    rw [vrpNominalCounterpart_apply]
    refine le_antisymm ?_ (le_iInf₂ fun p hp ↦ ?_)
    · refine (iInf₂_le (xTour, TTour) hTour).trans ?_
      rw [Fin.sum_univ_two]
      exact EReal.coe_le_coe_iff.mpr (by simp [Scheduling.tardiness_apply, TTour, bBar]; norm_num)
    · rw [Fin.sum_univ_two, h1E, EReal.coe_le_coe_iff]
      rcases hlow p hp with h1 | h0
      · have := Scheduling.tardiness_nonneg (bBar 0) (p.2 (vrpCustomer 0))
        have h1' : (1 : ℝ) ≤ Scheduling.tardiness (bBar 1) (p.2 (vrpCustomer 1)) := by
          rw [Scheduling.tardiness_apply, show bBar 1 = 2 from rfl]
          exact le_max_of_le_right (by linarith)
        linarith
      · have := Scheduling.tardiness_nonneg (bBar 1) (p.2 (vrpCustomer 1))
        have h0' : (3 : ℝ) ≤ Scheduling.tardiness (bBar 0) (p.2 (vrpCustomer 0)) := by
          rw [Scheduling.tardiness_apply, show bBar 0 = 2 from rfl]
          exact le_max_of_le_right (by linarith)
        linarith
  have hg0 : vrpGammaCounterpart 1 s t bBar Δb 0 = 1 := by
    rw [vrpGammaCounterpart_apply, gammaCounterpart_zero]
    exact hnom
  have hg1 : vrpGammaCounterpart 1 s t bBar Δb 1 = 2 := by
    rw [vrpGammaCounterpart_eq_projected,
      show (fun i (a : N → ℝ) (u : ℝ) ↦ max 0 (a i - u)) =
        fun i (a : N → ℝ) (u : ℝ) ↦ Scheduling.tardiness u (a i) from rfl,
      gammaCounterpart_deadline_interval_eq (vrpArrivalSet 1 s t) bBar hΔb 1]
    refine le_antisymm ?_ (le_iInf₂ fun a ha ↦ ?_)
    · refine (iInf₂_le ![0, 3] haTour).trans (iSup₂_le fun S hS ↦ ?_)
      have hcard : S.card ≤ 1 := (Finset.mem_filter.mp hS).2
      rw [h2E, EReal.coe_le_coe_iff]
      rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
      · rw [Finset.sdiff_empty, Finset.sum_empty, zero_add, Fin.sum_univ_two]
        norm_num [bBar]
      · have hS_eq : S = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hi₀, fun j hj ↦ Finset.card_le_one.mp hcard j hj i₀ hi₀⟩
        subst hS_eq
        have hi₀_cases : i₀ = 0 ∨ i₀ = 1 := by
          rw [Fin.ext_iff, Fin.ext_iff]
          simp only [Fin.val_zero, Fin.val_one]
          omega
        rcases hi₀_cases with rfl | rfl
        · rw [show (Finset.univ \ ({0} : Finset (Fin 2)) : Finset (Fin 2)) = {1} by decide]
          simp [bBar, Δb]; norm_num
        · rw [show (Finset.univ \ ({1} : Finset (Fin 2)) : Finset (Fin 2)) = {0} by decide]
          simp [bBar, Δb]; norm_num
    · have hSmem : ({1} : Finset (Fin 2)) ∈ Finset.univ.powerset.filter
          (fun S : Finset (Fin 2) ↦ S.card ≤ 1) := by decide
      refine le_trans ?_ (le_iSup₂ ({1} : Finset (Fin 2)) hSmem)
      rw [show (Finset.univ \ ({1} : Finset (Fin 2)) : Finset (Fin 2)) = {0} by decide,
        Finset.sum_singleton, Finset.sum_singleton, h2E, EReal.coe_le_coe_iff]
      rcases hlowA a ha with h1 | h0
      · have h0nn : 0 ≤ max 0 (a 0 - bBar 0) := le_max_left 0 _
        have h1ge : 2 ≤ max 0 (a 1 - bBar 1 + Δb 1) :=
          le_max_of_le_right (by norm_num [bBar, Δb]; linarith)
        linarith
      · have h1nn : 0 ≤ max 0 (a 1 - bBar 1 + Δb 1) := le_max_left 0 _
        have h0ge : 3 ≤ max 0 (a 0 - bBar 0) :=
          le_max_of_le_right (by norm_num [bBar]; linarith)
        linarith
  have hrep1 : deadlineRepairedCounterpart (vrpArrivalSet 1 s t) bBar Δb 1 = 2 :=
    (vrpGammaCounterpart_eq_deadlineRepairedCounterpart 1 s t bBar hΔb (le_refl 1)).symm.trans hg1
  have hmin : ∀ Γ : ℕ, IsMinOn (deadlineRepairedObj bBar Δb Γ (some (Sum.inr 1)))
      (deadlineRepairedSet (vrpArrivalSet 1 s t) bBar Δb (some (Sum.inr 1))) ![0, 3] := fun Γ ↦ by
    refine (isMinOn_deadlineRepairedObj_inr_iff _ bBar Δb 0 Γ 1 ![0, 3]).mp ?_
    rintro a ⟨ha, _⟩
    rw [Set.mem_ofPred_eq]
    rw [deadlineRepairedObj_inr, deadlineRepairedObj_inr, Fin.sum_univ_two, Fin.sum_univ_two]
    have hval : max (max 0 ((![0, 3] : N → ℝ) 0 - bBar 0))
        ((![0, 3] : N → ℝ) 0 - bBar 0 + Δb 0 - Δb 1) +
        max (max 0 ((![0, 3] : N → ℝ) 1 - bBar 1))
          ((![0, 3] : N → ℝ) 1 - bBar 1 + Δb 1 - Δb 1) + ((0 : ℕ) : ℝ) * Δb 1 = 1 := by
      norm_num [bBar, Δb]
    rw [hval]
    have ht0 : 0 ≤ max (max 0 (a 0 - bBar 0)) (a 0 - bBar 0 + Δb 0 - Δb 1) :=
      le_max_of_le_left (le_max_left 0 _)
    have ht1 : 0 ≤ max (max 0 (a 1 - bBar 1)) (a 1 - bBar 1 + Δb 1 - Δb 1) :=
      le_max_of_le_left (le_max_left 0 _)
    have hΓ0 : ((0 : ℕ) : ℝ) * Δb 1 = 0 := by norm_num
    rw [hΓ0, add_zero]
    rcases hlowA a ha with h1 | h0
    · have ha1 : 1 ≤ max (max 0 (a 1 - bBar 1)) (a 1 - bBar 1 + Δb 1 - Δb 1) :=
        le_max_of_le_left (le_max_of_le_right (by norm_num [bBar]; linarith))
      linarith
    · have ha0 : 3 ≤ max (max 0 (a 0 - bBar 0)) (a 0 - bBar 0 + Δb 0 - Δb 1) :=
        le_max_of_le_left (le_max_of_le_right (by norm_num [bBar]; linarith))
      linarith
  exact ⟨hcomp, hTour, hSplit, hnom, hg0, hg1, hrep1, hmin⟩

end NonVacuityWitness

end Papers.arxiv_2304_01688
