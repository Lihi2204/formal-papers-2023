/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concepción Domínguez, Ricardo Gázquez, Juan
   Miguel Morales, Salvador Pineda, "The Cooperative Maximal Covering Location Problem with
   ordered partial attractions", arXiv:2305.15169, https://arxiv.org/abs/2305.15169, DOI:
   https://doi.org/10.1016/j.cor.2024.106782. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2305_15169.ValidInequalities
public import Papers.arxiv_2305_15169.Benders

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Example and Discrepancy Counterexamples for OCMCLP

Worked verification of Example 1 (`\label{ex:ejemplo1}`, Table 1) across all four OCMCLP
formulations (`\eqref{BL1}`, `\eqref{SingleLevelNoLineal}`, `\eqref{SL}`, and
`\eqref{MasterProblem}`), together with explicit Lean counterexamples witnessing two
statement discrepancies in `04_arxiv.tex`:

1. **Appendix A perspective hull closure (`erratum1_*`)**: when `W^1(i, t, s) = ∅`
   (specifically, customer `i = 3` under optimal solution `exEjemplo1AX` of Example 1(a)),
   `closure (perspWMinus ...) = ∅ ≠ {(0, 0)} = convexHull ℝ (perspW0 2 ∪ perspW1 ...)`.
2. **Section 5 simplified Benders cut `\eqref{eq:BendersCut}` (`erratum2_*`)**:
   - Strictly increasing partial attractions can produce a strict inequality
     `η^*_{jk} < λ_{r^*_{jk}} a_{jk} - λ_{τ⁻¹(j)} ū_j`, weakening the cut RHS strictly.
   - Non-decreasing partial attractions allowing ties `a_{jk} = ū_j` can cause
     `\eqref{eq:BendersCut}` to cut off every global optimal solution of `\eqref{BL1}` and
     `\eqref{SingleLevelNoLineal}`.

## Main declarations

- `Papers.arxiv_2305_15169.orderedMedian_fin2_eq`.
- **Example 1**: `Papers.arxiv_2305_15169.exEjemplo1Inst`,
  `Papers.arxiv_2305_15169.exEjemplo1InstA`, `Papers.arxiv_2305_15169.exEjemplo1InstB`,
  `Papers.arxiv_2305_15169.exEjemplo1InstA_standingAssumptions`,
  `Papers.arxiv_2305_15169.exEjemplo1InstB_standingAssumptions`,
  `Papers.arxiv_2305_15169.exEjemplo1InstA_hasMonotoneCost`,
  `Papers.arxiv_2305_15169.exEjemplo1InstB_hasMonotoneCost`,
  `Papers.arxiv_2305_15169.exEjemplo1A_isBilevelOptimal`,
  `Papers.arxiv_2305_15169.exEjemplo1A_isSingleLevelOptimal`,
  `Papers.arxiv_2305_15169.exEjemplo1A_isBilevelRelaxedZOptimal`,
  `Papers.arxiv_2305_15169.exEjemplo1A_isMilpOptimal`,
  `Papers.arxiv_2305_15169.exEjemplo1A_isMilpRelaxedSigmaOptimal`,
  `Papers.arxiv_2305_15169.exEjemplo1A_isMilpOpenedSigmaOptimal`,
  `Papers.arxiv_2305_15169.exEjemplo1A_isMilpZeroedRankOptimal`,
  `Papers.arxiv_2305_15169.exEjemplo1A_isMasterBendersOptimal`,
  `Papers.arxiv_2305_15169.exEjemplo1B_isBilevelOptimal`,
  `Papers.arxiv_2305_15169.exEjemplo1B_isMilpOptimal`,
  `Papers.arxiv_2305_15169.exEjemplo1B_isMasterBendersOptimal`.
- **Discrepancy 1 counterexample (Appendix A)**:
  `Papers.arxiv_2305_15169.erratum1_perspW1_empty_ejemplo1`,
  `Papers.arxiv_2305_15169.erratum1_closure_perspWMinus_ne_convexHull`,
  `Papers.arxiv_2305_15169.exEjemplo1A_closure_perspWMinus_eq_convexHull_customer0`.
- **Discrepancy 2 counterexamples (Section 5, `\eqref{eq:BendersCut}`)**:
  `Papers.arxiv_2305_15169.exBendersGapInst`,
  `Papers.arxiv_2305_15169.exBendersGapInst_hasMonotoneCost`,
  `Papers.arxiv_2305_15169.exBendersGapInst_strictPos`,
  `Papers.arxiv_2305_15169.exBendersGapCand_isLocationFeasible`,
  `Papers.arxiv_2305_15169.exBendersGap_bendersCutSimpHolds_of_strict`,
  `Papers.arxiv_2305_15169.erratum2_strict_eta_lt_simpCoeff`,
  `Papers.arxiv_2305_15169.erratum2_linearOACut_separates_while_simp_accepts`,
  `Papers.arxiv_2305_15169.exBendersTieInst`,
  `Papers.arxiv_2305_15169.exBendersTieInst_hasMonotoneCost`,
  `Papers.arxiv_2305_15169.erratum2_bendersCutSimp_cuts_every_optimum`.
- **Multiperiod standing-assumption witness**:
  `Papers.arxiv_2305_15169.exMultiperiodInst`,
  `Papers.arxiv_2305_15169.exMultiperiodInst_standingAssumptions`,
  `Papers.arxiv_2305_15169.exMultiperiod_isBilevelOptimal`,
  `Papers.arxiv_2305_15169.exMultiperiod_isMilpOptimal`,
  `Papers.arxiv_2305_15169.exMultiperiod_isMasterBendersOptimal`,
  `Papers.arxiv_2305_15169.exMultiperiod_fractional_upgrade_separating`.

## Source correspondence

Section 2 (`\label{ex:ejemplo1}`, Table 1), Section 5 (`\eqref{eq:BendersCut}`), and Appendix A of
`04_arxiv.tex` (`arXiv:2305.15169`).

## Formalization notes

See `Papers/arxiv_2305_15169/README.md` (`## Formalization Notes`) for full documentation of both
statement discrepancies.
-/

@[expose] public section

namespace Papers.arxiv_2305_15169

open Optimization

section Fin2OrderedMedian

/-- Closed-form evaluation of `orderedMedian` on two candidate locations `Fin 2`. -/
theorem orderedMedian_fin2_eq (lam u : Fin 2 → ℝ) :
    orderedMedian lam u =
      if u 1 ≤ u 0 then lam 0 * u 0 + lam 1 * u 1 else lam 0 * u 1 + lam 1 * u 0 := by
  split_ifs with h
  · have hanti : Antitone (u ∘ Equiv.refl (Fin 2)) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact h
      · exact absurd hij (by decide)
      · exact le_rfl
    rw [orderedMedian_eq_sum_comp_perm hanti, Fin.sum_univ_two]
    simp
  · have hlt : u 0 ≤ u 1 := (not_le.mp h).le
    have hanti : Antitone (u ∘ Equiv.swap (0 : Fin 2) 1) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · simp
      · simpa using hlt
      · exact absurd hij (by decide)
      · simp
    rw [orderedMedian_eq_sum_comp_perm hanti, Fin.sum_univ_two]
    simp

end Fin2OrderedMedian

section PrivateHelpers

private lemma monotone_fin2 {f : Fin 2 → ℝ} (h01 : f 0 ≤ f 1) : Monotone f := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact h01
  · exact absurd hij (by decide)
  · exact le_rfl

private lemma monotone_fin3 {f : Fin 3 → ℝ} (h01 : f 0 ≤ f 1) (h12 : f 1 ≤ f 2) : Monotone f := by
  intro i j hij
  have hij' : i.val ≤ j.val := hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij' ⊢ <;> first
    | exact le_rfl
    | exact h01
    | exact h12
    | exact h01.trans h12
    | omega

private lemma antitone_fin2 {f : Fin 2 → ℝ} (h10 : f 1 ≤ f 0) : Antitone f := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact h10
  · exact absurd hij (by decide)
  · exact le_rfl

private lemma isLocationFeasible_onePeriod {I S : Type*}
    {inst : OcmclpInstance I S} (hP : inst.numPeriods = 1)
    {x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ}
    (hbin : ∀ j k t, IsBinary (x j k t))
    (hsum : ∀ j t, ∑ k : Fin (inst.numTypes j), x j k t ≤ 1)
    (hbud : ∀ t : Fin inst.numPeriods,
      (∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j), inst.cost j k t * x j k t) ≤
        inst.budget t) :
    IsLocationFeasible inst x := by
  refine ⟨fun t ↦ ?_, hsum, fun j t ht ↦ ?_, hbin⟩
  · have ht0 : t.val = 0 := by omega
    rw [cumulCost_def, cumulBudget_def]
    have hfilt : (Finset.univ.filter fun t' : Fin inst.numPeriods ↦ t' ≤ t) = {t} := by
      ext t'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.le_def]
      omega
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton]
    have hprev : ∀ j k, xPrev x j k t = 0 := fun j k ↦ by
      simp [xPrev_def, ht0]
    simpa [hprev] using hbud t
  · omega

end PrivateHelpers

/-! ### 1. Example 1 (`\label{ex:ejemplo1}`, Table 1) -/

section Ejemplo1

/-- Partial attraction tensor `a_{ijk}^{ts}` on `Fin 3 × Fin 2 × Fin 3` for the
three-customer, two-site instance. -/
noncomputable def exEjemplo1Attraction (i : Fin 3) (j : Fin 2) (k : Fin 3) (_t _s : Fin 1) : ℝ :=
  if i.val = 0 then
    if j.val = 0 then
      if k.val = 0 then 2 else if k.val = 1 then 5 / 2 else 3
    else
      if k.val = 0 then 1 else if k.val = 1 then 3 / 2 else 2
  else if i.val = 1 then
    if j.val = 0 then
      if k.val = 0 then 2 else if k.val = 1 then 3 else 4
    else
      if k.val = 0 then 1 else if k.val = 1 then 3 / 2 else 2
  else
    if j.val = 0 then
      if k.val = 0 then 3 / 2 else if k.val = 1 then 2 else 5 / 2
    else
      if k.val = 0 then 5 / 2 else if k.val = 1 then 3 else 7 / 2

/-- Facility installation costs `c_{jk} = (2, 3, 5)` on `Fin 2 × Fin 3`. -/
def exEjemplo1Cost (_j : Fin 2) (k : Fin 3) (_t : Fin 1) : ℝ :=
  if k.val = 0 then 2 else if k.val = 1 then 3 else 5

/-- Three-customer, two-site, single-period, single-scenario OCMCLP instance parametrized by
customer-independent OMf weight `lam`. -/
noncomputable abbrev exEjemplo1Inst (lam : Fin 2 → ℝ) : OcmclpInstance (Fin 3) (Fin 1) where
  numLocations := 2
  numPeriods := 1
  numTypes := fun _ ↦ 3
  budget := fun _ ↦ 5
  cost := exEjemplo1Cost
  weight := fun _ _ ↦ 1
  threshold := fun _ _ _ ↦ 3
  attraction := exEjemplo1Attraction
  omfWeight := fun _ r ↦ lam r

/-- Non-cooperative ordered median weights `λ = (1, 0)` on `Fin 2`. -/
def exEjemplo1LamA (r : Fin 2) : ℝ := if r.val = 0 then 1 else 0

/-- Cooperative ordered median weights `λ = (0.9, 0.5)` on `Fin 2`. -/
noncomputable def exEjemplo1LamB (r : Fin 2) : ℝ := if r.val = 0 then 9 / 10 else 1 / 2

/-- Three-customer, two-site OCMCLP instance with non-cooperative weights `λ = (1, 0)`. -/
noncomputable abbrev exEjemplo1InstA : OcmclpInstance (Fin 3) (Fin 1) :=
  exEjemplo1Inst exEjemplo1LamA

/-- Three-customer, two-site OCMCLP instance with cooperative weights `λ = (0.9, 0.5)`. -/
noncomputable abbrev exEjemplo1InstB : OcmclpInstance (Fin 3) (Fin 1) :=
  exEjemplo1Inst exEjemplo1LamB

private lemma exEjemplo1Inst_standing_base (lam : Fin 2 → ℝ) :
    HasNonnegAttraction (exEjemplo1Inst lam) ∧
    HasMonotoneAttraction (exEjemplo1Inst lam) ∧
    HasPosWeight (exEjemplo1Inst lam) ∧
    HasPositiveTypes (exEjemplo1Inst lam) := by
  refine ⟨fun i j k t s ↦ ?_, fun i j t s ↦ monotone_fin3 ?_ ?_, fun _ _ ↦ zero_lt_one,
    fun _ ↦ by dsimp; norm_num⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      dsimp [exEjemplo1Attraction] <;> norm_num
  · fin_cases i <;> fin_cases j <;>
      dsimp [exEjemplo1Attraction] <;> norm_num
  · fin_cases i <;> fin_cases j <;>
      dsimp [exEjemplo1Attraction] <;> norm_num

/-- All six standing assumptions hold on `exEjemplo1InstA`. -/
theorem exEjemplo1InstA_standingAssumptions :
    HasNonnegAttraction exEjemplo1InstA ∧
    HasMonotoneAttraction exEjemplo1InstA ∧
    HasNonnegOmfWeight exEjemplo1InstA ∧
    HasAntitoneOmfWeight exEjemplo1InstA ∧
    HasPosWeight exEjemplo1InstA ∧
    HasPositiveTypes exEjemplo1InstA := by
  obtain ⟨ha, hm, hw, ht⟩ := exEjemplo1Inst_standing_base exEjemplo1LamA
  refine ⟨ha, hm, fun i r ↦ ?_, fun i ↦ antitone_fin2 ?_, hw, ht⟩
  · fin_cases r <;> dsimp [exEjemplo1LamA] <;> norm_num
  · dsimp [exEjemplo1LamA]; norm_num

/-- All six standing assumptions hold on `exEjemplo1InstB`. -/
theorem exEjemplo1InstB_standingAssumptions :
    HasNonnegAttraction exEjemplo1InstB ∧
    HasMonotoneAttraction exEjemplo1InstB ∧
    HasNonnegOmfWeight exEjemplo1InstB ∧
    HasAntitoneOmfWeight exEjemplo1InstB ∧
    HasPosWeight exEjemplo1InstB ∧
    HasPositiveTypes exEjemplo1InstB := by
  obtain ⟨ha, hm, hw, ht⟩ := exEjemplo1Inst_standing_base exEjemplo1LamB
  refine ⟨ha, hm, fun i r ↦ ?_, fun i ↦ antitone_fin2 ?_, hw, ht⟩
  · fin_cases r <;> dsimp [exEjemplo1LamB] <;> norm_num
  · dsimp [exEjemplo1LamB]; norm_num

/-- Installation costs are non-decreasing in facility type on `exEjemplo1InstA`. -/
theorem exEjemplo1InstA_hasMonotoneCost : HasMonotoneCost exEjemplo1InstA :=
  fun _ _ ↦ monotone_fin3 (by dsimp [exEjemplo1Cost]; norm_num)
    (by dsimp [exEjemplo1Cost]; norm_num)

/-- Installation costs are non-decreasing in facility type on `exEjemplo1InstB`. -/
theorem exEjemplo1InstB_hasMonotoneCost : HasMonotoneCost exEjemplo1InstB :=
  fun _ _ ↦ monotone_fin3 (by dsimp [exEjemplo1Cost]; norm_num)
    (by dsimp [exEjemplo1Cost]; norm_num)

/-- Optimal location decision `x*` for `exEjemplo1InstA`: facility type `k = 2` open at
site `j = 0`. -/
def exEjemplo1AX (j : Fin 2) (k : Fin 3) (_t : Fin 1) : ℝ :=
  if j.val = 0 ∧ k.val = 2 then 1 else 0

/-- Optimal coverage decision `z* = (1, 1, 0)` for `exEjemplo1InstA`. -/
def exEjemplo1AZ (i : Fin 3) (_t _s : Fin 1) : ℝ :=
  if i.val = 2 then 0 else 1

/-- Optimal first-level plan `(x*, z*)` for `exEjemplo1InstA`. -/
def exEjemplo1AOptLoc : LocationPlan exEjemplo1InstA := ⟨exEjemplo1AX, exEjemplo1AZ⟩

/-- Location feasibility of `exEjemplo1AX` for `exEjemplo1InstA`. -/
theorem exEjemplo1A_isLocationFeasible : IsLocationFeasible exEjemplo1InstA exEjemplo1AX := by
  refine isLocationFeasible_onePeriod rfl (fun j k t ↦ ?_) (fun j t ↦ ?_) (fun t ↦ ?_)
  · exact isBinary_ite _
  · rw [Fin.sum_univ_three]
    fin_cases j <;> simp [exEjemplo1AX]
  · rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_three, exEjemplo1Cost, exEjemplo1AX]
    norm_num

/-- Covering objective value `2` achieved by `exEjemplo1AZ` on `exEjemplo1InstA`. -/
theorem exEjemplo1A_coveringObjective :
    coveringObjective exEjemplo1InstA exEjemplo1AZ = 2 := by
  rw [coveringObjective_apply, Fin.sum_univ_one, Fin.sum_univ_three]
  simp [exEjemplo1AZ]
  norm_num

private lemma exEjemplo1A_cost_le {x : Fin 2 → Fin 3 → Fin 1 → ℝ}
    (hx : IsLocationFeasible exEjemplo1InstA x) :
    2 * x 0 0 0 + 3 * x 0 1 0 + 5 * x 0 2 0 +
      (2 * x 1 0 0 + 3 * x 1 1 0 + 5 * x 1 2 0) ≤ 5 := by
  have hbud := hx.budget_le 0
  rw [cumulCost_def, cumulBudget_def, Finset.sum_filter, Fin.sum_univ_one,
    Finset.sum_filter, Fin.sum_univ_one] at hbud
  simp only [le_rfl, ↓reduceIte, Fin.sum_univ_two, Fin.sum_univ_three, xPrev_def,
    Fin.val_zero, lt_self_iff_false, sub_zero] at hbud
  simpa [exEjemplo1Cost] using hbud

private lemma exEjemplo1A_z0_and_z2_not_both_one {p : BilevelPlan exEjemplo1InstA}
    (hp : IsBilevelFeasible exEjemplo1InstA p) :
    ¬ (p.z 0 0 0 = 1 ∧ p.z 2 0 0 = 1) := by
  rintro ⟨hz0, hz2⟩
  obtain ⟨ha, hm, hlam0, hanti, _, _⟩ := exEjemplo1InstA_standingAssumptions
  have hu0 : 3 ≤ orderedMedian (exEjemplo1InstA.omfWeight 0)
      (fun j ↦ partialAttraction exEjemplo1InstA p.x 0 j 0 0) := by
    have hcov := hp.covering_le 0 0 0
    have hU := hp.U_eq_orderedMedian hanti 0 0 0
    simp only [hp.u_eq] at hU
    rw [hU, hz0, mul_one] at hcov
    have hT : exEjemplo1InstA.threshold 0 0 0 = 3 := rfl
    rw [hT, mul_one] at hcov
    exact hcov
  rw [orderedMedian_fin2_eq] at hu0
  have hu01_le : partialAttraction exEjemplo1InstA p.x 0 1 0 0 ≤ 2 := by
    rw [partialAttraction_apply, Fin.sum_univ_three]
    have hxbin := fun k ↦ hp.locationFeasible.x_binary 1 k 0
    have hsum1 := hp.locationFeasible.sum_type_le 1 0
    rw [Fin.sum_univ_three] at hsum1
    simp only [exEjemplo1Attraction]
    norm_num
    nlinarith [(hxbin 0).nonneg, (hxbin 1).nonneg, (hxbin 2).nonneg]
  have hu00_ge : 3 ≤ partialAttraction exEjemplo1InstA p.x 0 0 0 0 := by
    simp only [exEjemplo1LamA, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at hu0
    split_ifs at hu0 with hcmp <;> linarith
  have hx02 : p.x 0 2 0 = 1 := by
    rcases hp.locationFeasible.x_binary 0 2 0 with hx0 | hx1
    · rw [partialAttraction_apply, Fin.sum_univ_three] at hu00_ge
      have hxsum0 := hp.locationFeasible.sum_type_le 0 0
      rw [Fin.sum_univ_three] at hxsum0
      have hxbin0 := (hp.locationFeasible.x_binary 0 0 0).nonneg
      have hxbin1 := (hp.locationFeasible.x_binary 0 1 0).nonneg
      simp only [exEjemplo1Attraction, hx0] at hu00_ge
      norm_num at hu00_ge
      linarith
    · exact hx1
  have hcost := exEjemplo1A_cost_le hp.locationFeasible
  have hxbin := fun j k ↦ hp.locationFeasible.x_binary j k 0
  have hx10 : p.x 1 0 0 = 0 := by
    linarith [hx02, (hxbin 0 0).nonneg, (hxbin 0 1).nonneg, (hxbin 1 0).nonneg,
      (hxbin 1 1).nonneg, (hxbin 1 2).nonneg]
  have hx11 : p.x 1 1 0 = 0 := by
    linarith [hx02, (hxbin 0 0).nonneg, (hxbin 0 1).nonneg, (hxbin 1 0).nonneg,
      (hxbin 1 1).nonneg, (hxbin 1 2).nonneg]
  have hx12 : p.x 1 2 0 = 0 := by
    linarith [hx02, (hxbin 0 0).nonneg, (hxbin 0 1).nonneg, (hxbin 1 0).nonneg,
      (hxbin 1 1).nonneg, (hxbin 1 2).nonneg]
  have hx0sum := hp.locationFeasible.sum_type_le 0 0
  rw [Fin.sum_univ_three] at hx0sum
  have hx00 : p.x 0 0 0 = 0 := by linarith [hx02, (hxbin 0 0).nonneg, (hxbin 0 1).nonneg]
  have hx01 : p.x 0 1 0 = 0 := by linarith [hx02, (hxbin 0 0).nonneg, (hxbin 0 1).nonneg]
  have hu2 : 3 ≤ orderedMedian (exEjemplo1InstA.omfWeight 2)
      (fun j ↦ partialAttraction exEjemplo1InstA p.x 2 j 0 0) := by
    have hcov := hp.covering_le 2 0 0
    have hU := hp.U_eq_orderedMedian hanti 2 0 0
    simp only [hp.u_eq] at hU
    rw [hU, hz2, mul_one] at hcov
    have hT : exEjemplo1InstA.threshold 2 0 0 = 3 := rfl
    rw [hT, mul_one] at hcov
    exact hcov
  rw [orderedMedian_fin2_eq] at hu2
  have hu20 : partialAttraction exEjemplo1InstA p.x 2 0 0 0 = 5 / 2 := by
    rw [partialAttraction_apply, Fin.sum_univ_three]
    simp [exEjemplo1Attraction, hx00, hx01, hx02]
  have hu21 : partialAttraction exEjemplo1InstA p.x 2 1 0 0 = 0 := by
    rw [partialAttraction_apply, Fin.sum_univ_three]
    simp [exEjemplo1Attraction, hx10, hx11, hx12]
  rw [hu20, hu21] at hu2
  simp only [exEjemplo1LamA, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at hu2
  norm_num at hu2

/-- Optimality of `exEjemplo1AOptLoc` in the bilevel OCMCLP model for `exEjemplo1InstA`. -/
theorem exEjemplo1A_isBilevelOptimal :
    ∃ p : BilevelPlan exEjemplo1InstA,
      IsBilevelOptimal exEjemplo1InstA p ∧ p.toLocationPlan = exEjemplo1AOptLoc := by
  obtain ⟨_, _, _, hanti, _, _⟩ := exEjemplo1InstA_standingAssumptions
  have hcov : ∀ i (t s : Fin 1), exEjemplo1InstA.threshold i t s * exEjemplo1AZ i t s ≤
      orderedMedian (exEjemplo1InstA.omfWeight i)
        (fun j ↦ partialAttraction exEjemplo1InstA exEjemplo1AX i j t s) *
        exEjemplo1AZ i t s := by
    intro i t s
    have ht0 : t = 0 := Subsingleton.elim t 0
    have hs0 : s = 0 := Subsingleton.elim s 0
    subst ht0 hs0
    have hU : ∀ i' : Fin 3, orderedMedian (exEjemplo1InstA.omfWeight i')
        (fun j ↦ partialAttraction exEjemplo1InstA exEjemplo1AX i' j 0 0) =
        if i'.val = 0 then 3 else if i'.val = 1 then 4 else 5 / 2 := by
      intro i'
      have hu0 : partialAttraction exEjemplo1InstA exEjemplo1AX i' 0 0 0 =
          if i'.val = 0 then 3 else if i'.val = 1 then 4 else 5 / 2 := by
        rw [partialAttraction_apply, Fin.sum_univ_three]
        fin_cases i' <;> simp [exEjemplo1Attraction, exEjemplo1AX]
      have hu1 : partialAttraction exEjemplo1InstA exEjemplo1AX i' 1 0 0 = 0 := by
        rw [partialAttraction_apply, Fin.sum_univ_three]
        simp [exEjemplo1AX]
      rw [orderedMedian_fin2_eq, hu0, hu1]
      (fin_cases i' <;> simp [exEjemplo1LamA]); norm_num
    rw [hU i]
    (fin_cases i <;> simp [exEjemplo1AZ]); norm_num
  obtain ⟨p, hp, hloc⟩ := exists_isBilevelFeasible_of_le_orderedMedian hanti
    exEjemplo1A_isLocationFeasible (z := exEjemplo1AZ)
    (fun i _ _ ↦ by dsimp [exEjemplo1AZ]; split_ifs <;> simp) hcov
  refine ⟨p, ⟨hp, fun p' hp' ↦ ?_⟩, hloc⟩
  have hpz : p.z = exEjemplo1AZ := congrArg LocationPlan.z hloc
  rw [hpz, exEjemplo1A_coveringObjective, coveringObjective_apply, Fin.sum_univ_one,
    Fin.sum_univ_three]
  simp only [Fintype.card_unique, Nat.cast_one, div_one, one_mul, Fin.sum_univ_one]
  have hz1 : p'.z 1 0 0 ≤ 1 := (hp'.z_binary 1 0 0).le_one
  have hz02 : p'.z 0 0 0 + p'.z 2 0 0 ≤ 1 := by
    rcases hp'.z_binary 0 0 0 with h0 | h0 <;> rcases hp'.z_binary 2 0 0 with h2 | h2
    · linarith
    · linarith
    · linarith
    · exact False.elim (exEjemplo1A_z0_and_z2_not_both_one hp' ⟨h0, h2⟩)
  linarith

/-- Optimality of `exEjemplo1AOptLoc` in the linearized MILP model for `exEjemplo1InstA`. -/
theorem exEjemplo1A_isMilpOptimal :
    ∃ m : MilpPlan exEjemplo1InstA,
      IsMilpOptimal exEjemplo1InstA m ∧ m.toLocationPlan = exEjemplo1AOptLoc := by
  obtain ⟨ha, hmono, hlam0, hanti, hwpos, _⟩ := exEjemplo1InstA_standingAssumptions
  exact (isMilpOptimal_iff_isBilevelOptimal_location ha hmono hlam0 hanti hwpos
    exEjemplo1AOptLoc).mpr exEjemplo1A_isBilevelOptimal

/-- Optimality of `exEjemplo1AOptLoc` in the Benders master problem for `exEjemplo1InstA`. -/
theorem exEjemplo1A_isMasterBendersOptimal :
    IsMasterBendersOptimal exEjemplo1InstA exEjemplo1AOptLoc := by
  obtain ⟨ha, hmono, hlam0, hanti, hwpos, _⟩ := exEjemplo1InstA_standingAssumptions
  exact (isMasterBendersOptimal_iff_isBilevelOptimal_location ha hmono hlam0 hanti hwpos
    exEjemplo1AOptLoc).mpr exEjemplo1A_isBilevelOptimal

/-- Optimal location decision `x*` for `exEjemplo1InstB`: `(j = 0, k = 1)` and `(j = 1, k = 0)`. -/
def exEjemplo1BX (j : Fin 2) (k : Fin 3) (_t : Fin 1) : ℝ :=
  if (j.val = 0 ∧ k.val = 1) ∨ (j.val = 1 ∧ k.val = 0) then 1 else 0

/-- Optimal coverage decision `z* = (0, 1, 1)` for `exEjemplo1InstB`. -/
def exEjemplo1BZ (i : Fin 3) (_t _s : Fin 1) : ℝ :=
  if i.val = 0 then 0 else 1

/-- Optimal first-level plan `(x*, z*)` for `exEjemplo1InstB`. -/
def exEjemplo1BOptLoc : LocationPlan exEjemplo1InstB := ⟨exEjemplo1BX, exEjemplo1BZ⟩

/-- Location feasibility of `exEjemplo1BX` for `exEjemplo1InstB`. -/
theorem exEjemplo1B_isLocationFeasible : IsLocationFeasible exEjemplo1InstB exEjemplo1BX := by
  refine isLocationFeasible_onePeriod rfl (fun j k t ↦ ?_) (fun j t ↦ ?_) (fun t ↦ ?_)
  · exact isBinary_ite _
  · rw [Fin.sum_univ_three]
    fin_cases j <;> simp [exEjemplo1BX]
  · rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_three, exEjemplo1Cost, exEjemplo1BX]
    norm_num

/-- Covering objective value `2` achieved by `exEjemplo1BZ` on `exEjemplo1InstB`. -/
theorem exEjemplo1B_coveringObjective :
    coveringObjective exEjemplo1InstB exEjemplo1BZ = 2 := by
  rw [coveringObjective_apply, Fin.sum_univ_one, Fin.sum_univ_three]
  simp [exEjemplo1BZ]
  norm_num

private lemma exEjemplo1B_cost_le {x : Fin 2 → Fin 3 → Fin 1 → ℝ}
    (hx : IsLocationFeasible exEjemplo1InstB x) :
    2 * x 0 0 0 + 3 * x 0 1 0 + 5 * x 0 2 0 +
      (2 * x 1 0 0 + 3 * x 1 1 0 + 5 * x 1 2 0) ≤ 5 := by
  have hbud := hx.budget_le 0
  rw [cumulCost_def, cumulBudget_def, Finset.sum_filter, Fin.sum_univ_one,
    Finset.sum_filter, Fin.sum_univ_one] at hbud
  simp only [le_rfl, ↓reduceIte, Fin.sum_univ_two, Fin.sum_univ_three, xPrev_def,
    Fin.val_zero, lt_self_iff_false, sub_zero] at hbud
  simpa [exEjemplo1Cost] using hbud

private lemma exEjemplo1B_z0_eq_zero {p : BilevelPlan exEjemplo1InstB}
    (hp : IsBilevelFeasible exEjemplo1InstB p) :
    p.z 0 0 0 = 0 := by
  obtain ⟨_, _, _, hanti, _, _⟩ := exEjemplo1InstB_standingAssumptions
  have hx := hp.locationFeasible
  have hcost := exEjemplo1B_cost_le hx
  have hxbin := fun j k ↦ hx.x_binary j k 0
  have hxsum0 := hx.sum_type_le 0 0
  have hxsum1 := hx.sum_type_le 1 0
  rw [Fin.sum_univ_three] at hxsum0 hxsum1
  let u0 := partialAttraction exEjemplo1InstB p.x 0 0 0 0
  let u1 := partialAttraction exEjemplo1InstB p.x 0 1 0 0
  have hu0_eq : u0 = 2 * p.x 0 0 0 + (5 / 2) * p.x 0 1 0 + 3 * p.x 0 2 0 := by
    simp only [u0, partialAttraction_apply, Fin.sum_univ_three, exEjemplo1Attraction]
    norm_num
  have hu1_eq : u1 = 1 * p.x 1 0 0 + (3 / 2) * p.x 1 1 0 + 2 * p.x 1 2 0 := by
    simp only [u1, partialAttraction_apply, Fin.sum_univ_three, exEjemplo1Attraction]
    norm_num
  have hU_lt : orderedMedian (exEjemplo1InstB.omfWeight 0)
      (fun j ↦ partialAttraction exEjemplo1InstB p.x 0 j 0 0) < 3 := by
    have hf : (fun j : Fin 2 ↦ partialAttraction exEjemplo1InstB p.x 0 j 0 0) =
        fun j ↦ if j.val = 0 then u0 else u1 := by
      ext j; fin_cases j <;> rfl
    rw [hf, orderedMedian_fin2_eq]
    simp only [Fin.val_one, ↓reduceIte, Fin.val_zero, exEjemplo1LamB]
    norm_num
    have hlin : (9 / 10 : ℝ) * u0 + (1 / 2) * u1 < 3 ∧
        (9 / 10 : ℝ) * u1 + (1 / 2) * u0 < 3 := by
      by_cases hx02 : p.x 0 2 0 = 1
      · have hx00 : p.x 0 0 0 = 0 := by linarith [(hxbin 0 0).nonneg, (hxbin 0 1).nonneg]
        have hx01 : p.x 0 1 0 = 0 := by linarith [(hxbin 0 0).nonneg, (hxbin 0 1).nonneg]
        have hx10 : p.x 1 0 0 = 0 := by
          linarith [(hxbin 0 0).nonneg, (hxbin 0 1).nonneg, (hxbin 1 0).nonneg,
            (hxbin 1 1).nonneg, (hxbin 1 2).nonneg]
        have hx11 : p.x 1 1 0 = 0 := by
          linarith [(hxbin 0 0).nonneg, (hxbin 0 1).nonneg, (hxbin 1 0).nonneg,
            (hxbin 1 1).nonneg, (hxbin 1 2).nonneg]
        have hx12 : p.x 1 2 0 = 0 := by
          linarith [(hxbin 0 0).nonneg, (hxbin 0 1).nonneg, (hxbin 1 0).nonneg,
            (hxbin 1 1).nonneg, (hxbin 1 2).nonneg]
        rw [hu0_eq, hu1_eq, hx00, hx01, hx02, hx10, hx11, hx12]
        constructor <;> norm_num
      · have hx02_0 : p.x 0 2 0 = 0 := (hxbin 0 2).eq_zero_of_ne_one hx02
        by_cases hx12 : p.x 1 2 0 = 1
        · have hx10 : p.x 1 0 0 = 0 := by linarith [(hxbin 1 0).nonneg, (hxbin 1 1).nonneg]
          have hx11 : p.x 1 1 0 = 0 := by linarith [(hxbin 1 0).nonneg, (hxbin 1 1).nonneg]
          have hx00 : p.x 0 0 0 = 0 := by
            linarith [(hxbin 0 0).nonneg, (hxbin 0 1).nonneg, (hxbin 1 0).nonneg,
              (hxbin 1 1).nonneg, hx02_0]
          have hx01 : p.x 0 1 0 = 0 := by
            linarith [(hxbin 0 0).nonneg, (hxbin 0 1).nonneg, (hxbin 1 0).nonneg,
              (hxbin 1 1).nonneg, hx02_0]
          rw [hu0_eq, hu1_eq, hx00, hx01, hx02_0, hx10, hx11, hx12]
          constructor <;> norm_num
        · have hx12_0 : p.x 1 2 0 = 0 := (hxbin 1 2).eq_zero_of_ne_one hx12
          by_cases hx01 : p.x 0 1 0 = 1
          · have hx00 : p.x 0 0 0 = 0 := by linarith [(hxbin 0 0).nonneg, hx02_0]
            have hx11_0 : p.x 1 1 0 = 0 := by
              rcases hxbin 1 1 with h0 | h1
              · exact h0
              · exfalso
                linarith [(hxbin 0 0).nonneg, (hxbin 1 0).nonneg, hx02_0, hx12_0]
            have hu0v : u0 = 5 / 2 := by rw [hu0_eq, hx00, hx01, hx02_0]; norm_num
            have hu1_le : u1 ≤ 1 := by
              rw [hu1_eq, hx11_0, hx12_0]
              linarith [(hxbin 1 0).nonneg, (hxbin 1 0).le_one]
            have hu1_nn : 0 ≤ u1 := by
              rw [hu1_eq, hx11_0, hx12_0]
              linarith [(hxbin 1 0).nonneg]
            constructor <;> linarith
          · have hx01_0 : p.x 0 1 0 = 0 := (hxbin 0 1).eq_zero_of_ne_one hx01
            have hu0_le : u0 ≤ 2 := by
              rw [hu0_eq, hx01_0, hx02_0]
              linarith [(hxbin 0 0).nonneg, (hxbin 0 0).le_one]
            have hu1_le : u1 ≤ 3 / 2 := by
              rw [hu1_eq, hx12_0]
              linarith [(hxbin 1 0).nonneg, (hxbin 1 1).nonneg]
            constructor <;> linarith
    split_ifs <;> [exact hlin.1; exact hlin.2]
  have hcov := hp.covering_le 0 0 0
  have hU := hp.U_eq_orderedMedian hanti 0 0 0
  simp only [hp.u_eq] at hU
  rw [hU] at hcov
  have hT : exEjemplo1InstB.threshold 0 0 0 = 3 := rfl
  rw [hT] at hcov
  rcases hp.z_binary 0 0 0 with hz0 | hz1
  · exact hz0
  · exfalso
    rw [hz1, mul_one, mul_one] at hcov
    change 3 ≤ orderedMedian (exEjemplo1InstB.omfWeight 0)
      (fun j ↦ partialAttraction exEjemplo1InstB p.x 0 j 0 0) at hcov
    linarith

/-- Optimality of `exEjemplo1BOptLoc` in the bilevel OCMCLP model for `exEjemplo1InstB`. -/
theorem exEjemplo1B_isBilevelOptimal :
    ∃ p : BilevelPlan exEjemplo1InstB,
      IsBilevelOptimal exEjemplo1InstB p ∧ p.toLocationPlan = exEjemplo1BOptLoc := by
  obtain ⟨_, _, _, hanti, _, _⟩ := exEjemplo1InstB_standingAssumptions
  have hcov : ∀ i (t s : Fin 1), exEjemplo1InstB.threshold i t s * exEjemplo1BZ i t s ≤
      orderedMedian (exEjemplo1InstB.omfWeight i)
        (fun j ↦ partialAttraction exEjemplo1InstB exEjemplo1BX i j t s) *
        exEjemplo1BZ i t s := by
    intro i t s
    have ht0 : t = 0 := Subsingleton.elim t 0
    have hs0 : s = 0 := Subsingleton.elim s 0
    subst ht0 hs0
    have hU : ∀ i' : Fin 3, orderedMedian (exEjemplo1InstB.omfWeight i')
        (fun j ↦ partialAttraction exEjemplo1InstB exEjemplo1BX i' j 0 0) =
        if i'.val = 0 then 11 / 4 else if i'.val = 1 then 16 / 5 else 13 / 4 := by
      intro i'
      have hu0 : partialAttraction exEjemplo1InstB exEjemplo1BX i' 0 0 0 =
          if i'.val = 0 then 5 / 2 else if i'.val = 1 then 3 else 2 := by
        rw [partialAttraction_apply, Fin.sum_univ_three]
        fin_cases i' <;> simp [exEjemplo1Attraction, exEjemplo1BX]
      have hu1 : partialAttraction exEjemplo1InstB exEjemplo1BX i' 1 0 0 =
          if i'.val = 0 then 1 else if i'.val = 1 then 1 else 5 / 2 := by
        rw [partialAttraction_apply, Fin.sum_univ_three]
        fin_cases i' <;> simp [exEjemplo1Attraction, exEjemplo1BX]
      rw [orderedMedian_fin2_eq, hu0, hu1]
      fin_cases i' <;> simp [exEjemplo1LamB] <;> norm_num
    rw [hU i]
    fin_cases i <;> simp [exEjemplo1BZ] <;> norm_num
  obtain ⟨p, hp, hloc⟩ := exists_isBilevelFeasible_of_le_orderedMedian hanti
    exEjemplo1B_isLocationFeasible (z := exEjemplo1BZ)
    (fun i _ _ ↦ by dsimp [exEjemplo1BZ]; split_ifs <;> simp) hcov
  refine ⟨p, ⟨hp, fun p' hp' ↦ ?_⟩, hloc⟩
  have hpz : p.z = exEjemplo1BZ := congrArg LocationPlan.z hloc
  rw [hpz, exEjemplo1B_coveringObjective, coveringObjective_apply, Fin.sum_univ_one,
    Fin.sum_univ_three]
  simp only [Fintype.card_unique, Nat.cast_one, div_one, one_mul, Fin.sum_univ_one]
  linarith [exEjemplo1B_z0_eq_zero hp', (hp'.z_binary 1 0 0).le_one,
    (hp'.z_binary 2 0 0).le_one]

/-- Optimality of `exEjemplo1BOptLoc` in the linearized MILP model for `exEjemplo1InstB`. -/
theorem exEjemplo1B_isMilpOptimal :
    ∃ m : MilpPlan exEjemplo1InstB,
      IsMilpOptimal exEjemplo1InstB m ∧ m.toLocationPlan = exEjemplo1BOptLoc := by
  obtain ⟨ha, hmono, hlam0, hanti, hwpos, _⟩ := exEjemplo1InstB_standingAssumptions
  exact (isMilpOptimal_iff_isBilevelOptimal_location ha hmono hlam0 hanti hwpos
    exEjemplo1BOptLoc).mpr exEjemplo1B_isBilevelOptimal

/-- Optimality of `exEjemplo1BOptLoc` in the Benders master problem for `exEjemplo1InstB`. -/
theorem exEjemplo1B_isMasterBendersOptimal :
    IsMasterBendersOptimal exEjemplo1InstB exEjemplo1BOptLoc := by
  obtain ⟨ha, hmono, hlam0, hanti, hwpos, _⟩ := exEjemplo1InstB_standingAssumptions
  exact (isMasterBendersOptimal_iff_isBilevelOptimal_location ha hmono hlam0 hanti hwpos
    exEjemplo1BOptLoc).mpr exEjemplo1B_isBilevelOptimal

/-- Optimality of `exEjemplo1AOptLoc` in the single-level MINLP model for `exEjemplo1InstA`. -/
theorem exEjemplo1A_isSingleLevelOptimal :
    ∃ q : SingleLevelPlan exEjemplo1InstA,
      IsSingleLevelOptimal exEjemplo1InstA q ∧ q.toLocationPlan = exEjemplo1AOptLoc := by
  obtain ⟨ha, _, hlam0, hanti, hwpos, _⟩ := exEjemplo1InstA_standingAssumptions
  exact (isBilevelOptimal_iff_isSingleLevelOptimal_location ha hlam0 hanti hwpos
    exEjemplo1AOptLoc).mp exEjemplo1A_isBilevelOptimal

/-- Optimality of `exEjemplo1AOptLoc` in the `z`-relaxed bilevel model for `exEjemplo1InstA`. -/
theorem exEjemplo1A_isBilevelRelaxedZOptimal :
    ∃ p : BilevelPlan exEjemplo1InstA,
      IsBilevelRelaxedZOptimal exEjemplo1InstA p ∧ p.toLocationPlan = exEjemplo1AOptLoc := by
  obtain ⟨_, _, _, _, hwpos, _⟩ := exEjemplo1InstA_standingAssumptions
  exact (isBilevelOptimal_iff_isBilevelRelaxedZOptimal_location hwpos
    exEjemplo1AOptLoc).mp exEjemplo1A_isBilevelOptimal

/-- Optimality of `exEjemplo1AOptLoc` in the `σ`-relaxed MILP model for `exEjemplo1InstA`. -/
theorem exEjemplo1A_isMilpRelaxedSigmaOptimal :
    ∃ m : MilpPlan exEjemplo1InstA,
      IsMilpRelaxedSigmaOptimal exEjemplo1InstA m ∧ m.toLocationPlan = exEjemplo1AOptLoc := by
  obtain ⟨ha, hmono, hlam0, hanti, hwpos, _⟩ := exEjemplo1InstA_standingAssumptions
  exact (isMilpOptimal_iff_isMilpRelaxedSigmaOptimal_location ha hmono hlam0 hanti hwpos
    exEjemplo1AOptLoc).mp exEjemplo1A_isMilpOptimal

/-- Optimality of `exEjemplo1AOptLoc` in the open-site-bounded MILP model for
`exEjemplo1InstA`. -/
theorem exEjemplo1A_isMilpOpenedSigmaOptimal :
    ∃ m : MilpPlan exEjemplo1InstA,
      IsMilpOpenedSigmaOptimal exEjemplo1InstA m ∧ m.toLocationPlan = exEjemplo1AOptLoc :=
  (isMilpOptimal_iff_isMilpOpenedSigmaOptimal_location exEjemplo1InstA
    exEjemplo1AOptLoc).mp exEjemplo1A_isMilpOptimal

/-- Optimality of `exEjemplo1AOptLoc` in the zeroed-zero-weight-rank MILP model for
`exEjemplo1InstA` (non-trivially exercising `exEjemplo1LamA 1 = 0`). -/
theorem exEjemplo1A_isMilpZeroedRankOptimal :
    ∃ m : MilpPlan exEjemplo1InstA,
      IsMilpZeroedRankOptimal exEjemplo1InstA m ∧ m.toLocationPlan = exEjemplo1AOptLoc := by
  obtain ⟨ha, _, _, _, _, _⟩ := exEjemplo1InstA_standingAssumptions
  exact (isMilpOptimal_iff_isMilpZeroedRankOptimal_location ha
    exEjemplo1AOptLoc).mp exEjemplo1A_isMilpOptimal

end Ejemplo1

/-! ### 2. Discrepancy 1 Counterexample (Appendix A) -/

section Discrepancy1Counterexample

/-- Under `exEjemplo1AX` on `exEjemplo1InstA`, the active-indicator polytope `perspW1` for
uncovered customer `i = 2` is empty. -/
theorem erratum1_perspW1_empty_ejemplo1 :
    perspW1 exEjemplo1LamA
      (fun j ↦ partialAttraction exEjemplo1InstA exEjemplo1AX 2 j 0 0)
      (exEjemplo1InstA.threshold 2 0 0) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨σ, z⟩ hmem
  rw [mem_perspW1_iff, assignmentWeightedSum_apply] at hmem
  dsimp only at hmem
  have hu0 : partialAttraction exEjemplo1InstA exEjemplo1AX 2 0 0 0 = 5 / 2 := by
    rw [partialAttraction_apply, Fin.sum_univ_three]
    simp [exEjemplo1Attraction, exEjemplo1AX]
  have hu1 : partialAttraction exEjemplo1InstA exEjemplo1AX 2 1 0 0 = 0 := by
    rw [partialAttraction_apply, Fin.sum_univ_three]
    simp [exEjemplo1Attraction, exEjemplo1AX]
  have hcol0 := hmem.2.1 0
  rw [Fin.sum_univ_two] at hcol0
  have hnn00 := hmem.2.2.2.1 0 0
  have hnn10 := hmem.2.2.2.1 1 0
  have hT := hmem.1
  rw [Fin.sum_univ_two] at hT
  simp only [Fin.sum_univ_two, hu0, hu1, exEjemplo1LamA] at hT
  norm_num at hT
  linarith

/-- For uncovered customer `i = 2` under `exEjemplo1AX` on `exEjemplo1InstA`,
`closure (perspWMinus ...) = ∅`, whereas `(0, 0) ∈ perspW0 2 ⊆ convexHull ℝ (perspW0 2 ∪
perspW1 ...)`. -/
theorem erratum1_closure_perspWMinus_ne_convexHull :
    closure (perspWMinus exEjemplo1LamA
        (fun j ↦ partialAttraction exEjemplo1InstA exEjemplo1AX 2 j 0 0)
        (exEjemplo1InstA.threshold 2 0 0)) ≠
      convexHull ℝ (perspW0 2 ∪
        perspW1 exEjemplo1LamA
          (fun j ↦ partialAttraction exEjemplo1InstA exEjemplo1AX 2 j 0 0)
          (exEjemplo1InstA.threshold 2 0 0)) := by
  intro heq
  have hne := (closure_perspWMinus_eq_convexHull_iff _ _ _).mp heq
  rw [erratum1_perspW1_empty_ejemplo1] at hne
  exact hne.ne_empty rfl

/-- For covered customer `i = 0` under `exEjemplo1AX` on `exEjemplo1InstA`,
`perspW1` is nonempty (witnessed by `(permAssignment (Equiv.refl (Fin 2)), 1)`), so
`closure (perspWMinus ...) = convexHull ℝ (perspW0 2 ∪ perspW1 ...)`. -/
theorem exEjemplo1A_closure_perspWMinus_eq_convexHull_customer0 :
    closure (perspWMinus exEjemplo1LamA
        (fun j ↦ partialAttraction exEjemplo1InstA exEjemplo1AX 0 j 0 0)
        (exEjemplo1InstA.threshold 0 0 0)) =
      convexHull ℝ (perspW0 2 ∪
        perspW1 exEjemplo1LamA
          (fun j ↦ partialAttraction exEjemplo1InstA exEjemplo1AX 0 j 0 0)
          (exEjemplo1InstA.threshold 0 0 0)) := by
  refine (closure_perspWMinus_eq_convexHull_iff _ _ _).mpr
    ⟨(permAssignment (Equiv.refl (Fin 2)), 1), ?_⟩
  rw [mem_perspW1_iff, assignmentWeightedSum_apply]
  refine ⟨?_, fun r ↦ ?_, fun j ↦ ?_, fun j r ↦ ?_, rfl⟩
  · dsimp only
    simp [partialAttraction_apply, Fin.sum_univ_three, exEjemplo1Attraction, exEjemplo1AX,
      exEjemplo1LamA]
  · rw [sum_permAssignment_left]
  · rw [sum_permAssignment_right]
  · by_cases h : r = j <;> simp [permAssignment_apply, h]

end Discrepancy1Counterexample

/-! ### 3. Discrepancy 2 Counterexamples (`\eqref{eq:BendersCut}`, Section 5) -/

section Discrepancy2Counterexamples

/-- Strictly type-increasing OCMCLP instance on which `bendersEtaOpt` is strictly smaller than
`bendersCutSimpCoeff` (`4 < 7`). -/
abbrev exBendersGapInst : OcmclpInstance (Fin 1) (Fin 1) where
  numLocations := 2
  numPeriods := 1
  numTypes := fun _ ↦ 2
  budget := fun _ ↦ 2
  cost := fun _ k _ ↦ if k.val = 0 then 1 else 2
  weight := fun _ _ ↦ 1
  threshold := fun _ _ _ ↦ 12
  attraction := fun _ j k _ _ ↦
    if j.val = 0 then if k.val = 0 then 1 else 4
    else if k.val = 0 then 3 else 5
  omfWeight := fun _ r ↦ if r.val = 0 then 2 else 1

/-- Standing assumptions (plus strict attraction increase in `k`) for `exBendersGapInst`. -/
theorem exBendersGapInst_standingAssumptions :
    HasNonnegAttraction exBendersGapInst ∧
    HasMonotoneAttraction exBendersGapInst ∧
    HasNonnegOmfWeight exBendersGapInst ∧
    HasAntitoneOmfWeight exBendersGapInst ∧
    HasPosWeight exBendersGapInst ∧
    HasPositiveTypes exBendersGapInst := by
  refine ⟨fun i j k t s ↦ ?_, fun i j t s ↦ monotone_fin2 ?_, fun i r ↦ ?_,
    fun i ↦ antitone_fin2 ?_, fun _ _ ↦ zero_lt_one, fun _ ↦ by dsimp; norm_num⟩
  · fin_cases j <;> fin_cases k <;> simp
  · (fin_cases j <;> simp); norm_num
  · fin_cases r <;> simp
  · simp

/-- Installation costs are non-decreasing in facility type on `exBendersGapInst`. -/
theorem exBendersGapInst_hasMonotoneCost : HasMonotoneCost exBendersGapInst :=
  fun _ _ ↦ monotone_fin2 (by dsimp; norm_num)

/-- Strict positivity and monotonicity of parameters on `exBendersGapInst`, including strict
type-monotonicity of attractions. -/
theorem exBendersGapInst_strictPos :
    (∀ i j k t s, 0 < exBendersGapInst.attraction i j k t s) ∧
    (∀ i r, 0 < exBendersGapInst.omfWeight i r) ∧
    (∀ i, StrictAnti (exBendersGapInst.omfWeight i)) ∧
    (∀ j k t, 0 < exBendersGapInst.cost j k t) ∧
    (∀ j t, StrictMono (fun k ↦ exBendersGapInst.cost j k t)) ∧
    (∀ i t s, 0 < exBendersGapInst.threshold i t s) ∧
    (∀ t, 0 < exBendersGapInst.budget t) ∧
    (∀ i j t s, StrictMono (fun k ↦ exBendersGapInst.attraction i j k t s)) := by
  refine ⟨fun i j k t s ↦ ?_, fun i r ↦ ?_, fun i r₁ r₂ hlt ↦ ?_, fun j k t ↦ ?_,
    fun j t k₁ k₂ hlt ↦ ?_, fun _ _ _ ↦ by dsimp; norm_num, fun _ ↦ by dsimp; norm_num,
    fun i j t s k₁ k₂ hlt ↦ ?_⟩
  · fin_cases j <;> fin_cases k <;> simp
  · fin_cases r <;> simp
  · fin_cases r₁ <;> fin_cases r₂ <;> simp at hlt ⊢
  · fin_cases k <;> simp
  · fin_cases k₁ <;> fin_cases k₂ <;> simp at hlt ⊢
  · (fin_cases j <;> fin_cases k₁ <;> fin_cases k₂ <;> simp at hlt ⊢); norm_num

/-- Reference location plan `x̄` opening type `0` at both locations `j = 0, 1`. -/
def exBendersGapXBar (_j : Fin 2) (k : Fin 2) (_t : Fin 1) : ℝ :=
  if k.val = 0 then 1 else 0

/-- Candidate location plan `(x, z)` opening type `1` at `j = 0`, closing `j = 1`, with `z = 1`. -/
def exBendersGapCand : LocationPlan exBendersGapInst where
  x := fun j k _ ↦ if j.val = 0 ∧ k.val = 1 then 1 else 0
  z := fun _ _ _ ↦ 1

/-- Location feasibility of `exBendersGapXBar` for `exBendersGapInst`. -/
theorem exBendersGapXBar_isLocationFeasible :
    IsLocationFeasible exBendersGapInst exBendersGapXBar := by
  refine isLocationFeasible_onePeriod rfl (fun j k t ↦ ?_) (fun j t ↦ ?_) (fun t ↦ ?_)
  · exact isBinary_ite _
  · rw [Fin.sum_univ_two]; fin_cases j <;> simp [exBendersGapXBar]
  · rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, exBendersGapXBar]
    norm_num

/-- Location feasibility of `exBendersGapCand.x` for `exBendersGapInst`. -/
theorem exBendersGapCand_isLocationFeasible :
    IsLocationFeasible exBendersGapInst exBendersGapCand.x := by
  refine isLocationFeasible_onePeriod rfl (fun j k t ↦ ?_) (fun j t ↦ ?_) (fun t ↦ ?_)
  · exact isBinary_ite _
  · rw [Fin.sum_univ_two]; fin_cases j <;> simp [exBendersGapCand]
  · rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, exBendersGapCand]
    norm_num

/-- On `exBendersGapInst` with `x̄ = exBendersGapXBar` and `τ = Equiv.swap 0 1`, the strict
condition `ū_j < a_{0jk}^{00}` holds above `barTypeIndex`, so `bendersCutSimpHolds` is valid for
every single-level feasible plan. -/
theorem exBendersGap_bendersCutSimpHolds_of_strict
    {q : SingleLevelPlan exBendersGapInst} (hq : IsSingleLevelFeasible exBendersGapInst q) :
    bendersCutSimpHolds exBendersGapInst 0 0 0 exBendersGapXBar (Equiv.swap 0 1)
      q.toLocationPlan := by
  obtain ⟨ha, hmono, hlam0, hanti, _, _⟩ := exBendersGapInst_standingAssumptions
  have huBar : ∀ j : Fin 2, partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0 =
      if j.val = 0 then 1 else 3 := fun j ↦ by
    rw [partialAttraction_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [exBendersGapXBar]
  have hantiU : Antitone ((fun j ↦ partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0) ∘
      Equiv.swap (0 : Fin 2) 1) := by
    refine antitone_fin2 ?_
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_right, Equiv.swap_apply_left,
      huBar 0, huBar 1]
    norm_num
  refine bendersCutSimpHolds_of_strict ha hmono hlam0 hanti hq
    (fun j k t ↦ exBendersGapXBar_isLocationFeasible.x_binary j k t)
    (fun j t ↦ exBendersGapXBar_isLocationFeasible.sum_type_le j t) 0 0 0 hantiU ?_
  intro j k hk
  have hbar : barTypeIndex (fun k' ↦ exBendersGapXBar j k' 0) = 1 := by
    refine barTypeIndex_eq_succ_of_unique_one (k₀ := 0) (by simp [exBendersGapXBar]) ?_
    intro k' hk'
    fin_cases k'
    · exact absurd rfl hk'
    · simp [exBendersGapXBar]
  rw [hbar] at hk
  have hk1 : k = 1 := by ext; fin_cases k <;> simp at hk ⊢
  subst hk1
  rw [huBar j]
  (fin_cases j <;> simp); norm_num

/-- Strict gap `4 < 7` between `bendersEtaOpt` and `bendersCutSimpCoeff` on `exBendersGapInst`
at `exBendersGapXBar`. -/
theorem erratum2_strict_eta_lt_simpCoeff :
    let uBar : Fin 2 → ℝ := fun j ↦ partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    Antitone (uBar ∘ τ) ∧
      bendersEtaOpt (exBendersGapInst.omfWeight 0) uBar τ
          (fun j k ↦ exBendersGapInst.attraction 0 j k 0 0)
          (fun j k ↦ exBendersGapXBar j k 0) 0 1 <
        bendersCutSimpCoeff (exBendersGapInst.omfWeight 0) uBar τ
          (fun j k ↦ exBendersGapInst.attraction 0 j k 0 0)
          (fun j k ↦ exBendersGapXBar j k 0) 0 1 := by
  dsimp only
  have huBar : ∀ j : Fin 2, partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0 =
      if j.val = 0 then 1 else 3 := by
    intro j
    rw [partialAttraction_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [exBendersGapXBar]
  have hanti : Antitone ((fun j ↦ partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0) ∘
      Equiv.swap (0 : Fin 2) 1) := by
    refine antitone_fin2 ?_
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_right, Equiv.swap_apply_left,
      huBar 0, huBar 1]
    norm_num
  refine ⟨hanti, ?_⟩
  have hbar : barTypeIndex (fun k' ↦ exBendersGapXBar 0 k' 0) = 1 := by
    refine barTypeIndex_eq_succ_of_unique_one (k₀ := 0) (by simp [exBendersGapXBar]) ?_
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · simp [exBendersGapXBar]
  have hrStar : bendersRStar (fun j ↦ partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0)
      (Equiv.swap 0 1) 4 (Fin.pos (0 : Fin 2)) = 0 := by
    rw [bendersRStar_def]
    refine (Finset.min'_eq_iff _ _ _).mpr ⟨?_, fun q _ ↦ Fin.zero_le q⟩
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rw [Equiv.swap_apply_left, huBar 1]
    norm_num
  rw [bendersEtaOpt_def, bendersCutSimpCoeff_def, hbar]
  simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hrStar,
    Equiv.symm_swap, Equiv.swap_apply_left, huBar 0]
  rw [bendersGammaOpt_def, bendersDeltaOpt_def, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [exBendersGapXBar]

/-- On `exBendersGapInst`, `linearOACutHolds` cuts off `exBendersGapCand` (`12 ≰ 11`),
whereas `bendersCutSimpHolds` accepts it (`12 ≤ 14`). -/
theorem erratum2_linearOACut_separates_while_simp_accepts :
    let uBar : Fin 2 → ℝ := fun j ↦ partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let σStar := bendersPrimalOpt exBendersGapInst.numTypes
      (fun j k ↦ exBendersGapXBar j k 0) τ
    let ηStar := bendersEtaOpt (exBendersGapInst.omfWeight 0) uBar τ
      (fun j k ↦ exBendersGapInst.attraction 0 j k 0 0) (fun j k ↦ exBendersGapXBar j k 0)
    ¬ linearOACutHolds exBendersGapInst 0 0 0 exBendersGapXBar σStar ηStar exBendersGapCand ∧
      bendersCutSimpHolds exBendersGapInst 0 0 0 exBendersGapXBar τ exBendersGapCand := by
  have huBar : ∀ j : Fin 2, partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0 =
      if j.val = 0 then 1 else 3 := by
    intro j
    rw [partialAttraction_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [exBendersGapXBar]
  have hbar0 : barTypeIndex (fun k' ↦ exBendersGapXBar 0 k' 0) = 1 := by
    refine barTypeIndex_eq_succ_of_unique_one (k₀ := 0) (by simp [exBendersGapXBar]) ?_
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · simp [exBendersGapXBar]
  have hbar1 : barTypeIndex (fun k' ↦ exBendersGapXBar 1 k' 0) = 1 := by
    refine barTypeIndex_eq_succ_of_unique_one (k₀ := 0) (by simp [exBendersGapXBar]) ?_
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · simp [exBendersGapXBar]
  have hr01 : bendersRStar (fun j ↦ partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0)
      (Equiv.swap 0 1) 4 (Fin.pos (0 : Fin 2)) = 0 := by
    rw [bendersRStar_def]
    refine (Finset.min'_eq_iff _ _ _).mpr ⟨?_, fun q _ ↦ Fin.zero_le q⟩
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rw [Equiv.swap_apply_left, huBar 1]
    norm_num
  have hprimal : subPrimalObj (exBendersGapInst.omfWeight 0)
      (fun j k ↦ exBendersGapInst.attraction 0 j k 0 0)
      (bendersPrimalOpt exBendersGapInst.numTypes (fun j k ↦ exBendersGapXBar j k 0)
        (Equiv.swap 0 1)) = 7 := by
    rw [subPrimalObj_bendersPrimalOpt (exBendersGapInst.omfWeight 0)
      (fun j ↦ partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0)
      (x := fun j k ↦ exBendersGapXBar j k 0)
      (fun j k ↦ isBinary_ite _)
      (fun j ↦ by rw [Fin.sum_univ_two]; dsimp [exBendersGapXBar]; norm_num)
      (fun j ↦ partialAttraction_apply exBendersGapInst exBendersGapXBar 0 j 0 0)
      (Equiv.swap 0 1), Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right,
      huBar 0, huBar 1]
    simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
    norm_num
  have hdiff := erratum2_strict_eta_lt_simpCoeff
  have heta01 : bendersEtaOpt (exBendersGapInst.omfWeight 0)
      (fun j ↦ partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0)
      (Equiv.swap 0 1) (fun j k ↦ exBendersGapInst.attraction 0 j k 0 0)
      (fun j k ↦ exBendersGapXBar j k 0) 0 1 = 4 := by
    rw [bendersEtaOpt_def, hbar0]
    simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hr01]
    rw [bendersGammaOpt_def, bendersDeltaOpt_def, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [exBendersGapXBar]; norm_num
  have heta00 : bendersEtaOpt (exBendersGapInst.omfWeight 0)
      (fun j ↦ partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0)
      (Equiv.swap 0 1) (fun j k ↦ exBendersGapInst.attraction 0 j k 0 0)
      (fun j k ↦ exBendersGapXBar j k 0) 0 0 = 0 := by
    simp [bendersEtaOpt_def, hbar0]
  have heta10 : bendersEtaOpt (exBendersGapInst.omfWeight 0)
      (fun j ↦ partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0)
      (Equiv.swap 0 1) (fun j k ↦ exBendersGapInst.attraction 0 j k 0 0)
      (fun j k ↦ exBendersGapXBar j k 0) 1 0 = 0 := by
    simp [bendersEtaOpt_def, hbar1]
  have heta11_nn : 0 ≤ bendersEtaOpt (exBendersGapInst.omfWeight 0)
      (fun j ↦ partialAttraction exBendersGapInst exBendersGapXBar 0 j 0 0)
      (Equiv.swap 0 1) (fun j k ↦ exBendersGapInst.attraction 0 j k 0 0)
      (fun j k ↦ exBendersGapXBar j k 0) 1 1 := by
    obtain ⟨ha, hmono, hlam0, hanti, _, _⟩ := exBendersGapInst_standingAssumptions
    exact bendersEtaOpt_nonneg (fun j k ↦ ha 0 j k 0 0) (fun j ↦ hmono 0 j 0 0)
      (hlam0 0) (hanti 0) (fun j k ↦ isBinary_ite _)
      (fun j ↦ by rw [Fin.sum_univ_two]; dsimp [exBendersGapXBar]; norm_num)
      (fun j ↦ partialAttraction_apply exBendersGapInst exBendersGapXBar 0 j 0 0) hdiff.1 1 1
  have hcand00 : exBendersGapCand.x 0 0 0 = 0 := by simp [exBendersGapCand]
  have hcand01 : exBendersGapCand.x 0 1 0 = 1 := by simp [exBendersGapCand]
  have hcand10 : exBendersGapCand.x 1 0 0 = 0 := by simp [exBendersGapCand]
  have hcand11 : exBendersGapCand.x 1 1 0 = 0 := by simp [exBendersGapCand]
  have hcandz : exBendersGapCand.z 0 0 0 = 1 := rfl
  have hx00 : exBendersGapXBar 0 0 0 = 1 := by simp [exBendersGapXBar]
  have hx01 : exBendersGapXBar 0 1 0 = 0 := by simp [exBendersGapXBar]
  have hx10 : exBendersGapXBar 1 0 0 = 1 := by simp [exBendersGapXBar]
  have hx11 : exBendersGapXBar 1 1 0 = 0 := by simp [exBendersGapXBar]
  have hT : exBendersGapInst.threshold 0 0 0 = 12 := rfl
  constructor
  · rw [linearOACutHolds_iff, linearOACutRhs_apply, hprimal, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, heta00, heta01, heta10, hcand00, hcand01, hcand10, hcand11, hcandz,
      hx00, hx01, hx10, hx11, hT]
    simp only [sub_self, mul_zero, max_self]
    norm_num
  · rw [bendersCutSimpHolds_iff, bendersCutSimpRhs_apply]
    simp only [Fin.sum_univ_two, Finset.sum_filter, hbar0, hbar1,
      hcand01, hcand11, hcandz, mul_zero, mul_one,
      Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
      lt_self_iff_false, Nat.lt_add_one]
    rw [hr01]
    simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right, huBar 0, huBar 1,
      Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
    norm_num

/-- Non-decreasing OCMCLP instance with a tie `a_{0,0,1} = a_{0,0,0} = 1` on which
`bendersCutSimpHolds` cuts off every global optimal `(x, z)` solution, while satisfying strictly
positive attractions, OMf weights, thresholds, weights, budgets, and costs. -/
noncomputable abbrev exBendersTieInst : OcmclpInstance (Fin 2) (Fin 1) where
  numLocations := 2
  numPeriods := 1
  numTypes := fun _ ↦ 2
  budget := fun _ ↦ 2
  cost := fun j k _ ↦
    if j.val = 0 then (if k.val = 0 then 1 else 2) else (if k.val = 0 then 3 else 4)
  weight := fun _ _ ↦ 1
  threshold := fun _ _ _ ↦ 2
  attraction := fun i j k _ _ ↦
    if j.val = 0 then if i.val = 0 then 1 else if k.val = 0 then 1 else 2
    else if k.val = 0 then 1 / 2 else 3 / 4
  omfWeight := fun i r ↦ if r.val = 0 then (if i.val = 0 then 2 else 1) else 1 / 4

/-- All six standing assumptions hold on `exBendersTieInst`. -/
theorem exBendersTieInst_standingAssumptions :
    HasNonnegAttraction exBendersTieInst ∧
    HasMonotoneAttraction exBendersTieInst ∧
    HasNonnegOmfWeight exBendersTieInst ∧
    HasAntitoneOmfWeight exBendersTieInst ∧
    HasPosWeight exBendersTieInst ∧
    HasPositiveTypes exBendersTieInst := by
  refine ⟨fun i j k t s ↦ ?_, fun i j t s ↦ monotone_fin2 ?_, fun i r ↦ ?_,
    fun i ↦ antitone_fin2 ?_, fun _ _ ↦ zero_lt_one, fun _ ↦ by dsimp; norm_num⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · fin_cases i <;> fin_cases r <;> simp
  · fin_cases i <;> simp <;> norm_num

/-- Installation costs are non-decreasing in facility type on `exBendersTieInst`. -/
theorem exBendersTieInst_hasMonotoneCost : HasMonotoneCost exBendersTieInst :=
  fun j _ ↦ monotone_fin2 (by fin_cases j <;> dsimp <;> norm_num)

/-- Strict positivity and monotonicity of parameters on `exBendersTieInst`: `a_{ijk}^{ts} > 0`,
`λ_{ir} > 0`, `λ_i` strictly decreasing, `c_{jk}^t > 0` strictly increasing in `k`, `T_i^{ts} > 0`,
and `b^t > 0`. -/
theorem exBendersTieInst_strictPos :
    (∀ i j k t s, 0 < exBendersTieInst.attraction i j k t s) ∧
    (∀ i r, 0 < exBendersTieInst.omfWeight i r) ∧
    (∀ i, StrictAnti (exBendersTieInst.omfWeight i)) ∧
    (∀ j k t, 0 < exBendersTieInst.cost j k t) ∧
    (∀ j t, StrictMono (fun k ↦ exBendersTieInst.cost j k t)) ∧
    (∀ i t s, 0 < exBendersTieInst.threshold i t s) ∧
    (∀ t, 0 < exBendersTieInst.budget t) := by
  refine ⟨fun i j k t s ↦ ?_, fun i r ↦ ?_, fun i r₁ r₂ hlt ↦ ?_, fun j k t ↦ ?_,
    fun j t k₁ k₂ hlt ↦ ?_, fun _ _ _ ↦ by dsimp; norm_num, fun _ ↦ by dsimp; norm_num⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases r <;> simp
  · fin_cases i <;> fin_cases r₁ <;> fin_cases r₂ <;> simp at hlt ⊢ <;> norm_num
  · fin_cases j <;> fin_cases k <;> simp
  · (fin_cases j <;> fin_cases k₁ <;> fin_cases k₂ <;> simp at hlt ⊢); norm_num

/-- Reference location vector `x̄` opening `(j = 0, k = 0)` on `exBendersTieInst`. -/
def exBendersTieXBar (j : Fin 2) (k : Fin 2) (_t : Fin 1) : ℝ :=
  if j.val = 0 ∧ k.val = 0 then 1 else 0

/-- Optimal location decision `x*` opening `(j = 0, k = 1)` on `exBendersTieInst`. -/
def exBendersTieOptX (j : Fin 2) (k : Fin 2) (_t : Fin 1) : ℝ :=
  if j.val = 0 ∧ k.val = 1 then 1 else 0

/-- Optimal coverage vector `z* = (1, 1)` achieving objective `2` on `exBendersTieInst`. -/
def exBendersTieOptZ (_i : Fin 2) (_t _s : Fin 1) : ℝ := 1

/-- Location-coverage plan `(x*, z*)` for `exBendersTieInst`. -/
def exBendersTieOptLoc : LocationPlan exBendersTieInst :=
  ⟨exBendersTieOptX, exBendersTieOptZ⟩

/-- Location feasibility of reference vector `exBendersTieXBar`. -/
theorem exBendersTieXBar_isLocationFeasible :
    IsLocationFeasible exBendersTieInst exBendersTieXBar := by
  refine isLocationFeasible_onePeriod rfl (fun j k t ↦ ?_) (fun j t ↦ ?_) (fun t ↦ ?_)
  · exact isBinary_ite _
  · rw [Fin.sum_univ_two]; fin_cases j <;> simp [exBendersTieXBar]
  · rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, exBendersTieXBar]
    norm_num

/-- Location feasibility of `exBendersTieOptX`. -/
theorem exBendersTieOptX_isLocationFeasible :
    IsLocationFeasible exBendersTieInst exBendersTieOptX := by
  refine isLocationFeasible_onePeriod rfl (fun j k t ↦ ?_) (fun j t ↦ ?_) (fun t ↦ ?_)
  · exact isBinary_ite _
  · rw [Fin.sum_univ_two]; fin_cases j <;> simp [exBendersTieOptX]
  · rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, exBendersTieOptX]
    norm_num

/-- Existence and characterization of optimal solutions on `exBendersTieInst`. -/
theorem exBendersTie_isBilevelOptimal :
    ∃ p : BilevelPlan exBendersTieInst,
      IsBilevelOptimal exBendersTieInst p ∧ p.toLocationPlan = exBendersTieOptLoc := by
  obtain ⟨_, _, _, hanti, hwpos, _⟩ := exBendersTieInst_standingAssumptions
  have hcov : ∀ i (t s : Fin 1), exBendersTieInst.threshold i t s * exBendersTieOptZ i t s ≤
      orderedMedian (exBendersTieInst.omfWeight i)
        (fun j ↦ partialAttraction exBendersTieInst exBendersTieOptX i j t s) *
        exBendersTieOptZ i t s := by
    intro i t s
    have ht0 : t = 0 := Subsingleton.elim t 0
    have hs0 : s = 0 := Subsingleton.elim s 0
    subst ht0 hs0
    have ha0 : partialAttraction exBendersTieInst exBendersTieOptX i 0 0 0 =
        if i.val = 0 then 1 else 2 := by
      rw [partialAttraction_apply, Fin.sum_univ_two]
      fin_cases i <;> simp [exBendersTieOptX]
    have ha1 : partialAttraction exBendersTieInst exBendersTieOptX i 1 0 0 = 0 := by
      rw [partialAttraction_apply, Fin.sum_univ_two]
      simp [exBendersTieOptX]
    rw [orderedMedian_fin2_eq, ha0, ha1]
    fin_cases i <;> simp [exBendersTieOptZ]
  obtain ⟨p, hp, hloc⟩ := exists_isBilevelFeasible_of_le_orderedMedian hanti
    exBendersTieOptX_isLocationFeasible (z := exBendersTieOptZ) (fun _ _ _ ↦ isBinary_one) hcov
  refine ⟨p, ⟨hp, fun p' hp' ↦ ?_⟩, hloc⟩
  have hpz : p.z = exBendersTieOptZ := congrArg LocationPlan.z hloc
  rw [hpz, coveringObjective_apply, coveringObjective_apply]
  exact (coveringObjective_le_of_le_one hwpos.hasNonnegWeight
    fun i t s ↦ (hp'.z_binary i t s).le_one).trans_eq
    (by simp [exBendersTieOptZ])

/-- On `exBendersTieInst` with location-feasible reference `x̄ = exBendersTieXBar` and sorting
permutation `τ = id`, optimal single-level plans exist and every optimal single-level plan
satisfies `linearOACutHolds` yet violates `bendersCutSimpHolds`. -/
theorem erratum2_bendersCutSimp_cuts_every_optimum :
    Antitone ((fun j ↦ partialAttraction exBendersTieInst exBendersTieXBar 0 j 0 0) ∘
        Equiv.refl (Fin 2)) ∧
      (∃ q : SingleLevelPlan exBendersTieInst, IsSingleLevelOptimal exBendersTieInst q) ∧
      ∀ q : SingleLevelPlan exBendersTieInst, IsSingleLevelOptimal exBendersTieInst q →
        linearOACutHolds exBendersTieInst 0 0 0 exBendersTieXBar
            (bendersPrimalOpt exBendersTieInst.numTypes
              (fun j k ↦ exBendersTieXBar j k 0) (Equiv.refl (Fin 2)))
            (bendersEtaOpt (exBendersTieInst.omfWeight 0)
              (fun j ↦ partialAttraction exBendersTieInst exBendersTieXBar 0 j 0 0)
              (Equiv.refl (Fin 2)) (fun j k ↦ exBendersTieInst.attraction 0 j k 0 0)
              (fun j k ↦ exBendersTieXBar j k 0))
            q.toLocationPlan ∧
          ¬ bendersCutSimpHolds exBendersTieInst 0 0 0 exBendersTieXBar
              (Equiv.refl (Fin 2)) q.toLocationPlan := by
  obtain ⟨ha, hmono, hlam0, hanti, hwpos, _⟩ := exBendersTieInst_standingAssumptions
  have huBar : ∀ j : Fin 2, partialAttraction exBendersTieInst exBendersTieXBar 0 j 0 0 =
      if j.val = 0 then 1 else 0 := by
    intro j
    rw [partialAttraction_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [exBendersTieXBar]
  have huAnti : Antitone ((fun j ↦ partialAttraction exBendersTieInst exBendersTieXBar 0 j 0 0) ∘
      Equiv.refl (Fin 2)) := by
    refine antitone_fin2 ?_
    rw [Function.comp_apply, Function.comp_apply, Equiv.refl_apply, Equiv.refl_apply,
      huBar 0, huBar 1]
    norm_num
  obtain ⟨q₀, hq₀, -⟩ := (isBilevelOptimal_iff_isSingleLevelOptimal_location ha hlam0 hanti hwpos
    exBendersTieOptLoc).mp exBendersTie_isBilevelOptimal
  refine ⟨huAnti, ⟨q₀, hq₀⟩, fun q hq ↦ ⟨?_, ?_⟩⟩
  · exact linearOACutHolds_of_isSingleLevelFeasible ha hmono hlam0 hanti hq.1
      (fun j k t ↦ exBendersTieXBar_isLocationFeasible.x_binary j k t)
      (fun j t ↦ exBendersTieXBar_isLocationFeasible.sum_type_le j t) 0 0 0 huAnti
  · have hq0obj : coveringObjective exBendersTieInst q₀.z = 2 := by
      obtain ⟨p₀, hp₀, hp₀loc⟩ := exBendersTie_isBilevelOptimal
      have hsame :
          coveringObjective exBendersTieInst q₀.z = coveringObjective exBendersTieInst p₀.z :=
        le_antisymm
          (by
            obtain ⟨p', hp', -, hle⟩ :=
              exists_isBilevelFeasible_ge_of_isSingleLevelFeasible ha hlam0 hanti hq₀.1
            exact (coveringObjective_mono hwpos.hasNonnegWeight hle).trans (hp₀.2 p' hp'))
          (by
            obtain ⟨q', hq', hq'loc⟩ := hp₀.1.exists_isSingleLevelFeasible
            have hqz : q'.z = p₀.z := congrArg LocationPlan.z hq'loc
            exact hqz ▸ hq₀.2 q' hq')
      have hp₀z : p₀.z = exBendersTieOptZ := congrArg LocationPlan.z hp₀loc
      rw [hsame, hp₀z, coveringObjective_apply, Fin.sum_univ_one, Fin.sum_univ_two]
      simp [exBendersTieOptZ]; norm_num
    have hqge : 2 ≤ coveringObjective exBendersTieInst q.z := hq0obj ▸ hq.2 q₀ hq₀.1
    rw [coveringObjective_apply, Fin.sum_univ_one, Fin.sum_univ_two] at hqge
    simp only [Fintype.card_unique, Nat.cast_one, div_one, one_mul, Fin.sum_univ_one] at hqge
    have hzIcc0 := hq.1.z_mem_Icc 0 0 0
    have hzIcc1 := hq.1.z_mem_Icc 1 0 0
    have hqz0 : q.z 0 0 0 = 1 := by linarith [hzIcc0.2, hzIcc1.2]
    have hqz1 : q.z 1 0 0 = 1 := by linarith [hzIcc0.2, hzIcc1.2]
    have hbud := hq.1.locationFeasible.budget_le 0
    rw [cumulCost_def, cumulBudget_def, Finset.sum_filter, Fin.sum_univ_one,
      Finset.sum_filter, Fin.sum_univ_one] at hbud
    simp only [le_rfl, ↓reduceIte, Fin.sum_univ_two, xPrev_def, Fin.val_zero, Fin.val_one,
      Nat.one_ne_zero, lt_self_iff_false, sub_zero] at hbud
    have hxbin := fun j k ↦ hq.1.locationFeasible.x_binary j k 0
    have hx10 : q.x 1 0 0 = 0 := by
      rcases hxbin 1 0 with h0 | h1
      · exact h0
      · exfalso; linarith [(hxbin 0 0).nonneg, (hxbin 0 1).nonneg, (hxbin 1 1).nonneg]
    have hx11 : q.x 1 1 0 = 0 := by
      rcases hxbin 1 1 with h0 | h1
      · exact h0
      · exfalso; linarith [(hxbin 0 0).nonneg, (hxbin 0 1).nonneg, (hxbin 1 0).nonneg]
    have hcov1 := hq.1.covering_le 1 0 0
    have hU1 := hq.1.U_le_orderedMedian ha hlam0 hanti 1 0 0
    simp only [hq.1.u_eq] at hU1
    have hu1_eq : orderedMedian (exBendersTieInst.omfWeight 1)
        (fun j ↦ partialAttraction exBendersTieInst q.x 1 j 0 0) = q.x 0 0 0 + 2 * q.x 0 1 0 := by
      rw [orderedMedian_fin2_eq]
      have ha0 : partialAttraction exBendersTieInst q.x 1 0 0 0 = q.x 0 0 0 + 2 * q.x 0 1 0 := by
        rw [partialAttraction_apply, Fin.sum_univ_two]
        simp
      have ha1 : partialAttraction exBendersTieInst q.x 1 1 0 0 = 0 := by
        rw [partialAttraction_apply, Fin.sum_univ_two]
        simp [hx10, hx11]
      rw [ha0, ha1]
      have hnn : 0 ≤ q.x 0 0 0 + 2 * q.x 0 1 0 := by
        linarith [(hxbin 0 0).nonneg, (hxbin 0 1).nonneg]
      simp [hnn]
    rw [hqz1, mul_one] at hcov1
    have hx01 : q.x 0 1 0 = 1 := by
      rcases hxbin 0 1 with h0 | h1
      · have hx00_le : q.x 0 0 0 ≤ 1 := (hxbin 0 0).le_one
        exfalso; linarith [hcov1, hU1, hu1_eq]
      · exact h1
    have hx0sum := hq.1.locationFeasible.sum_type_le 0 0
    rw [Fin.sum_univ_two] at hx0sum
    have hx00 : q.x 0 0 0 = 0 := by linarith [hx01, (hxbin 0 0).nonneg]
    have hbar0 : barTypeIndex (fun k' ↦ exBendersTieXBar 0 k' 0) = 1 := by
      refine barTypeIndex_eq_succ_of_unique_one (k₀ := 0) (by simp [exBendersTieXBar]) ?_
      intro k hk
      fin_cases k
      · exact absurd rfl hk
      · simp [exBendersTieXBar]
    have hbar1 : barTypeIndex (fun k' ↦ exBendersTieXBar 1 k' 0) = 0 :=
      barTypeIndex_eq_zero_of_forall_zero fun k ↦ by simp [exBendersTieXBar]
    have hr01 : bendersRStar (fun j ↦ partialAttraction exBendersTieInst exBendersTieXBar 0 j 0 0)
        (Equiv.refl (Fin 2)) 1 (Fin.pos (0 : Fin 2)) = 1 := by
      rw [bendersRStar_def]
      refine (Finset.min'_eq_iff _ _ _).mpr ⟨Finset.mem_insert.mpr (Or.inl rfl), fun r hr ↦ ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hflt
      · exact le_rfl
      · have hlt := (Finset.mem_filter.mp hflt).2
        fin_cases r
        · exfalso; simp only [Equiv.refl_apply, huBar] at hlt; norm_num at hlt
        · exact le_rfl
    rw [bendersCutSimpHolds_iff, bendersCutSimpRhs_apply]
    simp only [Fin.sum_univ_two, Finset.sum_filter, hbar0, hbar1,
      SingleLevelPlan.toLocationPlan_z, SingleLevelPlan.toLocationPlan_x,
      hqz0, hx01, hx10, hx11, mul_zero, mul_one,
      Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
      lt_self_iff_false, Nat.lt_add_one]
    rw [hr01]
    simp only [Equiv.refl_symm, Equiv.refl_apply, huBar 0, huBar 1,
      Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
    norm_num

end Discrepancy2Counterexamples

/-! ### 4. Multiperiod, Multi-Scenario Standing-Assumption Witness -/

section MultiperiodWitness

/-- Two-period (`numPeriods = 2`), two-scenario (`S = Fin 2`), two-location, two-type,
two-customer OCMCLP instance exercising multiperiod facility upgrades and all seven standing
assumptions. -/
noncomputable abbrev exMultiperiodInst : OcmclpInstance (Fin 2) (Fin 2) where
  numLocations := 2
  numPeriods := 2
  numTypes := fun _ ↦ 2
  budget := fun _ ↦ 2
  cost := fun _ k _ ↦ if k.val = 0 then 1 else 3
  weight := fun _ _ ↦ 1
  threshold := fun _ _ _ ↦ 3
  attraction := fun i j k _ s ↦
    if j.val = 0 then
      if k.val = 0 then (if i.val = 0 ∧ s.val = 0 then 3 else 2) else 3
    else
      if k.val = 0 then 0 else 1
  omfWeight := fun _ r ↦ if r.val = 0 then 1 else 1 / 2

/-- All seven standing assumptions hold on `exMultiperiodInst`. -/
theorem exMultiperiodInst_standingAssumptions :
    HasNonnegAttraction exMultiperiodInst ∧
    HasMonotoneAttraction exMultiperiodInst ∧
    HasNonnegOmfWeight exMultiperiodInst ∧
    HasAntitoneOmfWeight exMultiperiodInst ∧
    HasPosWeight exMultiperiodInst ∧
    HasPositiveTypes exMultiperiodInst ∧
    HasMonotoneCost exMultiperiodInst := by
  refine ⟨fun i j k _ s ↦ ?_, fun i j _ s ↦ monotone_fin2 ?_, fun _ r ↦ ?_,
    fun _ ↦ antitone_fin2 ?_, fun _ _ ↦ zero_lt_one, fun _ ↦ by dsimp; norm_num,
    fun _ _ ↦ monotone_fin2 (by dsimp; norm_num)⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases s <;> dsimp <;> norm_num
  · fin_cases i <;> fin_cases j <;> fin_cases s <;> dsimp <;> norm_num
  · fin_cases r <;> dsimp <;> norm_num
  · dsimp; norm_num

/-- Optimal location decision `x*` for `exMultiperiodInst`: opens `(j = 0, k = 0)` in period `0`
and upgrades to `(j = 0, k = 1)` in period `1`. -/
def exMultiperiodOptX (j : Fin 2) (k : Fin 2) (t : Fin 2) : ℝ :=
  if j.val = 0 ∧ ((t.val = 0 ∧ k.val = 0) ∨ (t.val = 1 ∧ k.val = 1)) then 1 else 0

/-- Optimal coverage decision `z*` for `exMultiperiodInst`: covers `(i = 0, s = 0)` in period `0`
and all `(i, s)` pairs in period `1`. -/
def exMultiperiodOptZ (i : Fin 2) (t : Fin 2) (s : Fin 2) : ℝ :=
  if t.val = 1 ∨ (i.val = 0 ∧ s.val = 0) then 1 else 0

/-- Optimal first-level plan `(x*, z*)` for `exMultiperiodInst`. -/
def exMultiperiodOptLoc : LocationPlan exMultiperiodInst :=
  ⟨exMultiperiodOptX, exMultiperiodOptZ⟩

/-- Existence and optimality of the multiperiod upgrade plan `exMultiperiodOptLoc` for
`exMultiperiodInst`. -/
theorem exMultiperiod_isBilevelOptimal :
    ∃ p : BilevelPlan exMultiperiodInst,
      IsBilevelOptimal exMultiperiodInst p ∧ p.toLocationPlan = exMultiperiodOptLoc := by
  obtain ⟨ha, _, _, hanti, _, _, _⟩ := exMultiperiodInst_standingAssumptions
  have hx : IsLocationFeasible exMultiperiodInst exMultiperiodOptX := by
    refine ⟨fun t ↦ ?_, fun j t ↦ ?_, fun j t ht ↦ ?_, fun _ _ _ ↦ isBinary_ite _⟩
    · rw [cumulCost_def, cumulBudget_def, Finset.sum_filter, Finset.sum_filter,
        Fin.sum_univ_two, Fin.sum_univ_two]
      (fin_cases t <;> simp [Fin.sum_univ_two, xPrev_def, exMultiperiodOptX]); norm_num
    · rw [Fin.sum_univ_two]
      fin_cases j <;> fin_cases t <;> simp [exMultiperiodOptX]
    · have ht1 : t = 1 := by ext; fin_cases t <;> simp at ht ⊢
      subst ht1
      rw [typeLevelSum_def, typeLevelSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases j <;> simp [exMultiperiodOptX]
  have hcov : ∀ i t s, exMultiperiodInst.threshold i t s * exMultiperiodOptZ i t s ≤
      orderedMedian (exMultiperiodInst.omfWeight i)
        (fun j ↦ partialAttraction exMultiperiodInst exMultiperiodOptX i j t s) *
        exMultiperiodOptZ i t s := by
    intro i t s
    have hu0 : partialAttraction exMultiperiodInst exMultiperiodOptX i 0 t s =
        if t.val = 1 ∨ (i.val = 0 ∧ s.val = 0) then 3 else 2 := by
      rw [partialAttraction_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases t <;> fin_cases s <;> simp [exMultiperiodOptX]
    have hu1 : partialAttraction exMultiperiodInst exMultiperiodOptX i 1 t s = 0 := by
      rw [partialAttraction_apply, Fin.sum_univ_two]
      simp [exMultiperiodOptX]
    rw [orderedMedian_fin2_eq, hu0, hu1]
    fin_cases i <;> fin_cases t <;> fin_cases s <;> simp [exMultiperiodOptZ]
  obtain ⟨p, hp, hloc⟩ := exists_isBilevelFeasible_of_le_orderedMedian hanti hx
    (z := exMultiperiodOptZ) (fun _ _ _ ↦ isBinary_ite _) hcov
  refine ⟨p, ⟨hp, fun p' hp' ↦ ?_⟩, hloc⟩
  have hbud0 := hp'.locationFeasible.budget_le 0
  rw [cumulCost_def, cumulBudget_def, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_two, Fin.sum_univ_two] at hbud0
  simp only [Fin.le_def, Fin.val_zero, Fin.val_one, le_rfl, ↓reduceIte,
    Fin.sum_univ_two, xPrev_def, lt_self_iff_false, sub_zero] at hbud0
  norm_num at hbud0
  have hxbin := fun j k ↦ hp'.locationFeasible.x_binary j k 0
  have hx01 : p'.x 0 1 0 = 0 := by
    rcases hxbin 0 1 with h | h
    · exact h
    · exfalso; linarith [(hxbin 0 0).nonneg, (hxbin 1 0).nonneg, (hxbin 1 1).nonneg]
  have hx11 : p'.x 1 1 0 = 0 := by
    rcases hxbin 1 1 with h | h
    · exact h
    · exfalso; linarith [(hxbin 0 0).nonneg, (hxbin 0 1).nonneg, (hxbin 1 0).nonneg]
  have hz_zero : ∀ i s : Fin 2, ¬ (i = 0 ∧ s = 0) → p'.z i 0 s = 0 := by
    intro i s hne
    have hu0 : partialAttraction exMultiperiodInst p'.x i 0 0 s ≤ 2 := by
      rw [partialAttraction_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases s
      · exact absurd ⟨rfl, rfl⟩ hne
      · simp [hx01]; linarith [(hxbin 0 0).nonneg, (hxbin 0 0).le_one]
      · simp [hx01]; linarith [(hxbin 0 0).nonneg, (hxbin 0 0).le_one]
      · simp [hx01]; linarith [(hxbin 0 0).nonneg, (hxbin 0 0).le_one]
    have hu1 : partialAttraction exMultiperiodInst p'.x i 1 0 s = 0 := by
      rw [partialAttraction_apply, Fin.sum_univ_two]
      simp [hx11]
    have hcov0 := hp'.covering_le i 0 s
    have hU0 := hp'.U_eq_orderedMedian hanti i 0 s
    simp only [hp'.u_eq] at hU0
    rw [hU0, orderedMedian_fin2_eq, hu1] at hcov0
    have hT : exMultiperiodInst.threshold i 0 s = 3 := rfl
    rw [hT] at hcov0
    have hu0_nn : 0 ≤ partialAttraction exMultiperiodInst p'.x i 0 0 s :=
      partialAttraction_nonneg ha hp'.locationFeasible.x_nonneg i 0 0 s
    rcases hp'.z_binary i 0 s with hz0 | hz1
    · exact hz0
    · exfalso
      rw [hz1, mul_one, mul_one] at hcov0
      split_ifs at hcov0 with hcmp <;> linarith
  have hpz : p.z = exMultiperiodOptZ := congrArg LocationPlan.z hloc
  rw [hpz, coveringObjective_apply, coveringObjective_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat, one_mul, exMultiperiodOptZ,
    Fin.val_zero, Fin.val_one, Nat.one_ne_zero, zero_ne_one, and_true, and_false, or_false,
    or_true, ↓reduceIte, hz_zero 0 1 (by decide), hz_zero 1 0 (by decide),
    hz_zero 1 1 (by decide)]
  linarith [(hp'.z_binary 0 0 0).le_one, (hp'.z_binary 0 1 0).le_one,
    (hp'.z_binary 0 1 1).le_one, (hp'.z_binary 1 1 0).le_one, (hp'.z_binary 1 1 1).le_one]

/-- Optimality of `exMultiperiodOptLoc` in the linearized MILP model for `exMultiperiodInst`. -/
theorem exMultiperiod_isMilpOptimal :
    ∃ m : MilpPlan exMultiperiodInst,
      IsMilpOptimal exMultiperiodInst m ∧ m.toLocationPlan = exMultiperiodOptLoc := by
  obtain ⟨ha, hmono, hlam0, hanti, hwpos, _, _⟩ := exMultiperiodInst_standingAssumptions
  exact (isMilpOptimal_iff_isBilevelOptimal_location ha hmono hlam0 hanti hwpos
    exMultiperiodOptLoc).mpr exMultiperiod_isBilevelOptimal

/-- Optimality of `exMultiperiodOptLoc` in the Benders master problem for `exMultiperiodInst`. -/
theorem exMultiperiod_isMasterBendersOptimal :
    IsMasterBendersOptimal exMultiperiodInst exMultiperiodOptLoc := by
  obtain ⟨ha, hmono, hlam0, hanti, hwpos, _, _⟩ := exMultiperiodInst_standingAssumptions
  exact (isMasterBendersOptimal_iff_isBilevelOptimal_location ha hmono hlam0 hanti hwpos
    exMultiperiodOptLoc).mpr exMultiperiod_isBilevelOptimal

/-- Fractional separation witness on `exMultiperiodInst` at site `j₀ = 0`: there exists a
`[0, 1]`-valued array satisfying the aggregated upgrade constraint `typeLevelSum x 0 0 ≤
typeLevelSum x 0 1` while strictly violating the disaggregated tail-sum inequality
`tailTypeSum x 0 1 0 ≤ tailTypeSum x 0 1 1`. -/
theorem exMultiperiod_fractional_upgrade_separating :
    ∃ x : ∀ j : Fin exMultiperiodInst.numLocations,
        Fin (exMultiperiodInst.numTypes j) → Fin exMultiperiodInst.numPeriods → ℝ,
      (∀ j k t, x j k t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j t, ∑ k : Fin (exMultiperiodInst.numTypes j), x j k t ≤ 1) ∧
      typeLevelSum x 0 (0 : Fin 2) ≤ typeLevelSum x 0 (1 : Fin 2) ∧
      tailTypeSum x 0 (1 : Fin 2) (1 : Fin 2) <
        tailTypeSum x 0 (1 : Fin 2) (0 : Fin 2) :=
  exists_fractional_upgrade_separating (inst := exMultiperiodInst) (j₀ := 0) le_rfl le_rfl

end MultiperiodWitness

end Papers.arxiv_2305_15169
