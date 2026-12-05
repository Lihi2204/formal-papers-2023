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

public import Papers.arxiv_2305_15169.BendersSubproblem

import Mathlib.Tactic.Linarith

/-!
# Generalized Benders Decomposition Master Problem and Cuts for OCMCLP

Master problem `\eqref{MasterProblem}` over `(x, z)`, generalized outer-approximation Benders
cuts `\eqref{linearOAcuts}`, and exact analysis of the simplified cut `\eqref{eq:BendersCut}`
for the Cooperative Maximal Covering Location Problem with ordered partial attractions (OCMCLP).

## Main declarations

- **Generalized Benders cuts `\eqref{linearOAcuts}` and Master `\eqref{MasterProblem}`**:
  `Papers.arxiv_2305_15169.linearOACutRhs`,
  `Papers.arxiv_2305_15169.linearOACutHolds`,
  `Papers.arxiv_2305_15169.linearOACutHolds_of_isSingleLevelFeasible`,
  `Papers.arxiv_2305_15169.IsMasterBendersFeasible`,
  `Papers.arxiv_2305_15169.IsMasterBendersOptimal`,
  `Papers.arxiv_2305_15169.isMasterBendersFeasible_iff_exists_isSingleLevelFeasible`,
  `Papers.arxiv_2305_15169.sSup_isMasterBendersFeasible_eq_sSup_isSingleLevelFeasible`,
  `Papers.arxiv_2305_15169.isMasterBendersOptimal_iff_isSingleLevelOptimal_location`,
  `Papers.arxiv_2305_15169.isMasterBendersOptimal_iff_isBilevelOptimal_location`.
- **Simplified Benders cut `\eqref{eq:BendersCut}`**:
  `Papers.arxiv_2305_15169.bendersCutSimpCoeff`,
  `Papers.arxiv_2305_15169.bendersCutSimpRhs`,
  `Papers.arxiv_2305_15169.bendersCutSimpHolds`,
  `Papers.arxiv_2305_15169.bendersEtaOpt_diff_eq`,
  `Papers.arxiv_2305_15169.bendersGammaOpt_antitone`,
  `Papers.arxiv_2305_15169.bendersEtaOpt_le_simpCoeff_of_lt`,
  `Papers.arxiv_2305_15169.bendersCutSimpHolds_of_strict`.

## Source correspondence

Section 5 of `04_arxiv.tex`
(`arXiv:2305.15169`):
- Master problem `(MP)` `\eqref{MasterProblem}` and generalized Benders cuts
  `\eqref{linearOAcuts}`:
  `Papers.arxiv_2305_15169.linearOACutHolds`,
  `Papers.arxiv_2305_15169.IsMasterBendersFeasible`,
  `Papers.arxiv_2305_15169.isMasterBendersOptimal_iff_isSingleLevelOptimal_location`.
- Simplified Benders cut `\eqref{eq:BendersCut}`:
  `Papers.arxiv_2305_15169.bendersEtaOpt_diff_eq`,
  `Papers.arxiv_2305_15169.bendersCutSimpHolds_of_strict`.

## Formalization notes

Section 5 asserts after `\eqref{eq:BendersCut}` that `\eqref{eq:BendersCut}` coincides with
`\eqref{linearOAcuts}` by simplifying
`η^*_{jk} = λ_{r^*_{jk}} a_{jk} - γ^*_{r^*_{jk}} - δ^*_j` to
`λ_{r^*_{jk}} a_{jk} - λ_{τ⁻¹(j)} ū_j`. In general, the exact algebraic identity is
`(λ_{r^*_{jk}} a_{jk} - λ_{τ⁻¹(j)} ū_j) - η^*_{jk} = γ^*_{r^*_{jk}} - γ^*_{τ⁻¹(j)}`
(`Papers.arxiv_2305_15169.bendersEtaOpt_diff_eq`). Under standing nonnegativity and monotonicity
assumptions, `0 ≤ γ^*_{r^*_{jk}} - γ^*_{τ⁻¹(j)}` (making `\eqref{eq:BendersCut}` a valid
relaxation of `\eqref{linearOAcuts}`) holds whenever `ū_j < a_{jk}`
(`Papers.arxiv_2305_15169.bendersEtaOpt_le_simpCoeff_of_lt`), e.g. under strictly increasing
partial attractions in `k` and positive base attraction when site `j` is closed; however, equality
can fail strictly, and when non-decreasing attractions allow ties `a_{jk} = ū_j`, the simplified
cut `\eqref{eq:BendersCut}` can even cut off optimal solutions.
-/

@[expose] public section

namespace Papers.arxiv_2305_15169

open Optimization

/-! ### 1. Generalized Benders cuts `\eqref{linearOAcuts}` and Master `\eqref{MasterProblem}` -/

section MasterAndGeneralizedCuts

/-- Right-hand side of the generalized Benders outer-approximation cut at reference `x̄` using
subproblem primal matrix `σStar` and dual linking multipliers `ηStar`. -/
def linearOACutRhs {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (t : Fin inst.numPeriods) (s : S)
    (xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (σStar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numLocations → ℝ)
    (ηStar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → ℝ)
    (lp : LocationPlan inst) : ℝ :=
  subPrimalObj (inst.omfWeight i) (fun j k ↦ inst.attraction i j k t s) σStar * lp.z i t s +
    ∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j),
      max 0 (ηStar j k * (lp.x j k t - xBar j k t))

theorem linearOACutRhs_def {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (t : Fin inst.numPeriods) (s : S)
    (xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (σStar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numLocations → ℝ)
    (ηStar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → ℝ)
    (lp : LocationPlan inst) :
    linearOACutRhs inst i t s xBar σStar ηStar lp =
      subPrimalObj (inst.omfWeight i) (fun j k ↦ inst.attraction i j k t s) σStar * lp.z i t s +
        ∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j),
          max 0 (ηStar j k * (lp.x j k t - xBar j k t)) := rfl

@[simp, grind =]
theorem linearOACutRhs_apply {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (t : Fin inst.numPeriods) (s : S)
    (xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (σStar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numLocations → ℝ)
    (ηStar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → ℝ)
    (lp : LocationPlan inst) :
    linearOACutRhs inst i t s xBar σStar ηStar lp =
      subPrimalObj (inst.omfWeight i) (fun j k ↦ inst.attraction i j k t s) σStar * lp.z i t s +
        ∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j),
          max 0 (ηStar j k * (lp.x j k t - xBar j k t)) := rfl

/-- Outer-approximation cut `T_i^{ts} z_i^{ts} ≤ linearOACutRhs` evaluated at `lp`. -/
def linearOACutHolds {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (t : Fin inst.numPeriods) (s : S)
    (xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (σStar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numLocations → ℝ)
    (ηStar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → ℝ)
    (lp : LocationPlan inst) : Prop :=
  inst.threshold i t s * lp.z i t s ≤ linearOACutRhs inst i t s xBar σStar ηStar lp

@[simp, grind =]
theorem linearOACutHolds_iff {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (t : Fin inst.numPeriods) (s : S)
    (xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (σStar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numLocations → ℝ)
    (ηStar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → ℝ)
    (lp : LocationPlan inst) :
    linearOACutHolds inst i t s xBar σStar ηStar lp ↔
      inst.threshold i t s * lp.z i t s ≤ linearOACutRhs inst i t s xBar σStar ηStar lp :=
  Iff.rfl

/-- Validity of `linearOACutHolds` at `lp` for any reference `xBar` and any dual-feasible
multipliers `(γStar, δStar, ηStar)` matching `σStar` in objective at `xBar`. -/
theorem linearOACutHolds_of_sub_eq {I S : Type*} {inst : OcmclpInstance I S}
    (i : I) (t : Fin inst.numPeriods) (s : S)
    {xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ}
    {σStar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numLocations → ℝ}
    {γStar δStar : Fin inst.numLocations → ℝ}
    {ηStar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → ℝ}
    (hd : SubDualFeasible (fun j k ↦ inst.attraction i j k t s) (inst.omfWeight i)
      γStar δStar ηStar)
    (heq : subPrimalObj (inst.omfWeight i) (fun j k ↦ inst.attraction i j k t s) σStar =
      subDualObj (fun j k ↦ xBar j k t) γStar δStar ηStar)
    {lp : LocationPlan inst} (hxbin : ∀ j k, IsBinary (lp.x j k t))
    (hxsum : ∀ j, ∑ k : Fin (inst.numTypes j), lp.x j k t ≤ 1)
    (hzIcc : lp.z i t s ∈ Set.Icc (0 : ℝ) 1)
    (hcov : inst.threshold i t s * lp.z i t s ≤
      orderedMedian (inst.omfWeight i) (fun j ↦ partialAttraction inst lp.x i j t s) *
        lp.z i t s) :
    linearOACutHolds inst i t s xBar σStar ηStar lp := by
  let u : Fin inst.numLocations → ℝ := fun j ↦ partialAttraction inst lp.x i j t s
  let τ : Equiv.Perm (Fin inst.numLocations) := Tuple.sortDesc u
  let σ := bendersPrimalOpt inst.numTypes (fun j k ↦ lp.x j k t) τ
  have hp : SubPrimalFeasible inst.numTypes (fun j k ↦ lp.x j k t) σ :=
    subPrimalFeasible_bendersPrimalOpt hxbin hxsum τ
  have hprimal_eq : subPrimalObj (inst.omfWeight i) (fun j k ↦ inst.attraction i j k t s) σ =
      orderedMedian (inst.omfWeight i) u := by
    rw [subPrimalObj_bendersPrimalOpt (inst.omfWeight i) u hxbin hxsum
      (fun j ↦ partialAttraction_apply inst lp.x i j t s) τ]
    exact (orderedMedian_eq_sum_comp_perm (fun r₁ r₂ hr ↦ by
      simpa [TauCeti.decSort_eq_comp_sortDesc] using TauCeti.decSort_antitone u hr)).symm
  have hweak := sub_weak_duality hp hd
  have hU_bound : orderedMedian (inst.omfWeight i) u ≤
      subPrimalObj (inst.omfWeight i) (fun j k ↦ inst.attraction i j k t s) σStar +
        ∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j),
          ηStar j k * (lp.x j k t - xBar j k t) := by
    rw [← hprimal_eq, heq]
    simp only [subDualObj_apply] at hweak ⊢
    have hdiff :
        (∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j), lp.x j k t * ηStar j k) =
        (∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j), xBar j k t * ηStar j k) +
          ∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j),
            ηStar j k * (lp.x j k t - xBar j k t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hlin_z : (∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j),
        ηStar j k * (lp.x j k t - xBar j k t)) * lp.z i t s ≤
      ∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j),
        max 0 (ηStar j k * (lp.x j k t - xBar j k t)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc (ηStar j k * (lp.x j k t - xBar j k t)) * lp.z i t s
        ≤ max 0 (ηStar j k * (lp.x j k t - xBar j k t)) * lp.z i t s :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hzIcc.1
      _ ≤ max 0 (ηStar j k * (lp.x j k t - xBar j k t)) * 1 :=
          mul_le_mul_of_nonneg_left hzIcc.2 (le_max_left _ _)
      _ = max 0 (ηStar j k * (lp.x j k t - xBar j k t)) := mul_one _
  rw [linearOACutHolds_iff, linearOACutRhs_apply]
  calc inst.threshold i t s * lp.z i t s
      ≤ orderedMedian (inst.omfWeight i) u * lp.z i t s := hcov
    _ ≤ (subPrimalObj (inst.omfWeight i) (fun j k ↦ inst.attraction i j k t s) σStar +
          ∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j),
            ηStar j k * (lp.x j k t - xBar j k t)) * lp.z i t s :=
        mul_le_mul_of_nonneg_right hU_bound hzIcc.1
    _ = subPrimalObj (inst.omfWeight i) (fun j k ↦ inst.attraction i j k t s) σStar * lp.z i t s +
          (∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j),
            ηStar j k * (lp.x j k t - xBar j k t)) * lp.z i t s := by ring
    _ ≤ _ := add_le_add_right hlin_z _

/-- For nonnegative monotone attractions and nonnegative antitone OMf weights, single-level
feasible plans satisfy every generalized cut from binary `x̄` (`∑ ≤ 1`) and antitone `τ`. -/
theorem linearOACutHolds_of_isSingleLevelFeasible {I S : Type*} {inst : OcmclpInstance I S}
    (ha : HasNonnegAttraction inst) (hamono : HasMonotoneAttraction inst)
    (hlam0 : HasNonnegOmfWeight inst) (hanti : HasAntitoneOmfWeight inst)
    {q : SingleLevelPlan inst} (hq : IsSingleLevelFeasible inst q)
    {xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ}
    (hxBar_bin : ∀ j k t, IsBinary (xBar j k t))
    (hxBar_sum : ∀ j t, ∑ k : Fin (inst.numTypes j), xBar j k t ≤ 1)
    (i : I) (t : Fin inst.numPeriods) (s : S)
    {τ : Equiv.Perm (Fin inst.numLocations)}
    (huAnti : Antitone ((fun j ↦ partialAttraction inst xBar i j t s) ∘ τ)) :
    linearOACutHolds inst i t s xBar
      (bendersPrimalOpt inst.numTypes (fun j k ↦ xBar j k t) τ)
      (bendersEtaOpt (inst.omfWeight i) (fun j ↦ partialAttraction inst xBar i j t s) τ
        (fun j k ↦ inst.attraction i j k t s) (fun j k ↦ xBar j k t))
      q.toLocationPlan := by
  let uBar : Fin inst.numLocations → ℝ := fun j ↦ partialAttraction inst xBar i j t s
  have hd : SubDualFeasible (fun j k ↦ inst.attraction i j k t s) (inst.omfWeight i)
      (bendersGammaOpt (inst.omfWeight i) uBar τ)
      (bendersDeltaOpt (inst.omfWeight i) uBar τ)
      (bendersEtaOpt (inst.omfWeight i) uBar τ
        (fun j k ↦ inst.attraction i j k t s) (fun j k ↦ xBar j k t)) :=
    subDualFeasible_bendersDualOpt (fun j k ↦ ha i j k t s) (fun j ↦ hamono i j t s)
      (hlam0 i) (hanti i) (fun j k ↦ hxBar_bin j k t) (fun j ↦ hxBar_sum j t)
      (fun j ↦ partialAttraction_apply inst xBar i j t s) huAnti
  have heq : subPrimalObj (inst.omfWeight i) (fun j k ↦ inst.attraction i j k t s)
        (bendersPrimalOpt inst.numTypes (fun j k ↦ xBar j k t) τ) =
      subDualObj (fun j k ↦ xBar j k t)
        (bendersGammaOpt (inst.omfWeight i) uBar τ)
        (bendersDeltaOpt (inst.omfWeight i) uBar τ)
        (bendersEtaOpt (inst.omfWeight i) uBar τ
          (fun j k ↦ inst.attraction i j k t s) (fun j k ↦ xBar j k t)) :=
    subPrimalObj_eq_subDualObj_bendersOpt (inst.omfWeight i) uBar
      (fun j k ↦ hxBar_bin j k t) (fun j ↦ hxBar_sum j t)
      (fun j ↦ partialAttraction_apply inst xBar i j t s) τ
  have hcov : inst.threshold i t s * q.z i t s ≤
      orderedMedian (inst.omfWeight i) (fun j ↦ partialAttraction inst q.x i j t s) *
        q.z i t s := by
    have hU := hq.U_le_orderedMedian ha hlam0 hanti i t s
    have hU' : q.U i t s ≤
        orderedMedian (inst.omfWeight i) (fun j ↦ partialAttraction inst q.x i j t s) := by
      simpa [hq.u_eq] using hU
    exact (hq.covering_le i t s).trans (mul_le_mul_of_nonneg_right hU' (hq.z_mem_Icc i t s).1)
  exact linearOACutHolds_of_sub_eq i t s hd heq
    (fun j k ↦ hq.locationFeasible.x_binary j k t)
    (fun j ↦ hq.locationFeasible.sum_type_le j t) (hq.z_mem_Icc i t s) hcov

/-- Master-problem feasibility over `(x, z)`: `IsLocationFeasible`, `z ∈ [0, 1]`, and
`linearOACutHolds` over all location-feasible references `x̄`. -/
def IsMasterBendersFeasible {I S : Type*} (inst : OcmclpInstance I S)
    (lp : LocationPlan inst) : Prop :=
  IsLocationFeasible inst lp.x ∧
  (∀ i t s, lp.z i t s ∈ Set.Icc (0 : ℝ) 1) ∧
  ∀ xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ,
    IsLocationFeasible inst xBar → ∀ i t s,
      let uBar : Fin inst.numLocations → ℝ := fun j ↦ partialAttraction inst xBar i j t s
      let τ : Equiv.Perm (Fin inst.numLocations) := Tuple.sortDesc uBar
      linearOACutHolds inst i t s xBar
        (bendersPrimalOpt inst.numTypes (fun j k ↦ xBar j k t) τ)
        (bendersEtaOpt (inst.omfWeight i) uBar τ
          (fun j k ↦ inst.attraction i j k t s) (fun j k ↦ xBar j k t)) lp

theorem isMasterBendersFeasible_def {I S : Type*} (inst : OcmclpInstance I S)
    (lp : LocationPlan inst) :
    IsMasterBendersFeasible inst lp =
      (IsLocationFeasible inst lp.x ∧
       (∀ i t s, lp.z i t s ∈ Set.Icc (0 : ℝ) 1) ∧
       ∀ xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ,
         IsLocationFeasible inst xBar → ∀ i t s,
           let uBar : Fin inst.numLocations → ℝ := fun j ↦ partialAttraction inst xBar i j t s
           let τ : Equiv.Perm (Fin inst.numLocations) := Tuple.sortDesc uBar
           linearOACutHolds inst i t s xBar
             (bendersPrimalOpt inst.numTypes (fun j k ↦ xBar j k t) τ)
             (bendersEtaOpt (inst.omfWeight i) uBar τ
               (fun j k ↦ inst.attraction i j k t s) (fun j k ↦ xBar j k t)) lp) := rfl

/-- Master-problem optimality maximizing `coveringObjective` over `IsMasterBendersFeasible`. -/
def IsMasterBendersOptimal {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (lp : LocationPlan inst) : Prop :=
  IsMasterBendersFeasible inst lp ∧
    ∀ lp' : LocationPlan inst, IsMasterBendersFeasible inst lp' →
      coveringObjective inst lp'.z ≤ coveringObjective inst lp.z

theorem isMasterBendersOptimal_def {I S : Type*} [Fintype I] [Fintype S]
    (inst : OcmclpInstance I S) (lp : LocationPlan inst) :
    IsMasterBendersOptimal inst lp =
      (IsMasterBendersFeasible inst lp ∧
        ∀ lp' : LocationPlan inst, IsMasterBendersFeasible inst lp' →
          coveringObjective inst lp'.z ≤ coveringObjective inst lp.z) := rfl

/-- Under nonnegative monotone attractions and nonnegative antitone OMf weights, `lp = (x, z)`
is feasible for the Benders master problem iff it extends to a single-level feasible plan. -/
theorem isMasterBendersFeasible_iff_exists_isSingleLevelFeasible {I S : Type*}
    {inst : OcmclpInstance I S} (ha : HasNonnegAttraction inst)
    (hamono : HasMonotoneAttraction inst) (hlam0 : HasNonnegOmfWeight inst)
    (hanti : HasAntitoneOmfWeight inst) (lp : LocationPlan inst) :
    IsMasterBendersFeasible inst lp ↔
      ∃ q : SingleLevelPlan inst, IsSingleLevelFeasible inst q ∧ q.toLocationPlan = lp := by
  constructor
  · rintro ⟨hx, hzIcc, hcuts⟩
    have hcov : ∀ i t s, inst.threshold i t s * lp.z i t s ≤
        orderedMedian (inst.omfWeight i) (fun j ↦ partialAttraction inst lp.x i j t s) *
          lp.z i t s := by
      intro i t s
      have hcut := hcuts lp.x hx i t s
      dsimp only at hcut
      rw [linearOACutHolds_iff, linearOACutRhs_apply] at hcut
      have hzero : (∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j),
          max 0 (bendersEtaOpt (inst.omfWeight i) (fun j' ↦ partialAttraction inst lp.x i j' t s)
            (Tuple.sortDesc (fun j' ↦ partialAttraction inst lp.x i j' t s))
            (fun j' k' ↦ inst.attraction i j' k' t s) (fun j' k' ↦ lp.x j' k' t) j k *
            (lp.x j k t - lp.x j k t))) = 0 := by
        simp
      have hval : subPrimalObj (inst.omfWeight i) (fun j k ↦ inst.attraction i j k t s)
            (bendersPrimalOpt inst.numTypes (fun j k ↦ lp.x j k t)
              (Tuple.sortDesc (fun j' ↦ partialAttraction inst lp.x i j' t s))) =
          orderedMedian (inst.omfWeight i) (fun j ↦ partialAttraction inst lp.x i j t s) := by
        let u : Fin inst.numLocations → ℝ := fun j ↦ partialAttraction inst lp.x i j t s
        rw [subPrimalObj_bendersPrimalOpt (inst.omfWeight i) u
          (fun j k ↦ hx.x_binary j k t) (fun j ↦ hx.sum_type_le j t)
          (fun j ↦ partialAttraction_apply inst lp.x i j t s) (Tuple.sortDesc u)]
        exact (orderedMedian_eq_sum_comp_perm (fun r₁ r₂ hr ↦ by
          simpa [TauCeti.decSort_eq_comp_sortDesc] using TauCeti.decSort_antitone u hr)).symm
      rw [hzero, add_zero, hval] at hcut
      exact hcut
    refine ⟨⟨lp.x, lp.z, fun i j t s ↦ partialAttraction inst lp.x i j t s,
        fun i t s ↦ orderedMedian (inst.omfWeight i) (fun j ↦ partialAttraction inst lp.x i j t s),
        fun i t s ↦ sortDescAssignment (fun j ↦ partialAttraction inst lp.x i j t s)⟩,
      ⟨hx, fun _ _ _ _ ↦ rfl, hcov, fun _ _ _ ↦ (assignmentWeightedSum_sortDescAssignment _ _).symm,
        fun _ _ _ ↦ (isOrderedAssignment_sortDescAssignment
          _).isBinaryAssignment.isSubstochasticAssignment,
        hzIcc⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨hq.locationFeasible, hq.z_mem_Icc, fun xBar hxBar i t s ↦ ?_⟩
    exact linearOACutHolds_of_isSingleLevelFeasible ha hamono hlam0 hanti hq
      (fun j k t' ↦ hxBar.x_binary j k t') (fun j t' ↦ hxBar.sum_type_le j t') i t s
      (fun r₁ r₂ hr ↦ by
        simpa [TauCeti.decSort_eq_comp_sortDesc] using
          TauCeti.decSort_antitone (fun j ↦ partialAttraction inst xBar i j t s) hr)

/-- Under nonnegative monotone attractions and nonnegative antitone OMf weights, the Benders
master problem and single-level MINLP share the same optimal objective supremum. -/
theorem sSup_isMasterBendersFeasible_eq_sSup_isSingleLevelFeasible {I S : Type*} [Fintype I]
    [Fintype S] {inst : OcmclpInstance I S} (ha : HasNonnegAttraction inst)
    (hamono : HasMonotoneAttraction inst) (hlam0 : HasNonnegOmfWeight inst)
    (hanti : HasAntitoneOmfWeight inst) :
    sSup ((fun lp : LocationPlan inst ↦ coveringObjective inst lp.z) ''
        {lp | IsMasterBendersFeasible inst lp}) =
      sSup ((fun q : SingleLevelPlan inst ↦ coveringObjective inst q.z) ''
        {q | IsSingleLevelFeasible inst q}) := by
  have heq : (fun lp : LocationPlan inst ↦ coveringObjective inst lp.z) ''
        {lp | IsMasterBendersFeasible inst lp} =
      (fun q : SingleLevelPlan inst ↦ coveringObjective inst q.z) ''
        {q | IsSingleLevelFeasible inst q} := by
    refine Set.ext fun y ↦ ⟨?_, ?_⟩
    · rintro ⟨lp, hlp, rfl⟩
      obtain ⟨q, hq, hloc⟩ :=
        (isMasterBendersFeasible_iff_exists_isSingleLevelFeasible ha hamono hlam0 hanti lp).mp hlp
      have hqz : q.z = lp.z := congrArg LocationPlan.z hloc
      exact ⟨q, hq, congrArg (coveringObjective inst) hqz⟩
    · rintro ⟨q, hq, rfl⟩
      have hm : IsMasterBendersFeasible inst q.toLocationPlan :=
        (isMasterBendersFeasible_iff_exists_isSingleLevelFeasible ha hamono hlam0 hanti
          q.toLocationPlan).mpr ⟨q, hq, rfl⟩
      exact ⟨q.toLocationPlan, hm, rfl⟩
  rw [heq]

/-- Under nonnegative monotone attractions and nonnegative antitone OMf weights, `lp = (x, z)`
is optimal for the Benders master problem iff it extends to an optimal single-level MINLP plan. -/
theorem isMasterBendersOptimal_iff_isSingleLevelOptimal_location {I S : Type*} [Fintype I]
    [Fintype S] {inst : OcmclpInstance I S} (ha : HasNonnegAttraction inst)
    (hamono : HasMonotoneAttraction inst) (hlam0 : HasNonnegOmfWeight inst)
    (hanti : HasAntitoneOmfWeight inst) (lp : LocationPlan inst) :
    IsMasterBendersOptimal inst lp ↔
      ∃ q : SingleLevelPlan inst, IsSingleLevelOptimal inst q ∧ q.toLocationPlan = lp := by
  constructor
  · rintro ⟨hlp, hmax⟩
    obtain ⟨q, hq, hloc⟩ :=
      (isMasterBendersFeasible_iff_exists_isSingleLevelFeasible ha hamono hlam0 hanti lp).mp hlp
    refine ⟨q, ⟨hq, fun q' hq' ↦ ?_⟩, hloc⟩
    have hq'm : IsMasterBendersFeasible inst q'.toLocationPlan :=
      (isMasterBendersFeasible_iff_exists_isSingleLevelFeasible ha hamono hlam0 hanti
        q'.toLocationPlan).mpr ⟨q', hq', rfl⟩
    have hqz : q.z = lp.z := congrArg LocationPlan.z hloc
    rw [hqz]
    exact hmax q'.toLocationPlan hq'm
  · rintro ⟨q, ⟨hq, hmax⟩, hloc⟩
    have hlp : IsMasterBendersFeasible inst lp :=
      (isMasterBendersFeasible_iff_exists_isSingleLevelFeasible ha hamono hlam0 hanti lp).mpr
        ⟨q, hq, hloc⟩
    refine ⟨hlp, fun lp' hlp' ↦ ?_⟩
    obtain ⟨q', hq', hq'loc⟩ :=
      (isMasterBendersFeasible_iff_exists_isSingleLevelFeasible ha hamono hlam0 hanti lp').mp hlp'
    have hqz : q.z = lp.z := congrArg LocationPlan.z hloc
    have hq'z : q'.z = lp'.z := congrArg LocationPlan.z hq'loc
    rw [← hqz, ← hq'z]
    exact hmax q' hq'

/-- For nonnegative monotone attractions, nonnegative antitone OMf weights, positive weights,
and `[Nonempty S]`, `lp` is master-optimal iff it extends to a bilevel-optimal plan. -/
theorem isMasterBendersOptimal_iff_isBilevelOptimal_location {I S : Type*} [Fintype I]
    [Fintype S] [Nonempty S] {inst : OcmclpInstance I S} (ha : HasNonnegAttraction inst)
    (hamono : HasMonotoneAttraction inst) (hlam0 : HasNonnegOmfWeight inst)
    (hanti : HasAntitoneOmfWeight inst) (hwpos : HasPosWeight inst) (lp : LocationPlan inst) :
    IsMasterBendersOptimal inst lp ↔
      ∃ p : BilevelPlan inst, IsBilevelOptimal inst p ∧ p.toLocationPlan = lp :=
  (isMasterBendersOptimal_iff_isSingleLevelOptimal_location ha hamono hlam0 hanti lp).trans
    (isBilevelOptimal_iff_isSingleLevelOptimal_location ha hlam0 hanti hwpos lp).symm

end MasterAndGeneralizedCuts

/-! ### 2. Simplified Benders cut `\eqref{eq:BendersCut}` -/

section SimplifiedBendersCut

/-- Simplified upgrade coefficient `0` for `k.val + 1 ≤ barTypeIndex (x j)` and
`lam (bendersRStar uBar τ (a j k) _) * a j k - lam (τ.symm j) * uBar j` above it. -/
noncomputable def bendersCutSimpCoeff {n : ℕ} {m : Fin n → ℕ} (lam uBar : Fin n → ℝ)
    (τ : Equiv.Perm (Fin n)) (a x : ∀ j : Fin n, Fin (m j) → ℝ)
    (j : Fin n) (k : Fin (m j)) : ℝ :=
  if k.val + 1 ≤ barTypeIndex (x j) then 0
  else lam (bendersRStar uBar τ (a j k) (Fin.pos j)) * a j k - lam (τ.symm j) * uBar j

theorem bendersCutSimpCoeff_def {n : ℕ} {m : Fin n → ℕ} (lam uBar : Fin n → ℝ)
    (τ : Equiv.Perm (Fin n)) (a x : ∀ j : Fin n, Fin (m j) → ℝ)
    (j : Fin n) (k : Fin (m j)) :
    bendersCutSimpCoeff lam uBar τ a x j k =
      if k.val + 1 ≤ barTypeIndex (x j) then 0
      else lam (bendersRStar uBar τ (a j k) (Fin.pos j)) * a j k - lam (τ.symm j) * uBar j :=
  rfl

@[simp, grind =]
theorem bendersCutSimpCoeff_apply {n : ℕ} {m : Fin n → ℕ} (lam uBar : Fin n → ℝ)
    (τ : Equiv.Perm (Fin n)) (a x : ∀ j : Fin n, Fin (m j) → ℝ)
    (j : Fin n) (k : Fin (m j)) :
    bendersCutSimpCoeff lam uBar τ a x j k =
      if k.val + 1 ≤ barTypeIndex (x j) then 0
      else lam (bendersRStar uBar τ (a j k) (Fin.pos j)) * a j k - lam (τ.symm j) * uBar j :=
  rfl

/-- Right-hand side of the simplified outer-approximation cut at reference `x̄` and `τ`. -/
noncomputable def bendersCutSimpRhs {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (t : Fin inst.numPeriods) (s : S)
    (xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (τ : Equiv.Perm (Fin inst.numLocations)) (lp : LocationPlan inst) : ℝ :=
  let uBar : Fin inst.numLocations → ℝ := fun j ↦ partialAttraction inst xBar i j t s
  (∑ j : Fin inst.numLocations, inst.omfWeight i (τ.symm j) * uBar j) * lp.z i t s +
    ∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j) with
      barTypeIndex (fun k' ↦ xBar j k' t) < k.val + 1,
      (inst.omfWeight i (bendersRStar uBar τ (inst.attraction i j k t s) (Fin.pos j)) *
          inst.attraction i j k t s -
        inst.omfWeight i (τ.symm j) * uBar j) * lp.x j k t

theorem bendersCutSimpRhs_def {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (t : Fin inst.numPeriods) (s : S)
    (xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (τ : Equiv.Perm (Fin inst.numLocations)) (lp : LocationPlan inst) :
    bendersCutSimpRhs inst i t s xBar τ lp =
      (∑ j : Fin inst.numLocations,
        inst.omfWeight i (τ.symm j) * partialAttraction inst xBar i j t s) * lp.z i t s +
        ∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j) with
          barTypeIndex (fun k' ↦ xBar j k' t) < k.val + 1,
          (inst.omfWeight i (bendersRStar (fun j' ↦ partialAttraction inst xBar i j' t s) τ
              (inst.attraction i j k t s) (Fin.pos j)) *
              inst.attraction i j k t s -
            inst.omfWeight i (τ.symm j) * partialAttraction inst xBar i j t s) * lp.x j k t :=
  rfl

@[simp, grind =]
theorem bendersCutSimpRhs_apply {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (t : Fin inst.numPeriods) (s : S)
    (xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (τ : Equiv.Perm (Fin inst.numLocations)) (lp : LocationPlan inst) :
    bendersCutSimpRhs inst i t s xBar τ lp =
      (∑ j : Fin inst.numLocations,
        inst.omfWeight i (τ.symm j) * partialAttraction inst xBar i j t s) * lp.z i t s +
        ∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j) with
          barTypeIndex (fun k' ↦ xBar j k' t) < k.val + 1,
          (inst.omfWeight i (bendersRStar (fun j' ↦ partialAttraction inst xBar i j' t s) τ
              (inst.attraction i j k t s) (Fin.pos j)) *
              inst.attraction i j k t s -
            inst.omfWeight i (τ.symm j) * partialAttraction inst xBar i j t s) * lp.x j k t :=
  rfl

/-- Simplified outer-approximation cut `T_i^{ts} z_i^{ts} ≤ bendersCutSimpRhs` at `lp`. -/
def bendersCutSimpHolds {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (t : Fin inst.numPeriods) (s : S)
    (xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (τ : Equiv.Perm (Fin inst.numLocations)) (lp : LocationPlan inst) : Prop :=
  inst.threshold i t s * lp.z i t s ≤ bendersCutSimpRhs inst i t s xBar τ lp

theorem bendersCutSimpHolds_def {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (t : Fin inst.numPeriods) (s : S)
    (xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (τ : Equiv.Perm (Fin inst.numLocations)) (lp : LocationPlan inst) :
    bendersCutSimpHolds inst i t s xBar τ lp =
      (inst.threshold i t s * lp.z i t s ≤ bendersCutSimpRhs inst i t s xBar τ lp) := rfl

@[simp, grind =]
theorem bendersCutSimpHolds_iff {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (t : Fin inst.numPeriods) (s : S)
    (xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (τ : Equiv.Perm (Fin inst.numLocations)) (lp : LocationPlan inst) :
    bendersCutSimpHolds inst i t s xBar τ lp ↔
      inst.threshold i t s * lp.z i t s ≤ bendersCutSimpRhs inst i t s xBar τ lp := Iff.rfl

/-- Re-indexing `∑ j, lam (τ⁻¹ j) * uBar j = ∑ r, lam r * uBar (τ r)`. -/
theorem sum_lam_symm_mul_uBar_eq {n : ℕ} (lam uBar : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    (∑ j : Fin n, lam (τ.symm j) * uBar j) = ∑ r : Fin n, lam r * uBar (τ r) := by
  refine (Equiv.sum_comp τ (fun j ↦ lam (τ.symm j) * uBar j)).symm.trans ?_
  exact Finset.sum_congr rfl fun r _ ↦ by simp

/-- For `barTypeIndex (x j) < k.val + 1`, `bendersCutSimpCoeff - bendersEtaOpt` equals
`bendersGammaOpt lam uBar τ rStar - bendersGammaOpt lam uBar τ (τ.symm j)`. -/
theorem bendersEtaOpt_diff_eq {n : ℕ} {m : Fin n → ℕ} (lam uBar : Fin n → ℝ)
    (τ : Equiv.Perm (Fin n)) (a x : ∀ j : Fin n, Fin (m j) → ℝ)
    {j : Fin n} {k : Fin (m j)} (hk : barTypeIndex (x j) < k.val + 1) :
    bendersCutSimpCoeff lam uBar τ a x j k - bendersEtaOpt lam uBar τ a x j k =
      bendersGammaOpt lam uBar τ (bendersRStar uBar τ (a j k) (Fin.pos j)) -
        bendersGammaOpt lam uBar τ (τ.symm j) := by
  have hnot : ¬ k.val + 1 ≤ barTypeIndex (x j) := not_le_of_gt hk
  have hdiag : bendersGammaOpt lam uBar τ (τ.symm j) + bendersDeltaOpt lam uBar τ j =
      lam (τ.symm j) * uBar j := by
    simpa using bendersGammaOpt_add_bendersDeltaOpt lam uBar τ (τ.symm j)
  rw [bendersCutSimpCoeff_def, bendersEtaOpt_def]
  simp only [hnot, ↓reduceIte]
  linarith

/-- Whenever `ū_j < a_{jk}`, the threshold rank satisfies `r*_{jk} ≤ τ⁻¹(j)`. -/
theorem bendersRStar_le_symm_of_lt {n : ℕ} {uBar : Fin n → ℝ} {τ : Equiv.Perm (Fin n)}
    {a_jk : ℝ} {j : Fin n} (hlt : uBar j < a_jk) :
    bendersRStar uBar τ a_jk (Fin.pos j) ≤ τ.symm j := by
  rw [bendersRStar_def]
  refine Finset.min'_le _ _ ?_
  refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
  simpa using hlt

/-- When `lam` is antitone, `uBar` is nonnegative, and `uBar j < a j k`, `bendersEtaOpt` is
bounded above by `bendersCutSimpCoeff`. -/
theorem bendersEtaOpt_le_simpCoeff_of_lt {n : ℕ} {m : Fin n → ℕ} {lam uBar : Fin n → ℝ}
    (hanti : Antitone lam) (hu0 : ∀ j', 0 ≤ uBar j')
    (τ : Equiv.Perm (Fin n)) (a x : ∀ j' : Fin n, Fin (m j') → ℝ)
    {j : Fin n} {k : Fin (m j)} (hlt : uBar j < a j k) :
    bendersEtaOpt lam uBar τ a x j k ≤ bendersCutSimpCoeff lam uBar τ a x j k := by
  by_cases hk : k.val + 1 ≤ barTypeIndex (x j)
  · simp [bendersEtaOpt_def, hk]
  · have hdiff := bendersEtaOpt_diff_eq lam uBar τ a x (lt_of_not_ge hk)
    have hrle := bendersRStar_le_symm_of_lt (τ := τ) hlt
    have hg_ge : bendersGammaOpt lam uBar τ (τ.symm j) ≤
        bendersGammaOpt lam uBar τ (bendersRStar uBar τ (a j k) (Fin.pos j)) :=
      bendersGammaOpt_antitone hanti hu0 τ hrle
    linarith

/-- For nonnegative monotone attractions, nonnegative antitone OMf weights, antitone `τ`,
`ū_j < a_{ijk}^{ts}` above `k̄_j`, and `0 ≤ lp.x`, `linearOACutRhs ≤ bendersCutSimpRhs`. -/
theorem linearOACutRhs_le_bendersCutSimpRhs_of_strict {I S : Type*} {inst : OcmclpInstance I S}
    (ha : HasNonnegAttraction inst) (hamono : HasMonotoneAttraction inst)
    (hlam0 : HasNonnegOmfWeight inst) (hanti : HasAntitoneOmfWeight inst)
    (i : I) (t : Fin inst.numPeriods) (s : S)
    {xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ}
    (hxBar_bin : ∀ j k t', IsBinary (xBar j k t'))
    (hxBar_sum : ∀ j t', ∑ k : Fin (inst.numTypes j), xBar j k t' ≤ 1)
    {τ : Equiv.Perm (Fin inst.numLocations)}
    (huAnti : Antitone ((fun j ↦ partialAttraction inst xBar i j t s) ∘ τ))
    (hstrict : ∀ j (k : Fin (inst.numTypes j)),
      barTypeIndex (fun k' ↦ xBar j k' t) < k.val + 1 →
      partialAttraction inst xBar i j t s < inst.attraction i j k t s)
    {lp : LocationPlan inst} (hx0 : ∀ j k, 0 ≤ lp.x j k t) :
    linearOACutRhs inst i t s xBar
        (bendersPrimalOpt inst.numTypes (fun j k ↦ xBar j k t) τ)
        (bendersEtaOpt (inst.omfWeight i) (fun j ↦ partialAttraction inst xBar i j t s) τ
          (fun j k ↦ inst.attraction i j k t s) (fun j k ↦ xBar j k t)) lp ≤
      bendersCutSimpRhs inst i t s xBar τ lp := by
  let uBar : Fin inst.numLocations → ℝ := fun j ↦ partialAttraction inst xBar i j t s
  have hu0 : ∀ j, 0 ≤ uBar j := fun j ↦
    partialAttraction_nonneg ha (fun j' k' t' ↦ (hxBar_bin j' k' t').nonneg) i j t s
  have hprimal : subPrimalObj (inst.omfWeight i) (fun j k ↦ inst.attraction i j k t s)
        (bendersPrimalOpt inst.numTypes (fun j k ↦ xBar j k t) τ) =
      ∑ j : Fin inst.numLocations, inst.omfWeight i (τ.symm j) * uBar j := by
    rw [subPrimalObj_bendersPrimalOpt (inst.omfWeight i) uBar
      (fun j k ↦ hxBar_bin j k t) (fun j ↦ hxBar_sum j t)
      (fun j ↦ partialAttraction_apply inst xBar i j t s) τ,
      ← sum_lam_symm_mul_uBar_eq]
  rw [linearOACutRhs_apply, bendersCutSimpRhs_def, hprimal]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
  have hsplit : (∑ k : Fin (inst.numTypes j),
      max 0 (bendersEtaOpt (inst.omfWeight i) uBar τ
        (fun j' k' ↦ inst.attraction i j' k' t s) (fun j' k' ↦ xBar j' k' t) j k *
        (lp.x j k t - xBar j k t))) =
      ∑ k : Fin (inst.numTypes j) with barTypeIndex (fun k' ↦ xBar j k' t) < k.val + 1,
        bendersEtaOpt (inst.omfWeight i) uBar τ
          (fun j' k' ↦ inst.attraction i j' k' t s) (fun j' k' ↦ xBar j' k' t) j k *
          lp.x j k t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : barTypeIndex (fun k' ↦ xBar j k' t) < k.val + 1
    · have hxbar0 : xBar j k t = 0 := by
        have hlt := (barTypeIndex_lt_succ_iff (fun k' ↦ hxBar_bin j k' t)
          (hxBar_sum j t) k).mp hk
        exact hlt k le_rfl
      have heta_nn : 0 ≤ bendersEtaOpt (inst.omfWeight i) uBar τ
          (fun j' k' ↦ inst.attraction i j' k' t s) (fun j' k' ↦ xBar j' k' t) j k :=
        bendersEtaOpt_nonneg (fun j' k' ↦ ha i j' k' t s) (fun j' ↦ hamono i j' t s)
          (hlam0 i) (hanti i) (fun j' k' ↦ hxBar_bin j' k' t) (fun j' ↦ hxBar_sum j' t)
          (fun j' ↦ partialAttraction_apply inst xBar i j' t s) huAnti j k
      simp only [hk, ↓reduceIte, hxbar0, sub_zero, max_eq_right (mul_nonneg heta_nn (hx0 j k))]
    · have hle : k.val + 1 ≤ barTypeIndex (fun k' ↦ xBar j k' t) := not_lt.mp hk
      simp [hk, bendersEtaOpt_def, hle]
  rw [hsplit]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hklt := (Finset.mem_filter.mp hk).2
  have hle_c := bendersEtaOpt_le_simpCoeff_of_lt (hanti i) hu0 τ
    (fun j' k' ↦ inst.attraction i j' k' t s) (fun j' k' ↦ xBar j' k' t)
    (hstrict j k hklt)
  have hnot : ¬ k.val + 1 ≤ barTypeIndex (fun k' ↦ xBar j k' t) := not_le_of_gt hklt
  simp only [bendersCutSimpCoeff_def, hnot, ↓reduceIte] at hle_c
  exact mul_le_mul_of_nonneg_right hle_c (hx0 j k)

/-- Validity of `bendersCutSimpHolds` for single-level feasible plans under nonnegative monotone
attractions, nonnegative antitone OMf weights, antitone `τ`, and `ū_j < a_{ijk}^{ts}` above
`k̄_j`. -/
theorem bendersCutSimpHolds_of_strict {I S : Type*} {inst : OcmclpInstance I S}
    (ha : HasNonnegAttraction inst) (hamono : HasMonotoneAttraction inst)
    (hlam0 : HasNonnegOmfWeight inst) (hanti : HasAntitoneOmfWeight inst)
    {q : SingleLevelPlan inst} (hq : IsSingleLevelFeasible inst q)
    {xBar : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ}
    (hxBar_bin : ∀ j k t', IsBinary (xBar j k t'))
    (hxBar_sum : ∀ j t', ∑ k : Fin (inst.numTypes j), xBar j k t' ≤ 1)
    (i : I) (t : Fin inst.numPeriods) (s : S)
    {τ : Equiv.Perm (Fin inst.numLocations)}
    (huAnti : Antitone ((fun j ↦ partialAttraction inst xBar i j t s) ∘ τ))
    (hstrict : ∀ j (k : Fin (inst.numTypes j)),
      barTypeIndex (fun k' ↦ xBar j k' t) < k.val + 1 →
      partialAttraction inst xBar i j t s < inst.attraction i j k t s) :
    bendersCutSimpHolds inst i t s xBar τ q.toLocationPlan := by
  have hcut := linearOACutHolds_of_isSingleLevelFeasible ha hamono hlam0 hanti hq hxBar_bin
    hxBar_sum i t s huAnti
  have hrhs := linearOACutRhs_le_bendersCutSimpRhs_of_strict ha hamono hlam0 hanti i t s
    hxBar_bin hxBar_sum huAnti hstrict (lp := q.toLocationPlan)
    (fun j k ↦ hq.locationFeasible.x_nonneg j k t)
  exact hcut.trans hrhs

end SimplifiedBendersCut

end Papers.arxiv_2305_15169
