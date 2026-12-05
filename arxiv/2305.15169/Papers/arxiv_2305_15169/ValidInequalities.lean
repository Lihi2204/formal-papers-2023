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

public import Papers.arxiv_2305_15169.Linearization

import Mathlib.Tactic.Linarith

/-!
# Valid Inequalities and Preprocessing Techniques for the MILP OCMCLP Model

Valid inequalities and preprocessing reductions of Section 4.1 for the
linearized MILP formulation `\eqref{SL}`:

- **Proposition 3 (`\eqref{ddvv_cotautilidad}`)**: aggregated utility upper bound
  `∑_r w_{ijr}^{ts} ≤ u_{ij}^{ts}` dominating `\eqref{SL_rest_ulinear_cotasuperiorw2}`.
- **Proposition 4 (`\eqref{ddvv_outlets}`)**: disaggregated facility-type capacity bounds on each
  `w_{ijr}^{ts}`.
- **Proposition 5**: continuous relaxation of the binary rank
  variables `σ_{ijr}^{ts} ∈ [0, 1]` upon including `\eqref{ddvv_outlets}`.
- **Proposition 6 (`\eqref{ddvv_outletsSumada}`)**: rank-summed facility-type capacity bounds.
- **Proposition 7 (`\eqref{eq:SL_xcrecientedesagregadasVVII}`)**: disaggregated multiperiod upgrade
  constraints dominating `\eqref{SL_xcrecienteagregadas}` on LP relaxations.
- **Proposition 8**: restriction of rank assignments to
  open facilities `∑_r σ_{ijr}^{ts} ≤ ∑_k x_{jk}^t`.
- **Proposition 9**: rank preprocessing fixing
  `σ_{ijr}^{ts} = w_{ijr}^{ts} = 0` whenever `λ_{ir} = 0`.

## Main declarations

- `Papers.arxiv_2305_15169.IsMilpFeasible.sum_w_le_u`,
  `Papers.arxiv_2305_15169.forall_w_le_u_of_sum_w_le_u`,
  `Papers.arxiv_2305_15169.MilpPlan.w_le_u_of_sum_w_le_u`.
- `Papers.arxiv_2305_15169.outletCapRhs`,
  `Papers.arxiv_2305_15169.IsMilpFeasible.w_le_outletCapRhs`.
- `Papers.arxiv_2305_15169.IsMilpRelaxedSigmaFeasible`,
  `Papers.arxiv_2305_15169.IsMilpRelaxedSigmaOptimal`,
  `Papers.arxiv_2305_15169.IsMilpFeasible.isMilpRelaxedSigmaFeasible`,
  `Papers.arxiv_2305_15169.IsMilpRelaxedSigmaFeasible.exists_isSingleLevelFeasible`,
  `Papers.arxiv_2305_15169.isMilpOptimal_iff_isMilpRelaxedSigmaOptimal_location`.
- `Papers.arxiv_2305_15169.sumOutletCapRhs`,
  `Papers.arxiv_2305_15169.IsMilpFeasible.sum_w_le_sumOutletCapRhs`.
- `Papers.arxiv_2305_15169.tailTypeSum`,
  `Papers.arxiv_2305_15169.IsLocationFeasible.tailTypeSum_mono`,
  `Papers.arxiv_2305_15169.sum_tailTypeSum_eq_typeLevelSum`,
  `Papers.arxiv_2305_15169.typeLevelSum_le_of_tailTypeSum_mono`,
  `Papers.arxiv_2305_15169.exists_fractional_upgrade_separating`.
- `Papers.arxiv_2305_15169.IsMilpOpenedSigmaFeasible`,
  `Papers.arxiv_2305_15169.IsMilpOpenedSigmaOptimal`,
  `Papers.arxiv_2305_15169.IsMilpFeasible.exists_isMilpOpenedSigmaFeasible`,
  `Papers.arxiv_2305_15169.isMilpOptimal_iff_isMilpOpenedSigmaOptimal_location`.
- `Papers.arxiv_2305_15169.IsMilpZeroedRankFeasible`,
  `Papers.arxiv_2305_15169.IsMilpZeroedRankOptimal`,
  `Papers.arxiv_2305_15169.IsMilpFeasible.exists_isMilpZeroedRankFeasible`,
  `Papers.arxiv_2305_15169.isMilpOptimal_iff_isMilpZeroedRankOptimal_location`.

## Source correspondence

Subsection 4.1 of
`04_arxiv.tex` (`arXiv:2305.15169`):
- Proposition 3 (`\eqref{ddvv_cotautilidad}`):
  `Papers.arxiv_2305_15169.IsMilpFeasible.sum_w_le_u`,
  `Papers.arxiv_2305_15169.forall_w_le_u_of_sum_w_le_u`,
  `Papers.arxiv_2305_15169.MilpPlan.w_le_u_of_sum_w_le_u`.
- Proposition 4 (`\eqref{ddvv_outlets}`):
  `Papers.arxiv_2305_15169.IsMilpFeasible.w_le_outletCapRhs`.
- Proposition 5:
  `Papers.arxiv_2305_15169.IsMilpRelaxedSigmaFeasible`,
  `Papers.arxiv_2305_15169.isMilpOptimal_iff_isMilpRelaxedSigmaOptimal_location`.
- Proposition 6 (`\eqref{ddvv_outletsSumada}`):
  `Papers.arxiv_2305_15169.IsMilpFeasible.sum_w_le_sumOutletCapRhs`.
- Proposition 7 (`\eqref{eq:SL_xcrecientedesagregadasVVII}`):
  `Papers.arxiv_2305_15169.IsLocationFeasible.tailTypeSum_mono`,
  `Papers.arxiv_2305_15169.sum_tailTypeSum_eq_typeLevelSum`,
  `Papers.arxiv_2305_15169.exists_fractional_upgrade_separating`.
- Proposition 8:
  `Papers.arxiv_2305_15169.IsMilpOpenedSigmaFeasible`,
  `Papers.arxiv_2305_15169.isMilpOptimal_iff_isMilpOpenedSigmaOptimal_location`.
- Proposition 9:
  `Papers.arxiv_2305_15169.IsMilpZeroedRankFeasible`,
  `Papers.arxiv_2305_15169.isMilpOptimal_iff_isMilpZeroedRankOptimal_location`.
-/

@[expose] public section

namespace Papers.arxiv_2305_15169

open Optimization

section ValidInequalitiesAndPreprocessing

/-- Under nonnegative attractions, every MILP-feasible plan satisfies the rank-summed utility
bound `∑ r, m.w i t s j r ≤ m.u i j t s`. -/
theorem IsMilpFeasible.sum_w_le_u {I S : Type*} {inst : OcmclpInstance I S}
    (ha : HasNonnegAttraction inst) {m : MilpPlan inst} (hm : IsMilpFeasible inst m)
    (i : I) (t : Fin inst.numPeriods) (s : S) (j : Fin inst.numLocations) :
    ∑ r : Fin inst.numLocations, m.w i t s j r ≤ m.u i j t s := by
  have hsum1 : ∑ r : Fin inst.numLocations, m.σ i t s j r ≤ 1 :=
    (hm.sum_sigma_row_le i t s j).trans (hm.z_mem_Icc i t s).2
  rcases binary_sum_le_one_cases (fun r ↦ hm.sigma_binary i t s j r) hsum1 with
    hz | ⟨r₀, _, h0⟩
  · have hw0 : ∀ r : Fin inst.numLocations, m.w i t s j r = 0 := fun r ↦
      le_antisymm (by simpa [hz r] using hm.w_le_max_mul_sigma i t s j r)
        (hm.w_nonneg i t s j r)
    rw [Finset.sum_eq_zero fun r _ ↦ hw0 r, hm.u_eq i j t s]
    exact partialAttraction_nonneg ha hm.locationFeasible.x_nonneg i j t s
  · rw [Finset.sum_eq_single r₀]
    · exact hm.w_le_u i t s j r₀
    · intro r _ hne
      exact le_antisymm (by simpa [h0 r hne] using hm.w_le_max_mul_sigma i t s j r)
        (hm.w_nonneg i t s j r)
    · intro hmem; exact absurd (Finset.mem_univ r₀) hmem

/-- For nonnegative vectors `w : Fin n → ℝ`, the rank-sum bound `∑ r, w r ≤ u` implies each
individual upper bound `w r ≤ u`. -/
theorem forall_w_le_u_of_sum_w_le_u {n : ℕ} {w : Fin n → ℝ} {u : ℝ}
    (hw : ∀ r : Fin n, 0 ≤ w r) (hsum : ∑ r : Fin n, w r ≤ u) :
    ∀ r : Fin n, w r ≤ u := fun r ↦
  (Finset.single_le_sum (fun r' _ ↦ hw r') (Finset.mem_univ r)).trans hsum

/-- Direct dominance on `MilpPlan` (including LP relaxations): if `0 ≤ m.w` and `m` satisfies
the rank-summed bound `∑ r, m.w i t s j r ≤ m.u i j t s`, then every
`m.w i t s j r ≤ m.u i j t s`. -/
theorem MilpPlan.w_le_u_of_sum_w_le_u {I S : Type*} {inst : OcmclpInstance I S}
    {m : MilpPlan inst} (hw : ∀ i t s j r, 0 ≤ m.w i t s j r)
    (hsum : ∀ i t s j, ∑ r : Fin inst.numLocations, m.w i t s j r ≤ m.u i j t s)
    (i : I) (t : Fin inst.numPeriods) (s : S) (j r : Fin inst.numLocations) :
    m.w i t s j r ≤ m.u i j t s :=
  forall_w_le_u_of_sum_w_le_u (fun r' ↦ hw i t s j r') (hsum i t s j) r

/-- Right-hand side `a_{ijk}^{ts} σ + ∑_{k' > k} (a_{ijk'}^{ts} - a_{ijk}^{ts}) x_{jk'}^t` of
the facility-type capacity bound on `w_{ijr}^{ts}`. -/
def outletCapRhs {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S)
    (k : Fin (inst.numTypes j))
    (x : ∀ j' : Fin inst.numLocations, Fin (inst.numTypes j') → Fin inst.numPeriods → ℝ)
    (σ : ℝ) : ℝ :=
  inst.attraction i j k t s * σ +
    ∑ k' : Fin (inst.numTypes j) with k < k',
      (inst.attraction i j k' t s - inst.attraction i j k t s) * x j k' t

theorem outletCapRhs_def {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S)
    (k : Fin (inst.numTypes j))
    (x : ∀ j' : Fin inst.numLocations, Fin (inst.numTypes j') → Fin inst.numPeriods → ℝ)
    (σ : ℝ) :
    outletCapRhs inst i j t s k x σ =
      inst.attraction i j k t s * σ +
        ∑ k' : Fin (inst.numTypes j) with k < k',
          (inst.attraction i j k' t s - inst.attraction i j k t s) * x j k' t := rfl

@[simp, grind =]
theorem outletCapRhs_apply {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S)
    (k : Fin (inst.numTypes j))
    (x : ∀ j' : Fin inst.numLocations, Fin (inst.numTypes j') → Fin inst.numPeriods → ℝ)
    (σ : ℝ) :
    outletCapRhs inst i j t s k x σ =
      inst.attraction i j k t s * σ +
        ∑ k' : Fin (inst.numTypes j) with k < k',
          (inst.attraction i j k' t s - inst.attraction i j k t s) * x j k' t := rfl

/-- Under nonnegative monotone attractions, every MILP-feasible plan satisfies
`m.w i t s j r ≤ outletCapRhs inst i j t s k m.x (m.σ i t s j r)`. -/
theorem IsMilpFeasible.w_le_outletCapRhs {I S : Type*} {inst : OcmclpInstance I S}
    (ha : HasNonnegAttraction inst) (hmono : HasMonotoneAttraction inst)
    {m : MilpPlan inst} (hm : IsMilpFeasible inst m)
    (i : I) (t : Fin inst.numPeriods) (s : S) (j r : Fin inst.numLocations)
    (k : Fin (inst.numTypes j)) :
    m.w i t s j r ≤ outletCapRhs inst i j t s k m.x (m.σ i t s j r) := by
  have htail_nonneg : ∀ {σ₀ : ℝ}, 0 ≤ σ₀ →
      0 ≤ outletCapRhs inst i j t s k m.x σ₀ := fun {σ₀} hσ₀ ↦ by
    rw [outletCapRhs_apply]
    refine add_nonneg (mul_nonneg (ha i j k t s) hσ₀) (Finset.sum_nonneg fun k' hk' ↦ ?_)
    have hlt : k < k' := (Finset.mem_filter.mp hk').2
    exact mul_nonneg (sub_nonneg.mpr (hmono i j t s hlt.le))
      (hm.locationFeasible.x_nonneg j k' t)
  rcases hm.sigma_binary i t s j r with hσ0 | hσ1
  · have hw0 : m.w i t s j r = 0 :=
      le_antisymm (by simpa [hσ0] using hm.w_le_max_mul_sigma i t s j r) (hm.w_nonneg i t s j r)
    rw [hw0, hσ0]
    exact htail_nonneg le_rfl
  · rcases binary_sum_le_one_cases (fun k' ↦ hm.locationFeasible.x_binary j k' t)
        (hm.locationFeasible.sum_type_le j t) with hxz | ⟨k₀, hx1, hx0⟩
    · have hu0 : m.u i j t s = 0 := by
        rw [hm.u_eq i j t s]
        exact partialAttraction_eq_zero_of_all_zero hxz
      have hw0 : m.w i t s j r ≤ 0 := hu0 ▸ hm.w_le_u i t s j r
      exact hw0.trans (htail_nonneg (hσ1 ▸ zero_le_one))
    · have hu_eq : m.u i j t s = inst.attraction i j k₀ t s := by
        rw [hm.u_eq i j t s]
        exact partialAttraction_eq_attraction_of_unique_one hx1 hx0
      have hwu : m.w i t s j r ≤ inst.attraction i j k₀ t s := hu_eq ▸ hm.w_le_u i t s j r
      rw [outletCapRhs_apply, hσ1, mul_one]
      rcases lt_or_ge k k₀ with hkk₀ | hk₀k
      · have hsum_eq : (∑ k' : Fin (inst.numTypes j) with k < k',
            (inst.attraction i j k' t s - inst.attraction i j k t s) * m.x j k' t) =
            inst.attraction i j k₀ t s - inst.attraction i j k t s := by
          rw [Finset.sum_eq_single k₀]
          · simp [hx1]
          · intro k' _ hne; simp [hx0 k' hne]
          · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkk₀⟩) hmem
        rw [hsum_eq]
        linarith
      · have hsum_zero : (∑ k' : Fin (inst.numTypes j) with k < k',
            (inst.attraction i j k' t s - inst.attraction i j k t s) * m.x j k' t) = 0 := by
          refine Finset.sum_eq_zero fun k' hk' ↦ ?_
          have hlt : k < k' := (Finset.mem_filter.mp hk').2
          have hne : k' ≠ k₀ := fun heq ↦ (lt_of_le_of_lt hk₀k (heq ▸ hlt)).false
          simp [hx0 k' hne]
        rw [hsum_zero, add_zero]
        exact hwu.trans (hmono i j t s hk₀k)

/-- MILP feasibility with binary `σ_{ijr}^{ts}` relaxed to `[0, 1]` and augmented by the
facility-type capacity inequalities `w ≤ outletCapRhs`. -/
def IsMilpRelaxedSigmaFeasible {I S : Type*} (inst : OcmclpInstance I S)
    (m : MilpPlan inst) : Prop :=
  IsLocationFeasible inst m.x ∧
  (∀ i j t s, m.u i j t s = partialAttraction inst m.x i j t s) ∧
  (∀ i t s, inst.threshold i t s * m.z i t s ≤
    ∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations, inst.omfWeight i r * m.w i t s j r) ∧
  (∀ i t s r, ∑ j : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s) ∧
  (∀ i t s j, ∑ r : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s) ∧
  (∀ i t s j r, m.w i t s j r ≤ maxTypeAttraction inst i j t s * m.σ i t s j r) ∧
  (∀ i t s j r, m.w i t s j r ≤ m.u i j t s) ∧
  (∀ i t s j r k, m.w i t s j r ≤ outletCapRhs inst i j t s k m.x (m.σ i t s j r)) ∧
  (∀ i t s, m.z i t s ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i t s j r, 0 ≤ m.w i t s j r) ∧
  (∀ i t s j r, m.σ i t s j r ∈ Set.Icc (0 : ℝ) 1)

theorem isMilpRelaxedSigmaFeasible_def {I S : Type*} (inst : OcmclpInstance I S)
    (m : MilpPlan inst) :
    IsMilpRelaxedSigmaFeasible inst m =
      (IsLocationFeasible inst m.x ∧
       (∀ i j t s, m.u i j t s = partialAttraction inst m.x i j t s) ∧
       (∀ i t s, inst.threshold i t s * m.z i t s ≤
         ∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations,
           inst.omfWeight i r * m.w i t s j r) ∧
       (∀ i t s r, ∑ j : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s) ∧
       (∀ i t s j, ∑ r : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s) ∧
       (∀ i t s j r, m.w i t s j r ≤ maxTypeAttraction inst i j t s * m.σ i t s j r) ∧
       (∀ i t s j r, m.w i t s j r ≤ m.u i j t s) ∧
       (∀ i t s j r k, m.w i t s j r ≤ outletCapRhs inst i j t s k m.x (m.σ i t s j r)) ∧
       (∀ i t s, m.z i t s ∈ Set.Icc (0 : ℝ) 1) ∧
       (∀ i t s j r, 0 ≤ m.w i t s j r) ∧
       (∀ i t s j r, m.σ i t s j r ∈ Set.Icc (0 : ℝ) 1)) := rfl

@[simp, grind =]
theorem isMilpRelaxedSigmaFeasible_iff {I S : Type*} (inst : OcmclpInstance I S)
    (m : MilpPlan inst) :
    IsMilpRelaxedSigmaFeasible inst m ↔
      IsLocationFeasible inst m.x ∧
      (∀ i j t s, m.u i j t s = partialAttraction inst m.x i j t s) ∧
      (∀ i t s, inst.threshold i t s * m.z i t s ≤
        ∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations,
          inst.omfWeight i r * m.w i t s j r) ∧
      (∀ i t s r, ∑ j : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s) ∧
      (∀ i t s j, ∑ r : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s) ∧
      (∀ i t s j r, m.w i t s j r ≤ maxTypeAttraction inst i j t s * m.σ i t s j r) ∧
      (∀ i t s j r, m.w i t s j r ≤ m.u i j t s) ∧
      (∀ i t s j r k, m.w i t s j r ≤ outletCapRhs inst i j t s k m.x (m.σ i t s j r)) ∧
      (∀ i t s, m.z i t s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i t s j r, 0 ≤ m.w i t s j r) ∧
      (∀ i t s j r, m.σ i t s j r ∈ Set.Icc (0 : ℝ) 1) := Iff.rfl

/-- Optimality for the continuous-`σ` MILP relaxation augmented with `outletCapRhs`
inequalities. -/
def IsMilpRelaxedSigmaOptimal {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (m : MilpPlan inst) : Prop :=
  IsMilpRelaxedSigmaFeasible inst m ∧
    ∀ m' : MilpPlan inst, IsMilpRelaxedSigmaFeasible inst m' →
      coveringObjective inst m'.z ≤ coveringObjective inst m.z

theorem isMilpRelaxedSigmaOptimal_def {I S : Type*} [Fintype I] [Fintype S]
    (inst : OcmclpInstance I S) (m : MilpPlan inst) :
    IsMilpRelaxedSigmaOptimal inst m =
      (IsMilpRelaxedSigmaFeasible inst m ∧
        ∀ m' : MilpPlan inst, IsMilpRelaxedSigmaFeasible inst m' →
          coveringObjective inst m'.z ≤ coveringObjective inst m.z) := rfl

@[grind =]
theorem isMilpRelaxedSigmaOptimal_iff {I S : Type*} [Fintype I] [Fintype S]
    (inst : OcmclpInstance I S) (m : MilpPlan inst) :
    IsMilpRelaxedSigmaOptimal inst m ↔
      IsMilpRelaxedSigmaFeasible inst m ∧
        ∀ m' : MilpPlan inst, IsMilpRelaxedSigmaFeasible inst m' →
          coveringObjective inst m'.z ≤ coveringObjective inst m.z := Iff.rfl

/-- Under nonnegative monotone attractions, every MILP-feasible plan is feasible for the
continuous-`σ` relaxation with `outletCapRhs` inequalities. -/
theorem IsMilpFeasible.isMilpRelaxedSigmaFeasible {I S : Type*} {inst : OcmclpInstance I S}
    (ha : HasNonnegAttraction inst) (hmono : HasMonotoneAttraction inst)
    {m : MilpPlan inst} (hm : IsMilpFeasible inst m) :
    IsMilpRelaxedSigmaFeasible inst m :=
  ⟨hm.locationFeasible, hm.u_eq, hm.covering_le, hm.sum_sigma_col_le, hm.sum_sigma_row_le,
    hm.w_le_max_mul_sigma, hm.w_le_u, fun i t s j r k ↦ hm.w_le_outletCapRhs ha hmono i t s j r k,
    hm.z_mem_Icc, hm.w_nonneg, fun i t s j r ↦ (hm.sigma_binary i t s j r).mem_Icc⟩

/-- Under nonnegative OMf weights, every plan `m` feasible for the continuous-`σ` relaxation with
`outletCapRhs` inequalities projects to a single-level MINLP feasible plan `q` with
`q.toLocationPlan = m.toLocationPlan`. -/
theorem IsMilpRelaxedSigmaFeasible.exists_isSingleLevelFeasible {I S : Type*}
    {inst : OcmclpInstance I S} (hlam0 : HasNonnegOmfWeight inst) {m : MilpPlan inst}
    (hm : IsMilpRelaxedSigmaFeasible inst m) :
    ∃ q : SingleLevelPlan inst,
      IsSingleLevelFeasible inst q ∧ q.toLocationPlan = m.toLocationPlan := by
  classical
  let σ : I → Fin inst.numPeriods → S → Fin inst.numLocations → Fin inst.numLocations → ℝ :=
    fun i t s j r ↦ if 0 < m.z i t s then (m.z i t s)⁻¹ * m.σ i t s j r else 0
  let U : I → Fin inst.numPeriods → S → ℝ := fun i t s ↦
    assignmentWeightedSum (inst.omfWeight i) (fun j ↦ m.u i j t s) (σ i t s)
  have hx : IsLocationFeasible inst m.x := hm.1
  have hu_eq := hm.2.1
  have hcov := hm.2.2.1
  have hcol := hm.2.2.2.1
  have hrow := hm.2.2.2.2.1
  have hwu := hm.2.2.2.2.2.2.1
  have hout := hm.2.2.2.2.2.2.2.1
  have hzIcc := hm.2.2.2.2.2.2.2.2.1
  have hw0 := hm.2.2.2.2.2.2.2.2.2.1
  have hσIcc := hm.2.2.2.2.2.2.2.2.2.2
  refine ⟨⟨m.x, m.z, m.u, U, σ⟩, ⟨hx, hu_eq, ?_, fun _ _ _ ↦ rfl, ?_, hzIcc⟩, rfl⟩
  · intro i t s
    have hwle : ∀ j r, m.w i t s j r ≤ m.u i j t s * m.σ i t s j r := fun j r ↦ by
      rcases binary_sum_le_one_cases (fun k ↦ hx.x_binary j k t) (hx.sum_type_le j t) with
        hxz | ⟨k₀, hx1, hx0⟩
      · have hu0 : m.u i j t s = 0 := by
          rw [hu_eq i j t s]
          exact partialAttraction_eq_zero_of_all_zero hxz
        rw [hu0, zero_mul]
        exact hu0 ▸ hwu i t s j r
      · have hout0 := hout i t s j r k₀
        have htail0 : (∑ k' : Fin (inst.numTypes j) with k₀ < k',
            (inst.attraction i j k' t s - inst.attraction i j k₀ t s) * m.x j k' t) = 0 := by
          refine Finset.sum_eq_zero fun k' hk' ↦ ?_
          have hne : k' ≠ k₀ := ne_of_gt (Finset.mem_filter.mp hk').2
          simp [hx0 k' hne]
        have hu_k₀ : m.u i j t s = inst.attraction i j k₀ t s := by
          rw [hu_eq i j t s]
          exact partialAttraction_eq_attraction_of_unique_one hx1 hx0
        simpa [outletCapRhs_apply, htail0, hu_k₀] using hout0
    dsimp only
    rcases eq_or_lt_of_le (hzIcc i t s).1 with hzeq | hzpos
    · have hσ0 : ∀ j r : Fin inst.numLocations, m.σ i t s j r = 0 := fun j r ↦ by
        have hle : m.σ i t s j r ≤ ∑ j' : Fin inst.numLocations, m.σ i t s j' r :=
          Finset.single_le_sum (fun j' _ ↦ (hσIcc i t s j' r).1) (Finset.mem_univ j)
        exact le_antisymm (by linarith [hcol i t s r, hzeq]) (hσIcc i t s j r).1
      have hw0_all : ∀ j r, m.w i t s j r = 0 := fun j r ↦
        le_antisymm (by simpa [hσ0 j r] using hwle j r) (hw0 i t s j r)
      have hsum0 : (∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations,
          inst.omfWeight i r * m.w i t s j r) = 0 := by
        simp [hw0_all]
      have hU0 : U i t s = 0 := by
        simp [U, σ, ← hzeq, assignmentWeightedSum_apply]
      calc inst.threshold i t s * m.z i t s
          ≤ ∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations,
              inst.omfWeight i r * m.w i t s j r := hcov i t s
        _ = 0 := hsum0
        _ = U i t s * m.z i t s := by rw [hU0, zero_mul]
    · have hU_eq : (∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations,
          inst.omfWeight i r * (m.u i j t s * m.σ i t s j r)) = U i t s * m.z i t s := by
        simp only [U, assignmentWeightedSum_apply, σ, hzpos, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        have hzz : (m.z i t s)⁻¹ * m.z i t s = 1 := inv_mul_cancel₀ hzpos.ne'
        calc inst.omfWeight i r * (m.u i j t s * m.σ i t s j r)
            = inst.omfWeight i r * m.u i j t s * (1 * m.σ i t s j r) := by ring
          _ = inst.omfWeight i r * m.u i j t s *
                (((m.z i t s)⁻¹ * m.z i t s) * m.σ i t s j r) := by rw [hzz]
          _ = inst.omfWeight i r * m.u i j t s * ((m.z i t s)⁻¹ * m.σ i t s j r) *
                m.z i t s := by ring
      have hbound : (∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations,
          inst.omfWeight i r * m.w i t s j r) ≤ U i t s * m.z i t s := by
        rw [← hU_eq]
        exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (hwle j r) (hlam0 i r)
      exact (hcov i t s).trans hbound
  · intro i t s
    dsimp [σ]
    split_ifs with hzpos
    · refine ⟨fun r ↦ ?_, fun j ↦ ?_, fun j r ↦ ⟨?_, ?_⟩⟩
      · simp only [← Finset.mul_sum]
        rw [inv_mul_le_one₀ hzpos]
        exact hcol i t s r
      · simp only [← Finset.mul_sum]
        rw [inv_mul_le_one₀ hzpos]
        exact hrow i t s j
      · exact mul_nonneg (inv_nonneg.mpr hzpos.le) (hσIcc i t s j r).1
      · have hle : m.σ i t s j r ≤ ∑ j' : Fin inst.numLocations, m.σ i t s j' r :=
          Finset.single_le_sum (fun j' _ ↦ (hσIcc i t s j' r).1) (Finset.mem_univ j)
        rw [inv_mul_le_one₀ hzpos]
        exact hle.trans (hcol i t s r)
    · refine ⟨fun r ↦ ?_, fun j ↦ ?_, fun j r ↦ ?_⟩ <;> simp

/-- Under nonnegative monotone attractions, nonnegative antitone OMf weights, positive customer
weights, and nonempty scenarios, relaxing `σ` to `[0, 1]` with `outletCapRhs` inequalities
preserves the optimal `(x, z)` solution set. -/
theorem isMilpOptimal_iff_isMilpRelaxedSigmaOptimal_location {I S : Type*} [Fintype I] [Fintype S]
    [Nonempty S] {inst : OcmclpInstance I S} (ha : HasNonnegAttraction inst)
    (hmono : HasMonotoneAttraction inst) (hlam0 : HasNonnegOmfWeight inst)
    (hanti : HasAntitoneOmfWeight inst) (hwpos : HasPosWeight inst) (lp : LocationPlan inst) :
    (∃ m : MilpPlan inst, IsMilpOptimal inst m ∧ m.toLocationPlan = lp) ↔
      (∃ m : MilpPlan inst, IsMilpRelaxedSigmaOptimal inst m ∧ m.toLocationPlan = lp) := by
  constructor
  · rintro ⟨m, ⟨hm, hmmax⟩, hloc⟩
    refine ⟨m, ⟨hm.isMilpRelaxedSigmaFeasible ha hmono, fun m' hm' ↦ ?_⟩, hloc⟩
    obtain ⟨q', hq', hq'loc⟩ := hm'.exists_isSingleLevelFeasible hlam0
    obtain ⟨p', hp', -, hle⟩ :=
      exists_isBilevelFeasible_ge_of_isSingleLevelFeasible ha hlam0 hanti hq'
    obtain ⟨m'', hm'', hm''loc⟩ := hp'.exists_isMilpFeasible ha hmono
    have hq'z : q'.z = m'.z := congrArg LocationPlan.z hq'loc
    have hm''z : m''.z = p'.z := congrArg LocationPlan.z hm''loc
    rw [← hq'z]
    exact (coveringObjective_mono hwpos.hasNonnegWeight hle).trans (hm''z ▸ hmmax m'' hm'')
  · rintro ⟨m, ⟨hm, hmmax⟩, hloc⟩
    obtain ⟨q, hq, hqloc⟩ := hm.exists_isSingleLevelFeasible hlam0
    have hqopt : IsSingleLevelOptimal inst q := ⟨hq, fun q' hq' ↦ by
      obtain ⟨p', hp', -, hle⟩ :=
        exists_isBilevelFeasible_ge_of_isSingleLevelFeasible ha hlam0 hanti hq'
      obtain ⟨m', hm', hm'loc⟩ := hp'.exists_isMilpFeasible ha hmono
      have hqz : q.z = m.z := congrArg LocationPlan.z hqloc
      have hm'z : m'.z = p'.z := congrArg LocationPlan.z hm'loc
      rw [hqz]
      exact (coveringObjective_mono hwpos.hasNonnegWeight hle).trans
        (hm'z ▸ hmmax m' (hm'.isMilpRelaxedSigmaFeasible ha hmono))⟩
    exact (isMilpOptimal_iff_isSingleLevelOptimal_location ha hmono hlam0 hanti hwpos lp).mpr
      ⟨q, hqopt, hqloc.trans hloc⟩

/-- Right-hand side `(∑ r, a_{ijk}^{ts} σ_r) + ∑_{k' > k} (a_{ijk'}^{ts} - a_{ijk}^{ts}) x_{jk'}^t`
of the rank-summed facility-type capacity bound. -/
def sumOutletCapRhs {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S)
    (k : Fin (inst.numTypes j))
    (x : ∀ j' : Fin inst.numLocations, Fin (inst.numTypes j') → Fin inst.numPeriods → ℝ)
    (σ : Fin inst.numLocations → ℝ) : ℝ :=
  (∑ r : Fin inst.numLocations, inst.attraction i j k t s * σ r) +
    ∑ k' : Fin (inst.numTypes j) with k < k',
      (inst.attraction i j k' t s - inst.attraction i j k t s) * x j k' t

theorem sumOutletCapRhs_def {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S)
    (k : Fin (inst.numTypes j))
    (x : ∀ j' : Fin inst.numLocations, Fin (inst.numTypes j') → Fin inst.numPeriods → ℝ)
    (σ : Fin inst.numLocations → ℝ) :
    sumOutletCapRhs inst i j t s k x σ =
      (∑ r : Fin inst.numLocations, inst.attraction i j k t s * σ r) +
        ∑ k' : Fin (inst.numTypes j) with k < k',
          (inst.attraction i j k' t s - inst.attraction i j k t s) * x j k' t := rfl

@[simp, grind =]
theorem sumOutletCapRhs_apply {I S : Type*} (inst : OcmclpInstance I S) (i : I)
    (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S)
    (k : Fin (inst.numTypes j))
    (x : ∀ j' : Fin inst.numLocations, Fin (inst.numTypes j') → Fin inst.numPeriods → ℝ)
    (σ : Fin inst.numLocations → ℝ) :
    sumOutletCapRhs inst i j t s k x σ =
      (∑ r : Fin inst.numLocations, inst.attraction i j k t s * σ r) +
        ∑ k' : Fin (inst.numTypes j) with k < k',
          (inst.attraction i j k' t s - inst.attraction i j k t s) * x j k' t := rfl

/-- Under nonnegative monotone attractions, every MILP-feasible plan satisfies
`∑ r, m.w i t s j r ≤ sumOutletCapRhs inst i j t s k m.x (m.σ i t s j)`. -/
theorem IsMilpFeasible.sum_w_le_sumOutletCapRhs {I S : Type*} {inst : OcmclpInstance I S}
    (ha : HasNonnegAttraction inst) (hmono : HasMonotoneAttraction inst)
    {m : MilpPlan inst} (hm : IsMilpFeasible inst m)
    (i : I) (t : Fin inst.numPeriods) (s : S) (j : Fin inst.numLocations)
    (k : Fin (inst.numTypes j)) :
    ∑ r : Fin inst.numLocations, m.w i t s j r ≤
      sumOutletCapRhs inst i j t s k m.x (m.σ i t s j) := by
  have hsum1 : ∑ r : Fin inst.numLocations, m.σ i t s j r ≤ 1 :=
    (hm.sum_sigma_row_le i t s j).trans (hm.z_mem_Icc i t s).2
  rcases binary_sum_le_one_cases (fun r ↦ hm.sigma_binary i t s j r) hsum1 with
    hz | ⟨r₀, h1, h0⟩
  · have hw0 : ∀ r : Fin inst.numLocations, m.w i t s j r = 0 := fun r ↦
      le_antisymm (by simpa [hz r] using hm.w_le_max_mul_sigma i t s j r)
        (hm.w_nonneg i t s j r)
    rw [Finset.sum_eq_zero fun r _ ↦ hw0 r, sumOutletCapRhs_apply]
    refine add_nonneg (Finset.sum_nonneg fun r _ ↦ ?_) (Finset.sum_nonneg fun k' hk' ↦ ?_)
    · simp [hz r]
    · exact mul_nonneg (sub_nonneg.mpr (hmono i j t s (Finset.mem_filter.mp hk').2.le))
        (hm.locationFeasible.x_nonneg j k' t)
  · have hsum_w : ∑ r : Fin inst.numLocations, m.w i t s j r = m.w i t s j r₀ := by
      rw [Finset.sum_eq_single r₀]
      · intro r _ hne
        exact le_antisymm (by simpa [h0 r hne] using hm.w_le_max_mul_sigma i t s j r)
          (hm.w_nonneg i t s j r)
      · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
    have hsum_sig : (∑ r : Fin inst.numLocations, inst.attraction i j k t s * m.σ i t s j r) =
        inst.attraction i j k t s * m.σ i t s j r₀ := by
      rw [Finset.sum_eq_single r₀]
      · intro r _ hne; simp [h0 r hne]
      · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
    rw [hsum_w, sumOutletCapRhs_apply, hsum_sig, ← outletCapRhs_apply]
    exact hm.w_le_outletCapRhs ha hmono i t s j r₀ k

/-- Tail facility-type sum `∑_{k' ≥ k} x_{jk'}^t` used in disaggregated upgrade
monotonicity. -/
def tailTypeSum {n T : ℕ} {m : Fin n → ℕ}
    (x : ∀ j : Fin n, Fin (m j) → Fin T → ℝ) (j : Fin n) (k : Fin (m j)) (t : Fin T) : ℝ :=
  ∑ k' : Fin (m j) with k ≤ k', x j k' t

theorem tailTypeSum_def {n T : ℕ} {m : Fin n → ℕ}
    (x : ∀ j : Fin n, Fin (m j) → Fin T → ℝ) (j : Fin n) (k : Fin (m j)) (t : Fin T) :
    tailTypeSum x j k t = ∑ k' : Fin (m j) with k ≤ k', x j k' t := rfl

@[simp, grind =]
theorem tailTypeSum_apply {n T : ℕ} {m : Fin n → ℕ}
    (x : ∀ j : Fin n, Fin (m j) → Fin T → ℝ) (j : Fin n) (k : Fin (m j)) (t : Fin T) :
    tailTypeSum x j k t = ∑ k' : Fin (m j) with k ≤ k', x j k' t := rfl

/-- Every location-feasible binary vector `x` satisfies the disaggregated period-upgrade
inequality `tailTypeSum x j k (t - 1) ≤ tailTypeSum x j k t` for `0 < t`. -/
theorem IsLocationFeasible.tailTypeSum_mono {I S : Type*} {inst : OcmclpInstance I S}
    {x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ}
    (hx : IsLocationFeasible inst x) (j : Fin inst.numLocations)
    (k : Fin (inst.numTypes j)) {t : Fin inst.numPeriods} (ht : 0 < t.val) :
    tailTypeSum x j k ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤
      tailTypeSum x j k t := by
  let tPrev : Fin inst.numPeriods := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  rcases binary_sum_le_one_cases (fun k' ↦ hx.x_binary j k' tPrev) (hx.sum_type_le j tPrev) with
    hz | ⟨k₁, h1_1, h0_1⟩
  · rw [tailTypeSum_apply, Finset.sum_eq_zero (fun k' _ ↦ hz k')]
    exact Finset.sum_nonneg fun k' _ ↦ hx.x_nonneg j k' t
  · have hupg := hx.upgrade_le j ht
    have htPrev_val : typeLevelSum x j tPrev = (k₁.val : ℝ) + 1 := by
      rw [typeLevelSum_def, Finset.sum_eq_single k₁]
      · simp [h1_1]
      · intro k' _ hne; simp [h0_1 k' hne]
      · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
    rcases binary_sum_le_one_cases (fun k' ↦ hx.x_binary j k' t) (hx.sum_type_le j t) with
      hz2 | ⟨k₂, h1_2, h0_2⟩
    · have hzero : typeLevelSum x j t = 0 := by simp [typeLevelSum_def, hz2]
      rw [htPrev_val, hzero] at hupg
      have hpos : (0 : ℝ) < (k₁.val : ℝ) + 1 := by positivity
      linarith
    · rw [htPrev_val, typeLevelSum_def, Finset.sum_eq_single k₂] at hupg
      · simp only [h1_2, mul_one] at hupg
        have hk12 : k₁ ≤ k₂ :=
          Fin.mk_le_mk.mpr (by exact_mod_cast (by linarith : (k₁.val : ℝ) ≤ k₂.val))
        rcases le_or_gt k k₁ with hkk₁ | hk₁k
        · have hkk₂ : k ≤ k₂ := hkk₁.trans hk12
          have hs1 : tailTypeSum x j k tPrev = 1 := by
            rw [tailTypeSum_apply, Finset.sum_eq_single k₁]
            · exact h1_1
            · intro k' _ hne; exact h0_1 k' hne
            · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkk₁⟩) hmem
          have hs2 : tailTypeSum x j k t = 1 := by
            rw [tailTypeSum_apply, Finset.sum_eq_single k₂]
            · exact h1_2
            · intro k' _ hne; exact h0_2 k' hne
            · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkk₂⟩) hmem
          rw [hs1, hs2]
        · have hs1 : tailTypeSum x j k tPrev = 0 := by
            refine Finset.sum_eq_zero fun k' hk' ↦ ?_
            have hne : k' ≠ k₁ := ne_of_gt (lt_of_lt_of_le hk₁k (Finset.mem_filter.mp hk').2)
            exact h0_1 k' hne
          rw [hs1]
          exact Finset.sum_nonneg fun k' _ ↦ hx.x_nonneg j k' t
      · intro k' _ hne; simp [h0_2 k' hne]
      · intro hmem; exact absurd (Finset.mem_univ k₂) hmem

/-- Summing `tailTypeSum x j k t` over `k` recovers `typeLevelSum x j t` identically for
arbitrary real arrays `x`. -/
theorem sum_tailTypeSum_eq_typeLevelSum {n T : ℕ} {m : Fin n → ℕ}
    (x : ∀ j : Fin n, Fin (m j) → Fin T → ℝ) (j : Fin n) (t : Fin T) :
    ∑ k : Fin (m j), tailTypeSum x j k t = typeLevelSum x j t := by
  simp only [tailTypeSum_apply, typeLevelSum_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  have hcard : (Finset.univ.filter fun k : Fin (m j) ↦ k ≤ k').card = k'.val + 1 := by
    have himg : (Finset.univ.filter fun k : Fin (m j) ↦ k ≤ k') =
        (Finset.range (k'.val + 1)).attach.image
          (fun a ↦ ⟨a.1, lt_of_lt_of_le (Finset.mem_range.mp a.2) k'.isLt⟩) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hkk'
        exact ⟨k.val, Nat.lt_succ_of_le (Fin.le_def.mp hkk'), rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp ha)
    rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h))]
    simp
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_add, Nat.cast_one]

/-- Coordinatewise tail-sum monotonicity `tailTypeSum x j k t₀ ≤ tailTypeSum x j k t₁`
implies `typeLevelSum x j t₀ ≤ typeLevelSum x j t₁` for arbitrary real arrays `x`. -/
theorem typeLevelSum_le_of_tailTypeSum_mono {n T : ℕ} {m : Fin n → ℕ}
    {x : ∀ j : Fin n, Fin (m j) → Fin T → ℝ} {j : Fin n} {t₀ t₁ : Fin T}
    (h : ∀ k : Fin (m j), tailTypeSum x j k t₀ ≤ tailTypeSum x j k t₁) :
    typeLevelSum x j t₀ ≤ typeLevelSum x j t₁ := by
  rw [← sum_tailTypeSum_eq_typeLevelSum, ← sum_tailTypeSum_eq_typeLevelSum]
  exact Finset.sum_le_sum fun k _ ↦ h k

/-- Whenever `2 ≤ inst.numTypes j₀` and `2 ≤ inst.numPeriods`, there exists a fractional vector
`x` in `[0, 1]` with `∑ k, x j k t ≤ 1` satisfying `typeLevelSum x j₀ 0 ≤ typeLevelSum x j₀ 1`
while strictly violating `tailTypeSum x j₀ 1 0 ≤ tailTypeSum x j₀ 1 1`. -/
theorem exists_fractional_upgrade_separating {I S : Type*} {inst : OcmclpInstance I S}
    {j₀ : Fin inst.numLocations} (hK : 2 ≤ inst.numTypes j₀) (hT : 2 ≤ inst.numPeriods) :
    ∃ x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ,
      (∀ j k t, x j k t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j t, ∑ k : Fin (inst.numTypes j), x j k t ≤ 1) ∧
      typeLevelSum x j₀ ⟨0, by omega⟩ ≤ typeLevelSum x j₀ ⟨1, hT⟩ ∧
      tailTypeSum x j₀ ⟨1, hK⟩ ⟨1, hT⟩ < tailTypeSum x j₀ ⟨1, hK⟩ ⟨0, by omega⟩ := by
  classical
  let k0 : Fin (inst.numTypes j₀) := ⟨0, by omega⟩
  let k1 : Fin (inst.numTypes j₀) := ⟨1, hK⟩
  let t0 : Fin inst.numPeriods := ⟨0, by omega⟩
  let t1 : Fin inst.numPeriods := ⟨1, hT⟩
  have hne01 : t1 ≠ t0 := by simp [t0, t1, Fin.ext_iff]
  let x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ :=
    fun j k t ↦
      if j = j₀ then
        if t = t0 ∧ k.val = 1 then 1 / 2
        else if t = t1 ∧ k.val = 0 then 1
        else 0
      else 0
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro j k t
    dsimp [x]
    split_ifs <;> norm_num
  · intro j t
    by_cases hj : j = j₀
    · subst hj
      by_cases ht0 : t = t0
      · subst ht0
        rw [Finset.sum_eq_single k1]
        · dsimp [x, k1]; simp; norm_num
        · intro k _ hne
          have hkv : k.val ≠ 1 := fun h ↦ hne (Fin.ext h)
          simp [x, hkv, hne01.symm]
        · intro hmem; exact absurd (Finset.mem_univ k1) hmem
      · by_cases ht1 : t = t1
        · subst ht1
          rw [Finset.sum_eq_single k0]
          · dsimp [x, k0]; simp
          · intro k _ hne
            have hkv : k.val ≠ 0 := fun h ↦ hne (Fin.ext h)
            simp [x, hkv, hne01]
          · intro hmem; exact absurd (Finset.mem_univ k0) hmem
        · rw [Finset.sum_eq_zero]
          · norm_num
          · intro k _; simp [x, ht0, ht1]
    · simp [x, hj]
  · have ht0v : typeLevelSum x j₀ t0 = 1 := by
      rw [typeLevelSum_def, Finset.sum_eq_single k1]
      · dsimp [x, k1]; simp; norm_num
      · intro k _ hne
        have hkv : k.val ≠ 1 := fun h ↦ hne (Fin.ext h)
        simp [x, hkv, hne01.symm]
      · intro hmem; exact absurd (Finset.mem_univ k1) hmem
    have ht1v : typeLevelSum x j₀ t1 = 1 := by
      rw [typeLevelSum_def, Finset.sum_eq_single k0]
      · dsimp [x, k0]; simp
      · intro k _ hne
        have hkv : k.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp [x, hkv, hne01]
      · intro hmem; exact absurd (Finset.mem_univ k0) hmem
    rw [ht0v, ht1v]
  · have htl0 : tailTypeSum x j₀ k1 t0 = 1 / 2 := by
      rw [tailTypeSum_apply, Finset.sum_eq_single k1]
      · dsimp [x, k1]; simp
      · intro k _ hne
        have hkv : k.val ≠ 1 := fun h ↦ hne (Fin.ext h)
        simp [x, hkv, hne01.symm]
      · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k1, le_rfl⟩) hmem
    have htl1 : tailTypeSum x j₀ k1 t1 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_gt : 0 < k.val := by
        have hkge : k1 ≤ k := (Finset.mem_filter.mp hk).2
        have h1le : 1 ≤ k.val := Fin.le_def.mp hkge
        omega
      simp [x, hne01, hk_gt.ne']
    rw [htl0, htl1]
    norm_num

/-- MILP feasibility strengthened with open-site assignment bounds
`∑ r, m.σ i t s j r ≤ ∑ k, m.x j k t`. -/
def IsMilpOpenedSigmaFeasible {I S : Type*} (inst : OcmclpInstance I S)
    (m : MilpPlan inst) : Prop :=
  IsMilpFeasible inst m ∧
    ∀ i t s j, ∑ r : Fin inst.numLocations, m.σ i t s j r ≤
      ∑ k : Fin (inst.numTypes j), m.x j k t

theorem isMilpOpenedSigmaFeasible_def {I S : Type*} (inst : OcmclpInstance I S)
    (m : MilpPlan inst) :
    IsMilpOpenedSigmaFeasible inst m =
      (IsMilpFeasible inst m ∧
        ∀ i t s j, ∑ r : Fin inst.numLocations, m.σ i t s j r ≤
          ∑ k : Fin (inst.numTypes j), m.x j k t) := rfl

@[simp, grind =]
theorem isMilpOpenedSigmaFeasible_iff {I S : Type*} (inst : OcmclpInstance I S)
    (m : MilpPlan inst) :
    IsMilpOpenedSigmaFeasible inst m ↔
      IsMilpFeasible inst m ∧
        ∀ i t s j, ∑ r : Fin inst.numLocations, m.σ i t s j r ≤
          ∑ k : Fin (inst.numTypes j), m.x j k t := Iff.rfl

/-- Optimality for the MILP formulation strengthened with open-site assignment bounds. -/
def IsMilpOpenedSigmaOptimal {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (m : MilpPlan inst) : Prop :=
  IsMilpOpenedSigmaFeasible inst m ∧
    ∀ m' : MilpPlan inst, IsMilpOpenedSigmaFeasible inst m' →
      coveringObjective inst m'.z ≤ coveringObjective inst m.z

theorem isMilpOpenedSigmaOptimal_def {I S : Type*} [Fintype I] [Fintype S]
    (inst : OcmclpInstance I S) (m : MilpPlan inst) :
    IsMilpOpenedSigmaOptimal inst m =
      (IsMilpOpenedSigmaFeasible inst m ∧
        ∀ m' : MilpPlan inst, IsMilpOpenedSigmaFeasible inst m' →
          coveringObjective inst m'.z ≤ coveringObjective inst m.z) := rfl

@[simp, grind =]
theorem isMilpOpenedSigmaOptimal_iff {I S : Type*} [Fintype I] [Fintype S]
    (inst : OcmclpInstance I S) (m : MilpPlan inst) :
    IsMilpOpenedSigmaOptimal inst m ↔
      IsMilpOpenedSigmaFeasible inst m ∧
        ∀ m' : MilpPlan inst, IsMilpOpenedSigmaFeasible inst m' →
          coveringObjective inst m'.z ≤ coveringObjective inst m.z := Iff.rfl

/-- Every MILP-feasible plan projects to an open-site assignment feasible plan with identical
`(x, z)` location-coverage decisions. -/
theorem IsMilpFeasible.exists_isMilpOpenedSigmaFeasible {I S : Type*} {inst : OcmclpInstance I S}
    {m : MilpPlan inst} (hm : IsMilpFeasible inst m) :
    ∃ m' : MilpPlan inst,
      IsMilpOpenedSigmaFeasible inst m' ∧ m'.toLocationPlan = m.toLocationPlan := by
  classical
  let σ' : I → Fin inst.numPeriods → S → Fin inst.numLocations → Fin inst.numLocations → ℝ :=
    fun i t s j r ↦ if ∑ k : Fin (inst.numTypes j), m.x j k t = 0 then 0 else m.σ i t s j r
  have hw_zero_of_closed : ∀ i t s j r,
      ∑ k : Fin (inst.numTypes j), m.x j k t = 0 → m.w i t s j r = 0 := by
    intro i t s j r hsum
    have hx0 : ∀ k, m.x j k t = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
        hm.locationFeasible.x_nonneg j k' t).mp hsum k (Finset.mem_univ k)
    have hu0 : m.u i j t s = 0 := by
      rw [hm.u_eq i j t s]
      exact partialAttraction_eq_zero_of_all_zero hx0
    exact le_antisymm (hu0 ▸ hm.w_le_u i t s j r) (hm.w_nonneg i t s j r)
  have hm'feas : IsMilpFeasible inst ⟨m.x, m.z, m.u, m.w, σ'⟩ := by
    refine ⟨hm.locationFeasible, hm.u_eq, hm.covering_le, ?_, ?_, ?_, hm.w_le_u,
      hm.z_mem_Icc, hm.w_nonneg, ?_⟩
    · intro i t s r
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hm.sum_sigma_col_le i t s r)
      dsimp [σ']
      split_ifs
      · exact (hm.sigma_binary i t s j r).nonneg
      · exact le_rfl
    · intro i t s j
      dsimp [σ']
      split_ifs with hz
      · simp [(hm.z_mem_Icc i t s).1]
      · exact hm.sum_sigma_row_le i t s j
    · intro i t s j r
      dsimp [σ']
      split_ifs with hz
      · rw [hw_zero_of_closed i t s j r hz, mul_zero]
      · exact hm.w_le_max_mul_sigma i t s j r
    · intro i t s j r
      dsimp [σ']
      split_ifs
      · exact isBinary_zero
      · exact hm.sigma_binary i t s j r
  refine ⟨⟨m.x, m.z, m.u, m.w, σ'⟩, ⟨hm'feas, fun i t s j ↦ ?_⟩, rfl⟩
  dsimp only [σ']
  rcases binary_sum_le_one_cases (fun k ↦ hm.locationFeasible.x_binary j k t)
      (hm.locationFeasible.sum_type_le j t) with hz | ⟨k₀, h1, h0⟩
  · have hsum0 : ∑ k : Fin (inst.numTypes j), m.x j k t = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hz k
    simp [hsum0]
  · have hsum1 : ∑ k : Fin (inst.numTypes j), m.x j k t = 1 := by
      rw [Finset.sum_eq_single k₀]
      · exact h1
      · intro k _ hne; exact h0 k hne
      · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    have hne : ∑ k : Fin (inst.numTypes j), m.x j k t ≠ 0 := by linarith
    simp only [hne, ↓reduceIte]
    rw [hsum1]
    exact (hm.sum_sigma_row_le i t s j).trans (hm.z_mem_Icc i t s).2

/-- Enforcing open-site assignment bounds preserves the optimal `(x, z)` solution set of the
MILP formulation. -/
theorem isMilpOptimal_iff_isMilpOpenedSigmaOptimal_location {I S : Type*} [Fintype I] [Fintype S]
    (inst : OcmclpInstance I S) (lp : LocationPlan inst) :
    (∃ m : MilpPlan inst, IsMilpOptimal inst m ∧ m.toLocationPlan = lp) ↔
      (∃ m : MilpPlan inst, IsMilpOpenedSigmaOptimal inst m ∧ m.toLocationPlan = lp) := by
  constructor
  · rintro ⟨m, ⟨hm, hmmax⟩, hloc⟩
    obtain ⟨m', hm', hm'loc⟩ := hm.exists_isMilpOpenedSigmaFeasible
    refine ⟨m', ⟨hm', fun m'' hm'' ↦ ?_⟩, hm'loc.trans hloc⟩
    have hm'z : m'.z = m.z := congrArg LocationPlan.z hm'loc
    rw [hm'z]
    exact hmmax m'' hm''.1
  · rintro ⟨m, ⟨hm, hmmax⟩, hloc⟩
    refine ⟨m, ⟨hm.1, fun m' hm' ↦ ?_⟩, hloc⟩
    obtain ⟨m'', hm'', hm''loc⟩ := hm'.exists_isMilpOpenedSigmaFeasible
    have hm''z : m''.z = m'.z := congrArg LocationPlan.z hm''loc
    rw [← hm''z]
    exact hmmax m'' hm''

/-- MILP feasibility fixing `m.σ i t s j r = 0` and `m.w i t s j r = 0` whenever
`inst.omfWeight i r = 0`. -/
def IsMilpZeroedRankFeasible {I S : Type*} (inst : OcmclpInstance I S)
    (m : MilpPlan inst) : Prop :=
  IsMilpFeasible inst m ∧
    ∀ i t s j r, inst.omfWeight i r = 0 → m.σ i t s j r = 0 ∧ m.w i t s j r = 0

theorem isMilpZeroedRankFeasible_def {I S : Type*} (inst : OcmclpInstance I S)
    (m : MilpPlan inst) :
    IsMilpZeroedRankFeasible inst m =
      (IsMilpFeasible inst m ∧
        ∀ i t s j r, inst.omfWeight i r = 0 → m.σ i t s j r = 0 ∧ m.w i t s j r = 0) := rfl

@[simp, grind =]
theorem isMilpZeroedRankFeasible_iff {I S : Type*} (inst : OcmclpInstance I S)
    (m : MilpPlan inst) :
    IsMilpZeroedRankFeasible inst m ↔
      IsMilpFeasible inst m ∧
        ∀ i t s j r, inst.omfWeight i r = 0 → m.σ i t s j r = 0 ∧ m.w i t s j r = 0 := Iff.rfl

/-- Optimality for the zeroed-zero-weight-rank MILP formulation. -/
def IsMilpZeroedRankOptimal {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (m : MilpPlan inst) : Prop :=
  IsMilpZeroedRankFeasible inst m ∧
    ∀ m' : MilpPlan inst, IsMilpZeroedRankFeasible inst m' →
      coveringObjective inst m'.z ≤ coveringObjective inst m.z

theorem isMilpZeroedRankOptimal_def {I S : Type*} [Fintype I] [Fintype S]
    (inst : OcmclpInstance I S) (m : MilpPlan inst) :
    IsMilpZeroedRankOptimal inst m =
      (IsMilpZeroedRankFeasible inst m ∧
        ∀ m' : MilpPlan inst, IsMilpZeroedRankFeasible inst m' →
          coveringObjective inst m'.z ≤ coveringObjective inst m.z) := rfl

@[grind =]
theorem isMilpZeroedRankOptimal_iff {I S : Type*} [Fintype I] [Fintype S]
    (inst : OcmclpInstance I S) (m : MilpPlan inst) :
    IsMilpZeroedRankOptimal inst m ↔
      IsMilpZeroedRankFeasible inst m ∧
        ∀ m' : MilpPlan inst, IsMilpZeroedRankFeasible inst m' →
          coveringObjective inst m'.z ≤ coveringObjective inst m.z := Iff.rfl

/-- Under nonnegative partial attractions, every MILP-feasible plan projects to one with
`σ_{ijr}^{ts} = w_{ijr}^{ts} = 0` wherever `λ_{ir} = 0`, preserving `(x, z)`. -/
theorem IsMilpFeasible.exists_isMilpZeroedRankFeasible {I S : Type*} {inst : OcmclpInstance I S}
    (ha : HasNonnegAttraction inst) {m : MilpPlan inst} (hm : IsMilpFeasible inst m) :
    ∃ m' : MilpPlan inst,
      IsMilpZeroedRankFeasible inst m' ∧ m'.toLocationPlan = m.toLocationPlan := by
  classical
  let σ' : I → Fin inst.numPeriods → S → Fin inst.numLocations → Fin inst.numLocations → ℝ :=
    fun i t s j r ↦ if inst.omfWeight i r = 0 then 0 else m.σ i t s j r
  let w' : I → Fin inst.numPeriods → S → Fin inst.numLocations → Fin inst.numLocations → ℝ :=
    fun i t s j r ↦ if inst.omfWeight i r = 0 then 0 else m.w i t s j r
  have hm'feas : IsMilpFeasible inst ⟨m.x, m.z, m.u, w', σ'⟩ := by
    refine ⟨hm.locationFeasible, hm.u_eq, fun i t s ↦ ?_, fun i t s r ↦ ?_, fun i t s j ↦ ?_,
      fun i t s j r ↦ ?_, fun i t s j r ↦ ?_, hm.z_mem_Icc, fun i t s j r ↦ ?_,
      fun i t s j r ↦ ?_⟩
    · refine (hm.covering_le i t s).trans_eq (Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun r _ ↦ ?_)
      dsimp [w']
      split_ifs with hz
      · simp [hz]
      · rfl
    · refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hm.sum_sigma_col_le i t s r)
      dsimp [σ']
      split_ifs
      · exact (hm.sigma_binary i t s j r).nonneg
      · exact le_rfl
    · refine (Finset.sum_le_sum fun r _ ↦ ?_).trans (hm.sum_sigma_row_le i t s j)
      dsimp [σ']
      split_ifs
      · exact (hm.sigma_binary i t s j r).nonneg
      · exact le_rfl
    · dsimp [w', σ']
      split_ifs
      · simp
      · exact hm.w_le_max_mul_sigma i t s j r
    · dsimp [w']
      split_ifs
      · rw [hm.u_eq i j t s]
        exact partialAttraction_nonneg ha hm.locationFeasible.x_nonneg i j t s
      · exact hm.w_le_u i t s j r
    · dsimp [w']
      split_ifs
      · exact le_rfl
      · exact hm.w_nonneg i t s j r
    · dsimp [σ']
      split_ifs
      · exact isBinary_zero
      · exact hm.sigma_binary i t s j r
  refine ⟨⟨m.x, m.z, m.u, w', σ'⟩, ⟨hm'feas, fun i t s j r hz ↦ ?_⟩, rfl⟩
  dsimp [σ', w']
  simp [hz]

/-- Under nonnegative partial attractions, fixing `σ_{ijr}^{ts} = w_{ijr}^{ts} = 0` wherever
`λ_{ir} = 0` preserves the optimal `(x, z)` solution set of the MILP formulation. -/
theorem isMilpOptimal_iff_isMilpZeroedRankOptimal_location {I S : Type*} [Fintype I] [Fintype S]
    {inst : OcmclpInstance I S} (ha : HasNonnegAttraction inst) (lp : LocationPlan inst) :
    (∃ m : MilpPlan inst, IsMilpOptimal inst m ∧ m.toLocationPlan = lp) ↔
      (∃ m : MilpPlan inst, IsMilpZeroedRankOptimal inst m ∧ m.toLocationPlan = lp) := by
  constructor
  · rintro ⟨m, ⟨hm, hmmax⟩, hloc⟩
    obtain ⟨m', hm', hm'loc⟩ := hm.exists_isMilpZeroedRankFeasible ha
    refine ⟨m', ⟨hm', fun m'' hm'' ↦ ?_⟩, hm'loc.trans hloc⟩
    have hm'z : m'.z = m.z := congrArg LocationPlan.z hm'loc
    rw [hm'z]
    exact hmmax m'' hm''.1
  · rintro ⟨m, ⟨hm, hmmax⟩, hloc⟩
    refine ⟨m, ⟨hm.1, fun m' hm' ↦ ?_⟩, hloc⟩
    obtain ⟨m'', hm'', hm''loc⟩ := hm'.exists_isMilpZeroedRankFeasible ha
    have hm''z : m''.z = m'.z := congrArg LocationPlan.z hm''loc
    rw [← hm''z]
    exact hmmax m'' hm''

end ValidInequalitiesAndPreprocessing

end Papers.arxiv_2305_15169
