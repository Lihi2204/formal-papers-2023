module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R.N. van Lieshout, D.T.J. van der Schaft,
   "Dynamic Discretization Discovery for the Multi-Depot Vehicle Scheduling Problem with Trip
   Shifting", arXiv:2304.05665v1, https://arxiv.org/abs/2304.05665v1. Original paper copyright (c)
   2023 R.N. van Lieshout, D.T.J. van der Schaft, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2304_05665.FullNetwork

import Mathlib.Tactic.Linarith

/-!
# Timetable Post-Processing IP and Repaired Cost-Preserving Decomposition

Formalization of Section 4.5 (`4DDD.tex:192-243`, `\label{ss:pp}`) of `arXiv:2304.05665`:

1. The single-duty post-processing integer program (`\label{formulation:pp}`,
   `IsPostProcessFeasible`, `ppObjective`, `minDutyDeviation`), equivalence with minimizing total
   absolute departure-time deviation `∑ |π_i - t_i^s|` over nonnegative integer-time feasible
   schedules, and existence of an exact minimizer (`exists_optimal_postProcess`).
2. The post-processing duty-decomposition objective `postProcessDecompObj` and two sharp repaired
   decomposition formulations preserving total operating cost
   (`IsCostPreservingPostProcessDecomp`, `isCostPreservingPostProcessDecomp_preserves_opt`, and
   `isFlowConservingPostProcessDecomp_preserves_cost`). See `PostProcessingDecomp.lean` for the
   counterexample showing why an explicit cost-bound or flow-conservation constraint is needed.

## Main declarations

- `IsPostProcessFeasible`, `isPostProcessFeasible_iff`, `ppObjective`, `shiftDeviation`,
  `minDutyDeviation`, `isIntDutySchedule_of_isPostProcessFeasible`,
  `shiftDeviation_le_ppObjective`, `isPostProcessFeasible_posNegParts`, `minDutyDeviation_le`,
  `exists_optimal_postProcess`, `minDutyDeviation_eq_zero_iff`.
- `postProcessDecompObj`, `postProcessDecompObj_def`, `IsCostPreservingPostProcessDecomp`,
  `isCostPreservingPostProcessDecomp_preserves_opt`,
  `isFlowConservingPostProcessDecomp_preserves_cost`.

## Source correspondence

Corresponds to Section 4.5 (`4DDD.tex:192-243`, `\label{ss:pp}`, `\label{formulation:pp}`,
`\label{eq:ppObj}`, `\label{eq:compat}`, `\label{eq:linkPiDelta}`, `\label{eq:deltaDom}`,
`\label{eq:piDom}`) of `arXiv:2304.05665`. Proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2304_05665

open Finset

/-! ### 1. Duty post-processing IP (`formulation:pp`, Section 4.5.1) -/

/-- Feasibility of Problem `\label{formulation:pp}` (`4DDD.tex:202-236`): departure times `π` and
nonnegative integer shift variables `δ⁺, δ⁻ ∈ {0, ..., δ^max}` satisfying travel-time
compatibility (`\label{eq:compat}`), shift linking (`\label{eq:linkPiDelta}`), deviation bounds
(`\label{eq:deltaDom}`), and nonnegative departure times (`\label{eq:piDom}`). -/
def IsPostProcessFeasible {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (π : Fin p.length → ℤ) (δPos δNeg : Fin p.length → ℕ) : Prop :=
  (∀ (i : ℕ) (hi : i + 1 < p.length),
    π ⟨i, Nat.lt_of_succ_lt hi⟩ + inst.seqTravel p[i] p[i + 1] ≤ π ⟨i + 1, hi⟩) ∧
  (∀ i : Fin p.length,
    π i = (inst.trip p[i]).schedStart + (δPos i : ℤ) - (δNeg i : ℤ)) ∧
  (∀ i : Fin p.length, δPos i ≤ inst.deltaMax ∧ δNeg i ≤ inst.deltaMax) ∧
  (∀ i : Fin p.length, 0 ≤ π i)

/-- Definitional equivalence for `IsPostProcessFeasible`. -/
theorem isPostProcessFeasible_iff {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (π : Fin p.length → ℤ) (δPos δNeg : Fin p.length → ℕ) :
    IsPostProcessFeasible inst p π δPos δNeg ↔
      (∀ (i : ℕ) (hi : i + 1 < p.length),
        π ⟨i, Nat.lt_of_succ_lt hi⟩ + inst.seqTravel p[i] p[i + 1] ≤ π ⟨i + 1, hi⟩) ∧
      (∀ i : Fin p.length,
        π i = (inst.trip p[i]).schedStart + (δPos i : ℤ) - (δNeg i : ℤ)) ∧
      (∀ i : Fin p.length, δPos i ≤ inst.deltaMax ∧ δNeg i ≤ inst.deltaMax) ∧
      (∀ i : Fin p.length, 0 ≤ π i) :=
  Iff.rfl

/-- Objective function `∑_{i ∈ p} (δ⁺_i + δ⁻_i)` of `\label{formulation:pp}` (`4DDD.tex:208`). -/
def ppObjective {M : Type*} (p : List M) (δPos δNeg : Fin p.length → ℕ) : ℕ :=
  ∑ i : Fin p.length, (δPos i + δNeg i)

/-- Definitional unfolding of `ppObjective`. -/
theorem ppObjective_def {M : Type*} (p : List M) (δPos δNeg : Fin p.length → ℕ) :
    ppObjective p δPos δNeg = ∑ i : Fin p.length, (δPos i + δNeg i) := rfl

/-- Total absolute departure-time deviation `∑_{i ∈ p} |π_i - t_i^s|` of schedule `π`. -/
def shiftDeviation {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (π : Fin p.length → ℤ) : ℕ :=
  ∑ i : Fin p.length, (π i - (inst.trip p[i]).schedStart).natAbs

/-- Definitional unfolding of `shiftDeviation`. -/
theorem shiftDeviation_def {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (π : Fin p.length → ℤ) :
    shiftDeviation inst p π = ∑ i : Fin p.length, (π i - (inst.trip p[i]).schedStart).natAbs :=
  rfl

/-- Every feasible solution of `\label{formulation:pp}` gives a valid integer-time duty
schedule. -/
theorem isIntDutySchedule_of_isPostProcessFeasible {L D M : Type*} (inst : MDVSPTS L D M)
    {p : List M} {π : Fin p.length → ℤ} {δPos δNeg : Fin p.length → ℕ}
    (h : IsPostProcessFeasible inst p π δPos δNeg) :
    IsIntDutySchedule inst p π ∧ ∀ i : Fin p.length, 0 ≤ π i := by
  refine ⟨⟨fun i ↦ ?_, h.1⟩, h.2.2.2⟩
  have hlink := h.2.1 i
  have hdom := h.2.2.1 i
  omega

/-- The post-processing objective dominates the absolute timetable deviation `shiftDeviation`. -/
theorem shiftDeviation_le_ppObjective {L D M : Type*} (inst : MDVSPTS L D M) {p : List M}
    {π : Fin p.length → ℤ} {δPos δNeg : Fin p.length → ℕ}
    (h : IsPostProcessFeasible inst p π δPos δNeg) :
    shiftDeviation inst p π ≤ ppObjective p δPos δNeg := by
  rw [shiftDeviation_def, ppObjective_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlink := h.2.1 i
  have hdiff : π i - (inst.trip p[i]).schedStart = (δPos i : ℤ) - (δNeg i : ℤ) := by omega
  rw [hdiff]
  omega

/-- Any nonnegative integer-time duty schedule induces a feasible solution to
`\label{formulation:pp}` whose objective equals `shiftDeviation`. -/
theorem isPostProcessFeasible_posNegParts {L D M : Type*} (inst : MDVSPTS L D M) {p : List M}
    {π : Fin p.length → ℤ} (hsched : IsIntDutySchedule inst p π)
    (hnonneg : ∀ i : Fin p.length, 0 ≤ π i) :
    let δPos : Fin p.length → ℕ := fun i ↦ (π i - (inst.trip p[i]).schedStart).toNat
    let δNeg : Fin p.length → ℕ := fun i ↦ ((inst.trip p[i]).schedStart - π i).toNat
    IsPostProcessFeasible inst p π δPos δNeg ∧
    ppObjective p δPos δNeg = shiftDeviation inst p π := by
  intro δPos δNeg
  refine ⟨⟨hsched.2, fun i ↦ ?_, fun i ↦ ?_, hnonneg⟩, ?_⟩
  · dsimp only [δPos, δNeg]
    omega
  · have hwin := hsched.1 i
    dsimp only [δPos, δNeg]
    omega
  · rw [ppObjective_def, shiftDeviation_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [δPos, δNeg]
    omega

/-- Finite candidate space of bounded shift pairs `(δ⁺, δ⁻)` feasible for `\label{formulation:pp}`
on duty `p`. -/
noncomputable def ppCandidateSet {L D M : Type*} (inst : MDVSPTS L D M) (p : List M) :
    Finset ((Fin p.length → Fin (inst.deltaMax + 1)) ×
      (Fin p.length → Fin (inst.deltaMax + 1))) := by
  classical
  exact Finset.univ.filter fun q ↦
    IsPostProcessFeasible inst p
      (fun i ↦ (inst.trip p[i]).schedStart + (q.1 i : ℤ) - (q.2 i : ℤ))
      (fun i ↦ (q.1 i).1) (fun i ↦ (q.2 i).1)

/-- Membership characterization for `ppCandidateSet`. -/
theorem mem_ppCandidateSet_iff {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (q : (Fin p.length → Fin (inst.deltaMax + 1)) ×
      (Fin p.length → Fin (inst.deltaMax + 1))) :
    q ∈ ppCandidateSet inst p ↔
      IsPostProcessFeasible inst p
        (fun i ↦ (inst.trip p[i]).schedStart + (q.1 i : ℤ) - (q.2 i : ℤ))
        (fun i ↦ (q.1 i).1) (fun i ↦ (q.2 i).1) := by
  classical
  dsimp only [ppCandidateSet]
  simp only [mem_filter, mem_univ, true_and]

private theorem exists_ppCandidate_of_isPostProcessFeasible {L D M : Type*}
    (inst : MDVSPTS L D M) {p : List M} {π : Fin p.length → ℤ} {δPos δNeg : Fin p.length → ℕ}
    (h : IsPostProcessFeasible inst p π δPos δNeg) :
    ∃ q ∈ ppCandidateSet inst p,
      ppObjective p (fun i ↦ (q.1 i).1) (fun i ↦ (q.2 i).1) = ppObjective p δPos δNeg := by
  let q : (Fin p.length → Fin (inst.deltaMax + 1)) ×
      (Fin p.length → Fin (inst.deltaMax + 1)) :=
    (fun i ↦ ⟨δPos i, Nat.lt_succ_of_le (h.2.2.1 i).1⟩,
     fun i ↦ ⟨δNeg i, Nat.lt_succ_of_le (h.2.2.1 i).2⟩)
  refine ⟨q, (mem_ppCandidateSet_iff inst p q).mpr ?_, rfl⟩
  have hpi : (fun i ↦ (inst.trip p[i]).schedStart + (q.1 i : ℤ) - (q.2 i : ℤ)) = π := by
    ext i; exact (h.2.1 i).symm
  rw [hpi]
  exact h

/-- Minimum timetable deviation `δ_p` achievable by Problem `\label{formulation:pp}` for duty `p`
(`4DDD.tex:242`), defined as `0` when no nonnegative feasible schedule exists. -/
noncomputable def minDutyDeviation {L D M : Type*} (inst : MDVSPTS L D M) (p : List M) : ℕ :=
  let imgs := (ppCandidateSet inst p).image fun q ↦
    ppObjective p (fun i ↦ (q.1 i).1) (fun i ↦ (q.2 i).1)
  if h : imgs.Nonempty then imgs.min' h else 0

/-- Any feasible solution of `\label{formulation:pp}` has objective at least `minDutyDeviation`. -/
theorem minDutyDeviation_le {L D M : Type*} (inst : MDVSPTS L D M) {p : List M}
    {π : Fin p.length → ℤ} {δPos δNeg : Fin p.length → ℕ}
    (h : IsPostProcessFeasible inst p π δPos δNeg) :
    minDutyDeviation inst p ≤ ppObjective p δPos δNeg := by
  obtain ⟨q, hq, hobj⟩ := exists_ppCandidate_of_isPostProcessFeasible inst h
  dsimp only [minDutyDeviation]
  split_ifs with hne
  · rw [← hobj]
    exact Finset.min'_le _ _ (mem_image.mpr ⟨q, hq, rfl⟩)
  · exfalso; exact hne ⟨_, mem_image.mpr ⟨q, hq, rfl⟩⟩

/-- Existence of an optimal solution to `\label{formulation:pp}` achieving `minDutyDeviation`
whenever `p` admits a nonnegative integer-time feasible schedule. -/
theorem exists_optimal_postProcess {L D M : Type*} (inst : MDVSPTS L D M) {p : List M}
    (hex : ∃ π : Fin p.length → ℤ, IsIntDutySchedule inst p π ∧ ∀ i, 0 ≤ π i) :
    ∃ (πStar : Fin p.length → ℤ) (δPosStar δNegStar : Fin p.length → ℕ),
      IsPostProcessFeasible inst p πStar δPosStar δNegStar ∧
      ppObjective p δPosStar δNegStar = minDutyDeviation inst p ∧
      shiftDeviation inst p πStar = minDutyDeviation inst p ∧
      (∀ (π : Fin p.length → ℤ) (δPos δNeg : Fin p.length → ℕ),
        IsPostProcessFeasible inst p π δPos δNeg →
        ppObjective p δPosStar δNegStar ≤ ppObjective p δPos δNeg) ∧
      (∀ π : Fin p.length → ℤ, IsIntDutySchedule inst p π → (∀ i, 0 ≤ π i) →
        shiftDeviation inst p πStar ≤ shiftDeviation inst p π) := by
  classical
  obtain ⟨π₀, hsched₀, hnn₀⟩ := hex
  obtain ⟨hfeas₀, _⟩ := isPostProcessFeasible_posNegParts inst hsched₀ hnn₀
  obtain ⟨q₀, hq₀, _⟩ := exists_ppCandidate_of_isPostProcessFeasible inst hfeas₀
  let imgs := (ppCandidateSet inst p).image fun q ↦
    ppObjective p (fun i ↦ (q.1 i).1) (fun i ↦ (q.2 i).1)
  have hne : imgs.Nonempty := ⟨_, mem_image.mpr ⟨q₀, hq₀, rfl⟩⟩
  obtain ⟨qStar, hqStar, hmin_eq⟩ := mem_image.mp (imgs.min'_mem hne)
  let πStar : Fin p.length → ℤ := fun i ↦
    (inst.trip p[i]).schedStart + (qStar.1 i : ℤ) - (qStar.2 i : ℤ)
  let δPosStar : Fin p.length → ℕ := fun i ↦ (qStar.1 i).1
  let δNegStar : Fin p.length → ℕ := fun i ↦ (qStar.2 i).1
  have hfeasStar : IsPostProcessFeasible inst p πStar δPosStar δNegStar :=
    (mem_ppCandidateSet_iff inst p qStar).mp hqStar
  have hmin_def : minDutyDeviation inst p = imgs.min' hne := by
    dsimp only [minDutyDeviation]
    split_ifs with h
    · rfl
    · exact absurd hne h
  have hobj_eq : ppObjective p δPosStar δNegStar = minDutyDeviation inst p := by
    rw [hmin_def]; exact hmin_eq
  have hopt : ∀ (π : Fin p.length → ℤ) (δPos δNeg : Fin p.length → ℕ),
      IsPostProcessFeasible inst p π δPos δNeg →
      ppObjective p δPosStar δNegStar ≤ ppObjective p δPos δNeg := fun π δP δN h ↦
    hobj_eq ▸ minDutyDeviation_le inst h
  have hdev_ge : minDutyDeviation inst p ≤ shiftDeviation inst p πStar := by
    obtain ⟨hfp, heqp⟩ := isPostProcessFeasible_posNegParts inst
      (isIntDutySchedule_of_isPostProcessFeasible inst hfeasStar).1
      (isIntDutySchedule_of_isPostProcessFeasible inst hfeasStar).2
    rw [← heqp]
    exact minDutyDeviation_le inst hfp
  have hdev_eq : shiftDeviation inst p πStar = minDutyDeviation inst p :=
    le_antisymm (hobj_eq ▸ shiftDeviation_le_ppObjective inst hfeasStar) hdev_ge
  refine ⟨πStar, δPosStar, δNegStar, hfeasStar, hobj_eq, hdev_eq, hopt, fun π hs hnn ↦ ?_⟩
  obtain ⟨hfp, heqp⟩ := isPostProcessFeasible_posNegParts inst hs hnn
  rw [hdev_eq, ← heqp]
  exact minDutyDeviation_le inst hfp

/-- `minDutyDeviation inst p = 0` iff the unshifted schedule `i ↦ (inst.trip p[i]).schedStart` is
nonnegative and integer-time feasible. -/
theorem minDutyDeviation_eq_zero_iff {L D M : Type*} (inst : MDVSPTS L D M) {p : List M}
    (hex : ∃ π : Fin p.length → ℤ, IsIntDutySchedule inst p π ∧ ∀ i, 0 ≤ π i) :
    minDutyDeviation inst p = 0 ↔
      IsIntDutySchedule inst p (fun i ↦ (inst.trip p[i]).schedStart) ∧
        ∀ i : Fin p.length, 0 ≤ (inst.trip p[i]).schedStart := by
  constructor
  · intro h0
    obtain ⟨πStar, _, _, hfeas, _, hdev, _, _⟩ :=
      exists_optimal_postProcess inst hex
    rw [h0] at hdev
    rw [shiftDeviation_def, Finset.sum_eq_zero_iff] at hdev
    have hπeq : πStar = fun i ↦ (inst.trip p[i]).schedStart := by
      ext i
      have hi := hdev i (mem_univ i)
      omega
    have hsched := isIntDutySchedule_of_isPostProcessFeasible inst hfeas
    rw [hπeq] at hsched
    exact hsched
  · rintro ⟨hsched, hnn⟩
    have hfeas : IsPostProcessFeasible inst p (fun i ↦ (inst.trip p[i]).schedStart)
        (fun _ ↦ 0) (fun _ ↦ 0) :=
      ⟨hsched.2, fun _ ↦ by simp, fun _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩, hnn⟩
    have hobj0 : ppObjective p (fun _ ↦ (0 : ℕ)) (fun _ ↦ 0) = 0 := by
      simp [ppObjective_def]
    exact Nat.eq_zero_of_le_zero (hobj0 ▸ minDutyDeviation_le inst hfeas)

/-! ### 2. Post-processing objective and sharp repaired decomposition formulations -/

/-- Objective `∑_{p ∈ P} δ_p z_p` of the post-processing duty-decomposition binary program
(`4DDD.tex:241`). -/
noncomputable def postProcessDecompObj {L D M : Type*} (inst : MDVSPTS L D M)
    (P : Finset (List M)) (z : List M → ℝ) : ℝ :=
  ∑ p ∈ P, (minDutyDeviation inst p : ℝ) * z p

/-- Definitional unfolding of `postProcessDecompObj`. -/
theorem postProcessDecompObj_def {L D M : Type*} (inst : MDVSPTS L D M)
    (P : Finset (List M)) (z : List M → ℝ) :
    postProcessDecompObj inst P z = ∑ p ∈ P, (minDutyDeviation inst p : ℝ) * z p := rfl

/-- Depot-indexed post-processing duty-decomposition selector enforcing binary selection, full trip
coverage, and an explicit total operating-cost bound `∑ p ∈ P, cost(p) * z_p ≤ costBound`. -/
def IsCostPreservingPostProcessDecomp {L D M : Type*} [DecidableEq M]
    (inst : MDVSPTS L D M) (P : Finset (VehicleDuty D M)) (z : VehicleDuty D M → ℝ)
    (costBound : ℤ) : Prop :=
  (∀ p ∈ P, Optimization.IsBinary (z p)) ∧
  (∀ m : M, (∑ p ∈ P.filter (fun p ↦ m ∈ p.trips), z p) = 1) ∧
  (∑ p ∈ P, (p.cost inst : ℝ) * z p) ≤ (costBound : ℝ)

/-- Definitional equivalence for `IsCostPreservingPostProcessDecomp`. -/
theorem isCostPreservingPostProcessDecomp_iff {L D M : Type*} [DecidableEq M]
    (inst : MDVSPTS L D M) (P : Finset (VehicleDuty D M)) (z : VehicleDuty D M → ℝ)
    (costBound : ℤ) :
    IsCostPreservingPostProcessDecomp inst P z costBound ↔
      (∀ p ∈ P, Optimization.IsBinary (z p)) ∧
      (∀ m : M, (∑ p ∈ P.filter (fun p ↦ m ∈ p.trips), z p) = 1) ∧
      (∑ p ∈ P, (p.cost inst : ℝ) * z p) ≤ (costBound : ℝ) :=
  Iff.rfl

/-- Sharp repair (cost-bound constraint): any feasible solution of
`IsCostPreservingPostProcessDecomp` on implementable candidate duties yields a continuous-time
feasible `IsFullSchedule` of operating cost at most `costBound` (preserving optimality when
`costBound = OPT`). -/
theorem isCostPreservingPostProcessDecomp_preserves_opt {L D M : Type*} [DecidableEq M]
    (inst : MDVSPTS L D M) (P : Finset (VehicleDuty D M)) (z : VehicleDuty D M → ℝ)
    (costBound : ℤ) (hne : ∀ p ∈ P, p.trips ≠ []) (hnodup : ∀ p ∈ P, p.trips.Nodup)
    (hfeas : ∀ p ∈ P, IsIntFeasibleDuty inst p.trips)
    (hz : IsCostPreservingPostProcessDecomp inst P z costBound) :
    let sel := (P.filter fun p ↦ z p = 1).toList
    IsFullSchedule sel ∧
    (∀ d ∈ sel, IsContinuousFeasibleDuty inst d.trips) ∧
    totalDutyCost inst sel ≤ costBound := by
  classical
  intro sel
  have hcov_is : IsFullSchedule sel := by
    refine ⟨fun d hd ↦ hne d (Finset.mem_filter.mp (Finset.mem_toList.mp hd)).1, fun m ↦ ?_⟩
    have hcov := hz.2.1 m
    have hcast : (((sel.map fun d ↦ d.trips.count m).sum : ℕ) : ℝ) =
        ∑ p ∈ P.filter (fun p ↦ z p = 1), (p.trips.count m : ℝ) := by
      dsimp only [sel]
      rw [Finset.sum_map_toList, Nat.cast_sum]
    have hsum_sel : ∑ p ∈ P.filter (fun p ↦ z p = 1), (p.trips.count m : ℝ) =
        ∑ p ∈ P.filter (fun p ↦ m ∈ p.trips), z p := by
      have h1 : ∀ p ∈ P,
          (if z p = 1 then (p.trips.count m : ℝ) else 0) = if m ∈ p.trips then z p else 0 := by
        intro p hp
        rcases (Optimization.isBinary_iff (z p)).mp (hz.1 p hp) with hz0 | hz1
        · simp [hz0]
        · rw [hz1]; simp only [↓reduceIte]
          by_cases hm : m ∈ p.trips
          · have hc : p.trips.count m = 1 :=
              le_antisymm ((List.nodup_iff_count_le_one.mp (hnodup p hp)) m)
                (List.count_pos_iff.mpr hm)
            simp [hm, hc]
          · simp [hm, List.count_eq_zero.mpr hm]
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl h1
    have hreal : (((sel.map fun d ↦ d.trips.count m).sum : ℕ) : ℝ) = (1 : ℕ) := by
      simpa [hsum_sel] using hcast.trans (hsum_sel.trans hcov)
    exact Nat.cast_injective hreal
  refine ⟨hcov_is, fun d hd ↦ (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst d.trips).mpr
    (hfeas d (Finset.mem_filter.mp (Finset.mem_toList.mp hd)).1), ?_⟩
  have hcost_cast : (totalDutyCost inst sel : ℝ) =
      ∑ p ∈ P.filter (fun p ↦ z p = 1), (p.cost inst : ℝ) := by
    rw [totalDutyCost_def]
    dsimp only [sel]
    rw [Finset.sum_map_toList, Int.cast_sum]
  have hcost_eq : ∑ p ∈ P.filter (fun p ↦ z p = 1), (p.cost inst : ℝ) =
      ∑ p ∈ P, (p.cost inst : ℝ) * z p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases (Optimization.isBinary_iff (z p)).mp (hz.1 p hp) with hz0 | hz1
    · simp [hz0]
    · simp [hz1]
  have hle_r : (totalDutyCost inst sel : ℝ) ≤ (costBound : ℝ) :=
    (hcost_cast.trans hcost_eq).le.trans hz.2.2
  exact_mod_cast hle_r

private def layerOpenDutyCost {L D M : Type*} (inst : MDVSPTS L D M) (d : D) (l : L) : List M → ℤ
  | [] => inst.vehOutCost d + inst.tau (inst.depotLoc d) l
  | m₀ :: rest => inst.vehOutCost d + inst.tau (inst.depotLoc d) (inst.trip m₀).startLoc +
      tailDeadheadCost inst l rest m₀

private theorem layerOpenDutyCost_triangle {L D M : Type*} (inst : MDVSPTS L D M)
    (d : D) (k l : L) :
    ∀ ms : List M, layerOpenDutyCost inst d l ms ≤ layerOpenDutyCost inst d k ms + inst.tau k l
  | [] => by simp only [layerOpenDutyCost]; linarith [inst.tau_triangle (inst.depotLoc d) k l]
  | m₀ :: rest => by
    have htail : ∀ (r : List M) (mPrev : M),
        tailDeadheadCost inst l r mPrev ≤ tailDeadheadCost inst k r mPrev + inst.tau k l := by
      intro r; induction r with
      | nil => intro _; exact inst.tau_triangle _ k l
      | cons a r' ih => intro _; simp only [tailDeadheadCost_cons]; linarith [ih a]
    simp only [layerOpenDutyCost]; linarith [htail rest m₀]

private theorem tailDeadheadCost_append_singleton_pp {L D M : Type*} (inst : MDVSPTS L D M)
    (rest : List M) (mPrev m : M) (l : L) :
    tailDeadheadCost inst l (rest ++ [m]) mPrev =
      tailDeadheadCost inst (inst.trip m).startLoc rest mPrev +
        inst.tau (inst.trip m).endLoc l := by
  induction rest generalizing mPrev with
  | nil => simp
  | cons a r ih => simp [ih a, add_assoc]

private theorem duty_cost_le_walkCost_of_layer {L D M : Type*} {nodes : L → Finset ℤ}
    (inst : MDVSPTS L D M) (layer : TimeSpaceLayer L M nodes)
    (htrip : ∀ m k t l t', layer.hasTrip m k t l t' →
      k = (inst.trip m).startLoc ∧ l = (inst.trip m).endLoc) (d : D) :
    ∀ {v : LayerNode L nodes} (w : TauCeti.ArrowWalk (LayerArc layer) .depotStart v),
      (∀ l t hl, v = .at l t hl →
        layerOpenDutyCost inst d l (walkTrips w) ≤
          TauCeti.walkCost (layerArcCost inst layer d) w) ∧
      (v = .depotEnd → walkTrips w ≠ [] →
        (⟨d, walkTrips w⟩ : VehicleDuty D M).cost inst ≤
          TauCeti.walkCost (layerArcCost inst layer d) w) := by
  intro v w; induction w with
  | nil => exact ⟨(fun _ _ _ h ↦ nomatch h), fun h ↦ nomatch h⟩
  | @cons wMid vEnd p e ih =>
    obtain ⟨ih_at, _⟩ := ih
    have step_wc : TauCeti.walkCost (layerArcCost inst layer d)
        (@Quiver.Path.cons _ ⟨LayerArc layer⟩ _ _ _ p e) =
        TauCeti.walkCost (layerArcCost inst layer d) p + layerArcCost inst layer d e := rfl
    have step_wt : walkTrips (@Quiver.Path.cons _ ⟨LayerArc layer⟩ _ _ _ p e) =
        walkTrips p ++ (match e with | .trip m _ => [m] | _ => []) := by
      change walkTrips (TauCeti.ArrowWalk.cons p e) = _
      rw [walkTrips_cons]; cases e <;> rfl
    cases e with
    | @pullOut l t hl hpo =>
      cases p with
      | nil =>
        refine ⟨fun l' t' hl' h ↦ ?_, fun h ↦ nomatch h⟩
        cases h; rw [step_wc, step_wt, layerArcCost_pullOut]
        simp [layerOpenDutyCost, walkTrips_nil]
      | cons _ e' => exfalso; cases e'
    | @pullIn l t hl hpi =>
      have hcost := ih_at l t hl rfl
      refine ⟨(fun _ _ _ h ↦ nomatch h), fun _ hne ↦ ?_⟩
      rw [step_wt, List.append_nil] at hne
      rw [step_wc, step_wt, List.append_nil, layerArcCost_pullIn]
      rcases hwt : walkTrips p with _ | ⟨m₀, rest⟩
      · exact absurd hwt hne
      · have htri := layerOpenDutyCost_triangle inst d l (inst.depotLoc d) (m₀ :: rest)
        simp only [VehicleDuty.cost_cons, hwt, layerOpenDutyCost] at htri hcost ⊢
        linarith
    | @deadhead k l t t' hk hl hdh =>
      have hcost := ih_at k t hk rfl
      refine ⟨fun l' t'' hl' h ↦ ?_, fun h ↦ nomatch h⟩
      cases h; rw [step_wc, step_wt, layerArcCost_deadhead]; simp only [List.append_nil]
      linarith [layerOpenDutyCost_triangle inst d k l (walkTrips p)]
    | @wait l t t' ht ht' hwait =>
      have hcost := ih_at l t ht rfl
      refine ⟨fun l' t'' hl' h ↦ ?_, fun h ↦ nomatch h⟩
      cases h; rw [step_wc, step_wt, layerArcCost_wait, add_zero]
      simpa only [List.append_nil] using hcost
    | @trip k l t t' hk hl m htr =>
      have hcost := ih_at k t hk rfl
      obtain ⟨hk_eq, hl_eq⟩ := htrip m k t l t' htr
      refine ⟨fun l' t'' hl' h ↦ ?_, fun h ↦ nomatch h⟩
      cases h; rw [step_wc, step_wt, layerArcCost_trip, add_zero]
      rcases hwt : walkTrips p with _ | ⟨m₀, rest⟩
      · simpa [layerOpenDutyCost, hwt, hk_eq, hl_eq, inst.tau_self] using hcost
      · simpa [layerOpenDutyCost, hwt, tailDeadheadCost_append_singleton_pp, hk_eq, hl_eq,
          inst.tau_self, add_assoc] using hcost

private theorem sum_filter_depot {α D : Type*} [Fintype D] [DecidableEq D]
    (s : Finset α) (dep : α → D) (f : α → ℤ) :
    (∑ p ∈ s, f p) = ∑ d : D, ∑ p ∈ s.filter (fun p ↦ dep p = d), f p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]
    have hsplit : ∀ d : D,
        (∑ p ∈ (insert a s).filter (fun p ↦ dep p = d), f p) =
          (if dep a = d then f a else 0) + ∑ p ∈ s.filter (fun p ↦ dep p = d), f p := fun d ↦ by
      by_cases hda : dep a = d
      · have han : a ∉ s.filter (fun p ↦ dep p = d) := fun h ↦ ha (Finset.mem_filter.mp h).1
        rw [Finset.filter_insert]
        simp only [hda, ↓reduceIte, Finset.sum_insert han]
      · rw [Finset.filter_insert]
        simp only [hda, ↓reduceIte, zero_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp

/-- Sharp repair (arc-flow multiplicity conservation): if selected candidate duties `p ∈ P` with
`z p = 1` are realized by depot-to-depot walks `w p` whose combined arc-flow assignment on each
depot layer `d` does not exceed `x d`, then the selected full schedule incurs total operating cost
at most `networkFlowCost inst layer x`. -/
theorem isFlowConservingPostProcessDecomp_preserves_cost {L D M : Type*} [Fintype L] [Fintype D]
    [Fintype M] [DecidableEq D] [DecidableEq M] {nodes : L → Finset ℤ}
    (inst : MDVSPTS L D M) (layer : TimeSpaceLayer L M nodes)
    (htrip : ∀ m k t l t', layer.hasTrip m k t l t' →
      k = (inst.trip m).startLoc ∧ l = (inst.trip m).endLoc)
    (x : D → TauCeti.Assignment (LayerArc layer) ℤ)
    (P : Finset (VehicleDuty D M)) (z : VehicleDuty D M → ℝ)
    (w : VehicleDuty D M → TauCeti.ArrowWalk (LayerArc layer) .depotStart .depotEnd)
    (hne : ∀ p ∈ P, p.trips ≠ []) (hnodup : ∀ p ∈ P, p.trips.Nodup)
    (hfeas : ∀ p ∈ P, IsIntFeasibleDuty inst p.trips)
    (hwt : ∀ p ∈ P, walkTrips (w p) = p.trips)
    (hbin : ∀ p ∈ P, Optimization.IsBinary (z p))
    (hcov : ∀ m : M, (∑ p ∈ P.filter (fun p ↦ m ∈ p.trips), z p) = 1)
    (hflowCons : ∀ d : D,
      (∑ p ∈ P.filter (fun p ↦ p.depot = d ∧ z p = 1),
        TauCeti.walkAssignment (w p) (1 : ℤ)) ≤ x d) :
    let sel := (P.filter fun p ↦ z p = 1).toList
    IsFullSchedule sel ∧
    (∀ d ∈ sel, IsContinuousFeasibleDuty inst d.trips) ∧
    totalDutyCost inst sel ≤ networkFlowCost inst layer x := by
  classical
  intro sel
  have hcostBound : (∑ p ∈ P, (p.cost inst : ℝ) * z p) ≤
      (networkFlowCost inst layer x : ℝ) := by
    have hcost_cast : (∑ p ∈ P, (p.cost inst : ℝ) * z p) =
        ((∑ p ∈ P.filter (fun p ↦ z p = 1), p.cost inst : ℤ) : ℝ) := by
      rw [Finset.sum_filter]
      push_cast
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases (Optimization.isBinary_iff (z p)).mp (hbin p hp) with hz0 | hz1
      · simp [hz0]
      · simp [hz1]
    rw [hcost_cast]
    refine Int.cast_le.mpr ?_
    have hpart : (∑ p ∈ P.filter (fun p ↦ z p = 1), p.cost inst) =
        ∑ d : D, ∑ p ∈ P.filter (fun p ↦ p.depot = d ∧ z p = 1), p.cost inst := by
      rw [sum_filter_depot (P.filter fun p ↦ z p = 1) VehicleDuty.depot (VehicleDuty.cost inst)]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr
        (by ext p; simp only [Finset.mem_filter]; tauto) fun _ _ ↦ rfl
    rw [hpart, networkFlowCost_def]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hwalk : ∑ p ∈ P.filter (fun p ↦ p.depot = d ∧ z p = 1), p.cost inst ≤
        ∑ p ∈ P.filter (fun p ↦ p.depot = d ∧ z p = 1),
          TauCeti.walkCost (layerArcCost inst layer d) (w p) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      simp only [Finset.mem_filter] at hp
      have hp_eq : (⟨d, walkTrips (w p)⟩ : VehicleDuty D M) = p := by
        ext : 1
        · exact hp.2.1.symm
        · exact hwt p hp.1
      have hwb := (duty_cost_le_walkCost_of_layer inst layer htrip d (w p)).2 rfl
        (hwt p hp.1 ▸ hne p hp.1)
      rw [hp_eq] at hwb
      exact hwb
    have hassign : ∑ p ∈ P.filter (fun p ↦ p.depot = d ∧ z p = 1),
          TauCeti.walkCost (layerArcCost inst layer d) (w p) =
        TauCeti.assignmentCost (layerArcCost inst layer d)
          (∑ p ∈ P.filter (fun p ↦ p.depot = d ∧ z p = 1),
            TauCeti.walkAssignment (w p) (1 : ℤ)) := by
      have hsum_as : ∀ s : Finset (VehicleDuty D M),
          TauCeti.assignmentCost (layerArcCost inst layer d)
              (∑ p ∈ s, TauCeti.walkAssignment (w p) (1 : ℤ)) =
            ∑ p ∈ s, TauCeti.assignmentCost (layerArcCost inst layer d)
              (TauCeti.walkAssignment (w p) (1 : ℤ)) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, TauCeti.assignmentCost_add_right, Finset.sum_insert ha, ih]
      rw [hsum_as]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [TauCeti.assignmentCost_walkAssignment, smul_eq_mul, one_mul]
    have hmono : TauCeti.assignmentCost (layerArcCost inst layer d)
          (∑ p ∈ P.filter (fun p ↦ p.depot = d ∧ z p = 1),
            TauCeti.walkAssignment (w p) (1 : ℤ)) ≤
        TauCeti.assignmentCost (layerArcCost inst layer d) (x d) := by
      simp only [TauCeti.assignmentCost_def, smul_eq_mul]
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
        Finset.sum_le_sum fun e _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hflowCons d u v e) (layerArcCost_nonneg inst layer d e)
    exact hwalk.trans (hassign.le.trans hmono)
  exact isCostPreservingPostProcessDecomp_preserves_opt inst P z (networkFlowCost inst layer x)
    hne hnodup hfeas ⟨hbin, hcov, hcostBound⟩

end Papers.arxiv_2304_05665
