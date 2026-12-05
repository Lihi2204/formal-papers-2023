module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoriya Nikitina, Sergejs Rogovs,
   Matthias Gerdts, "Piecewise linear value function approximations in nonlinear dynamic
   scheduling problems with VTOLs", arXiv:2303.03351, https://arxiv.org/abs/2303.03351. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03351.KruzhkovSolver

/-!
# Forward Optimal Trajectory Recursion (`arXiv:2303.03351`, §4.3)

Formalization of Section 4.3 of *Piecewise linear value function
approximations in nonlinear dynamic scheduling problems with VTOLs* (`arXiv:2303.03351`):

1. **Grid start-time rounding (`vtolGridRoundUpIdx`, `vtolGridRoundUpTime`)**: ceiling rounding
   of continuous optimal start times `t^*_i` onto `Scheduling.gridTime t₀ h`, with minimality
   (`vtolGridRoundUpIdx_le_iff`) and one-step tightness bounds (`le_vtolGridRoundUpTime`,
   `vtolGridRoundUpTime_lt`).
2. **Forward Euler rollout and Bellman/Kružkov feedback (`vtolForwardTrajectory`,
   `IsVTOLOptimalFeedbackControl`)**: state recursion via `Dynamics.stateRollout`, equivalence
   with Kružkov supremum maximization (`isVTOLOptimalFeedbackControl_iff_kruzhkov`), and
   exact stopping criterion `vtolReachCost = 0 ↔ ∈ Ω_T` (`vtolTrajectory_stopping_iff`).
3. **Optimal control existence and termination (`exists_isVTOLOptimalFeedbackControl_of_ne_top`,
   `exists_optimal_vtolForwardTrajectory`)**: proves existence of a Bellman-optimal unit-sphere
   feedback control whenever `vtolReachCost ≠ ⊤` and constructs a complete finite-step optimal
   trajectory terminating on `fleet.target`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_03351`:

- `vtolGridRoundUpIdx`, `vtolGridRoundUpTime`, `vtolGridRoundUpIdx_le_iff`,
  `le_vtolGridRoundUpTime`, `vtolGridRoundUpTime_lt`.
- `vtolForwardTrajectory`, `vtolForwardTrajectory_zero`, `vtolForwardTrajectory_succ`,
  `vtolForwardTrajectory_add`.
- `IsVTOLOptimalFeedbackControl`, `isVTOLOptimalFeedbackControl_iff_bellman`,
  `isVTOLOptimalFeedbackControl_iff_kruzhkov`, `vtolTrajectory_stopping_iff`,
  `exists_isVTOLOptimalFeedbackControl_of_ne_top`, `exists_optimal_vtolForwardTrajectory`.

## Source correspondence

In `manuscript.tex`:
- Rounding `t^*_i` to grid nodes `t_{k_i}` (`manuscript.tex:669`): `vtolGridRoundUpIdx`,
  `vtolGridRoundUpTime`, `le_vtolGridRoundUpTime`, `vtolGridRoundUpTime_lt`.
- Forward trajectory recursion and stopping (`manuscript.tex:671-676`): `vtolForwardTrajectory`,
  `IsVTOLOptimalFeedbackControl`, `vtolTrajectory_stopping_iff`,
  `exists_optimal_vtolForwardTrajectory`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03351

open Filter MeasureTheory PaperLib Set Topology
open scoped ENNReal

section ForwardTrajectory

/-- Grid index `k_i = ⌈(t^* - t₀) / h⌉` obtained by rounding continuous start time `t^*` up to
the next node of `Scheduling.gridTime t₀ h`. -/
noncomputable def vtolGridRoundUpIdx (t₀ h tStar : ℝ) : ℕ :=
  Nat.ceil ((tStar - t₀) / h)

/-- Definitional unfolding of `vtolGridRoundUpIdx`. -/
theorem vtolGridRoundUpIdx_def (t₀ h tStar : ℝ) :
    vtolGridRoundUpIdx t₀ h tStar = Nat.ceil ((tStar - t₀) / h) := rfl

/-- Rounded-up grid start time `t_{k_i} = t₀ + k_i * h`. -/
noncomputable def vtolGridRoundUpTime (t₀ h tStar : ℝ) : ℝ :=
  Scheduling.gridTime t₀ h (vtolGridRoundUpIdx t₀ h tStar)

/-- Definitional unfolding of `vtolGridRoundUpTime`. -/
theorem vtolGridRoundUpTime_def (t₀ h tStar : ℝ) :
    vtolGridRoundUpTime t₀ h tStar =
      Scheduling.gridTime t₀ h (vtolGridRoundUpIdx t₀ h tStar) := rfl

/-- Minimality characterization of `vtolGridRoundUpIdx`: for `0 < h`, `vtolGridRoundUpIdx ≤ m` iff
`tStar ≤ Scheduling.gridTime t₀ h m`. -/
theorem vtolGridRoundUpIdx_le_iff {t₀ h tStar : ℝ} (hh : 0 < h) (m : ℕ) :
    vtolGridRoundUpIdx t₀ h tStar ≤ m ↔ tStar ≤ Scheduling.gridTime t₀ h m := by
  rw [vtolGridRoundUpIdx_def, Nat.ceil_le, Scheduling.gridTime_def, div_le_iff₀ hh]
  exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

/-- Rounding up never precedes `tStar`: for `0 < h`, `tStar ≤ vtolGridRoundUpTime t₀ h tStar`. -/
theorem le_vtolGridRoundUpTime {t₀ h tStar : ℝ} (hh : 0 < h) :
    tStar ≤ vtolGridRoundUpTime t₀ h tStar :=
  (vtolGridRoundUpIdx_le_iff hh _).mp le_rfl

/-- Strict one-step upper bound for `vtolGridRoundUpTime`: when `0 < h` and `t₀ ≤ tStar`,
`vtolGridRoundUpTime t₀ h tStar < tStar + h`. -/
theorem vtolGridRoundUpTime_lt {t₀ h tStar : ℝ} (hh : 0 < h) (ht : t₀ ≤ tStar) :
    vtolGridRoundUpTime t₀ h tStar < tStar + h := by
  rw [vtolGridRoundUpTime_def, vtolGridRoundUpIdx_def, Scheduling.gridTime_def]
  have hnn : 0 ≤ (tStar - t₀) / h := div_nonneg (sub_nonneg.mpr ht) hh.le
  have hceil := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hnn) hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hceil
  linarith

/-- Forward Euler discrete trajectory `x^*(t_{k_i + j})` generated by unit-sphere control sequence
`uSeq : ℕ → Metric.sphere 0 1`. -/
def vtolForwardTrajectory {n_x : ℕ} (h : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (uSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    ℕ → EuclideanSpace ℝ (Fin n_x) :=
  Dynamics.stateRollout (fun _ x u ↦ vtolEulerStep h x u) x₀ uSeq

/-- Definitional unfolding of `vtolForwardTrajectory`. -/
theorem vtolForwardTrajectory_def {n_x : ℕ} (h : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (uSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    vtolForwardTrajectory h x₀ uSeq =
      Dynamics.stateRollout (fun _ x u ↦ vtolEulerStep h x u) x₀ uSeq := rfl

/-- Initial state `vtolForwardTrajectory h x₀ uSeq 0 = x₀`. -/
@[simp, grind =]
lemma vtolForwardTrajectory_zero {n_x : ℕ} (h : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (uSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    vtolForwardTrajectory h x₀ uSeq 0 = x₀ := rfl

/-- One-step recursion `x^*(t_{k+1}) = f(x^*(t_k), u^*(t_k))` (`manuscript.tex:673`). -/
@[simp, grind =]
lemma vtolForwardTrajectory_succ {n_x : ℕ} (h : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (uSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (j : ℕ) :
    vtolForwardTrajectory h x₀ uSeq (j + 1) =
      vtolEulerStep h (vtolForwardTrajectory h x₀ uSeq j) (uSeq j) := rfl

/-- Semigroup time-shift identity for `vtolForwardTrajectory`. -/
theorem vtolForwardTrajectory_add {n_x : ℕ} (h : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (uSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (m n : ℕ) :
    vtolForwardTrajectory h x₀ uSeq (m + n) =
      vtolForwardTrajectory h (vtolForwardTrajectory h x₀ uSeq m) (fun k ↦ uSeq (m + k)) n :=
  Dynamics.stateRollout_add (fun _ x u ↦ vtolEulerStep h x u) x₀ uSeq m n

/-- Bellman one-step optimal feedback control condition (`manuscript.tex:672`): `u` minimizes
`V_h(t_{k+1}, x + h u)` over all `v ∈ Metric.sphere 0 1`. -/
def IsVTOLOptimalFeedbackControl {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (h t₀ : ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n_x))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) : Prop :=
  vtolReachCost fleet h t₀ (k + 1) (vtolEulerStep h x u) =
    ⨅ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1,
      vtolReachCost fleet h t₀ (k + 1) (vtolEulerStep h x v)

/-- Definitional unfolding of `IsVTOLOptimalFeedbackControl`. -/
theorem isVTOLOptimalFeedbackControl_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (h t₀ : ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n_x))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    IsVTOLOptimalFeedbackControl fleet h t₀ k x u =
      (vtolReachCost fleet h t₀ (k + 1) (vtolEulerStep h x u) =
        ⨅ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1,
          vtolReachCost fleet h t₀ (k + 1) (vtolEulerStep h x v)) := rfl

/-- Equivalence characterization of `IsVTOLOptimalFeedbackControl`. -/
@[simp, grind =]
lemma isVTOLOptimalFeedbackControl_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (h t₀ : ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n_x))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    IsVTOLOptimalFeedbackControl fleet h t₀ k x u ↔
      vtolReachCost fleet h t₀ (k + 1) (vtolEulerStep h x u) =
        ⨅ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1,
          vtolReachCost fleet h t₀ (k + 1) (vtolEulerStep h x v) := Iff.rfl

/-- Bellman-value form of `IsVTOLOptimalFeedbackControl` on `fleet.freeSpace (gridTime t₀ h k)`:
for `x ∈ freeSpace \ target`, `u` is optimal iff
`h + V_h(t_{k+1}, x + h u) = V_h(t_k, x)`. -/
theorem isVTOLOptimalFeedbackControl_iff_bellman {n_x N P : ℕ} (hnx : 0 < n_x)
    (fleet : VTOLFleet n_x N P) (h t₀ : ℝ) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin n_x)} (hxT : x ∉ fleet.target)
    (hxS : x ∈ fleet.freeSpace (Scheduling.gridTime t₀ h k))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    IsVTOLOptimalFeedbackControl fleet h t₀ k x u ↔
      ENNReal.ofReal h + vtolReachCost fleet h t₀ (k + 1) (vtolEulerStep h x u) =
        vtolReachCost fleet h t₀ k x := by
  have hbell := vtolReachCost_eq_bellman hnx fleet h t₀ k x
  classical
  rw [ite_eq_right hxT, ite_eq_left hxS] at hbell
  rw [isVTOLOptimalFeedbackControl_iff, hbell]
  constructor
  · intro hu
    rw [hu]
  · intro heq
    rw [add_comm (ENNReal.ofReal h), add_comm (ENNReal.ofReal h)] at heq
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp heq

/-- Kružkov-value equivalence for `IsVTOLOptimalFeedbackControl`: for `0 < h`, `u` attains the
Bellman minimum iff `u` attains the supremum of `vtolKruzhkovVal` at `(k + 1, x + h u)`. -/
theorem isVTOLOptimalFeedbackControl_iff_kruzhkov {n_x N P : ℕ} (hnx : 0 < n_x)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n_x))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    IsVTOLOptimalFeedbackControl fleet h t₀ k x u ↔
      vtolKruzhkovVal hnx fleet hh t₀ (k + 1, vtolEulerStep h x u) =
        sSup (Set.range fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1 ↦
          vtolKruzhkovVal hnx fleet hh t₀ (k + 1, vtolEulerStep h x v)) := by
  have heq_range :
      (Set.range fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1 ↦
          vtolKruzhkovVal hnx fleet hh t₀ (k + 1, vtolEulerStep h x v)) =
        Set.range fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1 ↦
          Dynamics.kruzhkovTransform (vtolReachCost fleet h t₀ (k + 1) (vtolEulerStep h x v)) := by
    congr 1; funext v
    exact vtolKruzhkovVal_eq_kruzhkovTransform_reachCost hnx fleet hh t₀ (k + 1)
      (vtolEulerStep h x v)
  rw [isVTOLOptimalFeedbackControl_iff, heq_range, ← Dynamics.kruzhkovTransform_iInf,
    vtolKruzhkovVal_eq_kruzhkovTransform_reachCost hnx fleet hh t₀ (k + 1) (vtolEulerStep h x u)]
  constructor
  · intro hu; rw [hu]
  · intro hkr
    have hinv := congrArg Dynamics.invKruzhkov hkr
    simpa only [Dynamics.invKruzhkov_kruzhkovTransform] using hinv

/-- Trajectory stopping equivalence (`manuscript.tex:676`): for `0 < h`,
`V_h(t_{k+1}, f(x, u)) = 0` holds iff `f(x, u) ∈ Ω_T`. -/
theorem vtolTrajectory_stopping_iff {n_x N P : ℕ} (hnx : 0 < n_x) (fleet : VTOLFleet n_x N P)
    {h : ℝ} (hh : 0 < h) (t₀ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n_x))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    vtolReachCost fleet h t₀ (k + 1) (vtolEulerStep h x u) = 0 ↔
      vtolEulerStep h x u ∈ fleet.target :=
  vtolReachCost_eq_zero_iff hnx fleet hh t₀ (k + 1) (vtolEulerStep h x u)

/-- **One-step optimal control existence**: at any active state `x ∈ freeSpace (gridTime t₀ h k)
\ target` with finite shortest-path cost (`vtolReachCost ≠ ⊤`) and `0 < h`, there exists an exact
Bellman minimizer `u* ∈ Metric.sphere 0 1` lowering `vtolReachCost` by `ENNReal.ofReal h`. -/
theorem exists_isVTOLOptimalFeedbackControl_of_ne_top {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    {h : ℝ} (hh : 0 < h) (t₀ : ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin n_x)}
    (hxT : x ∉ fleet.target) (hxS : x ∈ fleet.freeSpace (Scheduling.gridTime t₀ h k))
    (hfin : vtolReachCost fleet h t₀ k x ≠ ⊤) :
    ∃ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (M : ℕ),
      vtolReachCost fleet h t₀ k x = ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal h ∧
        IsVTOLOptimalFeedbackControl fleet h t₀ k x u ∧
        vtolReachCost fleet h t₀ (k + 1) (vtolEulerStep h x u) =
          (M : ℝ≥0∞) * ENNReal.ofReal h := by
  classical
  have hlt : vtolReachCost fleet h t₀ k x < ⊤ := lt_top_iff_ne_top.mpr hfin
  rw [vtolReachCost_apply, Dynamics.reachCost_def] at hlt
  have hex0 : ∃ m : ℕ, ∃ uSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1,
      Dynamics.IsReachInSteps (vtolEulerStep h) fleet.target
        (fun j ↦ fleet.freeSpace (Scheduling.gridTime t₀ h j)) k x uSeq m := by
    by_contra hnone
    push Not at hnone
    have htop : (⨅ (uSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (m : ℕ)
        (_ : Dynamics.IsReachInSteps (vtolEulerStep h) fleet.target
          (fun j ↦ fleet.freeSpace (Scheduling.gridTime t₀ h j)) k x uSeq m),
        (m : ℝ≥0∞) * ENNReal.ofReal h) = ⊤ :=
      iInf_eq_top.mpr fun uSeq ↦ iInf_eq_top.mpr fun m ↦ iInf_eq_top.mpr fun hm ↦
        absurd hm (hnone m uSeq)
    exact hlt.ne htop
  set M₀ := Nat.find hex0
  obtain ⟨uSeq₀, huSeq₀⟩ := Nat.find_spec hex0
  change Dynamics.IsReachInSteps (vtolEulerStep h) fleet.target
    (fun j ↦ fleet.freeSpace (Scheduling.gridTime t₀ h j)) k x uSeq₀ M₀ at huSeq₀
  have hM₀_pos : 0 < M₀ := by
    rcases Nat.eq_zero_or_pos M₀ with h0 | hpos
    · rw [h0] at huSeq₀
      rw [Dynamics.isReachInSteps_zero_iff] at huSeq₀
      exact absurd huSeq₀ hxT
    · exact hpos
  obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hM₀_pos.ne'
  rw [hM, Dynamics.isReachInSteps_succ_iff] at huSeq₀
  let u₀ := uSeq₀ 0
  have hnext_reach : Dynamics.IsReachInSteps (vtolEulerStep h) fleet.target
      (fun j ↦ fleet.freeSpace (Scheduling.gridTime t₀ h j)) (k + 1)
      (vtolEulerStep h x u₀) (fun j ↦ uSeq₀ (j + 1)) M := huSeq₀.2
  have hmin_ge : ∀ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1)
      (w : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (m : ℕ),
      Dynamics.IsReachInSteps (vtolEulerStep h) fleet.target
        (fun j ↦ fleet.freeSpace (Scheduling.gridTime t₀ h j)) (k + 1)
        (vtolEulerStep h x v) w m → M ≤ m := by
    intro v w m hm
    let vw : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1 := fun j ↦
      match j with
      | 0 => v
      | j + 1 => w j
    have hfull : Dynamics.IsReachInSteps (vtolEulerStep h) fleet.target
        (fun j ↦ fleet.freeSpace (Scheduling.gridTime t₀ h j)) k x vw (m + 1) := by
      rw [Dynamics.isReachInSteps_succ_iff]
      exact ⟨hxS, hm⟩
    have hle := Nat.find_min' hex0 ⟨vw, hfull⟩
    change M₀ ≤ m + 1 at hle
    omega
  have hu₀_cost :
      vtolReachCost fleet h t₀ (k + 1) (vtolEulerStep h x u₀) = (M : ℝ≥0∞) * ENNReal.ofReal h := by
    refine le_antisymm (Dynamics.reachCost_le hnext_reach) ?_
    rw [vtolReachCost_apply, Dynamics.reachCost_def]
    refine le_iInf fun w ↦ le_iInf fun m ↦ le_iInf fun hm ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ≥0∞).mpr (hmin_ge u₀ w m hm)) (by positivity)
  have hinf_cost : (⨅ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1,
      vtolReachCost fleet h t₀ (k + 1) (vtolEulerStep h x v)) = (M : ℝ≥0∞) * ENNReal.ofReal h := by
    refine le_antisymm (iInf_le_of_le u₀ hu₀_cost.le) ?_
    refine le_iInf fun v ↦ ?_
    rw [vtolReachCost_apply, Dynamics.reachCost_def]
    refine le_iInf fun w ↦ le_iInf fun m ↦ le_iInf fun hm ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ≥0∞).mpr (hmin_ge v w m hm)) (by positivity)
  have hcur_cost : vtolReachCost fleet h t₀ k x = ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal h := by
    have hfull_eq : vtolReachCost fleet h t₀ k x ≤ ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal h := by
      rw [show (M + 1 : ℕ) = M₀ from hM.symm]
      exact Dynamics.reachCost_le (Nat.find_spec hex0).choose_spec
    have hfull_ge : ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal h ≤ vtolReachCost fleet h t₀ k x := by
      rw [vtolReachCost_apply, Dynamics.reachCost_def]
      refine le_iInf fun w ↦ le_iInf fun m ↦ le_iInf fun hm ↦ ?_
      have hle : M₀ ≤ m := Nat.find_min' hex0 ⟨w, hm⟩
      rw [hM] at hle
      exact mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ≥0∞).mpr hle) (by positivity)
    exact le_antisymm hfull_eq hfull_ge
  have hopt : IsVTOLOptimalFeedbackControl fleet h t₀ k x u₀ := by
    rw [isVTOLOptimalFeedbackControl_iff, hu₀_cost, hinf_cost]
  exact ⟨u₀, M, hcur_cost, hopt, hu₀_cost⟩

private lemma exists_optimal_vtolForwardTrajectory_aux {n_x N P : ℕ} (hnx : 0 < n_x)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    ∀ (M k₀ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n_x)),
      vtolReachCost fleet h t₀ k₀ x₀ = (M : ℝ≥0∞) * ENNReal.ofReal h →
      ∃ uSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1,
        let xSeq := vtolForwardTrajectory h x₀ uSeq
        (∀ j < M, xSeq j ∈ fleet.freeSpace (Scheduling.gridTime t₀ h (k₀ + j)) ∧
          IsVTOLOptimalFeedbackControl fleet h t₀ (k₀ + j) (xSeq j) (uSeq j) ∧
          vtolReachCost fleet h t₀ (k₀ + j) (xSeq j) =
            ((M - j : ℕ) : ℝ≥0∞) * ENNReal.ofReal h) ∧
        xSeq M ∈ fleet.target ∧
        vtolReachCost fleet h t₀ (k₀ + M) (xSeq M) = 0 := by
  intro M
  induction M with
  | zero =>
    intro k₀ x₀ hcost
    obtain ⟨u₀⟩ := nonempty_vtolUnitSphere hnx
    rw [Nat.cast_zero, zero_mul] at hcost
    have hxT : x₀ ∈ fleet.target := (vtolReachCost_eq_zero_iff hnx fleet hh t₀ k₀ x₀).mp hcost
    exact ⟨fun _ ↦ u₀, fun j hj ↦ absurd hj (Nat.not_lt_zero j), hxT,
      by simpa only [Nat.add_zero, vtolForwardTrajectory_zero] using hcost⟩
  | succ M ih =>
    intro k₀ x₀ hcost
    have hnz : vtolReachCost fleet h t₀ k₀ x₀ ≠ 0 := by
      rw [hcost, mul_ne_zero_iff]
      exact ⟨Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M), (ENNReal.ofReal_pos.mpr hh).ne'⟩
    have hxT : x₀ ∉ fleet.target := mt (vtolReachCost_of_mem_target hnx fleet h t₀ k₀) hnz
    have hfin : vtolReachCost fleet h t₀ k₀ x₀ ≠ ⊤ := by
      rw [hcost]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top (M + 1)) ENNReal.ofReal_ne_top
    have hxS : x₀ ∈ fleet.freeSpace (Scheduling.gridTime t₀ h k₀) := by
      by_contra hxS'
      exact hfin (Dynamics.reachCost_of_notMem _ _ _ _ _ hxT hxS')
    obtain ⟨u₀, M', hM', hopt, hnext⟩ :=
      exists_isVTOLOptimalFeedbackControl_of_ne_top fleet hh t₀ k₀ hxT hxS hfin
    have hMeq : M = M' := by
      rw [hcost] at hM'
      have heq_cast := (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hh).ne'
        ENNReal.ofReal_ne_top).mp hM'
      exact Nat.succ_inj.mp (Nat.cast_injective (R := ℝ≥0∞) heq_cast)
    rw [← hMeq] at hnext
    obtain ⟨uTail, htail⟩ := ih (k₀ + 1) (vtolEulerStep h x₀ u₀) hnext
    let uSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1 := fun j ↦
      match j with
      | 0 => u₀
      | j + 1 => uTail j
    have hxShift : ∀ j : ℕ, vtolForwardTrajectory h x₀ uSeq (j + 1) =
        vtolForwardTrajectory h (vtolEulerStep h x₀ u₀) uTail j := fun j ↦ by
      rw [show (j + 1 : ℕ) = 1 + j by omega, vtolForwardTrajectory_add, vtolForwardTrajectory_succ,
        vtolForwardTrajectory_zero]
      have hu : (fun k ↦ uSeq (1 + k)) = uTail := funext fun k ↦ by
        rw [Nat.add_comm 1 k]
      rw [hu]
    refine ⟨uSeq, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        simpa only [Nat.add_zero, vtolForwardTrajectory_zero, Nat.sub_zero] using
          ⟨hxS, hopt, hcost⟩
      | succ j =>
        have hj' : j < M := Nat.lt_of_succ_lt_succ hj
        have hstep := htail.1 j hj'
        rw [hxShift j]
        simpa only [Nat.add_assoc, show 1 + j = j + 1 by omega, Nat.succ_sub_succ] using hstep
    · rw [hxShift M]; exact htail.2.1
    · rw [hxShift M]
      simpa only [Nat.add_assoc, show 1 + M = M + 1 by omega] using htail.2.2

/-- **Forward optimal trajectory termination theorem (`§4.3`)**: whenever `vtolReachCost` at
`(k₀, x₀)` is finite and `0 < h`, there exists a discrete optimal feedback trajectory reaching
`fleet.target` in exact step count `M` (`vtolReachCost = M * ENNReal.ofReal h`), attaining the
Bellman minimum at every intermediate step and stopping with `vtolReachCost = 0` at `xSeq M ∈ Ω_T`.
-/
theorem exists_optimal_vtolForwardTrajectory {n_x N P : ℕ} (hnx : 0 < n_x)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ)
    (k₀ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (hfin : vtolReachCost fleet h t₀ k₀ x₀ ≠ ⊤) :
    ∃ (M : ℕ) (uSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1),
      let xSeq := vtolForwardTrajectory h x₀ uSeq
      vtolReachCost fleet h t₀ k₀ x₀ = (M : ℝ≥0∞) * ENNReal.ofReal h ∧
      (∀ j < M, xSeq j ∈ fleet.freeSpace (Scheduling.gridTime t₀ h (k₀ + j)) ∧
        IsVTOLOptimalFeedbackControl fleet h t₀ (k₀ + j) (xSeq j) (uSeq j) ∧
        vtolReachCost fleet h t₀ (k₀ + j) (xSeq j) =
          ((M - j : ℕ) : ℝ≥0∞) * ENNReal.ofReal h) ∧
      xSeq M ∈ fleet.target ∧
      vtolReachCost fleet h t₀ (k₀ + M) (xSeq M) = 0 := by
  by_cases hxT : x₀ ∈ fleet.target
  · have hzero := vtolReachCost_of_mem_target hnx fleet h t₀ k₀ hxT
    obtain ⟨M, hM, hrest⟩ :=
      exists_optimal_vtolForwardTrajectory_aux hnx fleet hh t₀ 0 k₀ x₀ (by simpa using hzero)
    exact ⟨0, M, hzero.trans (by simp), hM, hrest⟩
  · have hxS : x₀ ∈ fleet.freeSpace (Scheduling.gridTime t₀ h k₀) := by
      by_contra hxS'
      exact hfin (Dynamics.reachCost_of_notMem _ _ _ _ _ hxT hxS')
    obtain ⟨u₀, M', hcost, _⟩ :=
      exists_isVTOLOptimalFeedbackControl_of_ne_top fleet hh t₀ k₀ hxT hxS hfin
    obtain ⟨uSeq, htraj⟩ :=
      exists_optimal_vtolForwardTrajectory_aux hnx fleet hh t₀ (M' + 1) k₀ x₀ hcost
    exact ⟨M' + 1, uSeq, hcost, htraj⟩

end ForwardTrajectory

end Papers.arxiv_2303_03351
