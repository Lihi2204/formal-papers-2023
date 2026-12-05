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

public import PaperLib.Optimization.PiecewiseLinear.AdaptiveRefinement
public import Papers.arxiv_2303_03351.VTOLBoundaries

/-!
# Single-Level MINLP, Piecewise-Linear MILP Relaxation, and Adaptive Refinement
(`arXiv:2303.03351`, §4.2)

Formalization of Section 4.2 (`\label{prob:MILP}` and Algorithm 1 `\label{alg:refine}`) of
*Piecewise linear value function approximations in nonlinear dynamic scheduling problems with
VTOLs* (`arXiv:2303.03351`):

1. **Bilevel-to-MINLP recasting (`vtolBigMConstraintSet`, `isClosed_exists_vtolBigMConstraintSet`,
   `vtolScheduleObj_eq_pwlLinearObj`)**: inserts `D_i(t_i) = vtolFlightDuration fleet i t_i` into
   the upper-level Big-M scheduling problem, proving exact equivalence with
   `Optimization.IsMinlpFeasible` (`isVTOLScheduleFeasible_iff_isMinlpFeasible`) and closedness of
   the projected Big-M constraint set.
2. **Grids, convex-combination envelopes, and Problem `(\Pi)` (`vtolUnderestimatorErr`,
   `vtolOverestimatorErr`, `IsVTOLEnvelopeMILP`, `IsVTOLMilpRelaxFeasible`,
   `IsVTOLMilpRelaxOptimal`, `exists_optimal_vtolMilpRelax`)**: formalizes the discretizations
   `\mathcal{G}_i` via `IntervalSubdivision (fleet.tMin i) (fleet.tMax i)`, the constraints
   `\eqref{eq:PW_contraints_z}`–`\eqref{eq:PW_all}`, and Problem `(\Pi)`,
   proving unconditional MILP minimum attainment from schedule feasibility and continuity of `D_i`
   together with relaxation soundness (`exists_isVTOLMilpRelaxFeasible_of_isVTOLScheduleFeasible`,
   `vtolMilpRelax_obj_le_minlp_obj`, `sInf_vtolMilpObjSet_le_sInf_minlpObjSet`, and
   `abs_vtolScheduleObj_sub_milp_le`).
3. **Algorithm 1 adaptive refinement (`IsVTOLRefinementStep`, `IsVTOLOptimalRefinementStep`,
   `vtolRefinement_step_bound`, `vtolRefinement_not_infinite`, `vtolRefinement_ensure_bounds`,
   `vtolAlgorithm1_terminates_and_ensures`)**: formalizes `\label{alg:refine}` via equidistant cell
   subdivision `Optimization.subdivideCell` (`L > 0`), proving end-to-end optimal-iterate
   existence, finite termination, and **Ensure** guarantees from continuity of `D_i`, feasibility
   of `\eqref{prob:SP}`, and `0 < ε`.
4. **Moving-obstacle piecewise-nonlinear witness (`vtolSchedulingMILP_witness`)**: constructs a
   well-posed 2-VTOL moving-obstacle `VTOLFleet 2 2 1` whose exact flight duration
   `D_i(t_i) = max 2 (7 / 2 - t_i)` is continuous, non-constant, and piecewise nonlinear with
   coarse-grid overestimator error `15 / 16 > 0`, verifying Algorithm 1 termination and **Ensure**
   bounds at `ε = 1 / 4 > 0` and `L = 1`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_03351`:

- `vtolBigMConstraintSet`, `isClosed_exists_vtolBigMConstraintSet`,
  `isVTOLScheduleFeasible_iff_isMinlpFeasible`, `vtolScheduleObj_eq_pwlLinearObj`.
- `vtolUnderestimatorErr`, `vtolOverestimatorErr`, `IsVTOLEnvelopeMILP`,
  `isVTOLEnvelopeMILP_threeCase_iff`, `existsUnique_activeCell_of_isVTOLEnvelopeMILP`,
  `IsVTOLMilpRelaxFeasible`, `IsVTOLMilpRelaxOptimal`, `vtolMilpRelaxObj`, `vtolMinlpObjSet`,
  `vtolMilpObjSet`.
- `exists_isVTOLMilpRelaxFeasible_of_isVTOLScheduleFeasible`, `exists_optimal_vtolMilpRelax`,
  `vtolMilpRelax_obj_le_minlp_obj`, `sInf_vtolMilpObjSet_le_sInf_minlpObjSet`,
  `abs_vtolScheduleObj_sub_milp_le`.
- `IsVTOLRefinementStep`, `IsVTOLOptimalRefinementStep`, `vtolRefinement_step_bound`,
  `vtolRefinement_not_infinite`, `vtolRefinement_ensure_bounds`,
  `vtolAlgorithm1_terminates_and_ensures`.
- `vtolSchedulingMILP_witness`.

## Source correspondence

In `manuscript.tex`:
- Single-level MINLP recasting (`manuscript.tex:486-490`): `vtolBigMConstraintSet`,
  `isClosed_exists_vtolBigMConstraintSet`, `isVTOLScheduleFeasible_iff_isMinlpFeasible`,
  `vtolScheduleObj_eq_pwlLinearObj`.
- Envelopes and grid `\mathcal{G}_i` (`manuscript.tex:536-553`): `vtolUnderestimatorErr`,
  `vtolOverestimatorErr`.
- Constraints `\eqref{eq:PW_contraints_z}`–`\eqref{eq:PW_all}` (`manuscript.tex:570-602`):
  `IsVTOLEnvelopeMILP`, `isVTOLEnvelopeMILP_threeCase_iff`,
  `existsUnique_activeCell_of_isVTOLEnvelopeMILP`.
- Problem `\eqref{prob:MILP}` (`\Pi`, `manuscript.tex:606-616`): `IsVTOLMilpRelaxFeasible`,
  `IsVTOLMilpRelaxOptimal`, `vtolMilpRelaxObj`,
  `exists_isVTOLMilpRelaxFeasible_of_isVTOLScheduleFeasible`, `exists_optimal_vtolMilpRelax`,
  `vtolMilpRelax_obj_le_minlp_obj`, `sInf_vtolMilpObjSet_le_sInf_minlpObjSet`,
  `abs_vtolScheduleObj_sub_milp_le`.
- Algorithm 1 (`\label{alg:refine}`, `manuscript.tex:621-664`): `IsVTOLRefinementStep`,
  `IsVTOLOptimalRefinementStep`, `vtolRefinement_step_bound`, `vtolRefinement_not_infinite`,
  `vtolRefinement_ensure_bounds`, `vtolAlgorithm1_terminates_and_ensures`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03351

open Filter MeasureTheory Set Topology

/-! ### Single-level MINLP recasting -/

section MinlpRecasting

/-- Big-M scheduling constraint set `{(t, d, w) | ...}` coupling start times `t : Fin N → ℝ`,
duration surrogates `d : Fin N → ℝ`, and binary precedence indicators `w : Fin N → Fin N → ℝ`. -/
def vtolBigMConstraintSet {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) :
    Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → Fin N → ℝ)) :=
  { p | ∀ i j : Fin N, i < j →
    Optimization.IsBinary (p.2.2 i j) ∧
      p.1 i + p.2.1 i - p.1 j ≤ fleet.bigM * (1 - p.2.2 i j) ∧
      p.1 j + p.2.1 j - p.1 i ≤ fleet.bigM * p.2.2 i j }

/-- Definitional membership characterization for `vtolBigMConstraintSet`. -/
@[simp, grind =]
lemma mem_vtolBigMConstraintSet_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (t d : Fin N → ℝ) (w : Fin N → Fin N → ℝ) :
    (t, d, w) ∈ vtolBigMConstraintSet fleet ↔
      ∀ i j : Fin N, i < j →
        Optimization.IsBinary (w i j) ∧
          t i + d i - t j ≤ fleet.bigM * (1 - w i j) ∧
          t j + d j - t i ≤ fleet.bigM * w i j := Iff.rfl

/-- Closedness of the `(t, d)` projection of `vtolBigMConstraintSet fleet` in
`(Fin N → ℝ) × (Fin N → ℝ)`, established as a finite union over binary precedence matrices
`Fin N → Fin N → Bool` of closed polyhedra. -/
theorem isClosed_exists_vtolBigMConstraintSet {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) :
    IsClosed { p : (Fin N → ℝ) × (Fin N → ℝ) | ∃ w : Fin N → Fin N → ℝ,
      (p.1, p.2, w) ∈ vtolBigMConstraintSet fleet } := by
  classical
  let S : (Fin N → Fin N → Bool) → Set ((Fin N → ℝ) × (Fin N → ℝ)) := fun b ↦
    { p | ∀ i j : Fin N, i < j →
      p.1 i + p.2 i - p.1 j ≤ fleet.bigM * (1 - if b i j then 1 else 0) ∧
      p.1 j + p.2 j - p.1 i ≤ fleet.bigM * (if b i j then 1 else 0) }
  have heq : { p : (Fin N → ℝ) × (Fin N → ℝ) | ∃ w : Fin N → Fin N → ℝ,
      (p.1, p.2, w) ∈ vtolBigMConstraintSet fleet } =
      ⋃ b : Fin N → Fin N → Bool, S b := by
    ext ⟨t, d⟩
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun i j ↦ decide (w i j = 1), fun i j hij ↦ ?_⟩
      obtain ⟨hbin, h1, h2⟩ := hw i j hij
      have hwb : (if decide (w i j = 1) = true then (1 : ℝ) else 0) = w i j := by
        rcases (Optimization.isBinary_iff (w i j)).mp hbin with hw0 | hw1
        · simp [hw0]
        · simp [hw1]
      simpa only [hwb] using ⟨h1, h2⟩
    · rintro ⟨b, hb⟩
      refine ⟨fun i j ↦ if b i j then 1 else 0, fun i j hij ↦ ?_⟩
      exact ⟨Optimization.isBinary_ite (b i j = true), hb i j hij⟩
  rw [heq]
  refine isClosed_iUnion_of_finite fun b ↦ ?_
  have hSb : S b = ⋂ (i : Fin N) (j : Fin N) (_ : i < j),
      ({ p : (Fin N → ℝ) × (Fin N → ℝ) |
          p.1 i + p.2 i - p.1 j ≤ fleet.bigM * (1 - if b i j then 1 else 0) } ∩
        { p : (Fin N → ℝ) × (Fin N → ℝ) |
          p.1 j + p.2 j - p.1 i ≤ fleet.bigM * (if b i j then 1 else 0) }) := by
    ext p; simp [S]
  rw [hSb]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- Exact equivalence between upper-level scheduling feasibility `IsVTOLScheduleFeasible` and
`Optimization.IsMinlpFeasible` over `[tMin i, tMax i]`, `vtolFlightDuration`, and
`vtolBigMConstraintSet`. -/
theorem isVTOLScheduleFeasible_iff_isMinlpFeasible {n_x N P : ℕ}
    (fleet : VTOLFleet n_x N P) (t : Fin N → ℝ) (w : Fin N → Fin N → ℝ) :
    IsVTOLScheduleFeasible fleet t w ↔
      Optimization.IsMinlpFeasible fleet.tMin fleet.tMax (vtolFlightDuration fleet)
        (vtolBigMConstraintSet fleet) t w := by
  rw [isVTOLScheduleFeasible_iff, Optimization.isMinlpFeasible_iff,
    mem_vtolBigMConstraintSet_iff]

/-- Exact objective identification between `vtolScheduleObj` and `Optimization.pwlLinearObj` with
unit start-time weights `c_t = 1` and uniform duration weight `c_d = fleet.alpha`. -/
theorem vtolScheduleObj_eq_pwlLinearObj {n_x N P : ℕ}
    (fleet : VTOLFleet n_x N P) (t : Fin N → ℝ) :
    vtolScheduleObj fleet t =
      Optimization.pwlLinearObj (fun _ ↦ 1) (fun _ ↦ fleet.alpha) t
        (fun i ↦ vtolFlightDuration fleet i (t i)) := by
  simp [vtolScheduleObj_apply, Optimization.pwlLinearObj_apply]

end MinlpRecasting

/-! ### Piecewise-linear envelopes and MILP relaxation -/

section MilpRelaxation

/-- Maximum underestimator error `e_u(D_i, [c, d])` (`manuscript.tex:548`). -/
noncomputable def vtolUnderestimatorErr {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (i : Fin N) (c d : ℝ) : ℝ :=
  Optimization.underestimatorErr (vtolFlightDuration fleet i) c d

/-- Definitional unfolding of `vtolUnderestimatorErr`. -/
theorem vtolUnderestimatorErr_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (c d : ℝ) :
    vtolUnderestimatorErr fleet i c d =
      Optimization.underestimatorErr (vtolFlightDuration fleet i) c d := rfl

/-- Maximum overestimator error `e_o(D_i, [c, d])` (`manuscript.tex:552`). -/
noncomputable def vtolOverestimatorErr {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (i : Fin N) (c d : ℝ) : ℝ :=
  Optimization.overestimatorErr (vtolFlightDuration fleet i) c d

/-- Definitional unfolding of `vtolOverestimatorErr`. -/
theorem vtolOverestimatorErr_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (c d : ℝ) :
    vtolOverestimatorErr fleet i c d =
      Optimization.overestimatorErr (vtolFlightDuration fleet i) c d := rfl

/-- Piecewise-linear convex-combination envelope constraints
`\eqref{eq:PW_contraints_z}`–`\eqref{eq:PW_all}` for VTOL `i` over grid `P_i`. -/
def IsVTOLEnvelopeMILP {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (P_i : IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
    (z : Fin P_i.n → ℝ) (lam : Fin (P_i.n + 1) → ℝ) (t d_pw e : ℝ) : Prop :=
  Optimization.SatisfiesPwlEnvelopeMILP P_i (vtolFlightDuration fleet i) z lam t d_pw e

/-- Definitional unfolding of `IsVTOLEnvelopeMILP`. -/
theorem isVTOLEnvelopeMILP_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (P_i : IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
    (z : Fin P_i.n → ℝ) (lam : Fin (P_i.n + 1) → ℝ) (t d_pw e : ℝ) :
    IsVTOLEnvelopeMILP fleet i P_i z lam t d_pw e =
      Optimization.SatisfiesPwlEnvelopeMILP P_i (vtolFlightDuration fleet i) z lam t d_pw e := rfl

/-- Equivalence characterization of `IsVTOLEnvelopeMILP`. -/
@[simp, grind =]
lemma isVTOLEnvelopeMILP_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (P_i : IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
    (z : Fin P_i.n → ℝ) (lam : Fin (P_i.n + 1) → ℝ) (t d_pw e : ℝ) :
    IsVTOLEnvelopeMILP fleet i P_i z lam t d_pw e ↔
      Optimization.SatisfiesPwlEnvelopeMILP P_i (vtolFlightDuration fleet i) z lam t d_pw e :=
  Iff.rfl

/-- Explicit three-case characterization matching `\eqref{eq:PW_contraints_z}`,
`\eqref{eq:PW_contraints_lam}`, `\eqref{eq:PW_contraints_z_lam}`, and `\eqref{eq:PW_all}`. -/
theorem isVTOLEnvelopeMILP_threeCase_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (P_i : IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
    (z : Fin P_i.n → ℝ) (lam : Fin (P_i.n + 1) → ℝ) (t d_pw e : ℝ) :
    IsVTOLEnvelopeMILP fleet i P_i z lam t d_pw e ↔
      (∑ k : Fin P_i.n, z k = 1) ∧
      (∀ k : Fin P_i.n, Optimization.IsBinary (z k)) ∧
      (∑ j : Fin (P_i.n + 1), lam j = 1) ∧
      (∀ j : Fin (P_i.n + 1), 0 ≤ lam j) ∧
      (lam 0 ≤ z ⟨0, P_i.hn⟩) ∧
      (∀ (j : Fin (P_i.n + 1)) (h1 : 0 < j.val) (h2 : j.val < P_i.n),
        lam j ≤ z ⟨j.val - 1, by omega⟩ + z ⟨j.val, h2⟩) ∧
      (lam (Fin.last P_i.n) ≤ z ⟨P_i.n - 1, Nat.sub_lt P_i.hn Nat.one_pos⟩) ∧
      (t = ∑ j : Fin (P_i.n + 1), lam j * P_i.pts j) ∧
      (d_pw = ∑ j : Fin (P_i.n + 1), lam j * vtolFlightDuration fleet i (P_i.pts j) + e) ∧
      (-∑ k : Fin P_i.n,
          vtolOverestimatorErr fleet i (P_i.pts k.castSucc) (P_i.pts k.succ) * z k ≤ e) ∧
      (e ≤ ∑ k : Fin P_i.n,
          vtolUnderestimatorErr fleet i (P_i.pts k.castSucc) (P_i.pts k.succ) * z k) :=
  Optimization.satisfiesPwlEnvelopeMILP_iff_threeCase P_i (vtolFlightDuration fleet i) z lam t
    d_pw e

/-- Unique active cell selection and error bound for any `IsVTOLEnvelopeMILP` tuple when
`vtolFlightDuration fleet i` is continuous on `[tMin i, tMax i]`. -/
theorem existsUnique_activeCell_of_isVTOLEnvelopeMILP {n_x N P : ℕ}
    {fleet : VTOLFleet n_x N P} {i : Fin N}
    (hD : ContinuousOn (vtolFlightDuration fleet i) (Icc (fleet.tMin i) (fleet.tMax i)))
    {P_i : IntervalSubdivision (fleet.tMin i) (fleet.tMax i)}
    {z : Fin P_i.n → ℝ} {lam : Fin (P_i.n + 1) → ℝ} {t d_pw e : ℝ}
    (h : IsVTOLEnvelopeMILP fleet i P_i z lam t d_pw e) :
    ∃! k₀ : Fin P_i.n, z k₀ = 1 ∧ (∀ k : Fin P_i.n, k ≠ k₀ → z k = 0) ∧
      t ∈ Icc (P_i.pts k₀.castSucc) (P_i.pts k₀.succ) ∧
      |vtolFlightDuration fleet i t - d_pw| ≤
        vtolUnderestimatorErr fleet i (P_i.pts k₀.castSucc) (P_i.pts k₀.succ) +
          vtolOverestimatorErr fleet i (P_i.pts k₀.castSucc) (P_i.pts k₀.succ) := by
  obtain ⟨k₀, ⟨hk₀, hother, _, _, ht, _⟩, _⟩ :=
    Optimization.existsUnique_activeCell_of_satisfiesPwlEnvelopeMILP h
  have hbd := Optimization.abs_sub_le_of_satisfiesPwlEnvelopeMILP hD h hk₀
  exact ⟨k₀, ⟨hk₀, hother, ht, hbd⟩, fun k ⟨hk, _⟩ ↦
    by_contra fun hne ↦ by have := hother k hne; linarith⟩

/-- Feasibility of Problem `(\Pi)`: piecewise-linear envelopes
`\eqref{eq:PW_contraints_z}`–`\eqref{eq:PW_all}` for all `i : Fin N`, together with the Big-M
non-overlap constraints on `(t, d_pw, w)`. -/
def IsVTOLMilpRelaxFeasible {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (G : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
    (t d_pw : Fin N → ℝ) (w : Fin N → Fin N → ℝ)
    (z : ∀ i : Fin N, Fin (G i).n → ℝ) (lam : ∀ i : Fin N, Fin ((G i).n + 1) → ℝ)
    (e : Fin N → ℝ) : Prop :=
  Optimization.IsMilpPwlRelaxFeasible G (vtolFlightDuration fleet)
    (vtolBigMConstraintSet fleet) t d_pw w z lam e

/-- Definitional unfolding of `IsVTOLMilpRelaxFeasible`. -/
theorem isVTOLMilpRelaxFeasible_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (G : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
    (t d_pw : Fin N → ℝ) (w : Fin N → Fin N → ℝ)
    (z : ∀ i : Fin N, Fin (G i).n → ℝ) (lam : ∀ i : Fin N, Fin ((G i).n + 1) → ℝ)
    (e : Fin N → ℝ) :
    IsVTOLMilpRelaxFeasible fleet G t d_pw w z lam e =
      Optimization.IsMilpPwlRelaxFeasible G (vtolFlightDuration fleet)
        (vtolBigMConstraintSet fleet) t d_pw w z lam e := rfl

/-- Equivalence characterization of `IsVTOLMilpRelaxFeasible`. -/
@[simp, grind =]
lemma isVTOLMilpRelaxFeasible_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (G : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
    (t d_pw : Fin N → ℝ) (w : Fin N → Fin N → ℝ)
    (z : ∀ i : Fin N, Fin (G i).n → ℝ) (lam : ∀ i : Fin N, Fin ((G i).n + 1) → ℝ)
    (e : Fin N → ℝ) :
    IsVTOLMilpRelaxFeasible fleet G t d_pw w z lam e ↔
      (∀ i : Fin N, IsVTOLEnvelopeMILP fleet i (G i) (z i) (lam i) (t i) (d_pw i) (e i)) ∧
        (t, d_pw, w) ∈ vtolBigMConstraintSet fleet := Iff.rfl

/-- Objective function `∑ i, (t_i + α * d_{pw,i})` of the MILP relaxation `(\Pi)`. -/
def vtolMilpRelaxObj {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (t d_pw : Fin N → ℝ) : ℝ :=
  Optimization.pwlLinearObj (fun _ ↦ 1) (fun _ ↦ fleet.alpha) t d_pw

/-- Definitional unfolding of `vtolMilpRelaxObj`. -/
theorem vtolMilpRelaxObj_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (t d_pw : Fin N → ℝ) :
    vtolMilpRelaxObj fleet t d_pw =
      Optimization.pwlLinearObj (fun _ ↦ 1) (fun _ ↦ fleet.alpha) t d_pw := rfl

/-- Pointwise evaluation of `vtolMilpRelaxObj`. -/
@[simp, grind =]
lemma vtolMilpRelaxObj_apply {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (t d_pw : Fin N → ℝ) :
    vtolMilpRelaxObj fleet t d_pw = ∑ i : Fin N, (t i + fleet.alpha * d_pw i) := by
  simp [vtolMilpRelaxObj_def, Optimization.pwlLinearObj_apply]

/-- Global optimality of `(tStar, dStar, wStar, zStar, lamStar, eStar)` for Problem `(\Pi)`. -/
def IsVTOLMilpRelaxOptimal {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (G : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
    (tStar dStar : Fin N → ℝ) (wStar : Fin N → Fin N → ℝ)
    (zStar : ∀ i : Fin N, Fin (G i).n → ℝ) (lamStar : ∀ i : Fin N, Fin ((G i).n + 1) → ℝ)
    (eStar : Fin N → ℝ) : Prop :=
  Optimization.IsOptimalMilpPwlRelax G (vtolFlightDuration fleet)
    (vtolBigMConstraintSet fleet) (fun _ ↦ 1) (fun _ ↦ fleet.alpha)
    tStar dStar wStar zStar lamStar eStar

/-- Definitional unfolding of `IsVTOLMilpRelaxOptimal`. -/
theorem isVTOLMilpRelaxOptimal_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (G : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
    (tStar dStar : Fin N → ℝ) (wStar : Fin N → Fin N → ℝ)
    (zStar : ∀ i : Fin N, Fin (G i).n → ℝ) (lamStar : ∀ i : Fin N, Fin ((G i).n + 1) → ℝ)
    (eStar : Fin N → ℝ) :
    IsVTOLMilpRelaxOptimal fleet G tStar dStar wStar zStar lamStar eStar =
      Optimization.IsOptimalMilpPwlRelax G (vtolFlightDuration fleet)
        (vtolBigMConstraintSet fleet) (fun _ ↦ 1) (fun _ ↦ fleet.alpha)
        tStar dStar wStar zStar lamStar eStar := rfl

/-- Equivalence characterization of `IsVTOLMilpRelaxOptimal`. -/
@[simp, grind =]
lemma isVTOLMilpRelaxOptimal_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (G : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
    (tStar dStar : Fin N → ℝ) (wStar : Fin N → Fin N → ℝ)
    (zStar : ∀ i : Fin N, Fin (G i).n → ℝ) (lamStar : ∀ i : Fin N, Fin ((G i).n + 1) → ℝ)
    (eStar : Fin N → ℝ) :
    IsVTOLMilpRelaxOptimal fleet G tStar dStar wStar zStar lamStar eStar ↔
      IsVTOLMilpRelaxFeasible fleet G tStar dStar wStar zStar lamStar eStar ∧
        ∀ (t' d' : Fin N → ℝ) (w' : Fin N → Fin N → ℝ)
          (z' : ∀ i : Fin N, Fin (G i).n → ℝ) (lam' : ∀ i : Fin N, Fin ((G i).n + 1) → ℝ)
          (e' : Fin N → ℝ),
          IsVTOLMilpRelaxFeasible fleet G t' d' w' z' lam' e' →
            vtolMilpRelaxObj fleet tStar dStar ≤ vtolMilpRelaxObj fleet t' d' := Iff.rfl

/-- Set of achievable exact MINLP objective values over `IsVTOLScheduleFeasible`. -/
noncomputable def vtolMinlpObjSet {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) : Set ℝ :=
  Optimization.minlpObjSet fleet.tMin fleet.tMax (vtolFlightDuration fleet)
    (vtolBigMConstraintSet fleet) (fun _ ↦ 1) (fun _ ↦ fleet.alpha)

/-- Set of achievable MILP relaxation objective values over grid family `G`. -/
noncomputable def vtolMilpObjSet {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (G : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)) : Set ℝ :=
  Optimization.milpPwlObjSet G (vtolFlightDuration fleet)
    (vtolBigMConstraintSet fleet) (fun _ ↦ 1) (fun _ ↦ fleet.alpha)

/-- **Exact MINLP-to-MILP relaxation lifting**: every upper-level schedule `(t, w)` satisfying
`IsVTOLScheduleFeasible` lifts to a feasible Problem `(\Pi)` tuple with `d_pw i = D_i(t_i)` and
identical objective value. -/
theorem exists_isVTOLMilpRelaxFeasible_of_isVTOLScheduleFeasible {n_x N P : ℕ}
    {fleet : VTOLFleet n_x N P}
    (hD : ∀ i : Fin N,
      ContinuousOn (vtolFlightDuration fleet i) (Icc (fleet.tMin i) (fleet.tMax i)))
    (G : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
    {t : Fin N → ℝ} {w : Fin N → Fin N → ℝ} (hfeas : IsVTOLScheduleFeasible fleet t w) :
    ∃ (d_pw : Fin N → ℝ) (z : ∀ i : Fin N, Fin (G i).n → ℝ)
      (lam : ∀ i : Fin N, Fin ((G i).n + 1) → ℝ) (e : Fin N → ℝ),
      IsVTOLMilpRelaxFeasible fleet G t d_pw w z lam e ∧
        (∀ i : Fin N, d_pw i = vtolFlightDuration fleet i (t i)) ∧
        vtolMilpRelaxObj fleet t d_pw = vtolScheduleObj fleet t := by
  have hminlp := (isVTOLScheduleFeasible_iff_isMinlpFeasible fleet t w).mp hfeas
  obtain ⟨d_pw, z, lam, e, hmilp, hd, hobj⟩ :=
    Optimization.exists_isMilpPwlRelaxFeasible_of_isMinlpFeasible (P := G) hD hminlp
  refine ⟨d_pw, z, lam, e, hmilp, hd, ?_⟩
  rw [vtolMilpRelaxObj_def, hobj, vtolScheduleObj_eq_pwlLinearObj]

/-- **MILP minimum attainment for Problem `(\Pi)`**: whenever `vtolFlightDuration fleet i` is
continuous on `[tMin i, tMax i]` and `\eqref{prob:SP}` admits at least one feasible schedule
`(t₀, w₀)`, Problem `(\Pi)` attains its global minimum on any grid family `G`. -/
theorem exists_optimal_vtolMilpRelax {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    (hD : ∀ i : Fin N,
      ContinuousOn (vtolFlightDuration fleet i) (Icc (fleet.tMin i) (fleet.tMax i)))
    (hfeas₀ : ∃ (t₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ),
      IsVTOLScheduleFeasible fleet t₀ w₀)
    (G : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)) :
    ∃ (tStar dStar : Fin N → ℝ) (wStar : Fin N → Fin N → ℝ)
      (zStar : ∀ i : Fin N, Fin (G i).n → ℝ) (lamStar : ∀ i : Fin N, Fin ((G i).n + 1) → ℝ)
      (eStar : Fin N → ℝ),
      IsVTOLMilpRelaxOptimal fleet G tStar dStar wStar zStar lamStar eStar := by
  obtain ⟨t₀, w₀, hf₀⟩ := hfeas₀
  exact Optimization.exists_isOptimalMilpPwlRelax G hD
    (isClosed_exists_vtolBigMConstraintSet fleet) (fun _ ↦ 1) (fun _ ↦ fleet.alpha)
    ⟨t₀, w₀, (isVTOLScheduleFeasible_iff_isMinlpFeasible fleet t₀ w₀).mp hf₀⟩

/-- **MILP relaxation lower bound**: any optimal solution `(tStar, dStar, ...)` of `(\Pi)`
lower-bounds the exact `vtolScheduleObj fleet t` of every feasible schedule `(t, w)`. -/
theorem vtolMilpRelax_obj_le_minlp_obj {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    (hD : ∀ i : Fin N,
      ContinuousOn (vtolFlightDuration fleet i) (Icc (fleet.tMin i) (fleet.tMax i)))
    {G : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)}
    {tStar dStar : Fin N → ℝ} {wStar : Fin N → Fin N → ℝ}
    {zStar : ∀ i : Fin N, Fin (G i).n → ℝ} {lamStar : ∀ i : Fin N, Fin ((G i).n + 1) → ℝ}
    {eStar : Fin N → ℝ}
    (hOpt : IsVTOLMilpRelaxOptimal fleet G tStar dStar wStar zStar lamStar eStar)
    {t : Fin N → ℝ} {w : Fin N → Fin N → ℝ} (hfeas : IsVTOLScheduleFeasible fleet t w) :
    vtolMilpRelaxObj fleet tStar dStar ≤ vtolScheduleObj fleet t := by
  rw [vtolMilpRelaxObj_def, vtolScheduleObj_eq_pwlLinearObj]
  exact Optimization.milpPwlRelax_obj_le_minlp_obj hD hOpt
    ((isVTOLScheduleFeasible_iff_isMinlpFeasible fleet t w).mp hfeas)

/-- **Optimal-value relaxation inequality**: whenever the scheduling problem is feasible and
`(\Pi)` is bounded below, `sInf (vtolMilpObjSet fleet G) ≤ sInf (vtolMinlpObjSet fleet)`. -/
theorem sInf_vtolMilpObjSet_le_sInf_minlpObjSet {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    (hD : ∀ i : Fin N,
      ContinuousOn (vtolFlightDuration fleet i) (Icc (fleet.tMin i) (fleet.tMax i)))
    (G : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
    (hNe : (vtolMinlpObjSet fleet).Nonempty) (hBdd : BddBelow (vtolMilpObjSet fleet G)) :
    sInf (vtolMilpObjSet fleet G) ≤ sInf (vtolMinlpObjSet fleet) :=
  Optimization.sInf_milpPwlObjSet_le_sInf_minlpObjSet (P := G) hD hNe hBdd

/-- **Cellwise objective error bound** for any feasible Problem `(\Pi)` tuple. -/
theorem abs_vtolScheduleObj_sub_milp_le {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    (hD : ∀ i : Fin N,
      ContinuousOn (vtolFlightDuration fleet i) (Icc (fleet.tMin i) (fleet.tMax i)))
    {G : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)}
    {t d_pw : Fin N → ℝ} {w : Fin N → Fin N → ℝ}
    {z : ∀ i : Fin N, Fin (G i).n → ℝ} {lam : ∀ i : Fin N, Fin ((G i).n + 1) → ℝ}
    {e : Fin N → ℝ} (hmilp : IsVTOLMilpRelaxFeasible fleet G t d_pw w z lam e)
    {k : ∀ i : Fin N, Fin (G i).n} (hk : ∀ i : Fin N, z i (k i) = 1) :
    |vtolScheduleObj fleet t - vtolMilpRelaxObj fleet t d_pw| ≤
      |fleet.alpha| * ∑ i : Fin N,
        (vtolUnderestimatorErr fleet i ((G i).pts (k i).castSucc) ((G i).pts (k i).succ) +
          vtolOverestimatorErr fleet i ((G i).pts (k i).castSucc) ((G i).pts (k i).succ)) := by
  rw [vtolScheduleObj_eq_pwlLinearObj, vtolMilpRelaxObj_def, Finset.mul_sum]
  exact Optimization.abs_pwlLinearObj_sub_le_of_isMilpPwlRelaxFeasible hD
    (fun _ ↦ 1) (fun _ ↦ fleet.alpha) hmilp hk

end MilpRelaxation

/-! ### Algorithm 1 adaptive refinement and finite termination -/

section AdaptiveRefinement

/-- One feasible-point adaptive refinement step over grids `G` with maximal tolerance `ε` and
`L > 0` new equidistant interior points per violated cell. -/
def IsVTOLRefinementStep {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (ε : ℝ)
    (L : ℕ) (hL : 0 < L)
    (G G' : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)) : Prop :=
  Optimization.IsAdaptiveRefinementStep (vtolFlightDuration fleet)
    (vtolBigMConstraintSet fleet) ε L hL G G'

/-- Definitional unfolding of `IsVTOLRefinementStep`. -/
theorem isVTOLRefinementStep_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (ε : ℝ)
    (L : ℕ) (hL : 0 < L)
    (G G' : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)) :
    IsVTOLRefinementStep fleet ε L hL G G' =
      Optimization.IsAdaptiveRefinementStep (vtolFlightDuration fleet)
        (vtolBigMConstraintSet fleet) ε L hL G G' := rfl

/-- One Algorithm 1 optimal-iterate refinement step: solves Problem `(\Pi^r)`
to global optimality (`IsVTOLMilpRelaxOptimal`) on `G` and subdivides every active cell violating
`ε < |D_i(t^r_i) - D^r_{i,pw}|` into `L + 1` equal subcells while keeping non-violating grids
unchanged. -/
def IsVTOLOptimalRefinementStep {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (ε : ℝ)
    (L : ℕ) (hL : 0 < L)
    (G G' : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)) : Prop :=
  Optimization.IsOptimalAdaptiveRefinementStep (vtolFlightDuration fleet)
    (vtolBigMConstraintSet fleet) (fun _ ↦ 1) (fun _ ↦ fleet.alpha) ε L hL G G'

/-- Definitional unfolding of `IsVTOLOptimalRefinementStep`. -/
theorem isVTOLOptimalRefinementStep_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (ε : ℝ)
    (L : ℕ) (hL : 0 < L)
    (G G' : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)) :
    IsVTOLOptimalRefinementStep fleet ε L hL G G' =
      Optimization.IsOptimalAdaptiveRefinementStep (vtolFlightDuration fleet)
        (vtolBigMConstraintSet fleet) (fun _ ↦ 1) (fun _ ↦ fleet.alpha) ε L hL G G' := rfl

/-- Equivalence characterization of `IsVTOLOptimalRefinementStep`. -/
@[simp, grind =]
lemma isVTOLOptimalRefinementStep_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (ε : ℝ)
    (L : ℕ) (hL : 0 < L)
    (G G' : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)) :
    IsVTOLOptimalRefinementStep fleet ε L hL G G' ↔
      ∃ (tStar dStar : Fin N → ℝ) (wStar : Fin N → Fin N → ℝ)
        (zStar : ∀ i : Fin N, Fin (G i).n → ℝ)
        (lamStar : ∀ i : Fin N, Fin ((G i).n + 1) → ℝ)
        (eStar : Fin N → ℝ) (k : ∀ i : Fin N, Fin (G i).n),
        IsVTOLMilpRelaxOptimal fleet G tStar dStar wStar zStar lamStar eStar ∧
        (∀ i : Fin N, zStar i (k i) = 1) ∧
        (∃ i : Fin N, ε < |vtolFlightDuration fleet i (tStar i) - dStar i|) ∧
        ∀ i : Fin N,
          (ε < |vtolFlightDuration fleet i (tStar i) - dStar i| →
            G' i = Optimization.subdivideCell (G i) (k i) L hL) ∧
          (|vtolFlightDuration fleet i (tStar i) - dStar i| ≤ ε → G' i = G i) := Iff.rfl

/-- Every Algorithm 1 optimal-iterate step is in particular a `IsVTOLRefinementStep`. -/
theorem IsVTOLOptimalRefinementStep.to_isVTOLRefinementStep {n_x N P : ℕ}
    {fleet : VTOLFleet n_x N P} {ε : ℝ} {L : ℕ} {hL : 0 < L}
    {G G' : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)}
    (h : IsVTOLOptimalRefinementStep fleet ε L hL G G') :
    IsVTOLRefinementStep fleet ε L hL G G' :=
  Optimization.IsOptimalAdaptiveRefinementStep.to_isAdaptiveRefinementStep h

/-- Explicit finite termination iteration bound for Algorithm 1: when every
duration `vtolFlightDuration fleet i` is continuous on `[tMin i, tMax i]`, `0 < ε`, and `0 < L`,
every chain of `R` refinement steps satisfies `R * L ≤ B` and `R ≤ B` for an explicit uniform
continuity bound `B`. -/
theorem vtolRefinement_step_bound {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    (hD : ∀ i : Fin N,
      ContinuousOn (vtolFlightDuration fleet i) (Icc (fleet.tMin i) (fleet.tMax i)))
    {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 0 < L) :
    ∃ δ > 0, let B : ℕ :=
        ∑ i : Fin N, Nat.floor ((fleet.tMax i - fleet.tMin i) * ((L : ℝ) + 1) / δ)
      ∀ (G : ℕ → ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)) (R : ℕ),
        (∀ r : ℕ, r < R → IsVTOLRefinementStep fleet ε L hL (G r) (G (r + 1))) →
        (∀ r : ℕ, r < R →
          (∑ i : Fin N, Optimization.refinableCellCount (δ / ((L : ℝ) + 1)) (G r i)) + L ≤
            ∑ i : Fin N, Optimization.refinableCellCount (δ / ((L : ℝ) + 1)) (G (r + 1) i)) ∧
        (∀ r : ℕ, r ≤ R →
          ∑ i : Fin N, Optimization.refinableCellCount (δ / ((L : ℝ) + 1)) (G r i) ≤ B) ∧
        R * L ≤ B ∧ R ≤ B :=
  Optimization.adaptiveRefinement_step_bound hD (vtolBigMConstraintSet fleet) hε hL

/-- Impossibility of an infinite Algorithm 1 refinement sequence under continuity of `D_i`,
`0 < ε`, and `0 < L`. -/
theorem vtolRefinement_not_infinite {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    (hD : ∀ i : Fin N,
      ContinuousOn (vtolFlightDuration fleet i) (Icc (fleet.tMin i) (fleet.tMax i)))
    {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 0 < L)
    (G : ℕ → ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)) :
    ¬ ∀ r : ℕ, IsVTOLRefinementStep fleet ε L hL (G r) (G (r + 1)) :=
  Optimization.not_infinite_adaptiveRefinement hD (vtolBigMConstraintSet fleet) hε hL G

/-- **Algorithm 1 `Ensure` bounds at a tolerant MILP optimum**: given an optimal MILP solution
`(tStar, dStar, ...)` of `(\Pi)` satisfying `∀ i, |D_i(t^*_i) - d^*_i| ≤ ε`, its MILP objective
lower-bounds `vtolScheduleObj fleet t₀` for every feasible schedule `(t₀, w₀)` of `\eqref{prob:SP}`
and approximates `vtolScheduleObj fleet tStar` within `|α| * N * ε`. -/
theorem vtolRefinement_ensure_bounds {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    (hD : ∀ i : Fin N,
      ContinuousOn (vtolFlightDuration fleet i) (Icc (fleet.tMin i) (fleet.tMax i)))
    {G : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)}
    {tStar dStar : Fin N → ℝ} {wStar : Fin N → Fin N → ℝ}
    {zStar : ∀ i : Fin N, Fin (G i).n → ℝ} {lamStar : ∀ i : Fin N, Fin ((G i).n + 1) → ℝ}
    {eStar : Fin N → ℝ}
    (hOpt : IsVTOLMilpRelaxOptimal fleet G tStar dStar wStar zStar lamStar eStar)
    {ε : ℝ} (hterm : ∀ i : Fin N, |vtolFlightDuration fleet i (tStar i) - dStar i| ≤ ε) :
    (∀ (t₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ),
      IsVTOLScheduleFeasible fleet t₀ w₀ →
        vtolMilpRelaxObj fleet tStar dStar ≤ vtolScheduleObj fleet t₀) ∧
    (|vtolScheduleObj fleet tStar - vtolMilpRelaxObj fleet tStar dStar| ≤
      |fleet.alpha| * (N : ℝ) * ε) := by
  obtain ⟨hlb, hgap⟩ := Optimization.adaptiveRefinement_ensure_bounds hD
    (fun _ ↦ 1) (fun _ ↦ fleet.alpha) hOpt hterm
  refine ⟨fun t₀ w₀ hfeas ↦ ?_, ?_⟩
  · rw [vtolMilpRelaxObj_def, vtolScheduleObj_eq_pwlLinearObj]
    exact hlb t₀ w₀ ((isVTOLScheduleFeasible_iff_isMinlpFeasible fleet t₀ w₀).mp hfeas)
  · rw [vtolScheduleObj_eq_pwlLinearObj, vtolMilpRelaxObj_def]
    refine hgap.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- **Algorithm 1 complete termination and `Ensure` theorem**: when every
flight duration `vtolFlightDuration fleet i` is continuous on `[tMin i, tMax i]`, `\eqref{prob:SP}`
admits at least one feasible schedule `(t₀, w₀)`, `0 < ε`, and `0 < L`, starting from any initial
grid family `G₀` Algorithm 1 executes a finite sequence of `R` optimal-iterate refinement steps
`G 0 = G₀, ..., G R` (bounded by `∑ i, ⌊(tMax i - tMin i)(L + 1)/δ⌋` for every uniform-continuity
threshold `δ > 0`) and returns a globally optimal MILP solution `(tStar, dStar, ...)` on `G R`
satisfying `∀ i, |D_i(t^*_i) - d^*_i| ≤ ε`, the global lower bound against every feasible schedule
of `\eqref{prob:SP}`, and the objective discrepancy bound `≤ |α| * N * ε`. -/
theorem vtolAlgorithm1_terminates_and_ensures {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    (hD : ∀ i : Fin N,
      ContinuousOn (vtolFlightDuration fleet i) (Icc (fleet.tMin i) (fleet.tMax i)))
    (hfeas₀ : ∃ (t₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ),
      IsVTOLScheduleFeasible fleet t₀ w₀)
    {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 0 < L)
    (G₀ : ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i)) :
    ∃ (R : ℕ) (G : ℕ → ∀ i : Fin N, IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
      (tStar dStar : Fin N → ℝ) (wStar : Fin N → Fin N → ℝ)
      (zStar : ∀ i : Fin N, Fin (G R i).n → ℝ)
      (lamStar : ∀ i : Fin N, Fin ((G R i).n + 1) → ℝ)
      (eStar : Fin N → ℝ),
      G 0 = G₀ ∧
      (∀ r : ℕ, r < R → IsVTOLOptimalRefinementStep fleet ε L hL (G r) (G (r + 1))) ∧
      (∀ ⦃δ : ℝ⦄, 0 < δ →
        (∀ (i : Fin N) ⦃c d : ℝ⦄,
          Icc c d ⊆ Icc (fleet.tMin i) (fleet.tMax i) → c ≤ d → d - c < δ →
            vtolUnderestimatorErr fleet i c d + vtolOverestimatorErr fleet i c d ≤ ε) →
        R ≤ ∑ i : Fin N,
          Nat.floor ((fleet.tMax i - fleet.tMin i) * ((L : ℝ) + 1) / δ)) ∧
      IsVTOLMilpRelaxOptimal fleet (G R) tStar dStar wStar zStar lamStar eStar ∧
      (∀ i : Fin N, |vtolFlightDuration fleet i (tStar i) - dStar i| ≤ ε) ∧
      (∀ (t₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ),
        IsVTOLScheduleFeasible fleet t₀ w₀ →
          vtolMilpRelaxObj fleet tStar dStar ≤ vtolScheduleObj fleet t₀) ∧
      (|vtolScheduleObj fleet tStar - vtolMilpRelaxObj fleet tStar dStar| ≤
        |fleet.alpha| * (N : ℝ) * ε) := by
  obtain ⟨t₀, w₀, hf₀⟩ := hfeas₀
  obtain ⟨R, G, tStar, dStar, wStar, zStar, lamStar, eStar,
      hG0, hchain, hR_le, hOpt, hterm, _, _⟩ :=
    Optimization.exists_terminating_optimalAdaptiveRefinement hD
      (isClosed_exists_vtolBigMConstraintSet fleet)
      ⟨t₀, w₀, (isVTOLScheduleFeasible_iff_isMinlpFeasible fleet t₀ w₀).mp hf₀⟩
      (fun _ ↦ 1) (fun _ ↦ fleet.alpha) hε hL G₀
  obtain ⟨hlb, hgap⟩ := vtolRefinement_ensure_bounds hD hOpt hterm
  exact ⟨R, G, tStar, dStar, wStar, zStar, lamStar, eStar,
    hG0, hchain, hR_le, hOpt, hterm, hlb, hgap⟩

end AdaptiveRefinement

/-! ### Moving-obstacle piecewise-nonlinear MILP & Algorithm 1 witness -/

section Witness

private noncomputable def milpWitnessObs (s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if s < 2 then { y : EuclideanSpace ℝ (Fin 2) | 3 / 2 < ‖y‖ ∧ ‖y‖ < 5 / 2 } else ∅

private noncomputable def milpWitnessCoarseGrid : IntervalSubdivision (0 : ℝ) 4 where
  n := 1
  hn := Nat.one_pos
  pts := ![0, 4]
  monotone := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  pts_zero := rfl
  pts_last := rfl

private noncomputable def milpWitnessFleet : VTOLFleet 2 2 1 where
  target := Metric.closedBall 0 1
  obstacle _ s := milpWitnessObs s
  freeSpace s := Metric.closedBall 0 10 \ (Metric.closedBall 0 1 ∪ milpWitnessObs s)
  ambient _ := Metric.closedBall 0 10
  initPos := ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![0, 3]]
  velocity := 1
  tMin _ := 0
  tMax _ := 4
  alpha := 1
  bigM := 20
  tStar := 4

private lemma milpWitness_initPos_norm (i : Fin 2) : ‖milpWitnessFleet.initPos i‖ = 3 := by
  fin_cases i <;>
  · simp only [milpWitnessFleet, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma milpWitness_isPartitionedAt (s : ℝ) : milpWitnessFleet.IsPartitionedAt s := by
  rw [VTOLFleet.isPartitionedAt_iff, VTOLFleet.obstaclesUnion_apply]
  have hobs : (⋃ p : Fin 1, milpWitnessFleet.obstacle p s) = milpWitnessObs s := by
    ext y; simp [milpWitnessFleet]
  rw [hobs]
  have hT_sub : milpWitnessFleet.target ⊆ Metric.closedBall 0 10 := fun y hy ↦ by
    rw [milpWitnessFleet, Metric.mem_closedBall, dist_zero_right] at hy
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hO_sub : milpWitnessObs s ⊆ Metric.closedBall 0 10 := fun y hy ↦ by
    dsimp only [milpWitnessObs] at hy
    split_ifs at hy with hs
    · rw [Metric.mem_closedBall, dist_zero_right]; linarith [hy.2]
    · exact False.elim hy
  have hdisj_TO : Disjoint milpWitnessFleet.target (milpWitnessObs s) := by
    rw [Set.disjoint_left]; intro y hyT hyO
    rw [milpWitnessFleet, Metric.mem_closedBall, dist_zero_right] at hyT
    dsimp only [milpWitnessObs] at hyO
    split_ifs at hyO with hs <;> [linarith [hyO.1]; exact hyO]
  refine ⟨?_, hdisj_TO, ?_, ?_⟩
  · ext y
    change y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 ↔ _
    simp only [milpWitnessFleet, Set.mem_union, Set.mem_sdiff]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · by_cases hyTO : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪ milpWitnessObs s
      · exact Or.inl hyTO
      · exact Or.inr ⟨hy, hyTO⟩
    · rintro ((hyT | hyO) | ⟨hy, _⟩)
      · exact hT_sub hyT
      · exact hO_sub hyO
      · exact hy
  · rw [Set.disjoint_left]; intro y hyT hyS; exact hyS.2 (Or.inl hyT)
  · rw [Set.disjoint_left]; intro y hyO hyS; exact hyS.2 (Or.inr hyO)

private lemma milpWitness_int_const (u : ℝ → EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (hab : a ≤ b)
    (c : EuclideanSpace ℝ (Fin 2)) (h : EqOn u (fun _ ↦ c) (uIoo a b)) :
    IntervalIntegrable u volume a b ∧ ∫ s in a..b, u s = (b - a) • c :=
  ⟨intervalIntegrable_const.congr_uIoo h.symm, by
    have hae : ∀ᵐ s ∂volume.restrict (uIoc a b), u s = c := by
      rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ h (by rwa [uIoo_of_le hab])
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae),
      intervalIntegral.integral_const]⟩

private lemma milpWitness_integrableOn_Ioo (a b : ℝ) :
    IntegrableOn (Set.indicator (Ioo a b) (fun _ ↦ (1 : ℝ))) (Ioi a) volume := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const (by
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    exact measure_Ioo_lt_top.ne)

private lemma milpWitness_admissible_ge (i : Fin 2) {t_i : ℝ} (ht_i : 3 / 2 ≤ t_i) :
    ∃ x u, IsVTOLPathAdmissible milpWitnessFleet i t_i x u ∧
      vtolPathLength milpWitnessFleet x t_i = 2 := by
  let x₀ := milpWitnessFleet.initPos i
  let v₀ : EuclideanSpace ℝ (Fin 2) := (-(1 / 3 : ℝ)) • x₀
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (max (1 : ℝ) (3 - (s - t_i)) / 3) • x₀
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ if s - t_i < 2 then v₀ else 0
  have hx₀ : ‖x₀‖ = 3 := milpWitness_initPos_norm i
  have hv₀ : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]; dsimp only [v₀]
    rw [norm_smul, Real.norm_eq_abs, hx₀]; norm_num
  have hx_norm : ∀ s, ‖x s‖ = max (1 : ℝ) (3 - (s - t_i)) := fun s ↦ by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      (le_trans zero_le_one (le_max_left _ _)) (by norm_num)), hx₀]; ring
  have hfree : ∀ s, t_i ≤ s → s - t_i < 2 → x s ∈ milpWitnessFleet.freeSpace s := by
    intro s hs hlt
    have hn : ‖x s‖ = 3 - (s - t_i) := by rw [hx_norm, max_eq_right (by linarith)]
    refine ⟨by rw [Metric.mem_closedBall, dist_zero_right, hn]; linarith, ?_⟩
    rintro (hT | hO)
    · rw [Metric.mem_closedBall, dist_zero_right, hn] at hT; linarith
    · dsimp only [milpWitnessObs] at hO
      split_ifs at hO with hs2 <;> [linarith [hO.2, hn]; exact hO]
  have htarget : ∀ s, 2 ≤ s - t_i → x s ∈ milpWitnessFleet.target := fun s hge ↦ by
    rw [milpWitnessFleet, Metric.mem_closedBall, dist_zero_right, hx_norm,
      max_eq_left (by linarith)]
  have hcost : EqOn (fun s ↦ Set.indicator (milpWitnessFleet.freeSpace s) (fun _ ↦ (1 : ℝ)) (x s))
      (Set.indicator (Ioo t_i (t_i + 2)) (fun _ ↦ (1 : ℝ))) (Ioi t_i) := fun s hs ↦ by
    rw [mem_Ioi] at hs; dsimp only
    rcases lt_or_ge s (t_i + 2) with hlt | hge
    · rw [Set.indicator_of_mem (hfree s hs.le (by linarith)),
        Set.indicator_of_mem (⟨hs, hlt⟩ : s ∈ Ioo t_i (t_i + 2))]
    · rw [Set.indicator_of_notMem ((milpWitness_isPartitionedAt s).not_mem_freeSpace_of_mem_target
          (htarget s (by linarith))),
        Set.indicator_of_notMem (fun hm : s ∈ Ioo t_i (t_i + 2) ↦ not_lt_of_ge hge hm.2)]
  have hadm : IsVTOLPathAdmissible milpWitnessFleet i t_i x u := by
    refine ⟨by simp [x, x₀], (((continuous_const.max (continuous_const.sub
      (continuous_id.sub continuous_const))).div_const 3).smul continuous_const).continuousOn,
      fun s hs ↦ ?_, ?_, fun s hs ↦ ?_,
      (milpWitness_integrableOn_Ioo t_i (t_i + 2)).congr_fun hcost.symm measurableSet_Ioi⟩
    · by_cases hlt : s - t_i < 2
      · exact Or.inl (hfree s hs hlt)
      · exact Or.inr (htarget s (not_lt.mp hlt))
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      by_cases hlt : s - t_i < 2
      · rw [vtolControlSet_of_mem_freeSpace (hfree s hs hlt)]
        dsimp only [u]; rw [ite_eq_left hlt]; exact hv₀
      · rw [vtolControlSet_of_mem_target_of_partitioned (milpWitness_isPartitionedAt s)
          (htarget s (not_lt.mp hlt)), mem_singleton_iff]
        dsimp only [u]; rw [ite_eq_right hlt]
    · rcases le_or_gt s (t_i + 2) with hle | hgt
      · obtain ⟨hi, hint⟩ := milpWitness_int_const u hs v₀ fun τ hτ ↦ by
          rw [uIoo_of_le hs] at hτ; exact ite_eq_left (by linarith [hτ.2])
        refine ⟨hi, ?_⟩
        rw [hint]; dsimp only [x, v₀, x₀]; rw [max_eq_right (by linarith)]
        ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · obtain ⟨hi1, hint1⟩ := milpWitness_int_const u (a := t_i) (b := t_i + 2) (by linarith) v₀
          fun τ hτ ↦ by
            rw [uIoo_of_le (by linarith : t_i ≤ t_i + 2)] at hτ
            exact ite_eq_left (by linarith [hτ.2])
        obtain ⟨hi2, hint2⟩ := milpWitness_int_const u hgt.le 0 fun τ hτ ↦ by
          rw [uIoo_of_le hgt.le] at hτ; exact ite_eq_right (by linarith [hτ.1])
        refine ⟨hi1.trans hi2, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint1, hint2, smul_zero,
          add_zero, show t_i + 2 - t_i = 2 by ring]
        dsimp only [x, v₀, x₀]; rw [max_eq_left (by linarith)]
        ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨x, u, hadm, ?_⟩
  rw [vtolPathLength_apply, setIntegral_congr_fun measurableSet_Ioi hcost,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith)]
  ring

private lemma milpWitness_admissible_le (i : Fin 2) {t_i : ℝ} (ht0 : 0 ≤ t_i)
    (ht1 : t_i ≤ 3 / 2) :
    ∃ x u, IsVTOLPathAdmissible milpWitnessFleet i t_i x u ∧
      vtolPathLength milpWitnessFleet x t_i = 7 / 2 - t_i := by
  let x₀ := milpWitnessFleet.initPos i
  let e₀ : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • x₀
  let T₁ : ℝ := (t_i + 3 / 2) / 2
  let r : ℝ → ℝ := fun s ↦ max 1 (min (3 + (s - t_i)) (9 / 2 - s))
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (r s / 3) • x₀
  let u : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ if s < T₁ then e₀ else if s < 7 / 2 then -e₀ else 0
  have hx₀ : ‖x₀‖ = 3 := milpWitness_initPos_norm i
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]; dsimp only [e₀]
    rw [norm_smul, Real.norm_eq_abs, hx₀]; norm_num
  have hne₀ : -e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp he₀
  have hr_ge : ∀ s, 1 ≤ r s := fun s ↦ le_max_left _ _
  have hx_norm : ∀ s, ‖x s‖ = r s := fun s ↦ by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (zero_le_one.trans (hr_ge s))
      (by norm_num)), hx₀]; ring
  have hfree : ∀ s, t_i ≤ s → s < 7 / 2 → x s ∈ milpWitnessFleet.freeSpace s := by
    intro s hs hlt
    have hr_val : 1 < r s ∧ r s ≤ 10 ∧ (s < 2 → 5 / 2 < r s) := by
      dsimp only [r]
      rcases le_or_gt s T₁ with hsT | hsT
      · have hmin : min (3 + (s - t_i)) (9 / 2 - s) = 3 + (s - t_i) :=
          min_eq_left (by dsimp [T₁] at hsT; linarith)
        rw [hmin, max_eq_right (by linarith)]
        exact ⟨by linarith, by dsimp [T₁] at hsT; linarith, fun _ ↦ by linarith⟩
      · have hmin : min (3 + (s - t_i)) (9 / 2 - s) = 9 / 2 - s :=
          min_eq_right (by dsimp [T₁] at hsT; linarith)
        rw [hmin, max_eq_right (by linarith)]
        exact ⟨by linarith, by dsimp [T₁] at hsT; linarith, fun hs2 ↦ by linarith⟩
    refine ⟨by rw [Metric.mem_closedBall, dist_zero_right, hx_norm]; exact hr_val.2.1, ?_⟩
    rintro (hT | hO)
    · rw [Metric.mem_closedBall, dist_zero_right, hx_norm] at hT; linarith [hr_val.1]
    · dsimp only [milpWitnessObs] at hO
      split_ifs at hO with hs2 <;> [linarith [hO.2, hx_norm s, hr_val.2.2 hs2]; exact hO]
  have htarget : ∀ s, 7 / 2 ≤ s → x s ∈ milpWitnessFleet.target := fun s hge ↦ by
    have hr1 : r s = 1 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [milpWitnessFleet, Metric.mem_closedBall, dist_zero_right, hx_norm, hr1]
  have hcost : EqOn (fun s ↦ Set.indicator (milpWitnessFleet.freeSpace s) (fun _ ↦ (1 : ℝ)) (x s))
      (Set.indicator (Ioo t_i (7 / 2)) (fun _ ↦ (1 : ℝ))) (Ioi t_i) := fun s hs ↦ by
    rw [mem_Ioi] at hs; dsimp only
    rcases lt_or_ge s (7 / 2) with hlt | hge
    · rw [Set.indicator_of_mem (hfree s hs.le hlt),
        Set.indicator_of_mem (⟨hs, hlt⟩ : s ∈ Ioo t_i (7 / 2))]
    · rw [Set.indicator_of_notMem ((milpWitness_isPartitionedAt s).not_mem_freeSpace_of_mem_target
          (htarget s hge)),
        Set.indicator_of_notMem (fun hm : s ∈ Ioo t_i (7 / 2) ↦ not_lt_of_ge hge hm.2)]
  have hti_T1 : t_i ≤ T₁ := by dsimp [T₁]; linarith
  have hT1_72 : T₁ ≤ 7 / 2 := by dsimp [T₁]; linarith
  have hadm : IsVTOLPathAdmissible milpWitnessFleet i t_i x u := by
    refine ⟨?_, ?_, fun s hs ↦ ?_, ?_, fun s hs ↦ ?_,
      (milpWitness_integrableOn_Ioo t_i (7 / 2)).congr_fun hcost.symm measurableSet_Ioi⟩
    · have hr0 : r t_i = 3 := by
        dsimp only [r]
        rw [sub_self, add_zero, min_eq_left (by linarith), max_eq_right (by norm_num)]
      dsimp only [x, x₀]; rw [hr0]; norm_num
    · have hc : Continuous x := by dsimp only [x, r]; fun_prop
      exact hc.continuousOn
    · rcases lt_or_ge s (7 / 2) with hlt | hge
      · exact Or.inl (hfree s hs hlt)
      · exact Or.inr (htarget s hge)
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      rcases lt_or_ge s (7 / 2) with hlt | hge
      · rw [vtolControlSet_of_mem_freeSpace (hfree s hs hlt)]
        dsimp only [u]; split_ifs <;> [exact he₀; exact hne₀]
      · rw [vtolControlSet_of_mem_target_of_partitioned (milpWitness_isPartitionedAt s)
          (htarget s hge), mem_singleton_iff]
        have hnot1 : ¬ s < T₁ := not_lt.mpr (hT1_72.trans hge)
        have hnot2 : ¬ s < 7 / 2 := not_lt.mpr hge
        dsimp only [u]; rw [ite_eq_right hnot1, ite_eq_right hnot2]
    · rcases le_or_gt s T₁ with hsT | hsT
      · obtain ⟨hi, hint⟩ := milpWitness_int_const u hs e₀ fun τ hτ ↦ by
          rw [uIoo_of_le hs] at hτ; exact ite_eq_left (hτ.2.trans_le hsT)
        refine ⟨hi, ?_⟩
        have hrs : r s = 3 + (s - t_i) := by
          dsimp only [r]
          rw [min_eq_left (by dsimp [T₁] at hsT; linarith), max_eq_right (by linarith)]
        rw [hint]; dsimp only [x, e₀, x₀]; rw [hrs]
        ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · obtain ⟨hi1, hint1⟩ := milpWitness_int_const u hti_T1 e₀ fun τ hτ ↦ by
          rw [uIoo_of_le hti_T1] at hτ; exact ite_eq_left hτ.2
        rcases le_or_gt s (7 / 2) with hs72 | hs72
        · obtain ⟨hi2, hint2⟩ := milpWitness_int_const u hsT.le (-e₀) fun τ hτ ↦ by
            rw [uIoo_of_le hsT.le] at hτ
            change (if τ < T₁ then e₀ else if τ < 7 / 2 then -e₀ else 0) = -e₀
            rw [ite_eq_right (not_lt.mpr hτ.1.le), ite_eq_left (hτ.2.trans_le hs72)]
          refine ⟨hi1.trans hi2, ?_⟩
          have hrs : r s = 9 / 2 - s := by
            dsimp only [r]
            rw [min_eq_right (by dsimp [T₁] at hsT; linarith), max_eq_right (by linarith)]
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint1, hint2]
          dsimp only [x, e₀, x₀, T₁]; rw [hrs]
          ext k; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
        · obtain ⟨hi2, hint2⟩ := milpWitness_int_const u hT1_72 (-e₀) fun τ hτ ↦ by
            rw [uIoo_of_le hT1_72] at hτ
            change (if τ < T₁ then e₀ else if τ < 7 / 2 then -e₀ else 0) = -e₀
            rw [ite_eq_right (not_lt.mpr hτ.1.le), ite_eq_left hτ.2]
          obtain ⟨hi3, hint3⟩ := milpWitness_int_const u hs72.le 0 fun τ hτ ↦ by
            rw [uIoo_of_le hs72.le] at hτ
            change (if τ < T₁ then e₀ else if τ < 7 / 2 then -e₀ else 0) = 0
            rw [ite_eq_right (not_lt.mpr (hT1_72.trans hτ.1.le)),
              ite_eq_right (not_lt.mpr hτ.1.le)]
          refine ⟨(hi1.trans hi2).trans hi3, ?_⟩
          have hrs : r s = 1 := max_eq_left ((min_le_right _ _).trans (by linarith))
          rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
            ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint1, hint2, hint3,
            smul_zero, add_zero]
          dsimp only [x, e₀, x₀, T₁]; rw [hrs]
          ext k; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨x, u, hadm, ?_⟩
  rw [vtolPathLength_apply, setIntegral_congr_fun measurableSet_Ioi hcost,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith)]

private lemma milpWitness_shortestLen_eq (i : Fin 2) {t_i : ℝ} (ht0 : 0 ≤ t_i) :
    vtolShortestPathLen milpWitnessFleet i t_i = max 2 (7 / 2 - t_i) := by
  have hx₀ : ‖milpWitnessFleet.initPos i‖ = 3 := milpWitness_initPos_norm i
  rcases le_or_gt (3 / 2) t_i with hge | hlt
  · rw [max_eq_left (by linarith)]
    obtain ⟨x, u, hadm, hlen⟩ := milpWitness_admissible_ge i hge
    refine le_antisymm ((vtolShortestPathLen_le hadm).trans_eq hlen) ?_
    refine le_vtolShortestPathLen ⟨x, u, hadm⟩ fun x' u' hadm' ↦ ?_
    have hfree' : ∀ s ∈ Ioo t_i (t_i + 2), x' s ∈ milpWitnessFleet.freeSpace s := fun s hs ↦ by
      have hae_bd : ∀ᵐ τ ∂volume, τ ∈ uIoc t_i s → ‖u' τ‖ ≤ (1 : ℝ) := by
        have hsub : uIoc t_i s ⊆ Ici t_i := by rw [uIoc_of_le hs.1.le]; exact fun _ h ↦ h.1.le
        rw [← ae_restrict_iff' measurableSet_uIoc]
        exact (ae_restrict_of_ae_restrict_of_subset hsub hadm'.2.2.2.1).mono
          fun _ h ↦ (mem_vtolControlSet_imp h).2
      have hnd : ‖x' s - milpWitnessFleet.initPos i‖ < 2 := by
        rw [(hadm'.2.2.2.2.1 s hs.1.le).2, add_sub_cancel_left]
        calc ‖∫ τ in t_i..s, u' τ‖ ≤ 1 * |s - t_i| :=
              intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_bd
          _ = s - t_i := by rw [one_mul, abs_of_pos (sub_pos.mpr hs.1)]
          _ < 2 := by linarith [hs.2]
      have hnx : 1 < ‖x' s‖ := by
        have htri : ‖milpWitnessFleet.initPos i‖ ≤
            ‖milpWitnessFleet.initPos i - x' s‖ + ‖x' s‖ := by
          simpa [sub_add_cancel] using norm_add_le (milpWitnessFleet.initPos i - x' s) (x' s)
        rw [hx₀, norm_sub_rev] at htri; linarith
      exact (hadm'.2.2.1 s hs.1.le).resolve_right fun hT ↦ by
        rw [milpWitnessFleet, Metric.mem_closedBall, dist_zero_right] at hT; linarith
    have hcon : EqOn (fun _ ↦ (1 : ℝ))
        (fun s ↦ Set.indicator (milpWitnessFleet.freeSpace s) (fun _ ↦ (1 : ℝ)) (x' s))
        (Ioo t_i (t_i + 2)) := fun s hs ↦
      (Set.indicator_of_mem (hfree' s hs) (fun _ ↦ (1 : ℝ))).symm
    have h2eq : (2 : ℝ) = ∫ s in Ioo t_i (t_i + 2),
        Set.indicator (milpWitnessFleet.freeSpace s) (fun _ ↦ (1 : ℝ)) (x' s) := by
      rw [← setIntegral_congr_fun measurableSet_Ioo hcon, setIntegral_const, smul_eq_mul,
        mul_one, Real.volume_real_Ioo_of_le (by linarith)]; ring
    rw [vtolPathLength_apply, h2eq]
    exact setIntegral_mono_set hadm'.2.2.2.2.2
      (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      Ioo_subset_Ioi_self.eventuallySubset
  · rw [max_eq_right (by linarith)]
    obtain ⟨x, u, hadm, hlen⟩ := milpWitness_admissible_le i ht0 hlt.le
    refine le_antisymm ((vtolShortestPathLen_le hadm).trans_eq hlen) ?_
    refine le_vtolShortestPathLen ⟨x, u, hadm⟩ fun x' u' hadm' ↦ ?_
    have hno_obs : ∀ s ∈ Ico t_i 2, ‖x' s‖ ≤ 3 / 2 ∨ 5 / 2 ≤ ‖x' s‖ := by
      intro s hs
      by_contra hmid; push Not at hmid
      rcases hadm'.2.2.1 s hs.1 with hS | hT
      · apply hS.2; right; dsimp only [milpWitnessObs]; rw [ite_eq_left hs.2]
        exact ⟨hmid.1, hmid.2⟩
      · rw [milpWitnessFleet, Metric.mem_closedBall, dist_zero_right] at hT; linarith [hmid.1]
    have hge_Ico : ∀ s ∈ Ico t_i 2, (5 / 2 : ℝ) ≤ ‖x' s‖ := by
      intro s₁ hs₁; by_contra hlt52; push Not at hlt52
      have hle32 : ‖x' s₁‖ ≤ 3 / 2 := (hno_obs s₁ hs₁).resolve_right (not_le.mpr hlt52)
      have hf_cont : ContinuousOn (fun s ↦ ‖x' s‖) (Icc t_i s₁) :=
        (hadm'.2.1.mono Icc_subset_Ici_self).norm
      have h2_mem : (2 : ℝ) ∈ Icc ‖x' s₁‖ ‖x' t_i‖ := by
        rw [hadm'.1, hx₀]; exact ⟨by linarith, by norm_num⟩
      obtain ⟨s₂, hs₂, hs₂_eq⟩ := intermediate_value_Icc' hs₁.1 hf_cont h2_mem
      rcases hno_obs s₂ ⟨hs₂.1, hs₂.2.trans_lt hs₁.2⟩ with h1 | h2 <;> linarith
    have hge_two : (5 / 2 : ℝ) ≤ ‖x' 2‖ := by
      let seq : ℕ → ℝ := fun n ↦ 2 - (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))
      have hseq_mem : ∀ n : ℕ, seq n ∈ Ico t_i 2 := fun n ↦ by
        have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        dsimp only [seq]; exact ⟨by linarith, by linarith⟩
      have hseq_tend : Tendsto seq atTop (𝓝 2) := by
        simpa only [seq, one_div, mul_zero, sub_zero] using
          (tendsto_const_nhds (x := (2 : ℝ))).sub
            ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      have hnorm_tend : Tendsto (fun n ↦ ‖x' (seq n)‖) atTop (𝓝 ‖x' 2‖) :=
        ((hadm'.2.1 2 (mem_Ici.mpr (by linarith))).norm).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
            (Eventually.of_forall fun n ↦ (hseq_mem n).1))
      exact ge_of_tendsto hnorm_tend (Eventually.of_forall fun n ↦ hge_Ico (seq n) (hseq_mem n))
    have hfree' : ∀ s ∈ Ioo t_i (7 / 2), x' s ∈ milpWitnessFleet.freeSpace s := fun s hs ↦ by
      have hnx : 1 < ‖x' s‖ := by
        rcases lt_or_ge s 2 with hs2 | hs2
        · linarith [hge_Ico s ⟨hs.1.le, hs2⟩]
        · have hae_bd : ∀ᵐ τ ∂volume, τ ∈ uIoc 2 s → ‖u' τ‖ ≤ (1 : ℝ) := by
            have hsub : uIoc 2 s ⊆ Ici t_i := by
              rw [uIoc_of_le hs2]; exact fun _ h ↦ (by linarith [h.1] : t_i ≤ _)
            rw [← ae_restrict_iff' measurableSet_uIoc]
            exact (ae_restrict_of_ae_restrict_of_subset hsub hadm'.2.2.2.1).mono
              fun _ h ↦ (mem_vtolControlSet_imp h).2
          have hi1 := (hadm'.2.2.2.2.1 2 (by linarith)).1
          have hi_all := (hadm'.2.2.2.2.1 s hs.1.le).1
          have hi2 : IntervalIntegrable u' volume 2 s := hi_all.mono_set (by
            rw [uIcc_of_le hs2, uIcc_of_le hs.1.le]
            exact Icc_subset_Icc (by linarith) le_rfl)
          have hdiff : x' s - x' 2 = ∫ τ in (2 : ℝ)..s, u' τ := by
            rw [(hadm'.2.2.2.2.1 s hs.1.le).2, (hadm'.2.2.2.2.1 2 (by linarith)).2,
              ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
            abel
          have hnd : ‖x' s - x' 2‖ < 3 / 2 := by
            rw [hdiff]
            calc ‖∫ τ in (2 : ℝ)..s, u' τ‖ ≤ 1 * |s - 2| :=
                  intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_bd
              _ = s - 2 := by rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hs2)]
              _ < 3 / 2 := by linarith [hs.2]
          have htri : ‖x' 2‖ ≤ ‖x' 2 - x' s‖ + ‖x' s‖ := by
            simpa [sub_add_cancel] using norm_add_le (x' 2 - x' s) (x' s)
          rw [norm_sub_rev] at htri; linarith
      exact (hadm'.2.2.1 s hs.1.le).resolve_right fun hT ↦ by
        rw [milpWitnessFleet, Metric.mem_closedBall, dist_zero_right] at hT; linarith
    have hcon : EqOn (fun _ ↦ (1 : ℝ))
        (fun s ↦ Set.indicator (milpWitnessFleet.freeSpace s) (fun _ ↦ (1 : ℝ)) (x' s))
        (Ioo t_i (7 / 2)) := fun s hs ↦
      (Set.indicator_of_mem (hfree' s hs) (fun _ ↦ (1 : ℝ))).symm
    have hlen_eq : 7 / 2 - t_i = ∫ s in Ioo t_i (7 / 2),
        Set.indicator (milpWitnessFleet.freeSpace s) (fun _ ↦ (1 : ℝ)) (x' s) := by
      rw [← setIntegral_congr_fun measurableSet_Ioo hcon, setIntegral_const, smul_eq_mul,
        mul_one, Real.volume_real_Ioo_of_le (by linarith)]
    rw [vtolPathLength_apply, hlen_eq]
    exact setIntegral_mono_set hadm'.2.2.2.2.2
      (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      Ioo_subset_Ioi_self.eventuallySubset

private lemma milpWitness_flightDuration_eq (i : Fin 2) {t_i : ℝ} (ht0 : 0 ≤ t_i) :
    vtolFlightDuration milpWitnessFleet i t_i = max 2 (7 / 2 - t_i) := by
  rw [vtolFlightDuration_apply, milpWitness_shortestLen_eq i ht0]
  have hv : milpWitnessFleet.velocity = 1 := rfl
  rw [hv, div_one]

private lemma milpWitness_coarse_errors (i : Fin 2) :
    vtolUnderestimatorErr milpWitnessFleet i 0 4 = 0 ∧
      vtolOverestimatorErr milpWitnessFleet i 0 4 = 15 / 16 := by
  let g : ℝ → ℝ := fun s ↦ max 2 (7 / 2 - s)
  have heq : EqOn (vtolFlightDuration milpWitnessFleet i) g (Icc 0 4) :=
    fun s hs ↦ milpWitness_flightDuration_eq i hs.1
  have hg_cont : ContinuousOn g (Icc 0 4) := by dsimp only [g]; fun_prop
  have hint : ∀ s, Optimization.cellInterpolant g 0 4 s = 7 / 2 - (3 / 8 : ℝ) * s := fun s ↦ by
    rw [Optimization.cellInterpolant_eq_convex]
    have hg0 : g 0 = 7 / 2 := by dsimp [g]; norm_num
    have hg4 : g 4 = 2 := by dsimp [g]; norm_num
    rw [hg0, hg4]; ring
  rw [vtolUnderestimatorErr_def, vtolOverestimatorErr_def,
    Optimization.underestimatorErr_congr heq, Optimization.overestimatorErr_congr heq]
  constructor
  · refine le_antisymm ?_ (Optimization.underestimatorErr_nonneg (by norm_num) hg_cont)
    rw [Optimization.underestimatorErr_le_iff (by norm_num) hg_cont]
    intro s hs; rw [hint s]; dsimp only [g]
    exact sub_nonpos.mpr (max_le (by linarith [hs.2]) (by linarith [hs.1]))
  · refine le_antisymm ?_ ?_
    · rw [Optimization.overestimatorErr_le_iff (by norm_num) hg_cont]
      intro s hs; rw [hint s]; dsimp only [g]
      rcases le_or_gt s (3 / 2) with hle | hgt
      · rw [max_eq_right (by linarith)]; linarith [hs.1]
      · rw [max_eq_left (by linarith)]; linarith
    · have hpt := Optimization.cellInterpolant_sub_le_overestimatorErr hg_cont
        (⟨by norm_num, by norm_num⟩ : (3 / 2 : ℝ) ∈ Icc 0 4)
      rw [hint (3 / 2)] at hpt
      have hg32 : g (3 / 2) = 2 := by dsimp [g]; norm_num
      rw [hg32] at hpt; linarith

/-- **Moving-obstacle 2-VTOL MILP relaxation and Algorithm 1 witness**: constructs a well-posed
2-VTOL moving-obstacle `VTOLFleet 2 2 1` whose obstacle vanishes at `t = 2` (`obstacle 0 0 ≠
obstacle 0 4`), yielding the continuous, non-constant, piecewise-nonlinear flight duration
`D_i(t_i) = max 2 (7 / 2 - t_i)` with strictly positive coarse-grid overestimator error
`15 / 16 > 0`, a waiting-optimal feasible schedule `![3 / 2, 7 / 2]` with objective `9 < 19 / 2`,
and end-to-end Algorithm 1 termination at `ε = 1 / 4 > 0` and `L = 1` in `R ≤ 128` steps. -/
theorem vtolSchedulingMILP_witness :
    ∃ (fleet : VTOLFleet 2 2 1)
      (G₀ : ∀ i : Fin 2, IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
      (w : Fin 2 → Fin 2 → ℝ),
      fleet.IsWellPosed ∧
      fleet.obstacle 0 0 ≠ fleet.obstacle 0 4 ∧
      (∀ (i : Fin 2) (t_i : ℝ), 0 ≤ t_i →
        vtolFlightDuration fleet i t_i = max 2 (7 / 2 - t_i)) ∧
      (∀ i : Fin 2,
        ContinuousOn (vtolFlightDuration fleet i) (Icc (fleet.tMin i) (fleet.tMax i))) ∧
      vtolUnderestimatorErr fleet 0 0 4 = 0 ∧
      vtolOverestimatorErr fleet 0 0 4 = 15 / 16 ∧
      IsVTOLScheduleFeasible fleet ![0, 4] w ∧
      vtolScheduleObj fleet ![0, 4] = 19 / 2 ∧
      IsVTOLScheduleFeasible fleet ![3 / 2, 7 / 2] w ∧
      vtolScheduleObj fleet ![3 / 2, 7 / 2] = 9 ∧
      ∃ (R : ℕ) (G : ℕ → ∀ i : Fin 2, IntervalSubdivision (fleet.tMin i) (fleet.tMax i))
        (tStar dStar : Fin 2 → ℝ) (wStar : Fin 2 → Fin 2 → ℝ)
        (zStar : ∀ i : Fin 2, Fin (G R i).n → ℝ)
        (lamStar : ∀ i : Fin 2, Fin ((G R i).n + 1) → ℝ)
        (eStar : Fin 2 → ℝ),
        R ≤ 128 ∧ G 0 = G₀ ∧
        (∀ r : ℕ, r < R →
          IsVTOLOptimalRefinementStep fleet (1 / 4) 1 Nat.one_pos (G r) (G (r + 1))) ∧
        IsVTOLMilpRelaxOptimal fleet (G R) tStar dStar wStar zStar lamStar eStar ∧
        (∀ i : Fin 2, |vtolFlightDuration fleet i (tStar i) - dStar i| ≤ 1 / 4) ∧
        vtolMilpRelaxObj fleet tStar dStar ≤ 9 ∧
        |vtolScheduleObj fleet tStar - vtolMilpRelaxObj fleet tStar dStar| ≤ 1 / 2 := by
  let G₀ : ∀ i : Fin 2,
      IntervalSubdivision (milpWitnessFleet.tMin i) (milpWitnessFleet.tMax i) :=
    fun _ ↦ milpWitnessCoarseGrid
  let w : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i < j then 1 else 0
  have hobs_ne : milpWitnessFleet.obstacle 0 0 ≠ milpWitnessFleet.obstacle 0 4 := by
    intro heq
    have hmem : WithLp.toLp 2 ![2, 0] ∈ milpWitnessFleet.obstacle 0 0 := by
      change WithLp.toLp 2 ![2, 0] ∈ milpWitnessObs 0
      dsimp only [milpWitnessObs]; rw [ite_eq_left (by norm_num : (0 : ℝ) < 2)]
      simp only [mem_ofPred_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [heq] at hmem
    change WithLp.toLp 2 ![2, 0] ∈ milpWitnessObs 4 at hmem
    dsimp only [milpWitnessObs] at hmem
    rw [ite_eq_right (by norm_num : ¬ (4 : ℝ) < 2)] at hmem
    exact hmem
  have hwp : milpWitnessFleet.IsWellPosed := by
    rw [VTOLFleet.isWellPosed_iff]
    refine ⟨by norm_num, by simp [milpWitnessFleet], fun _ ↦ by simp [milpWitnessFleet],
      fun s _ ↦ milpWitness_isPartitionedAt s, fun i t_i ht0 ↦ ?_, ?_⟩
    · rcases le_or_gt (3 / 2) t_i with hge | hlt
      · obtain ⟨x, u, hadm, _⟩ := milpWitness_admissible_ge i hge; exact ⟨x, u, hadm⟩
      · obtain ⟨x, u, hadm, _⟩ := milpWitness_admissible_le i ht0 hlt.le; exact ⟨x, u, hadm⟩
    · rw [VTOLFleet.isStaticAfterTStar_iff]
      have hobs4 : ∀ s : ℝ, 4 ≤ s → milpWitnessObs s = milpWitnessObs 4 := fun s hs ↦ by
        dsimp only [milpWitnessObs]
        rw [ite_eq_right (by linarith), ite_eq_right (by norm_num)]
      exact ⟨fun _ s hs ↦ hobs4 s hs, fun s hs ↦ by simp only [milpWitnessFleet, hobs4 s hs]⟩
  have hD_cont : ∀ i : Fin 2, ContinuousOn (vtolFlightDuration milpWitnessFleet i)
      (Icc (milpWitnessFleet.tMin i) (milpWitnessFleet.tMax i)) := fun i ↦ by
    have hc : ContinuousOn (fun s : ℝ ↦ max 2 (7 / 2 - s)) (Icc 0 4) := by fun_prop
    exact hc.congr fun s hs ↦ milpWitness_flightDuration_eq i hs.1
  have hfeas_imm : IsVTOLScheduleFeasible milpWitnessFleet ![0, 4] w := by
    rw [isVTOLScheduleFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [milpWitnessFleet], fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · have hw01 : w 0 1 = 1 := ite_eq_left (by decide : (0 : Fin 2) < 1)
      have hd0 := milpWitness_flightDuration_eq 0 (t_i := 0) le_rfl
      have hd1 := milpWitness_flightDuration_eq 1 (t_i := 4) (by norm_num)
      change Optimization.IsBinary (w 0 1) ∧
        (![0, 4] : Fin 2 → ℝ) 0 + vtolFlightDuration milpWitnessFleet 0 0 - 4 ≤
          milpWitnessFleet.bigM * (1 - w 0 1) ∧
        4 + vtolFlightDuration milpWitnessFleet 1 4 - 0 ≤ milpWitnessFleet.bigM * w 0 1
      rw [hw01, hd0, hd1]
      have hb : milpWitnessFleet.bigM = 20 := rfl
      rw [hb]; exact ⟨Optimization.isBinary_one, by norm_num, by norm_num⟩
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  have hobj_imm : vtolScheduleObj milpWitnessFleet ![0, 4] = 19 / 2 := by
    rw [vtolScheduleObj_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      milpWitness_flightDuration_eq 0 (t_i := 0) le_rfl,
      milpWitness_flightDuration_eq 1 (t_i := 4) (by norm_num)]
    have ha : milpWitnessFleet.alpha = 1 := rfl
    rw [ha]; norm_num
  have hfeas_wait : IsVTOLScheduleFeasible milpWitnessFleet ![3 / 2, 7 / 2] w := by
    rw [isVTOLScheduleFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [milpWitnessFleet] <;> norm_num, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · have hw01 : w 0 1 = 1 := ite_eq_left (by decide : (0 : Fin 2) < 1)
      have hd0 := milpWitness_flightDuration_eq 0 (t_i := 3 / 2) (by norm_num)
      have hd1 := milpWitness_flightDuration_eq 1 (t_i := 7 / 2) (by norm_num)
      change Optimization.IsBinary (w 0 1) ∧
        3 / 2 + vtolFlightDuration milpWitnessFleet 0 (3 / 2) - 7 / 2 ≤
          milpWitnessFleet.bigM * (1 - w 0 1) ∧
        7 / 2 + vtolFlightDuration milpWitnessFleet 1 (7 / 2) - 3 / 2 ≤
          milpWitnessFleet.bigM * w 0 1
      rw [hw01, hd0, hd1]
      have hb : milpWitnessFleet.bigM = 20 := rfl
      rw [hb]; exact ⟨Optimization.isBinary_one, by norm_num, by norm_num⟩
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  have hobj_wait : vtolScheduleObj milpWitnessFleet ![3 / 2, 7 / 2] = 9 := by
    rw [vtolScheduleObj_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      milpWitness_flightDuration_eq 0 (t_i := 3 / 2) (by norm_num),
      milpWitness_flightDuration_eq 1 (t_i := 7 / 2) (by norm_num)]
    have ha : milpWitnessFleet.alpha = 1 := rfl
    rw [ha]; norm_num
  obtain ⟨R, G, tStar, dStar, wStar, zStar, lamStar, eStar,
      hG0, hchain, hR_le, hOpt, hterm, hlb, hgap⟩ :=
    vtolAlgorithm1_terminates_and_ensures hD_cont ⟨![3 / 2, 7 / 2], w, hfeas_wait⟩
      (by norm_num : (0 : ℝ) < 1 / 4) Nat.one_pos G₀
  have hR_128 : R ≤ 128 := by
    have hmod : ∀ (i : Fin 2) ⦃c d : ℝ⦄,
        Icc c d ⊆ Icc (milpWitnessFleet.tMin i) (milpWitnessFleet.tMax i) →
        c ≤ d → d - c < 1 / 8 →
        vtolUnderestimatorErr milpWitnessFleet i c d +
          vtolOverestimatorErr milpWitnessFleet i c d ≤ 1 / 4 := by
      intro i c d hsub _ hlen
      have hosc : ∀ s ∈ Icc c d, ∀ u ∈ Icc c d,
          |vtolFlightDuration milpWitnessFleet i s -
            vtolFlightDuration milpWitnessFleet i u| ≤ 1 / 8 := by
        intro s hs u hu
        rw [milpWitness_flightDuration_eq i (hsub hs).1,
          milpWitness_flightDuration_eq i (hsub hu).1, abs_le]
        exact ⟨by
          have h1 : max 2 (7 / 2 - u) ≤ max 2 (7 / 2 - s) + (1 / 8 : ℝ) :=
            max_le (by linarith [le_max_left (2 : ℝ) (7 / 2 - s)])
              (by linarith [le_max_right (2 : ℝ) (7 / 2 - s), hs.2, hu.1, hlen])
          linarith,
          by
          have h2 : max 2 (7 / 2 - s) ≤ max 2 (7 / 2 - u) + (1 / 8 : ℝ) :=
            max_le (by linarith [le_max_left (2 : ℝ) (7 / 2 - u)])
              (by linarith [le_max_right (2 : ℝ) (7 / 2 - u), hs.1, hu.2, hlen])
          linarith⟩
      have hu := Optimization.underestimatorErr_le_of_oscillation (by norm_num) hosc
      have ho := Optimization.overestimatorErr_le_of_oscillation (by norm_num) hosc
      rw [vtolUnderestimatorErr_def, vtolOverestimatorErr_def]
      linarith
    have hbound := hR_le (by norm_num : (0 : ℝ) < 1 / 8) hmod
    have hsum : (∑ i : Fin 2, Nat.floor ((milpWitnessFleet.tMax i - milpWitnessFleet.tMin i) *
        (((1 : ℕ) : ℝ) + 1) / (1 / 8 : ℝ))) = 128 := by
      rw [Fin.sum_univ_two]
      have htMax : ∀ i, milpWitnessFleet.tMax i = 4 := fun _ ↦ rfl
      have htMin : ∀ i, milpWitnessFleet.tMin i = 0 := fun _ ↦ rfl
      rw [htMax 0, htMin 0, htMax 1, htMin 1]
      norm_num
    rwa [hsum] at hbound
  have herr0 := milpWitness_coarse_errors 0
  have ha1 : milpWitnessFleet.alpha = 1 := rfl
  refine ⟨milpWitnessFleet, G₀, w, hwp, hobs_ne,
    fun i t_i ht0 ↦ milpWitness_flightDuration_eq i ht0, hD_cont, herr0.1, herr0.2,
    hfeas_imm, hobj_imm, hfeas_wait, hobj_wait,
    R, G, tStar, dStar, wStar, zStar, lamStar, eStar, hR_128, hG0, hchain, hOpt, hterm,
    (hlb ![3 / 2, 7 / 2] w hfeas_wait).trans_eq hobj_wait,
    hgap.trans_eq (by rw [ha1]; norm_num)⟩

end Witness

end Papers.arxiv_2303_03351
