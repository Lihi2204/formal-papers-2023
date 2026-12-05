module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhou Sun, Lehan Wang, Zhaojun Nan,
   Yuxuan Sun, Sheng Zhou, Zhisheng Niu, "Optimizing Task-Specific Timeliness With Edge-Assisted
   Scheduling for Status Update", arXiv:2310.18895 (v1), https://arxiv.org/abs/2310.18895.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Core Definitions for Edge-Assisted Status-Update Scheduling

Core definitions for the multi-device edge-assisted status-update scheduling model, Age of
Information (AoI) evolution, cumulative and continuous penalty extensions, optimization
problems (P1)–(P4), KKT priority indices, and virtual-queue / Max-Weight scheduling indices.

## Main declarations

* `Papers.«arxiv-2310.18895».discreteCumPenalty`, `extCumPenalty`: discrete cumulative AoI
  penalty and continuous integral extension.
* `Papers.«arxiv-2310.18895».RoundRecord`, `roundLatency`, `roundLen`, `roundStart`, `IsRoundTraj`:
  update-round record and AoI round-trajectory predicate.
* `Papers.«arxiv-2310.18895».p2SingleObj`, `p2SingleVals`, `singleOptAge`, `p4Obj`, `p4Feasible`,
  `p4Lagrangian`: convex relaxation objectives, feasible domains, and Lagrangian.
* `Papers.«arxiv-2310.18895».priorityEdge`, `priorityLocal`, `priorityUnit`: KKT priority
  functions.
* `Papers.«arxiv-2310.18895».virtualQueueNext`, `localWeight`, `edgeWeight`,
  `maxWeightIndex`, `driftConstantPaper`, `driftConstant`: virtual queue dynamics and
  Max-Weight scheduling definitions.
* `Papers.«arxiv-2310.18895».aoiStep`, `aoiStepLiteral`: AoI reset rules matching the
  round-based formulation and the literal equation in Section I.

## Source correspondence

* `1-System.tex` (`\label{sec-1}`, `\label{target}`): slotted scheduling indicators, energy
  consumption, AoI evolution, and problem P1.
* `2-Bound.tex` (`\label{sec-2}`, `\label{upper-opt}`, `\label{lagrange}`, `\label{eq1-3}`,
  `\label{eq1-4}`): cumulative penalties, problems P2–P4, Lagrangian, and priority functions.
* `3-Policy.tex` (`\label{sec-3}`, `\label{evq}`, `\label{index}`): virtual queue update,
  eligible device sets, and Max-Weight priority index.

## Formalization notes

* Equation (1) in `1-System.tex` resets AoI to `d(k-1) + 1` after a round where `d` increments
  from `1` to `D`, yielding `D + 1` rather than `D` as depicted in `Figure/AoI.pdf` and used in
  `2-Bound.tex` and `Appendix.tex`. Both `aoiStep` (consistent `D` reset) and `aoiStepLiteral`
  (`D + 1` reset) are provided; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2310_18895

open scoped BigOperators

public section
noncomputable section

/-- Discrete cumulative penalty `F(h) = ∑_{x=0}^h f(x)`. -/
def discreteCumPenalty (f : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (h + 1), f x

/-- Definition of `discreteCumPenalty`. -/
theorem discreteCumPenalty_def (f : ℕ → ℝ) (h : ℕ) :
    discreteCumPenalty f h = ∑ x ∈ Finset.range (h + 1), f x := by rfl

/-- Evaluation of `discreteCumPenalty` at `0`. -/
@[simp]
theorem discreteCumPenalty_zero (f : ℕ → ℝ) :
    discreteCumPenalty f 0 = f 0 := by
  simp [discreteCumPenalty_def]

/-- Successor recurrence for `discreteCumPenalty`. -/
@[simp]
theorem discreteCumPenalty_succ (f : ℕ → ℝ) (h : ℕ) :
    discreteCumPenalty f (h + 1) = discreteCumPenalty f h + f (h + 1) := by
  simp [discreteCumPenalty_def, Finset.sum_range_succ]

/-- Difference of `discreteCumPenalty` equals the interval sum over `[a, b]`. -/
theorem discreteCumPenalty_sub_eq_sum_Icc (f : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    discreteCumPenalty f b - discreteCumPenalty f (a - 1) = ∑ x ∈ Finset.Icc a b, f x := by
  have h1 : a - 1 + 1 = a := Nat.sub_add_cancel ha
  simp only [discreteCumPenalty_def, h1]
  have hsplit : Finset.range (b + 1) = Finset.range a ∪ Finset.Ico a (b + 1) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a (b + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range] at hx1
    simp only [Finset.mem_Ico] at hx2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- Monotonicity of `discreteCumPenalty` for nonnegative penalty functions. -/
theorem discreteCumPenalty_mono {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Monotone (discreteCumPenalty f) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [discreteCumPenalty_succ]
    linarith [hf (m + 1)]

/-- Nonnegativity of `discreteCumPenalty` for nonnegative penalty functions. -/
theorem discreteCumPenalty_nonneg {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (h : ℕ) :
    0 ≤ discreteCumPenalty f h :=
  Finset.sum_nonneg fun x _ ↦ hf x

/-- Continuous integrated penalty `F̃(h) = ∫ x in 0..h, f̃ x`. -/
def extCumPenalty (f_tilde : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..h, f_tilde x

/-- Definition of `extCumPenalty`. -/
theorem extCumPenalty_def (f_tilde : ℝ → ℝ) (h : ℝ) :
    extCumPenalty f_tilde h = ∫ x in (0 : ℝ)..h, f_tilde x := by rfl

/-- Evaluation of `extCumPenalty` at `0`. -/
@[simp]
theorem extCumPenalty_zero (f_tilde : ℝ → ℝ) :
    extCumPenalty f_tilde 0 = 0 := by
  simp [extCumPenalty_def]

/-- Energy consumed in one slot by a device with local energy `E_l`, offloading energy `E_t`,
and binary indicators `u_l, u_t`. -/
def slotEnergy (E_l E_t : ℝ) (u_l u_t : ℕ) : ℝ :=
  E_l * (u_l : ℝ) + E_t * (u_t : ℝ)

/-- Definition of `slotEnergy`. -/
theorem slotEnergy_def (E_l E_t : ℝ) (u_l u_t : ℕ) :
    slotEnergy E_l E_t u_l u_t = E_l * (u_l : ℝ) + E_t * (u_t : ℝ) := by rfl

/-- Upper bound on `slotEnergy` when `0 ≤ E_l` and `u_l + u_t ≤ 1`. -/
theorem slotEnergy_le_max (E_l E_t : ℝ) (hEl : 0 ≤ E_l) {u_l u_t : ℕ}
    (hu : u_l + u_t ≤ 1) : slotEnergy E_l E_t u_l u_t ≤ max E_l E_t := by
  rw [slotEnergy_def]
  have h1 : u_l = 0 ∨ u_l = 1 := by omega
  have h2 : u_t = 0 ∨ u_t = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp at hu
  · simp [hEl]
  · simp
  · simp

/-- Nonnegativity of `slotEnergy`. -/
theorem slotEnergy_nonneg {E_l E_t : ℝ} (hEl : 0 ≤ E_l) (hEt : 0 ≤ E_t) (u_l u_t : ℕ) :
    0 ≤ slotEnergy E_l E_t u_l u_t := by
  rw [slotEnergy_def]
  positivity

/-- Consistent AoI transition at slot `k` matching Figure 2 and the round-based analysis:
if a round of total duration `d_prev` finished at slot `k - 1`, AoI resets to `d_prev`;
otherwise AoI increments by `1`. -/
def aoiStep (h_prev d_prev : ℕ) (finished : Bool) : ℕ :=
  if finished then d_prev else h_prev + 1

/-- Definition of `aoiStep`. -/
theorem aoiStep_def (h_prev d_prev : ℕ) (finished : Bool) :
    aoiStep h_prev d_prev finished = if finished then d_prev else h_prev + 1 := by rfl

@[simp]
theorem aoiStep_true (h_prev d_prev : ℕ) :
    aoiStep h_prev d_prev true = d_prev := by rfl

@[simp]
theorem aoiStep_false (h_prev d_prev : ℕ) :
    aoiStep h_prev d_prev false = h_prev + 1 := by rfl

/-- Literal AoI transition of Equation (1) in `1-System.tex`, where a finished round of
1-indexed latency `d_prev` resets AoI to `d_prev + 1`. -/
def aoiStepLiteral (h_prev d_prev : ℕ) (finished : Bool) : ℕ :=
  if finished then d_prev + 1 else h_prev + 1

/-- Definition of `aoiStepLiteral`. -/
theorem aoiStepLiteral_def (h_prev d_prev : ℕ) (finished : Bool) :
    aoiStepLiteral h_prev d_prev finished = if finished then d_prev + 1 else h_prev + 1 := by rfl

@[simp]
theorem aoiStepLiteral_true (h_prev d_prev : ℕ) :
    aoiStepLiteral h_prev d_prev true = d_prev + 1 := by rfl

@[simp]
theorem aoiStepLiteral_false (h_prev d_prev : ℕ) :
    aoiStepLiteral h_prev d_prev false = h_prev + 1 := by rfl

/-- Optimal peak age `G(ρ_l, ρ_t)` solving the single-device relaxation P3 for energy
fractions `(ρ_l, ρ_t)`. -/
def singleOptAge (E_l E_t E_bar D_bar_l D_bar_t D_bar_e ρ_l ρ_t : ℝ) : ℝ :=
  let a := E_bar / (E_l * D_bar_l)
  let b := E_bar / (E_t * D_bar_t)
  let c := D_bar_l - 1
  let d := D_bar_t + D_bar_e - 1
  (1 + a * c * ρ_l + b * d * ρ_t) / (a * ρ_l + b * ρ_t)

/-- Definition of `singleOptAge`. -/
theorem singleOptAge_def (E_l E_t E_bar D_bar_l D_bar_t D_bar_e ρ_l ρ_t : ℝ) :
    singleOptAge E_l E_t E_bar D_bar_l D_bar_t D_bar_e ρ_l ρ_t =
      (1 + (E_bar / (E_l * D_bar_l)) * (D_bar_l - 1) * ρ_l +
        (E_bar / (E_t * D_bar_t)) * (D_bar_t + D_bar_e - 1) * ρ_t) /
      ((E_bar / (E_l * D_bar_l)) * ρ_l + (E_bar / (E_t * D_bar_t)) * ρ_t) := by rfl

/-- Simplification of `singleOptAge` when `D_bar_l = 1`, `D_bar_t = 1`, `D_bar_e = 0`. -/
theorem singleOptAge_unit_delay (E_l E_t E_bar ρ_l ρ_t : ℝ) :
    singleOptAge E_l E_t E_bar 1 1 0 ρ_l ρ_t =
      1 / ((E_bar / E_l) * ρ_l + (E_bar / E_t) * ρ_t) := by
  simp [singleOptAge_def]

/-- Objective function of optimization problem P4 over energy allocation vectors
`ρ_l, ρ_t : ι → ℝ`. Here `v n = E[F_n(D_{l,n}-1)]` and `w n = E[F_n(D_{t,n}+D_{e,n}-1)]`. -/
def p4Obj {ι : Type*} [Fintype ι]
    (E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ι → ℝ)
    (f_tilde : ι → ℝ → ℝ) (ρ_l ρ_t : ι → ℝ) : ℝ :=
  ∑ n : ι,
    ((E_bar n / (E_l n * D_bar_l n)) * ρ_l n + (E_bar n / (E_t n * D_bar_t n)) * ρ_t n) *
      extCumPenalty (f_tilde n)
        (singleOptAge (E_l n) (E_t n) (E_bar n) (D_bar_l n) (D_bar_t n) (D_bar_e n)
          (ρ_l n) (ρ_t n)) -
  ∑ n : ι,
    ((E_bar n / (E_l n * D_bar_l n)) * v n * ρ_l n +
      (E_bar n / (E_t n * D_bar_t n)) * w n * ρ_t n)

/-- Definition of `p4Obj`. -/
theorem p4Obj_def {ι : Type*} [Fintype ι]
    (E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ι → ℝ)
    (f_tilde : ι → ℝ → ℝ) (ρ_l ρ_t : ι → ℝ) :
    p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ_l ρ_t =
      ∑ n : ι,
        ((E_bar n / (E_l n * D_bar_l n)) * ρ_l n + (E_bar n / (E_t n * D_bar_t n)) * ρ_t n) *
          extCumPenalty (f_tilde n)
            (singleOptAge (E_l n) (E_t n) (E_bar n) (D_bar_l n) (D_bar_t n) (D_bar_e n)
              (ρ_l n) (ρ_t n)) -
      ∑ n : ι,
        ((E_bar n / (E_l n * D_bar_l n)) * v n * ρ_l n +
          (E_bar n / (E_t n * D_bar_t n)) * w n * ρ_t n) := by rfl

/-- Feasible domain of optimization problem P4 as a set of pairs `(ρ_l, ρ_t)`. -/
def p4Feasible {ι : Type*} [Fintype ι] (M : ℕ) (E_t E_bar : ι → ℝ) :
    Set ((ι → ℝ) × (ι → ℝ)) :=
  {ρ | (∑ n : ι, ρ.2 n * E_bar n / E_t n ≤ (M : ℝ)) ∧
       (∀ n, ρ.1 n + ρ.2 n ≤ 1) ∧
       (∀ n, 0 ≤ ρ.1 n) ∧
       (∀ n, 0 ≤ ρ.2 n)}

/-- Membership characterization for `p4Feasible`. -/
@[simp]
theorem mem_p4Feasible_iff {ι : Type*} [Fintype ι] {M : ℕ} {E_t E_bar : ι → ℝ}
    {ρ : (ι → ℝ) × (ι → ℝ)} :
    ρ ∈ p4Feasible M E_t E_bar ↔
      (∑ n : ι, ρ.2 n * E_bar n / E_t n ≤ (M : ℝ)) ∧
      (∀ n, ρ.1 n + ρ.2 n ≤ 1) ∧
      (∀ n, 0 ≤ ρ.1 n) ∧
      (∀ n, 0 ≤ ρ.2 n) := by rfl

/-- Active feasible domain of P4 where every device has strictly positive energy allocation
`ρ_l n + ρ_t n > 0`, ensuring well-defined division in `singleOptAge`. -/
def p4ActiveFeasible {ι : Type*} [Fintype ι] (M : ℕ) (E_t E_bar : ι → ℝ) :
    Set ((ι → ℝ) × (ι → ℝ)) :=
  {ρ ∈ p4Feasible M E_t E_bar | ∀ n, 0 < ρ.1 n + ρ.2 n}

/-- Membership characterization for `p4ActiveFeasible`. -/
@[simp]
theorem mem_p4ActiveFeasible_iff {ι : Type*} [Fintype ι] {M : ℕ} {E_t E_bar : ι → ℝ}
    {ρ : (ι → ℝ) × (ι → ℝ)} :
    ρ ∈ p4ActiveFeasible M E_t E_bar ↔
      ρ ∈ p4Feasible M E_t E_bar ∧ ∀ n, 0 < ρ.1 n + ρ.2 n := by rfl

/-- Objective of the single-device relaxation **P2** (`2-Bound.tex:32-34`). -/
def p2SingleObj {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (f : ℕ → ℝ)
    (E_l E_t E_bar D_bar_l D_bar_t : ℝ) (D_l D_t D_e h_l_plus h_t_plus : Ω → ℕ)
    (ρ_l ρ_t : ℝ) : ℝ :=
  ((ρ_t * E_bar) / (E_t * D_bar_t)) *
      (∫ ω, discreteCumPenalty f (h_t_plus ω) - discreteCumPenalty f (D_t ω + D_e ω - 1) ∂P) +
    ((ρ_l * E_bar) / (E_l * D_bar_l)) *
      (∫ ω, discreteCumPenalty f (h_l_plus ω) - discreteCumPenalty f (D_l ω - 1) ∂P)

/-- Definition of `p2SingleObj`. -/
theorem p2SingleObj_def {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (f : ℕ → ℝ) (E_l E_t E_bar D_bar_l D_bar_t : ℝ) (D_l D_t D_e h_l_plus h_t_plus : Ω → ℕ)
    (ρ_l ρ_t : ℝ) :
    p2SingleObj P f E_l E_t E_bar D_bar_l D_bar_t D_l D_t D_e h_l_plus h_t_plus ρ_l ρ_t =
      ((ρ_t * E_bar) / (E_t * D_bar_t)) *
          (∫ ω, discreteCumPenalty f (h_t_plus ω) -
            discreteCumPenalty f (D_t ω + D_e ω - 1) ∂P) +
        ((ρ_l * E_bar) / (E_l * D_bar_l)) *
          (∫ ω, discreteCumPenalty f (h_l_plus ω) - discreteCumPenalty f (D_l ω - 1) ∂P) := by
  rfl

/-- Feasible objective values of the single-device relaxation **P2** (`2-Bound.tex:30-38`). -/
def p2SingleVals {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (f : ℕ → ℝ)
    (E_l E_t E_bar D_bar_l D_bar_t D_bar_e : ℝ) (D_l D_t D_e : Ω → ℕ) : Set ℝ :=
  {y | ∃ (h_l_plus h_t_plus : Ω → ℕ) (ρ_l ρ_t : ℝ),
    0 ≤ ρ_l ∧ 0 ≤ ρ_t ∧ ρ_l + ρ_t ≤ 1 ∧
    MeasureTheory.Integrable (fun ω ↦ discreteCumPenalty f (h_t_plus ω)) P ∧
    MeasureTheory.Integrable (fun ω ↦ discreteCumPenalty f (h_l_plus ω)) P ∧
    MeasureTheory.Integrable (fun ω ↦ (h_t_plus ω : ℝ)) P ∧
    MeasureTheory.Integrable (fun ω ↦ (h_l_plus ω : ℝ)) P ∧
    ((ρ_t * E_bar) / (E_t * D_bar_t)) *
        ((∫ ω, (h_t_plus ω : ℝ) ∂P) - (D_bar_t + D_bar_e - 1)) +
      ((ρ_l * E_bar) / (E_l * D_bar_l)) *
        ((∫ ω, (h_l_plus ω : ℝ) ∂P) - (D_bar_l - 1)) = 1 ∧
    y = p2SingleObj P f E_l E_t E_bar D_bar_l D_bar_t D_l D_t D_e h_l_plus h_t_plus ρ_l ρ_t}

/-- Membership characterization for `p2SingleVals`. -/
@[simp]
theorem mem_p2SingleVals_iff {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {f : ℕ → ℝ} {E_l E_t E_bar D_bar_l D_bar_t D_bar_e : ℝ} {D_l D_t D_e : Ω → ℕ} {y : ℝ} :
    y ∈ p2SingleVals P f E_l E_t E_bar D_bar_l D_bar_t D_bar_e D_l D_t D_e ↔
      ∃ (h_l_plus h_t_plus : Ω → ℕ) (ρ_l ρ_t : ℝ),
        0 ≤ ρ_l ∧ 0 ≤ ρ_t ∧ ρ_l + ρ_t ≤ 1 ∧
        MeasureTheory.Integrable (fun ω ↦ discreteCumPenalty f (h_t_plus ω)) P ∧
        MeasureTheory.Integrable (fun ω ↦ discreteCumPenalty f (h_l_plus ω)) P ∧
        MeasureTheory.Integrable (fun ω ↦ (h_t_plus ω : ℝ)) P ∧
        MeasureTheory.Integrable (fun ω ↦ (h_l_plus ω : ℝ)) P ∧
        ((ρ_t * E_bar) / (E_t * D_bar_t)) *
            ((∫ ω, (h_t_plus ω : ℝ) ∂P) - (D_bar_t + D_bar_e - 1)) +
          ((ρ_l * E_bar) / (E_l * D_bar_l)) *
            ((∫ ω, (h_l_plus ω : ℝ) ∂P) - (D_bar_l - 1)) = 1 ∧
        y = p2SingleObj P f E_l E_t E_bar D_bar_l D_bar_t D_l D_t D_e h_l_plus h_t_plus ρ_l ρ_t :=
  Iff.rfl

/-- Lagrangian function `L(x, y, α, β, γ, ν)` of problem P4. -/
def p4Lagrangian {ι : Type*} [Fintype ι] (M : ℕ)
    (E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ι → ℝ)
    (f_tilde : ι → ℝ → ℝ) (x y : ι → ℝ) (α : ℝ) (β γ ν : ι → ℝ) : ℝ :=
  (∑ n : ι, β n * (x n + y n - 1)) - (∑ n : ι, γ n * x n) - (∑ n : ι, ν n * y n) +
    p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde x y +
    α * ((∑ n : ι, y n * E_bar n / E_t n) - (M : ℝ))

/-- Definition of `p4Lagrangian`. -/
theorem p4Lagrangian_def {ι : Type*} [Fintype ι] (M : ℕ)
    (E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ι → ℝ)
    (f_tilde : ι → ℝ → ℝ) (x y : ι → ℝ) (α : ℝ) (β γ ν : ι → ℝ) :
    p4Lagrangian M E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde x y α β γ ν =
      (∑ n : ι, β n * (x n + y n - 1)) - (∑ n : ι, γ n * x n) - (∑ n : ι, ν n * y n) +
        p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde x y +
        α * ((∑ n : ι, y n * E_bar n / E_t n) - (M : ℝ)) := by rfl

/-- Edge offloading priority function `W_{t,n}(x)`. -/
def priorityEdge (f_tilde : ℝ → ℝ) (D_bar_t D_bar_e w x : ℝ) : ℝ :=
  x * f_tilde (x + D_bar_t + D_bar_e - 1) -
    (extCumPenalty f_tilde (x + D_bar_t + D_bar_e - 1) - w)

/-- Definition of `priorityEdge`. -/
theorem priorityEdge_def (f_tilde : ℝ → ℝ) (D_bar_t D_bar_e w x : ℝ) :
    priorityEdge f_tilde D_bar_t D_bar_e w x =
      x * f_tilde (x + D_bar_t + D_bar_e - 1) -
        (extCumPenalty f_tilde (x + D_bar_t + D_bar_e - 1) - w) := by rfl

/-- Local computing priority function `W_{l,n}(x)`. -/
def priorityLocal (f_tilde : ℝ → ℝ) (D_bar_l v x : ℝ) : ℝ :=
  x * f_tilde (x + D_bar_l - 1) - (extCumPenalty f_tilde (x + D_bar_l - 1) - v)

/-- Definition of `priorityLocal`. -/
theorem priorityLocal_def (f_tilde : ℝ → ℝ) (D_bar_l v x : ℝ) :
    priorityLocal f_tilde D_bar_l v x =
      x * f_tilde (x + D_bar_l - 1) - (extCumPenalty f_tilde (x + D_bar_l - 1) - v) := by rfl

/-- Simplified priority function `W_n(x) = x f̃(x) - F̃(x)` when unit delays hold
(`D_l = D_t = 1`, `D_e = 0`, `f(0) = 0`). -/
def priorityUnit (f_tilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * f_tilde x - extCumPenalty f_tilde x

/-- Definition of `priorityUnit`. -/
theorem priorityUnit_def (f_tilde : ℝ → ℝ) (x : ℝ) :
    priorityUnit f_tilde x = x * f_tilde x - extCumPenalty f_tilde x := by rfl

/-- When `D_bar_t = 1`, `D_bar_e = 0`, and `w = 0`, `priorityEdge` equals `priorityUnit`. -/
@[simp]
theorem priorityEdge_unit_delay (f_tilde : ℝ → ℝ) (x : ℝ) :
    priorityEdge f_tilde 1 0 0 x = priorityUnit f_tilde x := by
  simp [priorityEdge_def, priorityUnit_def]

/-- When `D_bar_l = 1` and `v = 0`, `priorityLocal` equals `priorityUnit`. -/
@[simp]
theorem priorityLocal_unit_delay (f_tilde : ℝ → ℝ) (x : ℝ) :
    priorityLocal f_tilde 1 0 x = priorityUnit f_tilde x := by
  simp [priorityLocal_def, priorityUnit_def]

/-- Virtual queue update `Q_n(k+1) = max(Q_n(k) - E_bar_n + E_n(k), 0)`. -/
def virtualQueueNext (Q E_bar E_curr : ℝ) : ℝ :=
  max (Q - E_bar + E_curr) 0

/-- Definition of `virtualQueueNext`. -/
theorem virtualQueueNext_def (Q E_bar E_curr : ℝ) :
    virtualQueueNext Q E_bar E_curr = max (Q - E_bar + E_curr) 0 := by rfl

@[simp]
theorem virtualQueueNext_nonneg (Q E_bar E_curr : ℝ) :
    0 ≤ virtualQueueNext Q E_bar E_curr :=
  le_max_right _ _

/-- One-step energy telescoping bound `E_curr - E_bar ≤ Q_{k+1} - Q_k`. -/
theorem sub_le_virtualQueueNext_sub (Q E_bar E_curr : ℝ) :
    E_curr - E_bar ≤ virtualQueueNext Q E_bar E_curr - Q := by
  rw [virtualQueueNext_def]
  linarith [le_max_left (Q - E_bar + E_curr) 0]

/-- Quadratic drift bound for `virtualQueueNext`. -/
theorem virtualQueueNext_sq_sub_sq_le (Q E_bar E_curr : ℝ) :
    virtualQueueNext Q E_bar E_curr ^ 2 - Q ^ 2 ≤
      (E_curr - E_bar) ^ 2 + 2 * Q * (E_curr - E_bar) := by
  rw [virtualQueueNext_def]
  rcases le_total 0 (Q - E_bar + E_curr) with h | h
  · rw [max_eq_left h]
    nlinarith
  · rw [max_eq_right h]
    nlinarith

/-- Local computing weight `W_{l,n}(h) / D_bar_{l,n} - V E_{l,n} Q_n`. -/
def localWeight (W_l D_bar_l V E_l Q : ℝ) : ℝ :=
  W_l / D_bar_l - V * E_l * Q

/-- Definition of `localWeight`. -/
theorem localWeight_def (W_l D_bar_l V E_l Q : ℝ) :
    localWeight W_l D_bar_l V E_l Q = W_l / D_bar_l - V * E_l * Q := by rfl

/-- Edge offloading weight `W_{t,n}(h) / D_bar_{t,n} - V E_{t,n} Q_n`. -/
def edgeWeight (W_t D_bar_t V E_t Q : ℝ) : ℝ :=
  W_t / D_bar_t - V * E_t * Q

/-- Definition of `edgeWeight`. -/
theorem edgeWeight_def (W_t D_bar_t V E_t Q : ℝ) :
    edgeWeight W_t D_bar_t V E_t Q = W_t / D_bar_t - V * E_t * Q := by rfl

/-- Eligible local computing set `C_l(k)` among idle devices. -/
def eligibleLocal {ι : Type*} (idle : Finset ι) (w_l : ι → ℝ) : Finset ι :=
  idle.filter fun n ↦ 0 ≤ w_l n

/-- Membership characterization for `eligibleLocal`. -/
@[simp]
theorem mem_eligibleLocal_iff {ι : Type*} {idle : Finset ι} {w_l : ι → ℝ} {n : ι} :
    n ∈ eligibleLocal idle w_l ↔ n ∈ idle ∧ 0 ≤ w_l n := by
  simp [eligibleLocal]

/-- Eligible edge offloading set `C_t(k)` among idle devices. -/
def eligibleEdge {ι : Type*} (idle : Finset ι) (w_t : ι → ℝ) : Finset ι :=
  idle.filter fun n ↦ 0 ≤ w_t n

/-- Membership characterization for `eligibleEdge`. -/
@[simp]
theorem mem_eligibleEdge_iff {ι : Type*} {idle : Finset ι} {w_t : ι → ℝ} {n : ι} :
    n ∈ eligibleEdge idle w_t ↔ n ∈ idle ∧ 0 ≤ w_t n := by
  simp [eligibleEdge]

/-- Max-Weight scheduling index `I_n(k)` unifying the three cases `C_l \ C_t`, `C_t \ C_l`,
and `C_l ∩ C_t`. Outside `C_l ∪ C_t` it defaults to `0`. -/
def maxWeightIndex (w_l w_t : ℝ) : ℝ :=
  if 0 ≤ w_l then
    if 0 ≤ w_t then w_t - w_l else w_l
  else
    if 0 ≤ w_t then w_t else 0

/-- Definition of `maxWeightIndex`. -/
theorem maxWeightIndex_def (w_l w_t : ℝ) :
    maxWeightIndex w_l w_t =
      if 0 ≤ w_l then
        if 0 ≤ w_t then w_t - w_l else w_l
      else
        if 0 ≤ w_t then w_t else 0 := by rfl

/-- Value of `maxWeightIndex` on `C_l \ C_t`. -/
@[simp]
theorem maxWeightIndex_local_only {w_l w_t : ℝ} (hl : 0 ≤ w_l) (ht : w_t < 0) :
    maxWeightIndex w_l w_t = w_l := by
  simp [maxWeightIndex_def, hl, not_le.2 ht]

/-- Value of `maxWeightIndex` on `C_t \ C_l`. -/
@[simp]
theorem maxWeightIndex_edge_only {w_l w_t : ℝ} (hl : w_l < 0) (ht : 0 ≤ w_t) :
    maxWeightIndex w_l w_t = w_t := by
  simp [maxWeightIndex_def, not_le.2 hl, ht]

/-- Value of `maxWeightIndex` on `C_l ∩ C_t`. -/
@[simp]
theorem maxWeightIndex_both {w_l w_t : ℝ} (hl : 0 ≤ w_l) (ht : 0 ≤ w_t) :
    maxWeightIndex w_l w_t = w_t - w_l := by
  simp [maxWeightIndex_def, hl, ht]

/-- Paper's stated drift constant `B = (V/2) ∑_n (max(E_{l,n}, E_{t,n}) - E_bar_n)^2`.
Note that this fails to bound `E_n(k) = 0` when `E_bar_n > (1/2) max(E_{l,n}, E_{t,n})`. -/
def driftConstantPaper {ι : Type*} [Fintype ι] (V : ℝ) (E_l E_t E_bar : ι → ℝ) : ℝ :=
  (V / 2) * ∑ n : ι, (max (E_l n) (E_t n) - E_bar n) ^ 2

/-- Definition of `driftConstantPaper`. -/
theorem driftConstantPaper_def {ι : Type*} [Fintype ι] (V : ℝ) (E_l E_t E_bar : ι → ℝ) :
    driftConstantPaper V E_l E_t E_bar =
      (V / 2) * ∑ n : ι, (max (E_l n) (E_t n) - E_bar n) ^ 2 := by rfl

/-- Corrected drift constant `B_true = (V/2) ∑_n max(E_bar_n^2, (max(E_{l,n}, E_{t,n}) -
E_bar_n)^2)` valid for all energy budgets `E_bar_n ≥ 0`. -/
def driftConstant {ι : Type*} [Fintype ι] (V : ℝ) (E_l E_t E_bar : ι → ℝ) : ℝ :=
  (V / 2) * ∑ n : ι, max (E_bar n ^ 2) ((max (E_l n) (E_t n) - E_bar n) ^ 2)

/-- Definition of `driftConstant`. -/
theorem driftConstant_def {ι : Type*} [Fintype ι] (V : ℝ) (E_l E_t E_bar : ι → ℝ) :
    driftConstant V E_l E_t E_bar =
      (V / 2) * ∑ n : ι, max (E_bar n ^ 2) ((max (E_l n) (E_t n) - E_bar n) ^ 2) := by rfl

/-- When `E_bar n ≤ (1/2) * max (E_l n) (E_t n)` for all `n`, `driftConstant` equals
`driftConstantPaper`. -/
theorem driftConstant_eq_paper {ι : Type*} [Fintype ι] (V : ℝ) {E_l E_t E_bar : ι → ℝ}
    (h : ∀ n, E_bar n ≤ (1 / 2 : ℝ) * max (E_l n) (E_t n)) (hEbar : ∀ n, 0 ≤ E_bar n) :
    driftConstant V E_l E_t E_bar = driftConstantPaper V E_l E_t E_bar := by
  rw [driftConstant_def, driftConstantPaper_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn := h n
  have h0 := hEbar n
  have hsq : E_bar n ^ 2 ≤ (max (E_l n) (E_t n) - E_bar n) ^ 2 := by nlinarith
  exact max_eq_right hsq

/-- Uniform quadratic drift bound `(slotEnergy - E_bar)^2` by `driftConstant`. -/
theorem slotEnergy_sub_sq_le {E_l E_t E_bar : ℝ} (hEl : 0 ≤ E_l) (hEt : 0 ≤ E_t)
    {u_l u_t : ℕ} (hu : u_l + u_t ≤ 1) :
    (slotEnergy E_l E_t u_l u_t - E_bar) ^ 2 ≤
      max (E_bar ^ 2) ((max E_l E_t - E_bar) ^ 2) := by
  have h0 := slotEnergy_nonneg hEl hEt u_l u_t
  have hmax := slotEnergy_le_max E_l E_t hEl hu
  rcases le_total (slotEnergy E_l E_t u_l u_t) E_bar with hle | hge
  · exact (by nlinarith : (slotEnergy E_l E_t u_l u_t - E_bar) ^ 2 ≤ E_bar ^ 2).trans
      (le_max_left _ _)
  · exact (by nlinarith :
      (slotEnergy E_l E_t u_l u_t - E_bar) ^ 2 ≤ (max E_l E_t - E_bar) ^ 2).trans
      (le_max_right _ _)

/-- Non-vacuity witness showing the simulation setting (30 devices of two types, 3 channels,
square penalty) produces a strictly positive active feasible point for P4. -/
theorem exists_nondegenerate_p4ActiveFeasible :
    ∃ (E_t E_bar : Fin 30 → ℝ) (ρ : (Fin 30 → ℝ) × (Fin 30 → ℝ)),
      (∀ n, 0 < E_t n) ∧ (∀ n, 0 < E_bar n) ∧ ρ ∈ p4ActiveFeasible 3 E_t E_bar := by
  refine ⟨fun _ ↦ 1, fun _ ↦ (2 / 5 : ℝ), (fun _ ↦ (1 / 2 : ℝ), fun _ ↦ (1 / 4 : ℝ)),
    fun _ ↦ one_pos, fun _ ↦ by norm_num, ?_⟩
  rw [mem_p4ActiveFeasible_iff, mem_p4Feasible_iff]
  refine ⟨⟨?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
    fun _ ↦ by norm_num⟩
  norm_num [Finset.sum_const, Finset.card_univ]

/-- Record describing one update round: computation mode (`isEdge`), local, transmission, and
edge computation latencies (`durL`, `durT`, `durE`), starting AoI `h⁻`, and peak AoI `h⁺`. -/
@[ext]
structure RoundRecord where
  /-- `true` for an edge-offloading round, `false` for a local-computing round. -/
  isEdge : Bool
  /-- Local computing duration `D_l`. -/
  durL : ℕ
  /-- Offloading transmission duration `D_t`. -/
  durT : ℕ
  /-- Edge computing duration `D_e`. -/
  durE : ℕ
  /-- Age at the start of the round `h⁻`. -/
  startAge : ℕ
  /-- Peak age at the end of the round `h⁺`. -/
  peakAge : ℕ

/-- Total computation latency `D_round` of a round: `durT + durE` if edge, else `durL`. -/
def roundLatency (r : RoundRecord) : ℕ :=
  if r.isEdge then r.durT + r.durE else r.durL

/-- Definition of `roundLatency`. -/
theorem roundLatency_def (r : RoundRecord) :
    roundLatency r = if r.isEdge then r.durT + r.durE else r.durL := by rfl

@[simp]
theorem roundLatency_of_isEdge {r : RoundRecord} (hr : r.isEdge = true) :
    roundLatency r = r.durT + r.durE := by
  simp [roundLatency_def, hr]

@[simp]
theorem roundLatency_of_not_isEdge {r : RoundRecord} (hr : r.isEdge = false) :
    roundLatency r = r.durL := by
  simp [roundLatency_def, hr]

/-- Number of slots `h⁺ - h⁻ + 1` in an update round. -/
def roundLen (r : RoundRecord) : ℕ :=
  r.peakAge - r.startAge + 1

/-- Definition of `roundLen`. -/
theorem roundLen_def (r : RoundRecord) : roundLen r = r.peakAge - r.startAge + 1 := by rfl

@[simp]
theorem roundLen_pos (r : RoundRecord) : 1 ≤ roundLen r := by
  rw [roundLen_def]; omega

/-- Start slot `Z c` of round `c` (`0`-indexed, with `Z 0 = 1`). -/
def roundStart (rounds : ℕ → RoundRecord) : ℕ → ℕ
  | 0 => 1
  | c + 1 => roundStart rounds c + roundLen (rounds c)

@[simp]
theorem roundStart_zero (rounds : ℕ → RoundRecord) : roundStart rounds 0 = 1 := by rfl

@[simp]
theorem roundStart_succ (rounds : ℕ → RoundRecord) (c : ℕ) :
    roundStart rounds (c + 1) = roundStart rounds c + roundLen (rounds c) := by rfl

/-- Explicit sum representation `Z c = 1 + ∑ i < c, roundLen (rounds i)`. -/
theorem roundStart_eq_one_add_sum (rounds : ℕ → RoundRecord) (c : ℕ) :
    roundStart rounds c = 1 + ∑ i ∈ Finset.range c, roundLen (rounds i) := by
  induction c with
  | zero => simp
  | succ c ih => rw [roundStart_succ, ih, Finset.sum_range_succ]; omega

/-- Strict monotonicity of round start times `Z`. -/
theorem strictMono_roundStart (rounds : ℕ → RoundRecord) : StrictMono (roundStart rounds) := by
  refine strictMono_nat_of_lt_succ fun c ↦ ?_
  have := roundLen_pos (rounds c)
  rw [roundStart_succ]; omega

/-- Lower bound `c + 1 ≤ roundStart rounds c`. -/
theorem succ_le_roundStart (rounds : ℕ → RoundRecord) (c : ℕ) :
    c + 1 ≤ roundStart rounds c := by
  induction c with
  | zero => simp
  | succ c ih =>
    have := roundLen_pos (rounds c)
    rw [roundStart_succ]; omega

/-- Consistency predicate tying a sequence of `RoundRecord`s to a discrete AoI trajectory `h`. -/
def IsRoundTraj (rounds : ℕ → RoundRecord) (h : ℕ → ℕ) : Prop :=
  (∀ c, 1 ≤ (rounds c).startAge) ∧
  (∀ c, (rounds c).startAge ≤ (rounds c).peakAge) ∧
  (∀ c t, t < roundLen (rounds c) → h (roundStart rounds c + t) = (rounds c).startAge + t)

/-- Characterization of `IsRoundTraj`. -/
theorem isRoundTraj_iff (rounds : ℕ → RoundRecord) (h : ℕ → ℕ) :
    IsRoundTraj rounds h ↔
      (∀ c, 1 ≤ (rounds c).startAge) ∧
      (∀ c, (rounds c).startAge ≤ (rounds c).peakAge) ∧
      (∀ c t, t < roundLen (rounds c) → h (roundStart rounds c + t) = (rounds c).startAge + t) :=
  Iff.rfl

end
end

end Papers.arxiv_2310_18895
