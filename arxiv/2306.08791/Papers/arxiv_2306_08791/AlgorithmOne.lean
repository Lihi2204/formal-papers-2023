module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael J. Neely, "A
   Two-Player Resource-Sharing Game with Asymmetric Information", arXiv:2306.08791 (v3),
   https://arxiv.org/abs/2306.08791. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_2306_08791.WorstCaseConvex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1: Threshold Strategies, (P3) Projection, Push-Back, and Sample-Path Bounds

Deterministic building blocks for Algorithm 1 in Section 4.2 (`subsec:Dp^A_approach`,
`subsec:solving_P3`) and Appendices E, F, G (`lines 311–436, 475–483, 517–540, 1242–1357`) of
`arXiv:2306.08791v3` (`main_v3.tex`):

1. `thresholdStrategy P Q`, `isPureStrategyA_thresholdStrategy`, `thresholdStrategy_weighted_ge`.
2. `onlineObj`, `onlineSubgrad`, `concaveOn_onlineObj`, `onlineObj_sub_le_inner_onlineSubgrad`.
3. `boxUpper`, `coordBox`, `boxSet`, `p3Obj`, `p3Sol`, `p3Sol_eq_extendedScalarBoxProj`,
   `p3Sol_mem_boxSet`, `isMinOn_p3Obj_p3Sol`, `p3Obj_eq_bregmanProxObj_half_norm_sq`.
4. Repaired `bregmanPushBack`, `bregmanPushBack_linear`, `euclideanPushBack_le`,
   `p3Obj_pushBack_le`.
5. `algo1Q`/`algo1Gamma`/`algo1Action`/`algo1XVec` (zero-based: `algo1Q s = Q(s+1)`,
   `algo1Gamma s = γ(s)`), `bound_on_nabla`, `max_avg_algo1Gamma_sub_algo1XVec_le`,
   `algo1Q_succ_le_add`, `algo1Gamma_succ_eq_zero_or_le`, `algo1Gamma_eq_zero_of_algo1Q_ge`,
   and `algo1Q_le`.

## Formalization notes

- `lemma:push_back` (line 418) omits `Convex ℝ C`; `bregmanPushBack` supplies it.
- `eqn:grads_f_t` omits `Ω_j(t)` on `A` using `Ω_j = 1` (`eqn:sigma_k`); `onlineSubgrad` uses
  `ωSamp j` uniformly, matching Appendix E and agreeing with `eqn:grads_f_t` when `ωSamp j = 1`.
- `eqn:que_results` (parts 2–3) and `lemma:que_bnd` tacitly assume `0 ≤ V` and `0 ≤ E_j`.
-/

public section

namespace Papers.arxiv_2306_08791

open MeasureTheory ProbabilityTheory Finset
open scoped Topology

/-! ### 1. Threshold Strategies (`eqn:def_mixture_strats`) -/

/-- Weighted reward coefficient `Q_k * x_k` for `k ∈ P.A` and `Q_k` for `k ∉ P.A`. -/
def thresholdWeight {n : ℕ} (P : ResourcePartition n) (Q : Fin n → ℝ)
    (x : P.A → ℝ) (k : Fin n) : ℝ :=
  if hk : k ∈ P.A then Q k * x ⟨k, hk⟩ else Q k

theorem thresholdWeight_def {n : ℕ} (P : ResourcePartition n) (Q : Fin n → ℝ)
    (x : P.A → ℝ) (k : Fin n) :
    thresholdWeight P Q x k = if hk : k ∈ P.A then Q k * x ⟨k, hk⟩ else Q k := (rfl)

@[simp] theorem thresholdWeight_of_mem_A {n : ℕ} (P : ResourcePartition n) (Q : Fin n → ℝ)
    (x : P.A → ℝ) {k : Fin n} (hk : k ∈ P.A) : thresholdWeight P Q x k = Q k * x ⟨k, hk⟩ := by
  simp only [thresholdWeight_def, hk, ↓reduceDIte]

@[simp] theorem thresholdWeight_of_notMem_A {n : ℕ} (P : ResourcePartition n) (Q : Fin n → ℝ)
    (x : P.A → ℝ) {k : Fin n} (hk : k ∉ P.A) : thresholdWeight P Q x k = Q k := by
  simp only [thresholdWeight_def, hk, ↓reduceDIte]

/-- Threshold pure strategy `g^A_Q` selecting the lowest-index resource maximizing
`{Q_j X_j : j ∈ A} ∪ {Q_j : j ∈ A^c}`. -/
noncomputable def thresholdStrategy {n : ℕ} [NeZero n] (P : ResourcePartition n)
    (Q : Fin n → ℝ) : StrategyA P :=
  StrategyA.ofPure P (fun x _ ↦ argMaxFin fun k : Fin n ↦ thresholdWeight P Q x k)
    (measurable_argMaxFin _ fun k ↦ by
      by_cases hk : k ∈ P.A
      · simp only [thresholdWeight_of_mem_A _ _ _ hk]
        exact measurable_const.mul ((measurable_pi_apply (⟨k, hk⟩ : P.A)).comp measurable_fst)
      · simp only [thresholdWeight_of_notMem_A _ _ _ hk]; exact measurable_const)

@[simp] theorem thresholdStrategy_apply {n : ℕ} [NeZero n] (P : ResourcePartition n)
    (Q : Fin n → ℝ) (u : ℝ) (x : P.A → ℝ) (z : P.AB → ℝ) :
    thresholdStrategy P Q u x z = argMaxFin fun k : Fin n ↦ thresholdWeight P Q x k :=
  StrategyA.ofPure_apply P _ _ u x z

/-- Every threshold strategy `thresholdStrategy P Q` is pure. -/
theorem isPureStrategyA_thresholdStrategy {n : ℕ} [NeZero n] (P : ResourcePartition n)
    (Q : Fin n → ℝ) : IsPureStrategyA (thresholdStrategy P Q) := isPureStrategyA_ofPure P _ _

/-- Pointwise optimality of `thresholdStrategy P Q`: every resource `k` has weighted value at most
that of `thresholdStrategy P Q u x z`. -/
theorem thresholdStrategy_weighted_ge {n : ℕ} [NeZero n] (P : ResourcePartition n)
    (Q : Fin n → ℝ) (u : ℝ) (x : P.A → ℝ) (z : P.AB → ℝ) (k : Fin n) :
    (if hk : k ∈ P.A then Q k * x ⟨k, hk⟩ else Q k) ≤
      (if hα : thresholdStrategy P Q u x z ∈ P.A then
        Q (thresholdStrategy P Q u x z) * x ⟨thresholdStrategy P Q u x z, hα⟩
       else Q (thresholdStrategy P Q u x z)) := by
  simpa only [thresholdWeight_def, thresholdStrategy_apply] using
    le_apply_argMaxFin (fun j : Fin n ↦ thresholdWeight P Q x j) k

/-! ### 2. Online Objective `f_t` and Subgradient `f'_t` (`eqn:def:f_t`, `eqn:grads_f_t`) -/

/-- Baseline reward vector `v_j`: `1` on `P.A` and `E_j` on `P.Ac`. -/
def baseWeight {n : ℕ} (P : ResourcePartition n) (E : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j ∈ P.A then 1 else E j

theorem baseWeight_def {n : ℕ} (P : ResourcePartition n) (E : Fin n → ℝ) (j : Fin n) :
    baseWeight P E j = if j ∈ P.A then 1 else E j := (rfl)

@[simp] theorem baseWeight_of_mem_A {n : ℕ} (P : ResourcePartition n) (E : Fin n → ℝ)
    {j : Fin n} (hj : j ∈ P.A) : baseWeight P E j = 1 := by
  rw [baseWeight_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hj).elim

@[simp] theorem baseWeight_of_notMem_A {n : ℕ} (P : ResourcePartition n) (E : Fin n → ℝ)
    {j : Fin n} (hj : j ∉ P.A) : baseWeight P E j = E j := by
  rw [baseWeight_def]; exact ite_eq_right_iff.mpr fun h ↦ (hj h).elim

theorem baseWeight_nonneg {n : ℕ} (P : ResourcePartition n) {E : Fin n → ℝ}
    (hE : ∀ j, 0 ≤ E j) (j : Fin n) : 0 ≤ baseWeight P E j := by
  by_cases hj : j ∈ P.A <;> simp [hj, hE j]

/-- Sample-path online concave objective:
`∑_{k ∈ A} x_k + ∑_{k ∈ A^c} E_k x_k - (1 / 2) max_k (x_k ω_k)`. -/
noncomputable def onlineObj {n : ℕ} [NeZero n] (P : ResourcePartition n)
    (E ωSamp x : Fin n → ℝ) : ℝ :=
  (∑ k ∈ P.A, x k) + (∑ k ∈ P.Ac, E k * x k) -
    (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ x k * ωSamp k

theorem onlineObj_def {n : ℕ} [NeZero n] (P : ResourcePartition n) (E ωSamp x : Fin n → ℝ) :
    onlineObj P E ωSamp x =
      (∑ k ∈ P.A, x k) + (∑ k ∈ P.Ac, E k * x k) -
        (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ x k * ωSamp k := (rfl)

/-- Concavity of the online sample-path objective `onlineObj P E ωSamp` on `ℝ^n`. -/
theorem concaveOn_onlineObj {n : ℕ} [NeZero n] (P : ResourcePartition n) (E ωSamp : Fin n → ℝ) :
    ConcaveOn ℝ Set.univ (onlineObj P E ωSamp) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [onlineObj_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin n ↦ (a * x k + b * y k) * ωSamp k) ≤
      a * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦ x k * ωSamp k) +
      b * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦ y k * ωSamp k) := by
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hxk := Finset.le_sup' (fun j : Fin n ↦ x j * ωSamp j) (Finset.mem_univ k)
    have hyk := Finset.le_sup' (fun j : Fin n ↦ y j * ωSamp j) (Finset.mem_univ k)
    rw [show (a * x k + b * y k) * ωSamp k = a * (x k * ωSamp k) + b * (y k * ωSamp k) by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left hxk ha) (mul_le_mul_of_nonneg_left hyk hb)
  have hlinA : ∑ k ∈ P.A, (a * x k + b * y k) = a * ∑ k ∈ P.A, x k + b * ∑ k ∈ P.A, y k := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hlinAc : ∑ k ∈ P.Ac, E k * (a * x k + b * y k) =
      a * ∑ k ∈ P.Ac, E k * x k + b * ∑ k ∈ P.Ac, E k * y k := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Sample-path supergradient of `onlineObj`:
`baseWeight P E j - (1 / 2) * 1_{argMaxFin (x · * ωSamp ·) = j} * ωSamp j`. -/
noncomputable def onlineSubgrad {n : ℕ} [NeZero n] (P : ResourcePartition n)
    (E ωSamp x : Fin n → ℝ) (j : Fin n) : ℝ :=
  baseWeight P E j -
    (1 / 2 : ℝ) * (if argMaxFin (fun k : Fin n ↦ x k * ωSamp k) = j then (1 : ℝ) else 0) * ωSamp j

theorem onlineSubgrad_def {n : ℕ} [NeZero n] (P : ResourcePartition n)
    (E ωSamp x : Fin n → ℝ) (j : Fin n) :
    onlineSubgrad P E ωSamp x j = baseWeight P E j -
      (1 / 2 : ℝ) * (if argMaxFin (fun k : Fin n ↦ x k * ωSamp k) = j then (1 : ℝ) else 0) *
        ωSamp j := (rfl)

theorem onlineSubgrad_of_mem_A_eq {n : ℕ} [NeZero n] (P : ResourcePartition n)
    (E ωSamp x : Fin n → ℝ) {j : Fin n} (hj : j ∈ P.A) (hω : ωSamp j = 1) :
    onlineSubgrad P E ωSamp x j = 1 - (1 / 2 : ℝ) *
      (if argMaxFin (fun k : Fin n ↦ x k * ωSamp k) = j then (1 : ℝ) else 0) := by
  rw [onlineSubgrad_def, baseWeight_of_mem_A _ _ hj, hω, mul_one]

theorem onlineSubgrad_of_notMem_A {n : ℕ} [NeZero n] (P : ResourcePartition n)
    (E ωSamp x : Fin n → ℝ) {j : Fin n} (hj : j ∉ P.A) :
    onlineSubgrad P E ωSamp x j = E j - (1 / 2 : ℝ) *
      (if argMaxFin (fun k : Fin n ↦ x k * ωSamp k) = j then (1 : ℝ) else 0) * ωSamp j := by
  rw [onlineSubgrad_def, baseWeight_of_notMem_A _ _ hj]

/-- When `0 ≤ ωSamp j`, `onlineSubgrad P E ωSamp x j ≤ baseWeight P E j`. -/
theorem onlineSubgrad_le_baseWeight {n : ℕ} [NeZero n] (P : ResourcePartition n)
    (E ωSamp x : Fin n → ℝ) {j : Fin n} (hω : 0 ≤ ωSamp j) :
    onlineSubgrad P E ωSamp x j ≤ baseWeight P E j := by
  rw [onlineSubgrad_def]
  have hnn : 0 ≤ (1 / 2 : ℝ) *
      (if argMaxFin (fun k : Fin n ↦ x k * ωSamp k) = j then (1 : ℝ) else 0) * ωSamp j := by
    split_ifs <;> positivity
  linarith

/-- Concave subgradient inequality for `onlineObj`:
`f_t(y) - f_t(x) ≤ ∑ j, f'_{t, j}(x) * (y_j - x_j)`. -/
theorem onlineObj_sub_le_inner_onlineSubgrad {n : ℕ} [NeZero n] (P : ResourcePartition n)
    (E ωSamp x y : Fin n → ℝ) :
    onlineObj P E ωSamp y - onlineObj P E ωSamp x ≤
      ∑ j : Fin n, onlineSubgrad P E ωSamp x j * (y j - x j) := by
  let f := fun k : Fin n ↦ x k * ωSamp k
  let kStar := argMaxFin f
  have hx_sup : Finset.univ.sup' Finset.univ_nonempty f = x kStar * ωSamp kStar :=
    le_antisymm (Finset.sup'_le _ _ fun k _ ↦ le_apply_argMaxFin f k)
      (Finset.le_sup' f (Finset.mem_univ kStar))
  have hy_sup := Finset.le_sup' (fun k : Fin n ↦ y k * ωSamp k) (Finset.mem_univ kStar)
  have hsplit : ∀ j : Fin n, onlineSubgrad P E ωSamp x j * (y j - x j) =
      baseWeight P E j * (y j - x j) -
        (if j = kStar then (1 / 2 : ℝ) * (y kStar - x kStar) * ωSamp kStar else 0) := fun j ↦ by
    rw [onlineSubgrad_def]
    by_cases hj : kStar = j
    · subst hj; dsimp only [kStar, f]; simp only [↓reduceIte]; ring
    · have hj' : j ≠ kStar := fun h ↦ hj h.symm
      change (baseWeight P E j - (1 / 2 : ℝ) * (if kStar = j then (1 : ℝ) else 0) * ωSamp j) *
        (y j - x j) = _
      simp only [hj, hj', ↓reduceIte, mul_zero, zero_mul, sub_zero]
  have hrhs : ∑ j : Fin n, onlineSubgrad P E ωSamp x j * (y j - x j) =
      (∑ j ∈ P.A, (y j - x j)) + (∑ j ∈ P.Ac, E j * (y j - x j)) -
        (1 / 2 : ℝ) * (y kStar - x kStar) * ωSamp kStar := by
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte,
      P.sum_eq_sum_A_add_sum_Ac (fun j ↦ baseWeight P E j * (y j - x j))]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [baseWeight_of_mem_A _ _ hj, one_mul]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [baseWeight_of_notMem_A _ _ (P.mem_Ac_iff.mp hj)]
  rw [onlineObj_def, onlineObj_def, hx_sup, hrhs]
  have hlinAc : (∑ k ∈ P.Ac, E k * y k) - (∑ k ∈ P.Ac, E k * x k) =
      ∑ k ∈ P.Ac, E k * (y k - x k) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_sub_distrib] at *; linarith

/-! ### 3. Constraint Box `\mathcal{K}` and Closed-Form Solution of `(P3)` -/

/-- Upper coordinate bound `u_j`: `E_j` for `j ∈ P.A` and `1` for `j ∈ P.Ac`. -/
noncomputable def boxUpper {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : ResourcePartition n)
    (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) (j : Fin n) : ℝ :=
  if j ∈ P.A then condMeanReward P μ W z j else 1

theorem boxUpper_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : ResourcePartition n)
    (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) (j : Fin n) :
    boxUpper P μ W z j = if j ∈ P.A then condMeanReward P μ W z j else 1 := (rfl)

@[simp] theorem boxUpper_of_mem_A {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : ResourcePartition n)
    (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) {j : Fin n} (hj : j ∈ P.A) :
    boxUpper P μ W z j = condMeanReward P μ W z j := by
  rw [boxUpper_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hj).elim

@[simp] theorem boxUpper_of_notMem_A {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    {j : Fin n} (hj : j ∉ P.A) : boxUpper P μ W z j = 1 := by
  rw [boxUpper_def]; exact ite_eq_right_iff.mpr fun h ↦ (hj h).elim

theorem boxUpper_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : ResourcePartition n)
    (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (j : Fin n) : 0 ≤ boxUpper P μ W z j := by
  by_cases hj : j ∈ P.A
  · rw [boxUpper_of_mem_A _ _ _ _ hj]; exact condMeanReward_nonneg P μ hW hz j
  · rw [boxUpper_of_notMem_A _ _ _ _ hj]; exact zero_le_one

/-- Coordinate box `{γ : Fin n → ℝ | ∀ j, γ j ∈ Set.Icc 0 (u j)}` for upper bounds `u`. -/
def coordBox {n : ℕ} (u : Fin n → ℝ) : Set (Fin n → ℝ) := {γ | ∀ j : Fin n, γ j ∈ Set.Icc 0 (u j)}

theorem coordBox_def {n : ℕ} (u : Fin n → ℝ) :
    coordBox u = {γ | ∀ j : Fin n, γ j ∈ Set.Icc 0 (u j)} := (rfl)

@[simp] theorem mem_coordBox_iff {n : ℕ} {u γ : Fin n → ℝ} :
    γ ∈ coordBox u ↔ ∀ j : Fin n, γ j ∈ Set.Icc 0 (u j) := Iff.rfl

theorem convex_coordBox {n : ℕ} (u : Fin n → ℝ) : Convex ℝ (coordBox u) :=
  fun _ hx _ hy _ _ ha hb hab j ↦ (convex_Icc 0 (u j)) (hx j) (hy j) ha hb hab

theorem isCompact_coordBox {n : ℕ} (u : Fin n → ℝ) : IsCompact (coordBox u) := by
  have heq : coordBox u = Set.pi Set.univ fun j : Fin n ↦ Set.Icc 0 (u j) := by
    ext γ; simp only [mem_coordBox_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem zero_mem_coordBox {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j) :
    (0 : Fin n → ℝ) ∈ coordBox u := fun j ↦ ⟨le_rfl, hu j⟩

/-- Constraint box `∏_{j ∈ A} [0, E_j] × [0, 1]^{n - a}` for auxiliary primal iterates. -/
noncomputable def boxSet {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : ResourcePartition n)
    (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) : Set (Fin n → ℝ) :=
  coordBox (boxUpper P μ W z)

theorem boxSet_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : ResourcePartition n)
    (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) :
    boxSet P μ W z = {γ | ∀ j : Fin n, γ j ∈ Set.Icc 0 (boxUpper P μ W z j)} := (rfl)

@[simp] theorem mem_boxSet_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : ResourcePartition n)
    (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) {γ : Fin n → ℝ} :
    γ ∈ boxSet P μ W z ↔ ∀ j : Fin n, γ j ∈ Set.Icc 0 (boxUpper P μ W z j) := Iff.rfl

theorem convex_boxSet {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : ResourcePartition n)
    (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) : Convex ℝ (boxSet P μ W z) :=
  convex_coordBox _

theorem isCompact_boxSet {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : ResourcePartition n)
    (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) : IsCompact (boxSet P μ W z) :=
  isCompact_coordBox _

theorem zero_mem_boxSet {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : ResourcePartition n)
    (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    (hu : ∀ j, 0 ≤ boxUpper P μ W z j) : (0 : Fin n → ℝ) ∈ boxSet P μ W z := zero_mem_coordBox hu

/-- Proximal-linear subproblem objective `-V ⟨g', γ⟩ + α ‖γ - γPrev‖₂² + ⟨Q, γ⟩`. -/
noncomputable def p3Obj {n : ℕ} (V α : ℝ) (Q g' γPrev γ : Fin n → ℝ) : ℝ :=
  (-V * ∑ j : Fin n, g' j * γ j) + α * ∑ j : Fin n, (γ j - γPrev j) ^ 2 + ∑ j : Fin n, Q j * γ j

theorem p3Obj_def {n : ℕ} (V α : ℝ) (Q g' γPrev γ : Fin n → ℝ) :
    p3Obj V α Q g' γPrev γ = (-V * ∑ j : Fin n, g' j * γ j) +
      α * ∑ j : Fin n, (γ j - γPrev j) ^ 2 + ∑ j : Fin n, Q j * γ j := (rfl)

theorem p3Obj_eq_sum {n : ℕ} (V α : ℝ) (Q g' γPrev γ : Fin n → ℝ) :
    p3Obj V α Q g' γPrev γ =
      ∑ j : Fin n, ((-V * g' j + Q j) * γ j + α * (γ j - γPrev j) ^ 2) := by
  rw [p3Obj_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Closed-form coordinatewise box-projection minimizer of `p3Obj` over `coordBox u`. -/
noncomputable def p3Sol {n : ℕ} (u : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j) (α V : ℝ)
    (Q g' γPrev : Fin n → ℝ) (j : Fin n) : ℝ :=
  (Set.projIcc 0 (u j) (hu j) (γPrev j - (-V * g' j + Q j) / (2 * α)) : ℝ)

theorem p3Sol_def {n : ℕ} (u : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j) (α V : ℝ)
    (Q g' γPrev : Fin n → ℝ) (j : Fin n) :
    p3Sol u hu α V Q g' γPrev j =
      (Set.projIcc 0 (u j) (hu j) (γPrev j - (-V * g' j + Q j) / (2 * α)) : ℝ) := (rfl)

/-- Bridge identifying `p3Sol` with `BoxProjection.extendedScalarBoxProj`. -/
theorem p3Sol_eq_extendedScalarBoxProj {n : ℕ} (u : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j) (α V : ℝ)
    (Q g' γPrev : Fin n → ℝ) (j : Fin n) :
    p3Sol u hu α V Q g' γPrev j = BoxProjection.extendedScalarBoxProj (0 : EReal) (u j : EReal)
      (γPrev j - (-V * g' j + Q j) / (2 * α)) :=
  (BoxProjection.extendedScalarBoxProj_coe_coe_eq_projIcc (hu j) _).symm

/-- Bridge identifying `p3Sol` with `BoxProjection.extendedEuclideanBoxProj`. -/
theorem p3Sol_eq_extendedEuclideanBoxProj {n : ℕ} (u : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j) (α V : ℝ)
    (Q g' γPrev : Fin n → ℝ) :
    WithLp.toLp 2 (p3Sol u hu α V Q g' γPrev) =
      BoxProjection.extendedEuclideanBoxProj (fun _ ↦ (0 : EReal)) (fun j ↦ (u j : EReal))
        (WithLp.toLp 2 fun j ↦ γPrev j - (-V * g' j + Q j) / (2 * α)) := by
  ext j; exact p3Sol_eq_extendedScalarBoxProj u hu α V Q g' γPrev j

theorem p3Sol_mem_coordBox {n : ℕ} (u : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j) (α V : ℝ)
    (Q g' γPrev : Fin n → ℝ) : p3Sol u hu α V Q g' γPrev ∈ coordBox u :=
  fun j ↦ (Set.projIcc 0 (u j) (hu j) _).2

theorem p3Sol_mem_boxSet {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : ResourcePartition n)
    (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    (hu : ∀ j, 0 ≤ boxUpper P μ W z j) (α V : ℝ) (Q g' γPrev : Fin n → ℝ) :
    p3Sol (boxUpper P μ W z) hu α V Q g' γPrev ∈ boxSet P μ W z := p3Sol_mem_coordBox _ _ _ _ _ _ _

private lemma sq_projIcc_sub_le {a b : ℝ} (hab : a ≤ b) {y : ℝ} (hy : y ∈ Set.Icc a b) (c : ℝ) :
    ((Set.projIcc a b hab c : ℝ) - c) ^ 2 ≤ (y - c) ^ 2 := by
  rw [Set.coe_projIcc]
  rcases le_total c a with hca | hca
  · rw [min_eq_right (hca.trans hab), max_eq_left hca]; have hya := hy.1; nlinarith
  · rcases le_total c b with hcb | hcb
    · rw [min_eq_right hcb, max_eq_right hca, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [min_eq_left hcb, max_eq_right hab]; have hyb := hy.2; nlinarith

/-- Optimality of `p3Sol` for `p3Obj` over `coordBox u`. -/
theorem isMinOn_p3Obj_p3Sol {n : ℕ} (u : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j) {α : ℝ} (hα : 0 < α)
    (V : ℝ) (Q g' γPrev : Fin n → ℝ) :
    IsMinOn (p3Obj V α Q g' γPrev) (coordBox u) (p3Sol u hu α V Q g' γPrev) := by
  intro γ hγ
  change p3Obj V α Q g' γPrev (p3Sol u hu α V Q g' γPrev) ≤ p3Obj V α Q g' γPrev γ
  rw [p3Obj_eq_sum, p3Obj_eq_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let d := -V * g' j + Q j
  let c := γPrev j - d / (2 * α)
  let r := p3Sol u hu α V Q g' γPrev j
  have hmul : α * (r - c) ^ 2 ≤ α * (γ j - c) ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_projIcc_sub_le (hu j) (hγ j) c) hα.le
  have hα0 : α ≠ 0 := hα.ne'
  have hid : ∀ x : ℝ, d * x + α * (x - γPrev j) ^ 2 =
      α * (x - c) ^ 2 + (d * γPrev j - d ^ 2 / (4 * α)) := fun x ↦ by
    dsimp only [c]; field_simp; ring
  rw [hid r, hid (γ j)]; linarith

/-- Optimality of `p3Sol` over the constraint box `boxSet P μ W z`. -/
theorem isMinOn_p3Obj_p3Sol_boxSet {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    (hu : ∀ j, 0 ≤ boxUpper P μ W z j) {α : ℝ} (hα : 0 < α) (V : ℝ) (Q g' γPrev : Fin n → ℝ) :
    IsMinOn (p3Obj V α Q g' γPrev) (boxSet P μ W z)
      (p3Sol (boxUpper P μ W z) hu α V Q g' γPrev) :=
  isMinOn_p3Obj_p3Sol (boxUpper P μ W z) hu hα V Q g' γPrev

/-- Bridge identifying `p3Obj` with `Optimization.bregmanProxObj` for `(1 / 2) * ‖·‖²` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem p3Obj_eq_bregmanProxObj_half_norm_sq {n : ℕ} (V α : ℝ) (Q g' γPrev γ : Fin n → ℝ) :
    p3Obj V α Q g' γPrev γ =
      Optimization.bregmanProxObj (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (innerSL ℝ (WithLp.toLp 2 fun j ↦ -V * g' j + Q j)) (2 * α)
        (WithLp.toLp 2 γPrev) (WithLp.toLp 2 γ) := by
  rw [Optimization.bregmanProxObj_half_norm_sq, innerSL_apply_apply, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, p3Obj_eq_sum]
  rw [show 2 * α / 2 = α by ring, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 4. Repaired Bregman Push-Back Lemma (`lemma:push_back`) -/

/-- Three-point Bregman push-back inequality on a real normed space `E`: if `C ⊆ G` is convex, `g`
is convex on `G`, `ω` is Fréchet differentiable at `xStar ∈ C`, and `xStar` minimizes
`x ↦ g x + α * D_ω(x, y)` over `C`, then for every `z ∈ C`,
`g xStar + α * D_ω(xStar, y) ≤ g z + α * D_ω(z, y) - α * D_ω(z, xStar)`. -/
theorem bregmanPushBack {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C G : Set E} {g ω : E → ℝ} {α : ℝ} {y xStar z : E}
    (hC : Convex ℝ C) (hCG : C ⊆ G) (hg : ConvexOn ℝ G g)
    (hxStar : xStar ∈ C) (hz : z ∈ C) (hω : DifferentiableAt ℝ ω xStar)
    (hmin : IsMinOn (fun x ↦ g x + α * bregmanDivergence ω x y) C xStar) :
    g xStar + α * bregmanDivergence ω xStar y ≤
      g z + α * bregmanDivergence ω z y - α * bregmanDivergence ω z xStar := by
  let ψ : ℝ → ℝ := fun t ↦ ω (xStar + t • (z - xStar))
  have hψ : HasDerivWithinAt ψ (fderiv ℝ ω xStar (z - xStar)) (Set.Ioi 0) 0 :=
    (hω.hasFDerivAt.hasLineDerivAt (z - xStar)).hasDerivWithinAt
  have hslope : Filter.Tendsto (slope ψ 0) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (fderiv ℝ ω xStar (z - xStar))) :=
    (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hψ
  have hrhs : Filter.Tendsto
      (fun t : ℝ ↦ g z - g xStar + α * (slope ψ 0 t - fderiv ℝ ω y (z - xStar)))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (g z - g xStar + α * (fderiv ℝ ω xStar (z - xStar) - fderiv ℝ ω y (z - xStar)))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (hslope.sub tendsto_const_nhds))
  have hnonneg : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 ≤ g z - g xStar + α * (slope ψ 0 t - fderiv ℝ ω y (z - xStar)) := by
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hmem := hC hxStar hz (sub_nonneg.mpr ht.2.le) ht0.le (sub_add_cancel 1 t)
    have hseg : (1 - t) • xStar + t • z = xStar + t • (z - xStar) := by module
    have hmin_t : g xStar + α * bregmanDivergence ω xStar y ≤
        g ((1 - t) • xStar + t • z) + α * bregmanDivergence ω ((1 - t) • xStar + t • z) y :=
      hmin hmem
    have hg_t : g ((1 - t) • xStar + t • z) ≤ (1 - t) * g xStar + t * g z := by
      simpa only [smul_eq_mul] using
        hg.2 (hCG hxStar) (hCG hz) (sub_nonneg.mpr ht.2.le) ht0.le (sub_add_cancel 1 t)
    have hbreg : bregmanDivergence ω ((1 - t) • xStar + t • z) y - bregmanDivergence ω xStar y =
        ψ t - ψ 0 - t * fderiv ℝ ω y (z - xStar) := by
      have hdiff : ((1 - t) • xStar + t • z) - y - (xStar - y) = t • (z - xStar) := by module
      simp only [ψ, zero_smul, add_zero, ← hseg, bregmanDivergence_def]
      rw [show ω ((1 - t) • xStar + t • z) - ω y - fderiv ℝ ω y ((1 - t) • xStar + t • z - y) -
          (ω xStar - ω y - fderiv ℝ ω y (xStar - y)) = ω ((1 - t) • xStar + t • z) - ω xStar -
            (fderiv ℝ ω y ((1 - t) • xStar + t • z - y) - fderiv ℝ ω y (xStar - y)) by ring,
        ← map_sub, hdiff, map_smul, smul_eq_mul]
    have hslope_eq : t * slope ψ 0 t = ψ t - ψ 0 := by
      rw [slope_def_field, sub_zero, mul_div_cancel₀ _ ht0.ne']
    have hmul : 0 ≤ t * (g z - g xStar + α * (slope ψ 0 t - fderiv ℝ ω y (z - xStar))) := by
      calc 0 ≤ (g ((1 - t) • xStar + t • z) - g xStar) +
            α * (bregmanDivergence ω ((1 - t) • xStar + t • z) y -
              bregmanDivergence ω xStar y) := by linarith
        _ ≤ t * (g z - g xStar) + α * (ψ t - ψ 0 - t * fderiv ℝ ω y (z - xStar)) := by
            rw [hbreg]; linarith
        _ = t * (g z - g xStar + α * (slope ψ 0 t - fderiv ℝ ω y (z - xStar))) := by
            rw [← hslope_eq]; ring
    exact nonneg_of_mul_nonneg_right hmul ht0
  have hlim := ge_of_tendsto hrhs hnonneg
  have h3 := bregmanDivergence_three_point ω z xStar y
  rw [sub_apply] at h3
  have h3' : α * (fderiv ℝ ω xStar (z - xStar) - fderiv ℝ ω y (z - xStar)) =
      α * (bregmanDivergence ω z y - bregmanDivergence ω z xStar -
        bregmanDivergence ω xStar y) := by rw [h3]; ring
  linarith

/-- Interior-domain variant of `bregmanPushBack` when `ω` is differentiable on `interior G` and
`xStar ∈ C ∩ interior G`. -/
theorem bregmanPushBack_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C G : Set E} {g ω : E → ℝ} {α : ℝ} {y xStar z : E}
    (hC : Convex ℝ C) (hCG : C ⊆ G) (hg : ConvexOn ℝ G g)
    (hω : DifferentiableOn ℝ ω (interior G)) (hxStar : xStar ∈ C ∩ interior G) (hz : z ∈ C)
    (hmin : IsMinOn (fun x ↦ g x + α * bregmanDivergence ω x y) C xStar) :
    g xStar + α * bregmanDivergence ω xStar y ≤
      g z + α * bregmanDivergence ω z y - α * bregmanDivergence ω z xStar :=
  bregmanPushBack hC hCG hg hxStar.1 hz (hω.differentiableAt (isOpen_interior.mem_nhds hxStar.2))
    hmin

/-- Linear-objective specialization of `bregmanPushBack` via `bregman_three_point_prox_le`. -/
theorem bregmanPushBack_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {ω : E → ℝ} {v : StrongDual ℝ E} {α : ℝ} {y xStar z : E}
    (hω_conv : ConvexOn ℝ C ω) (hα : 0 ≤ α) (hxStar : xStar ∈ C) (hz : z ∈ C)
    (hω_diff : DifferentiableAt ℝ ω xStar)
    (hmin : IsMinOn (Optimization.bregmanProxObj ω v α y) C xStar) :
    v xStar + α * bregmanDivergence ω xStar y ≤
      v z + α * bregmanDivergence ω z y - α * bregmanDivergence ω z xStar := by
  have h3 := Optimization.bregman_three_point_prox_le hω_conv hα hxStar hz hmin hω_diff
  rw [map_sub] at h3; linarith

/-- On a real inner product space `H`, `bregmanDivergence (fun z ↦ ‖z‖ ^ 2) x y = ‖x - y‖ ^ 2`.
-/
theorem bregmanDivergence_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : bregmanDivergence (fun z : H ↦ ‖z‖ ^ 2) x y = ‖x - y‖ ^ 2 := by
  have h2 : (fun z : H ↦ ‖z‖ ^ 2) = fun z : H ↦ 2 * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by ext z; ring
  rw [h2, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]; ring

/-- Euclidean squared-norm specialization of `bregmanPushBack` on `Fin n → ℝ` with `G = Set.univ`
and `D_ω(x, y) = ∑ j, (x j - y j)^2`. -/
theorem euclideanPushBack_le {n : ℕ} {C : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} {α : ℝ}
    {y xStar z : Fin n → ℝ} (hC : Convex ℝ C) (hg : ConvexOn ℝ Set.univ g)
    (hxStar : xStar ∈ C) (hz : z ∈ C)
    (hmin : IsMinOn (fun x ↦ g x + α * ∑ j : Fin n, (x j - y j) ^ 2) C xStar) :
    g xStar + α * ∑ j : Fin n, (xStar j - y j) ^ 2 ≤
      g z + α * ∑ j : Fin n, (z j - y j) ^ 2 - α * ∑ j : Fin n, (z j - xStar j) ^ 2 := by
  let toE : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hof : ∀ a : Fin n → ℝ, (toE a).ofLp = a := fun _ ↦ rfl
  have hg' : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin n) ↦ g u.ofLp) :=
    ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ hg.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have hω : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 2) (toE xStar) := by
    rw [show (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ 2) =
      fun u ↦ 2 * ((1 / 2 : ℝ) * ‖u‖ ^ 2) by ext u; ring]
    exact ((hasFDerivAt_half_norm_sq (toE xStar)).const_smul (2 : ℝ)).differentiableAt
  have hnorm_eq : ∀ a b : Fin n → ℝ, ‖toE a - toE b‖ ^ 2 = ∑ j : Fin n, (a j - b j) ^ 2 := by
    intro a b; rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hmin' : IsMinOn (fun u : EuclideanSpace ℝ (Fin n) ↦
      g u.ofLp + α * bregmanDivergence (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2) u (toE y))
      (toE '' C) (toE xStar) := by
    rintro u ⟨x, hx, rfl⟩
    change g (toE xStar).ofLp +
        α * bregmanDivergence (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2) (toE xStar) (toE y) ≤
      g (toE x).ofLp +
        α * bregmanDivergence (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2) (toE x) (toE y)
    rw [bregmanDivergence_norm_sq, bregmanDivergence_norm_sq, hnorm_eq, hnorm_eq, hof, hof]
    exact hmin hx
  have hpush := bregmanPushBack (hC.linear_image toE) (Set.subset_univ _) hg'
    ⟨xStar, hxStar, rfl⟩ ⟨z, hz, rfl⟩ hω hmin'
  simpa only [bregmanDivergence_norm_sq, hnorm_eq, hof] using hpush

/-- Specialization of `euclideanPushBack_le` to `p3Obj` and `p3Sol`: for `0 < α` and
`γ ∈ coordBox u`,
`p3Obj V α Q g' γPrev (p3Sol ...) ≤ p3Obj V α Q g' γPrev γ - α * ∑ j, (γ j - p3Sol ... j)^2`. -/
theorem p3Obj_pushBack_le {n : ℕ} (u : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j) {α : ℝ} (hα : 0 < α)
    (V : ℝ) (Q g' γPrev γ : Fin n → ℝ) (hγ : γ ∈ coordBox u) :
    p3Obj V α Q g' γPrev (p3Sol u hu α V Q g' γPrev) ≤
      p3Obj V α Q g' γPrev γ - α * ∑ j : Fin n, (γ j - p3Sol u hu α V Q g' γPrev j) ^ 2 := by
  let lin : (Fin n → ℝ) → ℝ := fun x ↦ ∑ j : Fin n, (-V * g' j + Q j) * x j
  have hlin_conv : ConvexOn ℝ Set.univ lin := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ ↦ by ring_nf; rfl
  have hp3_eq : ∀ x : Fin n → ℝ, p3Obj V α Q g' γPrev x =
      lin x + α * ∑ j : Fin n, (x j - γPrev j) ^ 2 := fun x ↦ by
    rw [p3Obj_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hmin : IsMinOn (fun x ↦ lin x + α * ∑ j : Fin n, (x j - γPrev j) ^ 2) (coordBox u)
      (p3Sol u hu α V Q g' γPrev) := by
    intro x hx
    change lin (p3Sol u hu α V Q g' γPrev) +
        α * ∑ j : Fin n, (p3Sol u hu α V Q g' γPrev j - γPrev j) ^ 2 ≤
      lin x + α * ∑ j : Fin n, (x j - γPrev j) ^ 2
    rw [← hp3_eq, ← hp3_eq]; exact isMinOn_p3Obj_p3Sol u hu hα V Q g' γPrev hx
  have hpush := euclideanPushBack_le (convex_coordBox u) hlin_conv
    (p3Sol_mem_coordBox u hu α V Q g' γPrev) hγ hmin
  rwa [← hp3_eq, ← hp3_eq] at hpush

/-! ### 5. Algorithm 1 Sample-Path Recursion and Deterministic Bounds -/

/-- Sample-path action realization vector: `X_j * 1_{act = j}` for `j ∈ P.A`, and `1_{act = j}` for
`j ∈ P.Ac`. -/
def actionXVec {n : ℕ} (P : ResourcePartition n) (x : P.A → ℝ) (act j : Fin n) : ℝ :=
  if hj : j ∈ P.A then x ⟨j, hj⟩ * (if act = j then (1 : ℝ) else 0)
  else if act = j then (1 : ℝ) else 0

theorem actionXVec_def {n : ℕ} (P : ResourcePartition n) (x : P.A → ℝ) (act j : Fin n) :
    actionXVec P x act j = if hj : j ∈ P.A then x ⟨j, hj⟩ * (if act = j then (1 : ℝ) else 0)
      else if act = j then (1 : ℝ) else 0 := (rfl)

@[simp] theorem actionXVec_of_mem_A {n : ℕ} (P : ResourcePartition n) (x : P.A → ℝ) (act : Fin n)
    {j : Fin n} (hj : j ∈ P.A) :
    actionXVec P x act j = x ⟨j, hj⟩ * (if act = j then (1 : ℝ) else 0) := by
  simp only [actionXVec_def, hj, ↓reduceDIte]

@[simp] theorem actionXVec_of_notMem_A {n : ℕ} (P : ResourcePartition n) (x : P.A → ℝ) (act : Fin n)
    {j : Fin n} (hj : j ∉ P.A) : actionXVec P x act j = if act = j then (1 : ℝ) else 0 := by
  simp only [actionXVec_def, hj, ↓reduceDIte]

theorem actionXVec_nonneg {n : ℕ} (P : ResourcePartition n) {x : P.A → ℝ} (hx : ∀ k, 0 ≤ x k)
    (act j : Fin n) : 0 ≤ actionXVec P x act j := by
  by_cases hj : j ∈ P.A <;> by_cases hact : act = j <;> simp [hj, hact, hx]

/-- Deterministic per-slot optimality of `thresholdStrategy P Q`: `∑ j, Q_j x_j` is maximized over
all actions `act : Fin n` by `thresholdStrategy P Q u x z`. -/
theorem sum_mul_actionXVec_le_thresholdStrategy {n : ℕ} [NeZero n] (P : ResourcePartition n)
    (Q : Fin n → ℝ) (u : ℝ) (x : P.A → ℝ) (z : P.AB → ℝ) (act : Fin n) :
    ∑ j : Fin n, Q j * actionXVec P x act j ≤
      ∑ j : Fin n, Q j * actionXVec P x (thresholdStrategy P Q u x z) j := by
  have heval : ∀ a : Fin n, ∑ j : Fin n, Q j * actionXVec P x a j =
      if h : a ∈ P.A then Q a * x ⟨a, h⟩ else Q a := fun a ↦ by
    have hterm : ∀ j : Fin n, Q j * actionXVec P x a j =
        if j = a then (if h : a ∈ P.A then Q a * x ⟨a, h⟩ else Q a) else 0 := fun j ↦ by
      by_cases hja : j = a
      · subst hja; by_cases hj : j ∈ P.A <;> simp [hj, mul_comm]
      · have haj : a ≠ j := fun h ↦ hja h.symm
        by_cases hj : j ∈ P.A <;> simp [hja, haj, hj]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']; simp
  rw [heval act, heval (thresholdStrategy P Q u x z)]
  exact thresholdStrategy_weighted_ge P Q u x z act

section Algo1

variable {n : ℕ} [NeZero n] (P : ResourcePartition n) (u : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j)
  (V α : ℝ) (E : Fin n → ℝ) (xSamp : ℕ → P.A → ℝ) (ωSamp : ℕ → Fin n → ℝ)

private noncomputable def algo1Step : ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (0, 0)
  | s + 1 =>
    let prev := algo1Step s
    let gNext := p3Sol u hu α V prev.1 (onlineSubgrad P E (ωSamp s) prev.2) prev.2
    let xCur := actionXVec P (xSamp s) (thresholdStrategy P prev.1 0 (xSamp s) 0)
    (fun j ↦ max (prev.1 j + gNext j - xCur j) 0, gNext)

/-- Virtual queue state `Q(s + 1)` at zero-based step `s : ℕ` (`algo1Q ... 0 = 0`). -/
noncomputable def algo1Q (s : ℕ) : Fin n → ℝ := (algo1Step P u hu V α E xSamp ωSamp s).1

/-- Auxiliary primal iterate `γ(s)` (`algo1Gamma ... 0 = 0`, and `algo1Gamma ... (s + 1)` minimizes
`p3Obj` at step `s`). -/
noncomputable def algo1Gamma (s : ℕ) : Fin n → ℝ := (algo1Step P u hu V α E xSamp ωSamp s).2

/-- Threshold action `g^A_{Q(s+1)}(X(s+1))` selected at step `s`. -/
noncomputable def algo1Action (s : ℕ) : Fin n :=
  thresholdStrategy P (algo1Q P u hu V α E xSamp ωSamp s) 0 (xSamp s) 0

/-- Realized indicator/reward vector `x(s + 1)` at step `s`. -/
noncomputable def algo1XVec (s : ℕ) : Fin n → ℝ :=
  actionXVec P (xSamp s) (algo1Action P u hu V α E xSamp ωSamp s)

@[simp] theorem algo1Q_zero : algo1Q P u hu V α E xSamp ωSamp 0 = 0 := (rfl)

@[simp] theorem algo1Gamma_zero : algo1Gamma P u hu V α E xSamp ωSamp 0 = 0 := (rfl)

theorem algo1Gamma_succ (s : ℕ) :
    algo1Gamma P u hu V α E xSamp ωSamp (s + 1) =
      p3Sol u hu α V (algo1Q P u hu V α E xSamp ωSamp s)
        (onlineSubgrad P E (ωSamp s) (algo1Gamma P u hu V α E xSamp ωSamp s))
        (algo1Gamma P u hu V α E xSamp ωSamp s) := (rfl)

theorem algo1Q_succ (s : ℕ) (j : Fin n) :
    algo1Q P u hu V α E xSamp ωSamp (s + 1) j = max (algo1Q P u hu V α E xSamp ωSamp s j +
      algo1Gamma P u hu V α E xSamp ωSamp (s + 1) j - algo1XVec P u hu V α E xSamp ωSamp s j) 0 :=
  (rfl)

theorem algo1Action_eq_thresholdStrategy (s : ℕ) (uRand : ℝ) (z : P.AB → ℝ) :
    algo1Action P u hu V α E xSamp ωSamp s =
      thresholdStrategy P (algo1Q P u hu V α E xSamp ωSamp s) uRand (xSamp s) z := by
  simp only [algo1Action, thresholdStrategy_apply]

theorem algo1XVec_def (s : ℕ) : algo1XVec P u hu V α E xSamp ωSamp s =
    actionXVec P (xSamp s) (algo1Action P u hu V α E xSamp ωSamp s) := (rfl)

theorem algo1Q_nonneg (s : ℕ) (j : Fin n) : 0 ≤ algo1Q P u hu V α E xSamp ωSamp s j := by
  cases s with | zero => simp | succ s => rw [algo1Q_succ]; exact le_max_right _ _

theorem algo1Gamma_mem_coordBox (s : ℕ) : algo1Gamma P u hu V α E xSamp ωSamp s ∈ coordBox u := by
  cases s with
  | zero => exact zero_mem_coordBox hu
  | succ s => rw [algo1Gamma_succ]; exact p3Sol_mem_coordBox _ _ _ _ _ _ _

theorem algo1Gamma_nonneg (s : ℕ) (j : Fin n) : 0 ≤ algo1Gamma P u hu V α E xSamp ωSamp s j :=
  (algo1Gamma_mem_coordBox P u hu V α E xSamp ωSamp s j).1

theorem algo1Gamma_le (s : ℕ) (j : Fin n) : algo1Gamma P u hu V α E xSamp ωSamp s j ≤ u j :=
  (algo1Gamma_mem_coordBox P u hu V α E xSamp ωSamp s j).2

end Algo1

/-! #### Appendix E: Subgradient-Proximal Lower Bound (`lemma:bound_on_nabla`) -/

/-- Quadratic-completion lower bound:
`-V * ∑ j, f'_{t, j}(γPrev) * (γ j - γPrev j) + α * ∑ j, (γ j - γPrev j)^2` is bounded below by
`-V^2 / (4α) * (|A| + ∑_{j ∈ A^c} E_j^2) - V^2 / (16α) * ∑ j, ωSamp_j^2`. -/
theorem bound_on_nabla {n : ℕ} [NeZero n] (P : ResourcePartition n) {E ωSamp : Fin n → ℝ}
    (hE : ∀ j, 0 ≤ E j) (hω : ∀ j, 0 ≤ ωSamp j) {α : ℝ} (hα : 0 < α) (V : ℝ)
    (γPrev γ : Fin n → ℝ) :
    -(V ^ 2 / (4 * α)) * ((P.A.card : ℝ) + ∑ j ∈ P.Ac, E j ^ 2) -
        V ^ 2 / (16 * α) * ∑ j : Fin n, ωSamp j ^ 2 ≤
      -V * (∑ j : Fin n, onlineSubgrad P E ωSamp γPrev j * (γ j - γPrev j)) +
        α * ∑ j : Fin n, (γ j - γPrev j) ^ 2 := by
  let g' := onlineSubgrad P E ωSamp γPrev
  let d := fun j : Fin n ↦ γ j - γPrev j
  let s := ∑ j : Fin n, d j ^ 2
  let nf2 := ∑ j : Fin n, g' j ^ 2
  let A := 2 * α * (-V * ∑ j : Fin n, g' j * d j)
  let B := V ^ 2 * nf2
  let C := 4 * α ^ 2 * s
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g' d
  have hA2 : A ^ 2 ≤ B * C := by
    rw [show A ^ 2 = (4 * α ^ 2 * V ^ 2) * (∑ j : Fin n, g' j * d j) ^ 2 by dsimp only [A]; ring,
      show B * C = (4 * α ^ 2 * V ^ 2) * (nf2 * s) by dsimp only [B, C]; ring]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hBC_nn : 0 ≤ B + C := add_nonneg
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hneg_le : -(B + C) ≤ 2 * A :=
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (B - C)]) hBC_nn).1
  have hquad : -(V ^ 2 / (4 * α)) * nf2 ≤ -V * (∑ j : Fin n, g' j * d j) + α * s := by
    rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 4 * α)]
    have hL : (4 * α) * (-(V ^ 2 / (4 * α)) * nf2) = -B := by dsimp only [B]; field_simp [hα.ne']
    have hR : (4 * α) * (-V * (∑ j : Fin n, g' j * d j) + α * s) = 2 * A + C := by
      dsimp only [A, C]; ring
    rw [hL, hR]; linarith
  have hterm : ∀ j : Fin n, g' j ^ 2 ≤ baseWeight P E j ^ 2 + (1 / 4 : ℝ) * ωSamp j ^ 2 := by
    intro j
    let t := (1 / 2 : ℝ) *
      (if argMaxFin (fun k : Fin n ↦ γPrev k * ωSamp k) = j then (1 : ℝ) else 0) * ωSamp j
    have ht_nn : 0 ≤ t := by dsimp only [t]; split_ifs <;> positivity [hω j]
    have ht_sq : t ^ 2 ≤ (1 / 4 : ℝ) * ωSamp j ^ 2 := by
      dsimp only [t]; split_ifs <;> nlinarith [sq_nonneg (ωSamp j)]
    change (baseWeight P E j - t) ^ 2 ≤ _
    nlinarith [mul_nonneg (baseWeight_nonneg P hE j) ht_nn]
  have hsum_bv : ∑ j : Fin n, baseWeight P E j ^ 2 = (P.A.card : ℝ) + ∑ j ∈ P.Ac, E j ^ 2 := by
    rw [P.sum_eq_sum_A_add_sum_Ac (fun j ↦ baseWeight P E j ^ 2)]
    congr 1
    · rw [Finset.sum_congr rfl fun j hj ↦ by rw [baseWeight_of_mem_A _ _ hj, one_pow]]; simp
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [baseWeight_of_notMem_A _ _ (P.mem_Ac_iff.mp hj)]
  have hnf2 : nf2 ≤ (P.A.card : ℝ) + (∑ j ∈ P.Ac, E j ^ 2) +
      (1 / 4 : ℝ) * ∑ j : Fin n, ωSamp j ^ 2 := by
    calc nf2 ≤ ∑ j : Fin n, (baseWeight P E j ^ 2 + (1 / 4 : ℝ) * ωSamp j ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (P.A.card : ℝ) + (∑ j ∈ P.Ac, E j ^ 2) + (1 / 4 : ℝ) * ∑ j : Fin n, ωSamp j ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, hsum_bv]
  have hmul := mul_le_mul_of_nonneg_left hnf2 (div_nonneg (sq_nonneg V) (by positivity : 0 ≤ 4 * α))
  linarith [show -(V ^ 2 / (4 * α)) *
      ((P.A.card : ℝ) + (∑ j ∈ P.Ac, E j ^ 2) + (1 / 4 : ℝ) * ∑ j : Fin n, ωSamp j ^ 2) =
      -(V ^ 2 / (4 * α)) * ((P.A.card : ℝ) + ∑ j ∈ P.Ac, E j ^ 2) -
        V ^ 2 / (16 * α) * ∑ j : Fin n, ωSamp j ^ 2 by ring]

/-! #### Appendix F & G: Queue Stability and `O(√α)` Sample-Path Bound -/

section Algo1Queue

variable {n : ℕ} [NeZero n] (P : ResourcePartition n) (u : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j)
  (V α : ℝ) (E : Fin n → ℝ) (xSamp : ℕ → P.A → ℝ) (ωSamp : ℕ → Fin n → ℝ)

theorem algo1Q_sub_algo1Q_ge (s : ℕ) (j : Fin n) :
    algo1Gamma P u hu V α E xSamp ωSamp (s + 1) j - algo1XVec P u hu V α E xSamp ωSamp s j ≤
      algo1Q P u hu V α E xSamp ωSamp (s + 1) j - algo1Q P u hu V α E xSamp ωSamp s j := by
  rw [algo1Q_succ]
  linarith [le_max_left (algo1Q P u hu V α E xSamp ωSamp s j +
    algo1Gamma P u hu V α E xSamp ωSamp (s + 1) j - algo1XVec P u hu V α E xSamp ωSamp s j) 0]

/-- Telescoping sample-path bound `∑_{s=0}^{N-1} (γ_{s+1, j} - x_{s, j}) ≤ Q_{N, j}`. -/
theorem sum_algo1Gamma_sub_algo1XVec_le (N : ℕ) (j : Fin n) :
    ∑ s ∈ Finset.range N,
        (algo1Gamma P u hu V α E xSamp ωSamp (s + 1) j -
          algo1XVec P u hu V α E xSamp ωSamp s j) ≤ algo1Q P u hu V α E xSamp ωSamp N j := by
  have hle := Finset.sum_le_sum (s := Finset.range N) fun s _ ↦
    algo1Q_sub_algo1Q_ge P u hu V α E xSamp ωSamp s j
  have htele := Finset.sum_range_sub (fun s ↦ algo1Q P u hu V α E xSamp ωSamp s j) N
  rw [algo1Q_zero, Pi.zero_apply, sub_zero] at htele; linarith

/-- Sample-path time-average queue bound: for `0 < T`,
`max ((1 / T) ∑_{s=0}^{T-2} (γ_{s+1, j} - x_{s, j}), 0) ≤ Q_{T-1, j} / T`. -/
theorem max_avg_algo1Gamma_sub_algo1XVec_le {T : ℕ} (hT : 0 < T) (j : Fin n) :
    max ((1 / (T : ℝ)) * ∑ s ∈ Finset.range (T - 1),
        (algo1Gamma P u hu V α E xSamp ωSamp (s + 1) j -
          algo1XVec P u hu V α E xSamp ωSamp s j)) 0 ≤
      algo1Q P u hu V α E xSamp ωSamp (T - 1) j / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum := sum_algo1Gamma_sub_algo1XVec_le P u hu V α E xSamp ωSamp (T - 1) j
  refine max_le ?_ (div_nonneg (algo1Q_nonneg P u hu V α E xSamp ωSamp (T - 1) j) hT_pos.le)
  rw [one_div, inv_mul_eq_div]; exact div_le_div_of_nonneg_right hsum hT_pos.le

/-- One-step virtual queue growth bound `Q_j(s + 1) ≤ Q_j(s) + u_j` for nonnegative `xSamp`. -/
theorem algo1Q_succ_le_add (hx : ∀ s k, 0 ≤ xSamp s k) (s : ℕ) (j : Fin n) :
    algo1Q P u hu V α E xSamp ωSamp (s + 1) j ≤ algo1Q P u hu V α E xSamp ωSamp s j + u j := by
  rw [algo1Q_succ]
  have hQ := algo1Q_nonneg P u hu V α E xSamp ωSamp s j
  have hγ := algo1Gamma_le P u hu V α E xSamp ωSamp (s + 1) j
  have hx0 : 0 ≤ algo1XVec P u hu V α E xSamp ωSamp s j :=
    actionXVec_nonneg P (hx s) (algo1Action P u hu V α E xSamp ωSamp s) j
  exact max_le (by linarith) (add_nonneg hQ (hu j))

private lemma algo1Q_le_add_mul_sub (hx : ∀ s k, 0 ≤ xSamp s k) (j : Fin n) {a b : ℕ}
    (hab : a ≤ b) : algo1Q P u hu V α E xSamp ωSamp b j ≤
      algo1Q P u hu V α E xSamp ωSamp a j + ((b - a : ℕ) : ℝ) * u j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := algo1Q_succ_le_add P u hu V α E xSamp ωSamp hx (a + d) j
    have ih' := ih (Nat.le_add_right a d)
    rw [← add_assoc, Nat.cast_add, Nat.cast_one]; linarith

/-- Threshold dichotomy: when `Q_j(s) ≥ (v_j + √2 u_j) √α`, either `γ_j(s + 1) = 0` or
`γ_j(s + 1) ≤ γ_j(s) - u_j / √(2 α)`. -/
theorem algo1Gamma_succ_eq_zero_or_le (hV : 0 ≤ V) (hα : 0 < α) (hVα : V ^ 2 ≤ α)
    (hE : ∀ k, 0 ≤ E k) {s : ℕ} (hω : ∀ k, 0 ≤ ωSamp s k) {j : Fin n}
    (hq : (baseWeight P E j + Real.sqrt 2 * u j) * Real.sqrt α ≤
      algo1Q P u hu V α E xSamp ωSamp s j) :
    algo1Gamma P u hu V α E xSamp ωSamp (s + 1) j = 0 ∨
      algo1Gamma P u hu V α E xSamp ωSamp (s + 1) j ≤
        algo1Gamma P u hu V α E xSamp ωSamp s j - u j / Real.sqrt (2 * α) := by
  let q := algo1Q P u hu V α E xSamp ωSamp s j
  let gPrev := algo1Gamma P u hu V α E xSamp ωSamp s j
  let f' := onlineSubgrad P E (ωSamp s) (algo1Gamma P u hu V α E xSamp ωSamp s) j
  let arg := gPrev - (-V * f' + q) / (2 * α)
  have hVf : V * f' ≤ baseWeight P E j * Real.sqrt α := by
    have hf' := onlineSubgrad_le_baseWeight P E (ωSamp s)
      (algo1Gamma P u hu V α E xSamp ωSamp s) (hω j)
    refine (mul_le_mul_of_nonneg_left hf' hV).trans ?_
    rw [mul_comm V]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hVα) (baseWeight_nonneg P hE j)
  have hfrac : (Real.sqrt 2 * u j * Real.sqrt α) / (2 * α) = u j / Real.sqrt (2 * α) := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hmul : Real.sqrt 2 * Real.sqrt α * (Real.sqrt 2 * Real.sqrt α) = 2 * α := by
      calc Real.sqrt 2 * Real.sqrt α * (Real.sqrt 2 * Real.sqrt α)
          = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt α * Real.sqrt α) := by ring
        _ = 2 * α := by rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt hα.le]
    rw [Real.sqrt_mul (by norm_num) α, ← hmul]; field_simp
  have hnum : (Real.sqrt 2 * u j * Real.sqrt α) / (2 * α) ≤ (-V * f' + q) / (2 * α) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [hfrac] at hnum
  have harg : arg ≤ gPrev - u j / Real.sqrt (2 * α) := by dsimp only [arg]; linarith
  have hγ : algo1Gamma P u hu V α E xSamp ωSamp (s + 1) j =
      (Set.projIcc 0 (u j) (hu j) arg : ℝ) := (rfl)
  rw [hγ, Set.coe_projIcc]
  rcases le_or_gt arg 0 with hle0 | hgt0
  · left; rw [min_eq_right (hle0.trans (hu j)), max_eq_left hle0]
  · right; rw [max_eq_right (le_min (hu j) hgt0.le)]; exact (min_le_right (u j) arg).trans harg

/-- Zero-pinning induction: if `γ_j(s₀) = 0` and `Q_j(s₀ + k) ≥ (v_j + √2 u_j) √α` for all
`k ≤ t₀`, then `γ_j(s₀ + k) = 0` for all `k ≤ t₀ + 1`. -/
theorem algo1Gamma_eq_zero_of_algo1Q_ge (hV : 0 ≤ V) (hα : 0 < α) (hVα : V ^ 2 ≤ α)
    (hE : ∀ k, 0 ≤ E k) (hω : ∀ s k, 0 ≤ ωSamp s k) {j : Fin n} {s₀ t₀ : ℕ}
    (hq : ∀ k ≤ t₀, (baseWeight P E j + Real.sqrt 2 * u j) * Real.sqrt α ≤
      algo1Q P u hu V α E xSamp ωSamp (s₀ + k) j)
    (hg0 : algo1Gamma P u hu V α E xSamp ωSamp s₀ j = 0) :
    ∀ k ≤ t₀ + 1, algo1Gamma P u hu V α E xSamp ωSamp (s₀ + k) j = 0 := by
  intro k hk
  induction k with
  | zero => simpa using hg0
  | succ k ih =>
    have hk_le : k ≤ t₀ := Nat.lt_succ_iff.mp hk
    have ihk := ih (hk_le.trans (Nat.le_succ t₀))
    rw [← add_assoc]
    rcases algo1Gamma_succ_eq_zero_or_le P u hu V α E xSamp ωSamp hV hα hVα hE
        (hω (s₀ + k)) (hq k hk_le) with hzero | hle
    · exact hzero
    · rw [ihk] at hle
      linarith [algo1Gamma_nonneg P u hu V α E xSamp ωSamp (s₀ + k + 1) j,
        div_nonneg (hu j) (Real.sqrt_nonneg (2 * α))]

private lemma algo1Gamma_eq_zero_of_large_queue (hV : 0 ≤ V) (hα : 0 < α) (hVα : V ^ 2 ≤ α)
    (hE : ∀ k, 0 ≤ E k) (hx : ∀ s k, 0 ≤ xSamp s k) (hω : ∀ s k, 0 ≤ ωSamp s k) (j : Fin n)
    {s : ℕ} (hcase1 : (baseWeight P E j + 2 * Real.sqrt 2 * u j) * Real.sqrt α <
      algo1Q P u hu V α E xSamp ωSamp s j) (hcase2 : Real.sqrt (2 * α) < (s : ℝ)) :
    algo1Gamma P u hu V α E xSamp ωSamp (s + 1) j = 0 := by
  let Q := algo1Q P u hu V α E xSamp ωSamp
  let γ := algo1Gamma P u hu V α E xSamp ωSamp
  have hs2α_pos : 0 < Real.sqrt (2 * α) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_eq : Real.sqrt (2 * α) = Real.sqrt 2 * Real.sqrt α := Real.sqrt_mul (by norm_num) α
  let M : ℕ := Nat.floor (Real.sqrt (2 * α))
  have hM_le : (M : ℝ) ≤ Real.sqrt (2 * α) := Nat.floor_le hs2α_pos.le
  have hlt_M1 : Real.sqrt (2 * α) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hMs : M < s := (Nat.cast_lt (α := ℝ)).mp (hM_le.trans_lt hcase2)
  let s₀ : ℕ := s - M
  have hq_window : ∀ k : ℕ, s₀ ≤ k → k ≤ s →
      (baseWeight P E j + Real.sqrt 2 * u j) * Real.sqrt α ≤ Q k j := by
    intro k _ hks
    have hgrow := algo1Q_le_add_mul_sub P u hu V α E xSamp ωSamp hx j hks
    have hsk_real : ((s - k : ℕ) : ℝ) ≤ Real.sqrt (2 * α) :=
      (Nat.cast_le (α := ℝ) |>.mpr (by omega)).trans hM_le
    have hmul_u := mul_le_mul_of_nonneg_right hsk_real (hu j)
    rw [hsqrt_eq] at hmul_u; linarith
  by_contra hnz
  have h_all_nz : ∀ m ≤ M, γ (s₀ + m + 1) j ≠ 0 := by
    intro m hm hm_zero
    by_cases hmM : m = M
    · rw [show s₀ + m + 1 = s + 1 by omega] at hm_zero; exact hnz hm_zero
    · let t₀ := s - (s₀ + m + 1)
      have hq_t₀ : ∀ r ≤ t₀, (baseWeight P E j + Real.sqrt 2 * u j) * Real.sqrt α ≤
          Q (s₀ + m + 1 + r) j := fun r hr ↦ hq_window _ (by omega) (by omega)
      have hcontr := algo1Gamma_eq_zero_of_algo1Q_ge P u hu V α E xSamp ωSamp hV hα hVα hE hω
        hq_t₀ hm_zero (t₀ + 1) le_rfl
      rw [show s₀ + m + 1 + (t₀ + 1) = s + 1 by omega] at hcontr; exact hnz hcontr
  have hdrop : ∀ m ≤ M + 1, γ (s₀ + m) j ≤ γ s₀ j - (m : ℝ) * (u j / Real.sqrt (2 * α)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih_m =>
      have hm_M : m ≤ M := Nat.lt_succ_iff.mp hm
      have hqm := hq_window (s₀ + m) (Nat.le_add_right s₀ m) (by omega)
      rcases algo1Gamma_succ_eq_zero_or_le P u hu V α E xSamp ωSamp hV hα hVα hE
          (hω (s₀ + m)) hqm with hz | hle
      · exact absurd hz (h_all_nz m hm_M)
      · have ih' := ih_m (hm_M.trans (Nat.le_succ M))
        rw [← add_assoc, Nat.cast_add, Nat.cast_one]; linarith
  have hfinal := hdrop (M + 1) le_rfl
  rw [show s₀ + (M + 1) = s + 1 by omega] at hfinal
  have hs₀_le_u := algo1Gamma_le P u hu V α E xSamp ωSamp s₀ j
  have hM1_ge : u j ≤ ((M + 1 : ℕ) : ℝ) * (u j / Real.sqrt (2 * α)) := by
    have hdiv_ge : 1 ≤ ((M + 1 : ℕ) : ℝ) / Real.sqrt (2 * α) :=
      (one_le_div hs2α_pos).mpr (by push_cast; exact hlt_M1.le)
    calc u j = 1 * u j := (one_mul _).symm
      _ ≤ (((M + 1 : ℕ) : ℝ) / Real.sqrt (2 * α)) * u j := mul_le_mul_of_nonneg_right hdiv_ge (hu j)
      _ = ((M + 1 : ℕ) : ℝ) * (u j / Real.sqrt (2 * α)) := by ring
  exact hnz (le_antisymm (by linarith) (algo1Gamma_nonneg P u hu V α E xSamp ωSamp (s + 1) j))

/-- Uniform deterministic virtual queue bound: assuming `V ≥ 0`, `α > 0`, `V² ≤ α`, `E ≥ 0`,
`xSamp ≥ 0`, and `ωSamp ≥ 0`, `Q_j(s) ≤ (v_j + 2√2 u_j) √α + u_j` for all `s : ℕ`. -/
theorem algo1Q_le (hV : 0 ≤ V) (hα : 0 < α) (hVα : V ^ 2 ≤ α) (hE : ∀ k, 0 ≤ E k)
    (hx : ∀ s k, 0 ≤ xSamp s k) (hω : ∀ s k, 0 ≤ ωSamp s k) (j : Fin n) :
    ∀ s : ℕ, algo1Q P u hu V α E xSamp ωSamp s j ≤
      (baseWeight P E j + 2 * Real.sqrt 2 * u j) * Real.sqrt α + u j := by
  let Q := algo1Q P u hu V α E xSamp ωSamp
  have hbv : 0 ≤ baseWeight P E j := baseWeight_nonneg P hE j
  have hsα : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrt_eq : Real.sqrt (2 * α) = Real.sqrt 2 * Real.sqrt α := Real.sqrt_mul (by norm_num) α
  intro s
  induction s with
  | zero =>
    rw [algo1Q_zero, Pi.zero_apply]
    have h1 := mul_nonneg (add_nonneg hbv (mul_nonneg (mul_nonneg two_pos.le hs2) (hu j))) hsα
    linarith [hu j]
  | succ s ih =>
    by_cases hcase1 : Q s j ≤ (baseWeight P E j + 2 * Real.sqrt 2 * u j) * Real.sqrt α
    · exact (algo1Q_succ_le_add P u hu V α E xSamp ωSamp hx s j).trans (by linarith)
    · push Not at hcase1
      by_cases hcase2 : (s : ℝ) ≤ Real.sqrt (2 * α)
      · have hgrow := algo1Q_le_add_mul_sub P u hu V α E xSamp ωSamp hx j (Nat.zero_le (s + 1))
        rw [algo1Q_zero, Pi.zero_apply, zero_add, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
          at hgrow
        have hstep1 := mul_le_mul_of_nonneg_right
          (by linarith : (s : ℝ) + 1 ≤ Real.sqrt (2 * α) + 1) (hu j)
        have hbv_α := mul_nonneg hbv hsα; have hrem := mul_nonneg (mul_nonneg hs2 (hu j)) hsα
        rw [hsqrt_eq] at hstep1; linarith
      · push Not at hcase2
        have hγ_zero := algo1Gamma_eq_zero_of_large_queue P u hu V α E xSamp ωSamp hV hα hVα hE hx
          hω j hcase1 hcase2
        have hQ_s1 : algo1Q P u hu V α E xSamp ωSamp (s + 1) j ≤ Q s j := by
          rw [algo1Q_succ, hγ_zero, add_zero]
          have hx0 : 0 ≤ algo1XVec P u hu V α E xSamp ωSamp s j := actionXVec_nonneg P (hx s) _ j
          exact max_le (by linarith) (algo1Q_nonneg P u hu V α E xSamp ωSamp s j)
        exact hQ_s1.trans ih

end Algo1Queue

end Papers.arxiv_2306_08791
