module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Primal subgradient methods
   with predefined stepsizes", arXiv:2311.13838 (v1), https://arxiv.org/abs/2311.13838v1. Original
   paper copyright (c) 2023 Yurii Nesterov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2311_13838.UnboundedBregman
public import Papers.arxiv_2311_13838.DivergenceDelay

/-!
# Subgradient Convergence and Approximate Multipliers on Unbounded Feasible Sets

Second half of Section 9 (`\label{sc-NoBound}`, lines 1558–1710) of Yurii Nesterov, *Primal
subgradient methods with predefined stepsizes* (`arXiv:2311.13838v1`), formalized under standard
Lean axioms on top of `Papers.arxiv_2311_13838.UnboundedBregman`. Defines the productive and
constraint step-index sets, accumulated step weights, approximate Lagrange multipliers, and
Bregman-restricted dual function `φ_D`, proves Theorem 7, specializes the
method to the square-root scaling schedule `γ_k = √k` and unconstrained `B`-Euclidean setting, and
establishes concrete counterexamples and a two-dimensional unbounded-domain witness.

## Main declarations

- `Papers.arxiv_2311_13838.unboundedActiveObjSet`,
  `Papers.arxiv_2311_13838.unboundedActiveConstSet`,
  `Papers.arxiv_2311_13838.unboundedAccumWeight`,
  `Papers.arxiv_2311_13838.unboundedApproxDual`,
  `Papers.arxiv_2311_13838.bestTestObjVal`,
  `Papers.arxiv_2311_13838.sigmaGrowth`: index sets, step-weight accumulators, approximate
  Lagrange multipliers `(9.7)`, best productive test-point value `f_0^*(N)`, and cumulative
  growth factor `Σ_N`.
- `Papers.arxiv_2311_13838.restrictedFeasible`,
  `Papers.arxiv_2311_13838.restrictedDualFunc`,
  `Papers.arxiv_2311_13838.IsMethodSGM5Traj.constraint_lt_of_mem_activeObjSet`,
  `Papers.arxiv_2311_13838.IsMethodSGM5Traj.constraint_le_of_mem_activeObjSet`,
  `Papers.arxiv_2311_13838.IsMethodSGM5Traj.unbounded_main_ineq`,
  `Papers.arxiv_2311_13838.sum_step_weight_ge_sigmaGrowth`: restricted domain `Q_D`, restricted
  dual `φ_D`, approximate feasibility `(9.8)`, fundamental inequality `(9.13)`, and cumulative
  step-weight lower bound `(9.14)`.
- `Papers.arxiv_2311_13838.unboundedActiveObjSet_nonempty_and_pos`,
  `Papers.arxiv_2311_13838.bestTestObjVal_sub_restrictedDualFunc_le`,
  `Papers.arxiv_2311_13838.bestTestObjVal_sub_sInf_feasible_le`: Theorem 7 (`(9.9)`–`(9.12)`).
- `Papers.arxiv_2311_13838.sqrtGammaSeq`,
  `Papers.arxiv_2311_13838.sigmaGrowth_sqrtGammaSeq_ge`,
  `Papers.arxiv_2311_13838.sqrt_step_factor_bounds`,
  `Papers.arxiv_2311_13838.dualStepVal_univ_quadProx_step_iff`,
  `Papers.arxiv_2311_13838.sgm5_univ_quadProx_sqrtGammaSeq_step`: square-root schedule
  `(9.15)`–`(9.16)` and unconstrained `B`-Euclidean specialization `(9.17)`.
- `Papers.arxiv_2311_13838.exists_th_Main4_xk_eval_counterexample`,
  `Papers.arxiv_2311_13838.exists_th_Main4_unbounded_f0_subgrad_counterexample`,
  `Papers.arxiv_2311_13838.exists_unbounded_plane_sgm5_witness`: compiling counterexamples for
  the two Theorem 7 errata and a two-dimensional unbounded-domain (`Q = Set.univ`) witness.

## Source correspondence

- `main.tex`, Section 9 (`\label{sc-NoBound}`, lines 1558–1710):
  - `\label{def-LMult}` `(9.7)` and `\label{eq-FFeas}` `(9.8)`: `unboundedActiveObjSet`,
    `unboundedActiveConstSet`, `unboundedAccumWeight`, `unboundedApproxDual`, `bestTestObjVal`,
    `IsMethodSGM5Traj.constraint_lt_of_mem_activeObjSet`,
    `IsMethodSGM5Traj.constraint_le_of_mem_activeObjSet`.
  - `\label{th-Main4}` (Theorem 7), `\label{eq-UGBound}` `(9.9)`, `\label{eq-IBound}` `(9.10)`,
    `\label{eq-NBig}` `(9.11)`, `\label{eq-SGap}` `(9.12)`, `\label{eq-IMain}` `(9.13)`,
    `\label{eq-SigmaN}` `(9.14)`: `sigmaGrowth`, `restrictedFeasible`, `restrictedDualFunc`,
    `IsMethodSGM5Traj.unbounded_main_ineq`, `sum_step_weight_ge_sigmaGrowth`,
    `unboundedActiveObjSet_nonempty_and_pos`, `bestTestObjVal_sub_restrictedDualFunc_le`,
    `bestTestObjVal_sub_sInf_feasible_le`, `exists_th_Main4_xk_eval_counterexample`,
    `exists_th_Main4_unbounded_f0_subgrad_counterexample`, `exists_unbounded_plane_sgm5_witness`.
  - `\label{def-Gamma}` `(9.15)`, `\label{eq-LSigma}` `(9.16)`, `\label{met-SGM6}` `(9.17)`:
    `sqrtGammaSeq`, `isIncreasingNonnegSeq_sqrtGammaSeq`, `sigmaGrowth_sqrtGammaSeq_ge`,
    `sqrt_step_factor_bounds`, `dualStepVal_univ_quadProx_step_iff`,
    `sgm5_univ_quadProx_sqrtGammaSeq_step`.

## Formalization Notes

- In Section 9 (`arXiv:2311.13838v1`, lines 1568–1573 and Theorem 7 `\label{th-Main4}`),
  `f_0^*(N)` and `(9.8)` are printed at `x_k`, whereas Step 2 of `(9.3)`
  tests `y_k` and the proof (lines 1616–1621) uses `f_0(y_k) ≥ f_0^*(N)`. Evaluating at `y_k`
  makes `(9.8)` and `(9.12)` hold; `exists_th_Main4_xk_eval_counterexample` shows both can fail
  at `x_k`.
- Condition `(9.9)` lists `i = 1, ..., m`, while line 1644 and `(9.14)` bound `a_k` for all `0 ≤
  k < N` including `k ∈ S_0(N)` (`i_k = 0`).
  Including `‖df0 (y k)‖ ≤ M` makes `(9.12)` hold;
  `exists_th_Main4_unbounded_f0_subgrad_counterexample` shows `(9.12)` fails without it.
- In `(9.17)`, exact specialization of `(9.3)` updates from `y_k` with step
  factor `√(2 * (1 - √(k / (k + 1))) * D_0) ∈ [√(D_0 / (k + 1)), √(2 * D_0 / (k + 1))]`.
-/

public section

namespace Papers.arxiv_2311_13838

open Filter Finset Optimization Set
open scoped InnerProductSpace Topology

/-! ### Multipliers `(9.7)`, Feasibility `(9.8)`, Restricted Dual `φ_D`, and Theorem 7 -/

section MultiplierDefs

variable {E : Type*}

/-- Productive objective-step index set `{k < N : i_seq k = none}`. -/
def unboundedActiveObjSet {m : ℕ} (i_seq : ℕ → Option (Fin m)) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun k ↦ i_seq k = none

/-- Definitional equality for `unboundedActiveObjSet`. -/
theorem unboundedActiveObjSet_def {m : ℕ} (i_seq : ℕ → Option (Fin m)) (N : ℕ) :
    unboundedActiveObjSet i_seq N = (Finset.range N).filter fun k ↦ i_seq k = none := by rfl

/-- Active constraint-step index set `{k < N : i_seq k = some i}` for constraint `i`. -/
def unboundedActiveConstSet {m : ℕ} (i_seq : ℕ → Option (Fin m)) (i : Fin m) (N : ℕ) :
    Finset ℕ :=
  (Finset.range N).filter fun k ↦ i_seq k = some i

/-- Definitional equality for `unboundedActiveConstSet`. -/
theorem unboundedActiveConstSet_def {m : ℕ} (i_seq : ℕ → Option (Fin m)) (i : Fin m) (N : ℕ) :
    unboundedActiveConstSet i_seq i N =
      (Finset.range N).filter fun k ↦ i_seq k = some i := by rfl

/-- Accumulated step weight `∑ k < N with i_seq k = idx, a k` for branch `idx`. -/
noncomputable def unboundedAccumWeight {m : ℕ} (i_seq : ℕ → Option (Fin m)) (a : ℕ → ℝ)
    (idx : Option (Fin m)) (N : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range N).filter (fun k ↦ i_seq k = idx), a k

/-- Definitional equality for `unboundedAccumWeight`. -/
theorem unboundedAccumWeight_def {m : ℕ} (i_seq : ℕ → Option (Fin m)) (a : ℕ → ℝ)
    (idx : Option (Fin m)) (N : ℕ) :
    unboundedAccumWeight i_seq a idx N =
      ∑ k ∈ (Finset.range N).filter (fun k ↦ i_seq k = idx), a k := by rfl

/-- Approximate Lagrange multiplier vector obtained by dividing each constraint's accumulated
step weight by the productive objective step weight. -/
noncomputable def unboundedApproxDual {m : ℕ} (i_seq : ℕ → Option (Fin m)) (a : ℕ → ℝ) (N : ℕ)
    (i : Fin m) : ℝ :=
  unboundedAccumWeight i_seq a (some i) N / unboundedAccumWeight i_seq a none N

/-- Unapplied definitional equality for `unboundedApproxDual`. -/
theorem unboundedApproxDual_def {m : ℕ} (i_seq : ℕ → Option (Fin m)) (a : ℕ → ℝ) (N : ℕ) :
    unboundedApproxDual i_seq a N = fun i : Fin m ↦
      unboundedAccumWeight i_seq a (some i) N / unboundedAccumWeight i_seq a none N := by rfl

/-- Best objective value `min_{k ∈ S_0(N)} f0 (y k)` over productive test iterates `y k`,
returning `0` when the productive index set is empty. -/
noncomputable def bestTestObjVal {m : ℕ} (f0 : E → ℝ) (y : ℕ → E)
    (i_seq : ℕ → Option (Fin m)) (N : ℕ) : ℝ :=
  if hS : (unboundedActiveObjSet i_seq N).Nonempty then
    (unboundedActiveObjSet i_seq N).inf' hS (fun k ↦ f0 (y k))
  else 0

/-- Definitional equality for `bestTestObjVal`. -/
theorem bestTestObjVal_def {m : ℕ} (f0 : E → ℝ) (y : ℕ → E)
    (i_seq : ℕ → Option (Fin m)) (N : ℕ) :
    bestTestObjVal f0 y i_seq N =
      if hS : (unboundedActiveObjSet i_seq N).Nonempty then
        (unboundedActiveObjSet i_seq N).inf' hS (fun k ↦ f0 (y k))
      else 0 := by rfl

/-- Cumulative square-root growth factor
`(1 / γ N) * ∑ k < N, √(γ (k + 1) * (γ (k + 1) - γ k))`. -/
noncomputable def sigmaGrowth (γ : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 / γ N) * ∑ k ∈ Finset.range N, Real.sqrt (γ (k + 1) * (γ (k + 1) - γ k))

/-- Membership characterization for `unboundedActiveObjSet`. -/
@[simp, grind =]
theorem mem_unboundedActiveObjSet_iff {m : ℕ} {i_seq : ℕ → Option (Fin m)} {N k : ℕ} :
    k ∈ unboundedActiveObjSet i_seq N ↔ k < N ∧ i_seq k = none := by
  simp [unboundedActiveObjSet_def]

/-- Membership characterization for `unboundedActiveConstSet`. -/
@[simp, grind =]
theorem mem_unboundedActiveConstSet_iff {m : ℕ} {i_seq : ℕ → Option (Fin m)} {i : Fin m}
    {N k : ℕ} :
    k ∈ unboundedActiveConstSet i_seq i N ↔ k < N ∧ i_seq k = some i := by
  simp [unboundedActiveConstSet_def]

/-- Productive-step evaluation of `unboundedAccumWeight` at `none`. -/
@[simp, grind =]
theorem unboundedAccumWeight_none {m : ℕ} (i_seq : ℕ → Option (Fin m)) (a : ℕ → ℝ) (N : ℕ) :
    unboundedAccumWeight i_seq a none N = ∑ k ∈ unboundedActiveObjSet i_seq N, a k := by rfl

/-- Constraint-step evaluation of `unboundedAccumWeight` at `some i`. -/
@[simp, grind =]
theorem unboundedAccumWeight_some {m : ℕ} (i_seq : ℕ → Option (Fin m)) (a : ℕ → ℝ) (i : Fin m)
    (N : ℕ) :
    unboundedAccumWeight i_seq a (some i) N = ∑ k ∈ unboundedActiveConstSet i_seq i N, a k := by
  rfl

/-- Pointwise evaluation of `unboundedApproxDual`. -/
@[simp, grind =]
theorem unboundedApproxDual_apply {m : ℕ} (i_seq : ℕ → Option (Fin m)) (a : ℕ → ℝ) (N : ℕ)
    (i : Fin m) :
    unboundedApproxDual i_seq a N i =
      unboundedAccumWeight i_seq a (some i) N / unboundedAccumWeight i_seq a none N := by rfl

/-- Pointwise evaluation of `sigmaGrowth`. -/
theorem sigmaGrowth_def (γ : ℕ → ℝ) (N : ℕ) :
    sigmaGrowth γ N =
      (1 / γ N) * ∑ k ∈ Finset.range N, Real.sqrt (γ (k + 1) * (γ (k + 1) - γ k)) := by rfl

/-- Evaluation of `sigmaGrowth` at horizon `0`. -/
@[simp, grind =]
theorem sigmaGrowth_zero (γ : ℕ → ℝ) : sigmaGrowth γ 0 = 0 := by simp [sigmaGrowth_def]

/-- Fiberwise partition identity decomposing `∑ k < N, a k` into productive and constraint
accumulated step weights. -/
theorem unboundedAccumWeight_none_add_sum_some {m : ℕ} (i_seq : ℕ → Option (Fin m)) (a : ℕ → ℝ)
    (N : ℕ) :
    unboundedAccumWeight i_seq a none N +
        ∑ i : Fin m, unboundedAccumWeight i_seq a (some i) N =
      ∑ k ∈ Finset.range N, a k := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.range N) (t := (Finset.univ : Finset (Option (Fin m))))
    (g := i_seq) (f := a) (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib, Fintype.sum_option]
  rfl

/-- Minimality bound `bestTestObjVal f0 y i_seq N ≤ f0 (y k)` for every productive index
`k ∈ unboundedActiveObjSet i_seq N`. -/
theorem bestTestObjVal_le_of_mem {m : ℕ} (f0 : E → ℝ) (y : ℕ → E)
    (i_seq : ℕ → Option (Fin m)) {N k : ℕ} (hk : k ∈ unboundedActiveObjSet i_seq N) :
    bestTestObjVal f0 y i_seq N ≤ f0 (y k) := by
  rw [bestTestObjVal_def]
  split_ifs with hS
  · exact Finset.inf'_le _ hk
  · exact absurd ⟨k, hk⟩ hS

/-- Attainment of `bestTestObjVal` at some productive iterate `k ∈ unboundedActiveObjSet i_seq N`
whenever that set is nonempty. -/
theorem exists_mem_bestTestObjVal_eq {m : ℕ} (f0 : E → ℝ) (y : ℕ → E)
    (i_seq : ℕ → Option (Fin m)) {N : ℕ} (hne : (unboundedActiveObjSet i_seq N).Nonempty) :
    ∃ k ∈ unboundedActiveObjSet i_seq N, f0 (y k) = bestTestObjVal f0 y i_seq N := by
  rw [bestTestObjVal_def]
  split_ifs
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ f0 (y j))
  exact ⟨k, hk, heq.symm⟩

end MultiplierDefs

section MainConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bregman-restricted domain `{x ∈ Q : nesterovBregman d x0 x ≤ D}` centered at anchor `x0`. -/
def restrictedFeasible (Q : Set E) (d : E → ℝ) (x0 : E) (D : ℝ) : Set E :=
  {x ∈ Q | nesterovBregman d x0 x ≤ D}

/-- Definitional equality for `restrictedFeasible`. -/
theorem restrictedFeasible_def (Q : Set E) (d : E → ℝ) (x0 : E) (D : ℝ) :
    restrictedFeasible Q d x0 D = {x ∈ Q | nesterovBregman d x0 x ≤ D} := by rfl

/-- Restricted Lagrangian dual function
`inf_{x ∈ restrictedFeasible Q d x0 D} (f0 x + ∑ i, lam i * f i x)`. -/
noncomputable def restrictedDualFunc {m : ℕ} (Q : Set E) (d : E → ℝ) (x0 : E) (D : ℝ)
    (f0 : E → ℝ) (f : Fin m → E → ℝ) (lam : Fin m → ℝ) : ℝ :=
  sInf ((fun x ↦ f0 x + ∑ i : Fin m, lam i * f i x) '' restrictedFeasible Q d x0 D)

/-- Membership characterization for `restrictedFeasible`. -/
@[simp, grind =]
theorem mem_restrictedFeasible_iff {Q : Set E} {d : E → ℝ} {x0 : E} {D : ℝ} {x : E} :
    x ∈ restrictedFeasible Q d x0 D ↔ x ∈ Q ∧ nesterovBregman d x0 x ≤ D := by rfl

/-- Unapplied definitional equality for `restrictedDualFunc`. -/
theorem restrictedDualFunc_def {m : ℕ} (Q : Set E) (d : E → ℝ) (x0 : E) (D : ℝ) (f0 : E → ℝ)
    (f : Fin m → E → ℝ) :
    restrictedDualFunc Q d x0 D f0 f = fun lam : Fin m → ℝ ↦
      sInf ((fun x ↦ f0 x + ∑ i : Fin m, lam i * f i x) '' restrictedFeasible Q d x0 D) := by rfl

/-- Pointwise evaluation of `restrictedDualFunc`. -/
@[simp, grind =]
theorem restrictedDualFunc_apply {m : ℕ} (Q : Set E) (d : E → ℝ) (x0 : E) (D : ℝ) (f0 : E → ℝ)
    (f : Fin m → E → ℝ) (lam : Fin m → ℝ) :
    restrictedDualFunc Q d x0 D f0 f lam =
      sInf ((fun x ↦ f0 x + ∑ i : Fin m, lam i * f i x) '' restrictedFeasible Q d x0 D) := by rfl

/-- Strict `ε`-feasibility of productive test iterates: for every `k ∈ unboundedActiveObjSet`
and every constraint `i`, the test point `y k` satisfies `f i (y k) < ε`. -/
theorem IsMethodSGM5Traj.constraint_lt_of_mem_activeObjSet {m : ℕ} {Q : Set E} {d : E → ℝ}
    {f : Fin m → E → ℝ} {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E}
    {γ : ℕ → ℝ} {D0 ε : ℝ} {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a) {N k : ℕ}
    (hk : k ∈ unboundedActiveObjSet i_seq N) (i : Fin m) :
    f i (y k) < ε := by
  rw [mem_unboundedActiveObjSet_iff] at hk
  rcases htraj.switch_or k with ⟨j, _, hj⟩ | ⟨hlt, _⟩
  · simp [hk.2] at hj
  · exact hlt i

/-- Non-strict `ε`-feasibility `f i (y k) ≤ ε` for every productive index
`k ∈ unboundedActiveObjSet i_seq N`. -/
theorem IsMethodSGM5Traj.constraint_le_of_mem_activeObjSet {m : ℕ} {Q : Set E} {d : E → ℝ}
    {f : Fin m → E → ℝ} {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E}
    {γ : ℕ → ℝ} {D0 ε : ℝ} {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a) {N k : ℕ}
    (hk : k ∈ unboundedActiveObjSet i_seq N) (i : Fin m) :
    f i (y k) ≤ ε :=
  (htraj.constraint_lt_of_mem_activeObjSet hk i).le

/-- Fundamental primal-dual inequality along an `IsMethodSGM5Traj` trajectory against any
reference point `z ∈ Q`. -/
theorem IsMethodSGM5Traj.unbounded_main_ineq {m : ℕ} {Q : Set E} {d : E → ℝ} {f0 : E → ℝ}
    {f : Fin m → E → ℝ} {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E}
    {γ : ℕ → ℝ} {D0 ε : ℝ} {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a)
    (hd : ConvexOn ℝ Q d) (hbconv : IsFirstArgBregmanConvex Q d)
    (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hf0_sub : ∀ u ∈ Q, IsSubgradOn Q f0 (df0 u) u)
    (hf_sub : ∀ (i : Fin m) (u : E), u ∈ Q → IsSubgradOn Q (f i) (df i u) u)
    (hγ : IsIncreasingNonnegSeq γ) (hD0 : 0 ≤ D0) (N : ℕ) {z : E} (hz : z ∈ Q) :
    unboundedAccumWeight i_seq a none N * (bestTestObjVal f0 y i_seq N - f0 z - ε) +
        ε * (∑ k ∈ Finset.range N, a k) -
        ∑ i : Fin m, unboundedAccumWeight i_seq a (some i) N * f i z ≤
      γ N * (nesterovBregman d (x 0) z + D0) := by
  have hbreg_nn : 0 ≤ γ N * nesterovBregman d (x N) z :=
    mul_nonneg (hγ.nonneg N)
      (nesterovBregman_nonneg hd (htraj.x_mem N) hz (hdiff _ (htraj.x_mem N)))
  have hsum := htraj.bregman_sum_le hd hbconv hdiff hγ hD0 N hz
  let g : ℕ → ℝ := fun k ↦ a k * (activeSubgrad df0 df (i_seq k) (y k)) (y k - z)
  have hpart : ∑ k ∈ Finset.range N, g k =
      (∑ k ∈ unboundedActiveObjSet i_seq N, g k) +
        ∑ i : Fin m, ∑ k ∈ unboundedActiveConstSet i_seq i N, g k := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.range N) (t := (Finset.univ : Finset (Option (Fin m))))
      (g := i_seq) (f := g) (fun _ _ ↦ Finset.mem_univ _)
    rw [← hfib, Fintype.sum_option]
    rfl
  have hS0 : unboundedAccumWeight i_seq a none N * (bestTestObjVal f0 y i_seq N - f0 z) ≤
      ∑ k ∈ unboundedActiveObjSet i_seq N, g k := by
    rw [unboundedAccumWeight_none, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pair := mem_unboundedActiveObjSet_iff.mp hk
    have hyk_mem := htraj.y_mem hd.1 hγ k
    have hsub := (isSubgradOn_iff.mp (hf0_sub (y k) hyk_mem)) z hz
    have hflip : df0 (y k) (z - y k) = -df0 (y k) (y k - z) := by rw [← map_neg, neg_sub]
    have hf_le := bestTestObjVal_le_of_mem f0 y i_seq hk
    have ha_nn := htraj.a_nonneg k
    dsimp only [g]
    rw [hk_pair.2, activeSubgrad_none]
    exact mul_le_mul_of_nonneg_left (by linarith) ha_nn
  have hSi : ∑ i : Fin m, unboundedAccumWeight i_seq a (some i) N * (ε - f i z) ≤
      ∑ i : Fin m, ∑ k ∈ unboundedActiveConstSet i_seq i N, g k := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [unboundedAccumWeight_some, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pair := mem_unboundedActiveConstSet_iff.mp hk
    have hyk_mem := htraj.y_mem hd.1 hγ k
    have hsub := (isSubgradOn_iff.mp (hf_sub i (y k) hyk_mem)) z hz
    have hflip : df i (y k) (z - y k) = -df i (y k) (y k - z) := by rw [← map_neg, neg_sub]
    have hfeas : ε ≤ f i (y k) := by
      rcases htraj.switch_or k with ⟨j, hεj, hj⟩ | ⟨_, hnone⟩
      · rw [hk_pair.2] at hj; cases hj; exact hεj
      · simp [hk_pair.2] at hnone
    have ha_nn := htraj.a_nonneg k
    dsimp only [g]
    rw [hk_pair.2, activeSubgrad_some]
    exact mul_le_mul_of_nonneg_left (by linarith) ha_nn
  have hwt := unboundedAccumWeight_none_add_sum_some i_seq a N
  have hrew : unboundedAccumWeight i_seq a none N * (bestTestObjVal f0 y i_seq N - f0 z - ε) +
      ε * (∑ k ∈ Finset.range N, a k) -
      ∑ i : Fin m, unboundedAccumWeight i_seq a (some i) N * f i z =
      unboundedAccumWeight i_seq a none N * (bestTestObjVal f0 y i_seq N - f0 z) +
        ∑ i : Fin m, unboundedAccumWeight i_seq a (some i) N * (ε - f i z) := by
    rw [← hwt]
    have hexp : ∑ i : Fin m, unboundedAccumWeight i_seq a (some i) N * (ε - f i z) =
        ε * (∑ i : Fin m, unboundedAccumWeight i_seq a (some i) N) -
          ∑ i : Fin m, unboundedAccumWeight i_seq a (some i) N * f i z := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp]; ring
  change _ ≤ _
  linarith

/-- Cumulative step-weight lower bound: when `‖g k‖ ≤ M` (`0 < M`) for all `k < N` and `d` is
`1`-strongly convex on `Q`, `(1 / M) * √(2 * D0) * γ N * sigmaGrowth γ N ≤ ∑ k < N, a k`. -/
theorem sum_step_weight_ge_sigmaGrowth {Q : Set E} {d : E → ℝ} {γ : ℕ → ℝ} {D0 M : ℝ}
    {y : ℕ → E} {g : ℕ → StrongDual ℝ E} {a : ℕ → ℝ} (N : ℕ)
    (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hγ : IsIncreasingNonnegSeq γ) (hD0 : 0 ≤ D0) (hM : 0 < M)
    (hstep : ∀ k < N,
      y k ∈ Q ∧ 0 ≤ a k ∧
      (∃ u ∈ Q, IsMinOn (bregmanProxObj d ((a k / γ (k + 1)) • g k) 1 (y k)) Q u) ∧
      dualStepVal Q d (g k) (y k) (a k / γ (k + 1)) = (1 - γ k / γ (k + 1)) * D0 ∧
      ‖g k‖ ≤ M) :
    (1 / M) * Real.sqrt (2 * D0) * γ N * sigmaGrowth γ N ≤ ∑ k ∈ Finset.range N, a k := by
  cases N with
  | zero => simp [sigmaGrowth_zero]
  | succ n =>
      have hγN_pos := hγ.pos_of_one_le (Nat.succ_pos n)
      have hsum_term : ∀ k ∈ Finset.range (n + 1),
          (1 / M) * Real.sqrt (2 * D0) * Real.sqrt (γ (k + 1) * (γ (k + 1) - γ k)) ≤ a k := by
        intro k hk
        obtain ⟨hyk, hak, hexk, hvalk, hnormk⟩ := hstep k (Finset.mem_range.mp hk)
        have hγ1_pos := hγ.succ_pos k
        have hlow := sqrt_two_mul_le_mul_norm hd hyk (hdiff _ hyk) hexk
          (div_nonneg hak hγ1_pos.le) hvalk
        have hmul := mul_le_mul_of_nonneg_left hlow hγ1_pos.le
        have hrhs : γ (k + 1) * (a k / γ (k + 1) * ‖g k‖) ≤ M * a k := by
          have hc : γ (k + 1) * (a k / γ (k + 1) * ‖g k‖) = a k * ‖g k‖ := by
            field_simp [hγ1_pos.ne']
          rw [hc, mul_comm M (a k)]
          exact mul_le_mul_of_nonneg_left hnormk hak
        have hlhs : γ (k + 1) * Real.sqrt (2 * ((1 - γ k / γ (k + 1)) * D0)) =
            Real.sqrt (2 * D0) * Real.sqrt (γ (k + 1) * (γ (k + 1) - γ k)) := by
          have hsub_nn := (hγ.sub_pos k).le
          have hprod_nn : 0 ≤ (2 * D0) * (γ (k + 1) * (γ (k + 1) - γ k)) := by positivity
          have hquot : 2 * ((1 - γ k / γ (k + 1)) * D0) =
              ((2 * D0) * (γ (k + 1) * (γ (k + 1) - γ k))) / γ (k + 1) ^ 2 := by
            field_simp [hγ1_pos.ne']
          rw [hquot, Real.sqrt_div hprod_nn, Real.sqrt_sq hγ1_pos.le,
            mul_div_cancel₀ _ hγ1_pos.ne', Real.sqrt_mul (by positivity)]
        have hMa :
            Real.sqrt (2 * D0) * Real.sqrt (γ (k + 1) * (γ (k + 1) - γ k)) ≤ M * a k := by
          linarith
        have hdiv : (1 / M) * Real.sqrt (2 * D0) * Real.sqrt (γ (k + 1) * (γ (k + 1) - γ k)) =
            (Real.sqrt (2 * D0) * Real.sqrt (γ (k + 1) * (γ (k + 1) - γ k))) / M := by ring
        rw [hdiv]
        exact (div_le_iff₀' hM).mpr hMa
      have hsum := Finset.sum_le_sum hsum_term
      rw [← Finset.mul_sum] at hsum
      have hrew : (1 / M) * Real.sqrt (2 * D0) * γ (n + 1) * sigmaGrowth γ (n + 1) =
          (1 / M) * Real.sqrt (2 * D0) *
            ∑ k ∈ Finset.range (n + 1), Real.sqrt (γ (k + 1) * (γ (k + 1) - γ k)) := by
        rw [sigmaGrowth_def]
        field_simp [hγN_pos.ne']
      linarith

/-- Nonemptiness of the productive index set and strict positivity of the productive accumulated
weight once `sigmaGrowth γ N` exceeds `((ρ0 + D0) / √(2 * D0)) * (M / ε)` for some feasible point
`yFeas ∈ Q` with `nesterovBregman d (x 0) yFeas ≤ ρ0`. -/
theorem unboundedActiveObjSet_nonempty_and_pos {m : ℕ} {Q : Set E} {d : E → ℝ}
    {f : Fin m → E → ℝ} {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E}
    {γ : ℕ → ℝ} {D0 ε M ρ0 : ℝ} {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    {N : ℕ} {yFeas : E}
    (hd : StrongConvexOn Q 1 d) (hbconv : IsFirstArgBregmanConvex Q d)
    (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hf_sub : ∀ (i : Fin m) (u : E), u ∈ Q → IsSubgradOn Q (f i) (df i u) u)
    (hdf_bound : ∀ (i : Fin m) (k : ℕ), k < N → ‖df i (y k)‖ ≤ M)
    (hγ : IsIncreasingNonnegSeq γ) (hD0 : 0 < D0) (hε : 0 < ε) (hM : 0 < M)
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a)
    (hyFeas_mem : yFeas ∈ Q) (hyFeas_feas : ∀ i : Fin m, f i yFeas ≤ 0)
    (hρ0 : nesterovBregman d (x 0) yFeas ≤ ρ0)
    (hSigma : ((ρ0 + D0) / Real.sqrt (2 * D0)) * (M / ε) < sigmaGrowth γ N) :
    (unboundedActiveObjSet i_seq N).Nonempty ∧ 0 < unboundedAccumWeight i_seq a none N := by
  have hd_conv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  have hρ0_nn : 0 ≤ ρ0 :=
    (nesterovBregman_nonneg hd_conv htraj.x_zero_mem hyFeas_mem
      (hdiff _ htraj.x_zero_mem)).trans hρ0
  have hSigma_pos : 0 < sigmaGrowth γ N :=
    lt_of_le_of_lt (by positivity) hSigma
  have hN1 : 1 ≤ N := by
    by_contra! hN0
    interval_cases N
    simp [sigmaGrowth_zero] at hSigma_pos
  have hγN_pos := hγ.pos_of_one_le hN1
  have hne : (unboundedActiveObjSet i_seq N).Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hsome : ∀ k < N, ∃ i : Fin m, ε ≤ f i (y k) ∧ i_seq k = some i := by
      intro k hk
      rcases htraj.switch_or k with hex | ⟨_, hnone⟩
      · exact hex
      · exfalso
        have hmem : k ∈ unboundedActiveObjSet i_seq N :=
          mem_unboundedActiveObjSet_iff.mpr ⟨hk, hnone⟩
        simp [hEmpty] at hmem
    have hsig := sum_step_weight_ge_sigmaGrowth
      (g := fun k ↦ activeSubgrad df0 df (i_seq k) (y k)) N hd hdiff hγ hD0.le hM
      fun k hk ↦ by
        obtain ⟨i, -, hi⟩ := hsome k hk
        refine ⟨htraj.y_mem hd_conv.1 hγ k, htraj.a_nonneg k, htraj.exists_isMinOn k,
          htraj.dualStepVal_eq k, ?_⟩
        rw [hi, activeSubgrad_some]
        exact hdf_bound i k hk
    have hbreg := htraj.bregman_sum_le hd_conv hbconv hdiff hγ hD0.le N hyFeas_mem
    have hbreg_xN : 0 ≤ γ N * nesterovBregman d (x N) yFeas :=
      mul_nonneg (hγ.nonneg N)
        (nesterovBregman_nonneg hd_conv (htraj.x_mem N) hyFeas_mem (hdiff _ (htraj.x_mem N)))
    have hlow_sum : ε * (∑ k ∈ Finset.range N, a k) ≤
        ∑ k ∈ Finset.range N, a k * (activeSubgrad df0 df (i_seq k) (y k)) (y k - yFeas) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨i, hεi, hi⟩ := hsome k (Finset.mem_range.mp hk)
      have hsub := (isSubgradOn_iff.mp (hf_sub i (y k) (htraj.y_mem hd_conv.1 hγ k)))
        yFeas hyFeas_mem
      have hflip : df i (y k) (yFeas - y k) = -df i (y k) (y k - yFeas) := by
        rw [← map_neg, neg_sub]
      have hfi := hyFeas_feas i
      rw [hi, activeSubgrad_some, mul_comm ε (a k)]
      exact mul_le_mul_of_nonneg_left (by linarith) (htraj.a_nonneg k)
    have hcomb1 : ε * ((1 / M) * Real.sqrt (2 * D0) * γ N * sigmaGrowth γ N) ≤
        γ N * (ρ0 + D0) := by
      calc
        ε * ((1 / M) * Real.sqrt (2 * D0) * γ N * sigmaGrowth γ N)
            ≤ ε * ∑ k ∈ Finset.range N, a k := mul_le_mul_of_nonneg_left hsig hε.le
        _ ≤ γ N * (nesterovBregman d (x 0) yFeas + D0) := by linarith
        _ ≤ γ N * (ρ0 + D0) := mul_le_mul_of_nonneg_left (by linarith) hγN_pos.le
    have hrt_pos : 0 < Real.sqrt (2 * D0) := by positivity
    have hcomb2 : (ρ0 + D0) * M < ε * (Real.sqrt (2 * D0) * sigmaGrowth γ N) := by
      have hm1 := mul_lt_mul_of_pos_left hSigma (mul_pos hrt_pos hε)
      have heq : Real.sqrt (2 * D0) * ε * (((ρ0 + D0) / Real.sqrt (2 * D0)) * (M / ε)) =
          (ρ0 + D0) * M := by field_simp [hrt_pos.ne', hε.ne']
      linarith
    have hm2 := mul_lt_mul_of_pos_left hcomb2 (div_pos hγN_pos hM)
    have heq1 : γ N / M * ((ρ0 + D0) * M) = γ N * (ρ0 + D0) := by field_simp [hM.ne']
    have heq2 : γ N / M * (ε * (Real.sqrt (2 * D0) * sigmaGrowth γ N)) =
        ε * ((1 / M) * Real.sqrt (2 * D0) * γ N * sigmaGrowth γ N) := by ring
    linarith
  refine ⟨hne, ?_⟩
  obtain ⟨k₀, hk₀⟩ := hne
  have hyk₀ := htraj.y_mem hd_conv.1 hγ k₀
  have hc_pos : 0 < (1 - γ k₀ / γ (k₀ + 1)) * D0 := mul_pos (hγ.one_sub_div_pos k₀) hD0
  have hlam_pos := pos_of_dualStepVal_eq_pos hd hyk₀ (hdiff _ hyk₀)
    (div_nonneg (htraj.a_nonneg k₀) (hγ.succ_pos k₀).le) hc_pos (htraj.dualStepVal_eq k₀)
  have hak₀_pos : 0 < a k₀ := by
    have := mul_pos hlam_pos (hγ.succ_pos k₀)
    rwa [div_mul_cancel₀ _ (hγ.succ_pos k₀).ne'] at this
  rw [unboundedAccumWeight_none]
  exact Finset.sum_pos' (fun k _ ↦ htraj.a_nonneg k) ⟨k₀, hk₀, hak₀_pos⟩

/-- Primal-dual duality-gap bound on possibly unbounded domains: if `xStar ∈ Q` is feasible with
`nesterovBregman d (x 0) xStar ≤ D`, objective and constraint subgradient norms at `y k` (`k < N`)
are bounded by `M`, and `((D + D0) / √(2 * D0)) * (M / ε) < sigmaGrowth γ N`, then
`bestTestObjVal - f0 xStar ≤ bestTestObjVal - restrictedDualFunc ≤ ε`. -/
theorem bestTestObjVal_sub_restrictedDualFunc_le {m : ℕ} {Q : Set E} {d : E → ℝ} {f0 : E → ℝ}
    {f : Fin m → E → ℝ} {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E}
    {γ : ℕ → ℝ} {D0 ε M D : ℝ} {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    {N : ℕ} {xStar : E}
    (hd : StrongConvexOn Q 1 d) (hbconv : IsFirstArgBregmanConvex Q d)
    (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hf0_sub : ∀ u ∈ Q, IsSubgradOn Q f0 (df0 u) u)
    (hf_sub : ∀ (i : Fin m) (u : E), u ∈ Q → IsSubgradOn Q (f i) (df i u) u)
    (hdf0_bound : ∀ k < N, ‖df0 (y k)‖ ≤ M)
    (hdf_bound : ∀ (i : Fin m) (k : ℕ), k < N → ‖df i (y k)‖ ≤ M)
    (hγ : IsIncreasingNonnegSeq γ) (hD0 : 0 < D0) (hε : 0 < ε) (hM : 0 < M)
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a)
    (hxStar_mem : xStar ∈ Q) (hxStar_feas : ∀ i : Fin m, f i xStar ≤ 0)
    (hD : nesterovBregman d (x 0) xStar ≤ D)
    (hSigma : ((D + D0) / Real.sqrt (2 * D0)) * (M / ε) < sigmaGrowth γ N) :
    bestTestObjVal f0 y i_seq N - f0 xStar ≤
        bestTestObjVal f0 y i_seq N -
          restrictedDualFunc Q d (x 0) D f0 f (unboundedApproxDual i_seq a N) ∧
      bestTestObjVal f0 y i_seq N -
          restrictedDualFunc Q d (x 0) D f0 f (unboundedApproxDual i_seq a N) ≤ ε := by
  have hd_conv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  obtain ⟨hS0_ne, hσ0_pos⟩ := unboundedActiveObjSet_nonempty_and_pos hd hbconv hdiff hf_sub
    hdf_bound hγ hD0 hε hM htraj hxStar_mem hxStar_feas hD hSigma
  obtain ⟨k₀, hk₀⟩ := hS0_ne
  have hN1 : 1 ≤ N := Nat.one_le_of_lt (mem_unboundedActiveObjSet_iff.mp hk₀).1
  have hγN_pos := hγ.pos_of_one_le hN1
  have hsig := sum_step_weight_ge_sigmaGrowth
    (g := fun k ↦ activeSubgrad df0 df (i_seq k) (y k)) N hd hdiff hγ hD0.le hM
    fun k hk ↦ by
      refine ⟨htraj.y_mem hd_conv.1 hγ k, htraj.a_nonneg k, htraj.exists_isMinOn k,
        htraj.dualStepVal_eq k, ?_⟩
      cases hi : i_seq k with
      | none => simp [activeSubgrad_none, hdf0_bound k hk]
      | some i => simp [activeSubgrad_some, hdf_bound i k hk]
  have hrt_pos : 0 < Real.sqrt (2 * D0) := by positivity
  have hε_sum_gt : γ N * (D + D0) < ε * ∑ k ∈ Finset.range N, a k := by
    have hm1 := mul_lt_mul_of_pos_left hSigma (mul_pos hrt_pos hε)
    have heq : Real.sqrt (2 * D0) * ε * (((D + D0) / Real.sqrt (2 * D0)) * (M / ε)) =
        (D + D0) * M := by field_simp [hrt_pos.ne', hε.ne']
    have hm2 := mul_lt_mul_of_pos_left (by linarith : (D + D0) * M <
      ε * (Real.sqrt (2 * D0) * sigmaGrowth γ N)) (div_pos hγN_pos hM)
    have heq1 : γ N / M * ((D + D0) * M) = γ N * (D + D0) := by field_simp [hM.ne']
    have heq2 : γ N / M * (ε * (Real.sqrt (2 * D0) * sigmaGrowth γ N)) =
        ε * ((1 / M) * Real.sqrt (2 * D0) * γ N * sigmaGrowth γ N) := by ring
    have hsig_mul := mul_le_mul_of_nonneg_left hsig hε.le
    linarith
  let lam := unboundedApproxDual i_seq a N
  let S : Set ℝ :=
    (fun z ↦ f0 z + ∑ i : Fin m, lam i * f i z) '' restrictedFeasible Q d (x 0) D
  have hlow_all : ∀ r ∈ S, bestTestObjVal f0 y i_seq N - ε ≤ r := by
    rintro _ ⟨z, hz_QD, rfl⟩
    rw [mem_restrictedFeasible_iff] at hz_QD
    have hmain := htraj.unbounded_main_ineq hd_conv hbconv hdiff hf0_sub hf_sub hγ hD0.le N
      hz_QD.1
    have hrhs_le : γ N * (nesterovBregman d (x 0) z + D0) ≤ γ N * (D + D0) :=
      mul_le_mul_of_nonneg_left (by linarith [hz_QD.2]) hγN_pos.le
    have hσ_rel : ∑ i : Fin m, unboundedAccumWeight i_seq a (some i) N * f i z =
        unboundedAccumWeight i_seq a none N * ∑ i : Fin m, lam i * f i z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [lam]
      rw [unboundedApproxDual_apply]
      field_simp [hσ0_pos.ne']
    have hneg : unboundedAccumWeight i_seq a none N *
        (bestTestObjVal f0 y i_seq N - (f0 z + ∑ i : Fin m, lam i * f i z) - ε) < 0 := by
      have hlin : unboundedAccumWeight i_seq a none N *
          (bestTestObjVal f0 y i_seq N - (f0 z + ∑ i : Fin m, lam i * f i z) - ε) =
          unboundedAccumWeight i_seq a none N * (bestTestObjVal f0 y i_seq N - f0 z - ε) -
            ∑ i : Fin m, unboundedAccumWeight i_seq a (some i) N * f i z := by
        rw [hσ_rel]; ring
      linarith
    have hlt := neg_of_mul_neg_right hneg hσ0_pos.le
    linarith
  have hxStar_QD : xStar ∈ restrictedFeasible Q d (x 0) D :=
    mem_restrictedFeasible_iff.mpr ⟨hxStar_mem, hD⟩
  have hS_ne : S.Nonempty := ⟨_, ⟨xStar, hxStar_QD, rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨bestTestObjVal f0 y i_seq N - ε, hlow_all⟩
  have hphi_ge : bestTestObjVal f0 y i_seq N - ε ≤ restrictedDualFunc Q d (x 0) D f0 f lam := by
    rw [restrictedDualFunc_apply]
    exact le_csInf hS_ne hlow_all
  have hlam_nn : ∀ i : Fin m, 0 ≤ lam i := fun i ↦ by
    dsimp only [lam]
    rw [unboundedApproxDual_apply, unboundedAccumWeight_some]
    exact div_nonneg (Finset.sum_nonneg fun k _ ↦ htraj.a_nonneg k) hσ0_pos.le
  have hphi_le : restrictedDualFunc Q d (x 0) D f0 f lam ≤ f0 xStar := by
    have hcs : restrictedDualFunc Q d (x 0) D f0 f lam ≤
        f0 xStar + ∑ i : Fin m, lam i * f i xStar := by
      rw [restrictedDualFunc_apply]
      exact csInf_le hS_bdd ⟨xStar, hxStar_QD, rfl⟩
    have hsum_np : ∑ i : Fin m, lam i * f i xStar ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nn i) (hxStar_feas i)
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Optimal-value corollary of the primal-dual gap bound stated directly against the constrained
optimal value `sInf (f0 '' {u ∈ Q | ∀ i, f i u ≤ 0})` when `xStar` is an optimal feasible
solution. -/
theorem bestTestObjVal_sub_sInf_feasible_le {m : ℕ} {Q : Set E} {d : E → ℝ} {f0 : E → ℝ}
    {f : Fin m → E → ℝ} {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E}
    {γ : ℕ → ℝ} {D0 ε M D : ℝ} {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    {N : ℕ} {xStar : E}
    (hd : StrongConvexOn Q 1 d) (hbconv : IsFirstArgBregmanConvex Q d)
    (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hf0_sub : ∀ u ∈ Q, IsSubgradOn Q f0 (df0 u) u)
    (hf_sub : ∀ (i : Fin m) (u : E), u ∈ Q → IsSubgradOn Q (f i) (df i u) u)
    (hdf0_bound : ∀ u ∈ Q, ‖df0 u‖ ≤ M)
    (hdf_bound : ∀ (i : Fin m) (u : E), u ∈ Q → ‖df i u‖ ≤ M)
    (hγ : IsIncreasingNonnegSeq γ) (hD0 : 0 < D0) (hε : 0 < ε) (hM : 0 < M)
    (htraj : IsMethodSGM5Traj Q d f df0 df γ D0 ε x y i_seq a)
    (hxStar_mem : xStar ∈ Q) (hxStar_feas : ∀ i : Fin m, f i xStar ≤ 0)
    (hxStar_opt : IsMinOn f0 {u ∈ Q | ∀ i : Fin m, f i u ≤ 0} xStar)
    (hD : nesterovBregman d (x 0) xStar ≤ D)
    (hSigma : ((D + D0) / Real.sqrt (2 * D0)) * (M / ε) < sigmaGrowth γ N) :
    bestTestObjVal f0 y i_seq N - sInf (f0 '' {u ∈ Q | ∀ i : Fin m, f i u ≤ 0}) ≤
        bestTestObjVal f0 y i_seq N -
          restrictedDualFunc Q d (x 0) D f0 f (unboundedApproxDual i_seq a N) ∧
      bestTestObjVal f0 y i_seq N -
          restrictedDualFunc Q d (x 0) D f0 f (unboundedApproxDual i_seq a N) ≤ ε := by
  have hd_conv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  have hleast : IsLeast (f0 '' {u ∈ Q | ∀ i : Fin m, f i u ≤ 0}) (f0 xStar) :=
    ⟨⟨xStar, ⟨hxStar_mem, hxStar_feas⟩, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hxStar_opt hu⟩
  rw [hleast.csInf_eq]
  exact bestTestObjVal_sub_restrictedDualFunc_le hd hbconv hdiff hf0_sub hf_sub
    (fun k _ ↦ hdf0_bound _ (htraj.y_mem hd_conv.1 hγ k))
    (fun i k _ ↦ hdf_bound i _ (htraj.y_mem hd_conv.1 hγ k))
    hγ hD0 hε hM htraj hxStar_mem hxStar_feas hD hSigma

end MainConvergence

/-! ### Square-Root Schedule `(9.15)`–`(9.16)` and Unconstrained Specialization `(9.17)` -/

section SqrtScheduleAndUnconstrained

/-- Square-root scaling schedule `γ k = √k`. -/
noncomputable def sqrtGammaSeq (k : ℕ) : ℝ := Real.sqrt (k : ℝ)

/-- Unapplied definitional equality for `sqrtGammaSeq`. -/
theorem sqrtGammaSeq_def : sqrtGammaSeq = fun k : ℕ ↦ Real.sqrt (k : ℝ) := by rfl

/-- Pointwise evaluation of `sqrtGammaSeq`. -/
theorem sqrtGammaSeq_apply (k : ℕ) : sqrtGammaSeq k = Real.sqrt (k : ℝ) := by rfl

/-- Evaluation of `sqrtGammaSeq` at `0`. -/
@[simp, grind =]
theorem sqrtGammaSeq_zero : sqrtGammaSeq 0 = 0 := by simp [sqrtGammaSeq_apply]

/-- Evaluation of `sqrtGammaSeq` at `1`. -/
@[simp, grind =]
theorem sqrtGammaSeq_one : sqrtGammaSeq 1 = 1 := by simp [sqrtGammaSeq_apply]

/-- The square-root scaling schedule `sqrtGammaSeq` satisfies `IsIncreasingNonnegSeq`. -/
theorem isIncreasingNonnegSeq_sqrtGammaSeq : IsIncreasingNonnegSeq sqrtGammaSeq :=
  isIncreasingNonnegSeq_iff.mpr fun k ↦
    ⟨Real.sqrt_nonneg _, Real.sqrt_lt_sqrt (Nat.cast_nonneg k) (by simp)⟩

/-- Conjugate rationalization identity
`sqrtGammaSeq (k + 1) * (sqrtGammaSeq (k + 1) - sqrtGammaSeq k) = √(k + 1) / (√(k + 1) + √k)`. -/
theorem sqrtGammaSeq_mul_sub_eq (k : ℕ) :
    sqrtGammaSeq (k + 1) * (sqrtGammaSeq (k + 1) - sqrtGammaSeq k) =
      Real.sqrt ((k : ℝ) + 1) / (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) := by
  rw [sqrtGammaSeq_apply, sqrtGammaSeq_apply, Nat.cast_add, Nat.cast_one]
  have hden_pos : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _)
  rw [eq_div_iff hden_pos.ne']
  have hdiff : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
      (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
    calc
      (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ))
          = Real.sqrt ((k : ℝ) + 1) ^ 2 - Real.sqrt (k : ℝ) ^ 2 := by ring
      _ = ((k : ℝ) + 1) - (k : ℝ) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg k)]
      _ = 1 := by ring
  calc
    Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
        (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ))
        = Real.sqrt ((k : ℝ) + 1) * ((Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
            (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ))) := by ring
    _ = Real.sqrt ((k : ℝ) + 1) := by rw [hdiff, mul_one]

/-- Uniform two-sided bounds `1 / 2 ≤ γ (k + 1) * (γ (k + 1) - γ k) ≤ 1` for `sqrtGammaSeq`. -/
theorem sqrtGammaSeq_mul_sub_mem_Icc (k : ℕ) :
    sqrtGammaSeq (k + 1) * (sqrtGammaSeq (k + 1) - sqrtGammaSeq k) ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  rw [sqrtGammaSeq_mul_sub_eq]
  have h1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h0 : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hden_pos : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) := by positivity
  refine ⟨(div_le_div_iff₀ zero_lt_two hden_pos).mpr (by linarith),
    (div_le_one hden_pos).mpr (by linarith)⟩

/-- Square-root growth lower bound `√(N / 2) ≤ sigmaGrowth sqrtGammaSeq N` for every `1 ≤ N`. -/
theorem sigmaGrowth_sqrtGammaSeq_ge {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt ((N : ℝ) / 2) ≤ sigmaGrowth sqrtGammaSeq N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : (N : ℝ) * Real.sqrt (1 / 2 : ℝ) ≤
      ∑ k ∈ Finset.range N,
        Real.sqrt (sqrtGammaSeq (k + 1) * (sqrtGammaSeq (k + 1) - sqrtGammaSeq k)) := by
    calc
      (N : ℝ) * Real.sqrt (1 / 2 : ℝ) =
          ∑ _k ∈ Finset.range N, Real.sqrt (1 / 2 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N,
          Real.sqrt (sqrtGammaSeq (k + 1) * (sqrtGammaSeq (k + 1) - sqrtGammaSeq k)) :=
        Finset.sum_le_sum fun k _ ↦ Real.sqrt_le_sqrt (sqrtGammaSeq_mul_sub_mem_Icc k).1
  rw [sigmaGrowth_def, sqrtGammaSeq_apply]
  have hrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hlhs : Real.sqrt ((N : ℝ) / 2) =
      (1 / Real.sqrt (N : ℝ)) * ((N : ℝ) * Real.sqrt (1 / 2 : ℝ)) := by
    calc
      Real.sqrt ((N : ℝ) / 2)
          = Real.sqrt (N : ℝ) * Real.sqrt (1 / 2 : ℝ) := by
            rw [show (N : ℝ) / 2 = (N : ℝ) * (1 / 2 : ℝ) by ring, Real.sqrt_mul hN_pos.le]
      _ = ((1 / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) *
            (Real.sqrt (N : ℝ) * Real.sqrt (1 / 2 : ℝ)) := by
            rw [one_div_mul_cancel hrtN_pos.ne', one_mul]
      _ = (1 / Real.sqrt (N : ℝ)) *
            ((Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * Real.sqrt (1 / 2 : ℝ)) := by ring
      _ = (1 / Real.sqrt (N : ℝ)) * ((N : ℝ) * Real.sqrt (1 / 2 : ℝ)) := by
            rw [Real.mul_self_sqrt hN_pos.le]
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma one_sub_sqrt_div_succ_eq (k : ℕ) :
    1 - Real.sqrt ((k : ℝ) / ((k : ℝ) + 1)) =
      (sqrtGammaSeq (k + 1) * (sqrtGammaSeq (k + 1) - sqrtGammaSeq k)) / ((k : ℝ) + 1) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1_pos
  rw [Real.sqrt_div (Nat.cast_nonneg k), sqrtGammaSeq_apply, sqrtGammaSeq_apply,
    Nat.cast_add, Nat.cast_one, eq_comm, div_eq_iff hk1_pos.ne']
  calc
    Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))
        = Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) -
            Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1) := by ring
    _ = (Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) -
            (Real.sqrt (k : ℝ) / Real.sqrt ((k : ℝ) + 1)) *
              (Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hrt_pos.ne']
    _ = (1 - Real.sqrt (k : ℝ) / Real.sqrt ((k : ℝ) + 1)) * ((k : ℝ) + 1) := by
          rw [Real.mul_self_sqrt hk1_pos.le]; ring

/-- Two-sided step-factor comparison for `0 ≤ D0` and `k : ℕ`:
`√(D0 / (k + 1)) ≤ √(2 * (1 - √(k / (k + 1))) * D0) ≤ √(2 * D0 / (k + 1))`. -/
theorem sqrt_step_factor_bounds {D0 : ℝ} (hD0 : 0 ≤ D0) (k : ℕ) :
    Real.sqrt (D0 / ((k : ℝ) + 1)) ≤
        Real.sqrt (2 * (1 - Real.sqrt ((k : ℝ) / ((k : ℝ) + 1))) * D0) ∧
      Real.sqrt (2 * (1 - Real.sqrt ((k : ℝ) / ((k : ℝ) + 1))) * D0) ≤
        Real.sqrt (2 * D0 / ((k : ℝ) + 1)) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbnd := sqrtGammaSeq_mul_sub_mem_Icc k
  rw [one_sub_sqrt_div_succ_eq k]
  refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
  · have hm := mul_le_mul_of_nonneg_right hbnd.1
      (div_nonneg (mul_nonneg zero_le_two hD0) hk1_pos.le)
    linarith [show (1 / 2 : ℝ) * (2 * D0 / ((k : ℝ) + 1)) = D0 / ((k : ℝ) + 1) by ring,
      show 2 * (sqrtGammaSeq (k + 1) * (sqrtGammaSeq (k + 1) - sqrtGammaSeq k) / ((k : ℝ) + 1)) *
        D0 = (sqrtGammaSeq (k + 1) * (sqrtGammaSeq (k + 1) - sqrtGammaSeq k)) *
          (2 * D0 / ((k : ℝ) + 1)) by ring]
  · have hm := mul_le_mul_of_nonneg_right hbnd.2
      (div_nonneg (mul_nonneg zero_le_two hD0) hk1_pos.le)
    linarith [show 1 * (2 * D0 / ((k : ℝ) + 1)) = 2 * D0 / ((k : ℝ) + 1) by ring,
      show 2 * (sqrtGammaSeq (k + 1) * (sqrtGammaSeq (k + 1) - sqrtGammaSeq k) / ((k : ℝ) + 1)) *
        D0 = (sqrtGammaSeq (k + 1) * (sqrtGammaSeq (k + 1) - sqrtGammaSeq k)) *
          (2 * D0 / ((k : ℝ) + 1)) by ring]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closed-form solution of the unconstrained quadratic indirect step-size equation on `Set.univ`
with `d = B.quadProx` for any `IsIncreasingNonnegSeq γ`, `0 ≤ D0`, and nonzero functional `g`. -/
theorem dualStepVal_univ_quadProx_step_iff (B : SelfAdjointPosDefOp E) {g : StrongDual ℝ E}
    (y : E) {γ : ℕ → ℝ} {D0 a : ℝ} (hγ : IsIncreasingNonnegSeq γ) (hD0 : 0 ≤ D0) (hg : g ≠ 0)
    (ha : 0 ≤ a) (k : ℕ) :
    dualStepVal Set.univ B.quadProx g y (a / γ (k + 1)) = (1 - γ k / γ (k + 1)) * D0 ↔
      a = Real.sqrt (2 * γ (k + 1) * (γ (k + 1) - γ k) * D0) / B.dualNorm g := by
  have hγ1_pos := hγ.succ_pos k
  have hc_nn : 0 ≤ 2 * ((1 - γ k / γ (k + 1)) * D0) :=
    mul_nonneg zero_le_two (mul_nonneg (hγ.one_sub_div_pos k).le hD0)
  let h : ℝ := Real.sqrt (2 * ((1 - γ k / γ (k + 1)) * D0))
  have hh_sq : (1 / 2 : ℝ) * h ^ 2 = (1 - γ k / γ (k + 1)) * D0 := by
    dsimp only [h]; rw [Real.sq_sqrt hc_nn]; ring
  rw [← hh_sq, dualStepVal_univ_quadProx_eq_half_sq_iff B y hg (Real.sqrt_nonneg _)
    (div_nonneg ha hγ1_pos.le)]
  have hmul_rt : γ (k + 1) * h = Real.sqrt (2 * γ (k + 1) * (γ (k + 1) - γ k) * D0) := by
    calc
      γ (k + 1) * h = Real.sqrt (γ (k + 1) ^ 2) * h := by
        rw [Real.sqrt_sq hγ1_pos.le]
      _ = Real.sqrt (γ (k + 1) ^ 2 * (2 * ((1 - γ k / γ (k + 1)) * D0))) := by
        dsimp only [h]
        rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sqrt (2 * γ (k + 1) * (γ (k + 1) - γ k) * D0) := by
        congr 1
        have hne := hγ1_pos.ne'
        field_simp [hne]
  constructor
  · intro hdiv
    rw [(div_eq_iff hγ1_pos.ne').mp hdiv, div_mul_eq_mul_div, mul_comm h, hmul_rt]
  · rintro rfl
    rw [← hmul_rt, div_right_comm, mul_div_cancel_left₀ h hγ1_pos.ne']

/-- Exact closed-form specialization of `IsMethodSGM5Traj` to `Q = Set.univ`, `d = B.quadProx`,
and `γ = sqrtGammaSeq`: closed-form expressions for the step weight `a k` and primal iterate
`x (k + 1)` whenever the active subgradient is nonzero. -/
theorem sgm5_univ_quadProx_sqrtGammaSeq_step {m : ℕ} (B : SelfAdjointPosDefOp E)
    {f : Fin m → E → ℝ} {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E}
    {D0 ε : ℝ} {x y : ℕ → E} {i_seq : ℕ → Option (Fin m)} {a : ℕ → ℝ}
    (htraj : IsMethodSGM5Traj Set.univ B.quadProx f df0 df sqrtGammaSeq D0 ε x y i_seq a)
    (hD0 : 0 ≤ D0) {k : ℕ} (hg : activeSubgrad df0 df (i_seq k) (y k) ≠ 0) :
    let gk := activeSubgrad df0 df (i_seq k) (y k)
    a k =
        Real.sqrt (2 * sqrtGammaSeq (k + 1) * (sqrtGammaSeq (k + 1) - sqrtGammaSeq k) * D0) /
          B.dualNorm gk ∧
      x (k + 1) =
        y k -
          (Real.sqrt (2 * (1 - Real.sqrt ((k : ℝ) / ((k : ℝ) + 1))) * D0) / B.dualNorm gk) •
            B.equiv.symm gk := by
  let gk := activeSubgrad df0 df (i_seq k) (y k)
  have ha_eq := (dualStepVal_univ_quadProx_step_iff B (y k) isIncreasingNonnegSeq_sqrtGammaSeq hD0
    hg (htraj.a_nonneg k) k).mp (htraj.dualStepVal_eq k)
  refine ⟨ha_eq, ?_⟩
  rw [htraj.x_succ_eq k, dualStepPoint_univ_quadProx]
  have hlam : a k / sqrtGammaSeq (k + 1) =
      Real.sqrt (2 * (1 - Real.sqrt ((k : ℝ) / ((k : ℝ) + 1))) * D0) / B.dualNorm gk := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsq_g : sqrtGammaSeq (k + 1) ^ 2 = (k : ℝ) + 1 := by
      rw [sqrtGammaSeq_apply, Nat.cast_add, Nat.cast_one, Real.sq_sqrt hk1_pos.le]
    have hquot : 2 * (1 - Real.sqrt ((k : ℝ) / ((k : ℝ) + 1))) * D0 =
        (2 * sqrtGammaSeq (k + 1) * (sqrtGammaSeq (k + 1) - sqrtGammaSeq k) * D0) /
          sqrtGammaSeq (k + 1) ^ 2 := by
      rw [one_sub_sqrt_div_succ_eq k, hsq_g]
      ring
    have hnum_nn : 0 ≤ 2 * sqrtGammaSeq (k + 1) * (sqrtGammaSeq (k + 1) - sqrtGammaSeq k) * D0 :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (isIncreasingNonnegSeq_sqrtGammaSeq.succ_pos k).le)
        (isIncreasingNonnegSeq_sqrtGammaSeq.sub_pos k).le) hD0
    rw [hquot, Real.sqrt_div hnum_nn,
      Real.sqrt_sq (isIncreasingNonnegSeq_sqrtGammaSeq.succ_pos k).le, ha_eq, div_right_comm]
  rw [hlam]

end SqrtScheduleAndUnconstrained

/-! ### Algorithmic `B.quadProx` Trajectory Builder, Counterexamples, and 2D Unbounded Witness -/

section CounterexamplesAndWitness

private noncomputable def quadUnivY {E : Type*} [AddCommGroup E] [Module ℝ E]
    (γ : ℕ → ℝ) (x0 xk : E) (k : ℕ) : E :=
  (1 - γ k / γ (k + 1)) • x0 + (γ k / γ (k + 1)) • xk

private noncomputable def quadUnivIdx {E : Type*} {m : ℕ} (f : Fin m → E → ℝ) (ε : ℝ)
    (yk : E) : Option (Fin m) := by
  classical
  exact if h : ∃ i : Fin m, ε ≤ f i yk then some (Classical.choose h) else none

private noncomputable def quadUnivA {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (B : SelfAdjointPosDefOp E) (df0 : E → StrongDual ℝ E)
    (df : Fin m → E → StrongDual ℝ E) (γ : ℕ → ℝ) (D0 : ℝ) (idx : Option (Fin m)) (yk : E)
    (k : ℕ) : ℝ :=
  Real.sqrt (2 * γ (k + 1) * (γ (k + 1) - γ k) * D0) /
    B.dualNorm (activeSubgrad df0 df idx yk)

private noncomputable def quadUnivNext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (B : SelfAdjointPosDefOp E) (f : Fin m → E → ℝ) (df0 : E → StrongDual ℝ E)
    (df : Fin m → E → StrongDual ℝ E) (γ : ℕ → ℝ) (D0 ε : ℝ) (x0 xk : E) (k : ℕ) : E :=
  let yk := quadUnivY γ x0 xk k
  let idx := quadUnivIdx f ε yk
  let ak := quadUnivA B df0 df γ D0 idx yk k
  yk - (ak / γ (k + 1)) • B.equiv.symm (activeSubgrad df0 df idx yk)

private noncomputable def quadUnivX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (B : SelfAdjointPosDefOp E) (f : Fin m → E → ℝ) (df0 : E → StrongDual ℝ E)
    (df : Fin m → E → StrongDual ℝ E) (γ : ℕ → ℝ) (D0 ε : ℝ) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 => quadUnivNext B f df0 df γ D0 ε x0 (quadUnivX B f df0 df γ D0 ε x0 k) k

private lemma quadUnivIdx_eq_none {E : Type*} {m : ℕ} {f : Fin m → E → ℝ} {ε : ℝ} {yk : E}
    (h : ∀ i : Fin m, f i yk < ε) :
    quadUnivIdx f ε yk = none := by
  dsimp only [quadUnivIdx]
  split_ifs with hex
  · obtain ⟨i, hi⟩ := hex
    exact absurd hi (not_le.mpr (h i))
  · rfl

private lemma quadUnivIdx_eq_some_of_unique {E : Type*} {m : ℕ} {f : Fin m → E → ℝ} {ε : ℝ}
    {yk : E} {i₀ : Fin m} (hi₀ : ε ≤ f i₀ yk)
    (huniq : ∀ j : Fin m, ε ≤ f j yk → j = i₀) :
    quadUnivIdx f ε yk = some i₀ := by
  dsimp only [quadUnivIdx]
  split_ifs with hex
  · exact congrArg some (huniq _ (Classical.choose_spec hex))
  · exact absurd ⟨i₀, hi₀⟩ hex

private lemma isMethodSGM5Traj_quadUniv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (B : SelfAdjointPosDefOp E) (f : Fin m → E → ℝ) (df0 : E → StrongDual ℝ E)
    (df : Fin m → E → StrongDual ℝ E) (γ : ℕ → ℝ) (D0 ε : ℝ) (x0 : E)
    (hγ : IsIncreasingNonnegSeq γ) (hD0 : 0 ≤ D0)
    (hdf0_ne : ∀ u : E, df0 u ≠ 0) (hdf_ne : ∀ (i : Fin m) (u : E), df i u ≠ 0) :
    let x := quadUnivX B f df0 df γ D0 ε x0
    let y := fun k ↦ quadUnivY γ x0 (x k) k
    let i_seq := fun k ↦ quadUnivIdx f ε (y k)
    let a := fun k ↦ quadUnivA B df0 df γ D0 (i_seq k) (y k) k
    IsMethodSGM5Traj Set.univ B.quadProx f df0 df γ D0 ε x y i_seq a := by
  refine isMethodSGM5Traj_iff.mpr ⟨Set.mem_univ x0, fun k ↦ ?_⟩
  let x := quadUnivX B f df0 df γ D0 ε x0
  let yk := quadUnivY γ x0 (x k) k
  let idx := quadUnivIdx f ε yk
  let gk := activeSubgrad df0 df idx yk
  let ak := quadUnivA B df0 df γ D0 idx yk k
  have hgk_ne : gk ≠ 0 := by
    dsimp only [gk]
    cases idx with
    | none => rw [activeSubgrad_none]; exact hdf0_ne yk
    | some i => rw [activeSubgrad_some]; exact hdf_ne i yk
  have hak_nn : 0 ≤ ak := div_nonneg (Real.sqrt_nonneg _) (B.dualNorm_nonneg gk)
  refine ⟨rfl, ?_, hak_nn, ⟨yk - (ak / γ (k + 1)) • B.equiv.symm gk, Set.mem_univ _,
    isMinOn_bregmanProxObj_quadProx_univ B gk yk (ak / γ (k + 1))⟩, ?_, ?_⟩
  · dsimp only [idx, quadUnivIdx]
    split_ifs with hex
    · exact Or.inl ⟨Classical.choose hex, Classical.choose_spec hex, rfl⟩
    · push Not at hex
      exact Or.inr ⟨hex, rfl⟩
  · exact (dualStepVal_univ_quadProx_step_iff B yk hγ hD0 hgk_ne hak_nn k).mpr rfl
  · change yk - (ak / γ (k + 1)) • B.equiv.symm gk =
      dualStepPoint Set.univ B.quadProx gk yk (ak / γ (k + 1))
    rw [dualStepPoint_univ_quadProx]

private lemma isIncreasingNonnegSeq_natCast : IsIncreasingNonnegSeq (fun k : ℕ ↦ (k : ℝ)) :=
  isIncreasingNonnegSeq_iff.mpr fun k ↦ ⟨Nat.cast_nonneg k, by simp⟩

private lemma sigmaGrowth_natCast_three :
    sigmaGrowth (fun k : ℕ ↦ (k : ℝ)) 3 = (1 + Real.sqrt 2 + Real.sqrt 3) / 3 := by
  rw [sigmaGrowth_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  ring

private lemma real_quadProx_eq :
    (SelfAdjointPosDefOp.ofHilbert ℝ).quadProx = fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 := by
  ext x
  rw [SelfAdjointPosDefOp.ofHilbert_quadProx, Real.norm_eq_abs, sq_abs]

/-- Counterexample showing that evaluating objective and constraint values at the primal iterate
`x k` instead of the convex-combination test point `y k` over productive indices can violate both
`ε`-optimality and `ε`-feasibility even when all hypotheses of the unbounded-domain convergence
theorem hold. -/
theorem exists_th_Main4_xk_eval_counterexample :
    ∃ (f0 : ℝ → ℝ) (f : Fin 2 → ℝ → ℝ) (df0 : ℝ → StrongDual ℝ ℝ)
      (df : Fin 2 → ℝ → StrongDual ℝ ℝ) (x y : ℕ → ℝ) (i_seq : ℕ → Option (Fin 2)) (a : ℕ → ℝ),
      let d : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2
      let γ : ℕ → ℝ := fun k ↦ (k : ℝ)
      StrongConvexOn Set.univ 1 d ∧
      IsFirstArgBregmanConvex Set.univ d ∧
      (∀ u ∈ (Set.univ : Set ℝ), IsSubgradOn Set.univ f0 (df0 u) u) ∧
      (∀ (i : Fin 2) (u : ℝ), u ∈ (Set.univ : Set ℝ) → IsSubgradOn Set.univ (f i) (df i u) u) ∧
      (∀ u : ℝ, ‖df0 u‖ ≤ (1 : ℝ)) ∧
      (∀ (i : Fin 2) (u : ℝ), ‖df i u‖ ≤ (1 : ℝ)) ∧
      IsIncreasingNonnegSeq γ ∧
      IsMethodSGM5Traj Set.univ d f df0 df γ (5 / 2) 1 x y i_seq a ∧
      ({u : ℝ | ∀ i : Fin 2, f i u ≤ 0} = {(1 : ℝ)}) ∧
      nesterovBregman d (x 0) 1 = 1 / 2 ∧
      (((1 / 2 + 5 / 2 : ℝ) / Real.sqrt (2 * (5 / 2))) * (1 / 1) < sigmaGrowth γ 3) ∧
      unboundedActiveObjSet i_seq 3 = {1} ∧
      (1 : ℝ) < f0 (x 1) - f0 1 ∧
      (1 : ℝ) < f 1 (x 1) := by
  let B := SelfAdjointPosDefOp.ofHilbert ℝ
  let d : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2
  have hd_eq : B.quadProx = d := real_quadProx_eq
  let f0 : ℝ → ℝ := fun u ↦ u
  let f : Fin 2 → ℝ → ℝ := ![fun u ↦ 1 - u, fun u ↦ u - 1]
  let df0 : ℝ → StrongDual ℝ ℝ := fun _ ↦ innerSL ℝ (1 : ℝ)
  let df : Fin 2 → ℝ → StrongDual ℝ ℝ :=
    ![fun _ ↦ innerSL ℝ (-1 : ℝ), fun _ ↦ innerSL ℝ (1 : ℝ)]
  let γ : ℕ → ℝ := fun k ↦ (k : ℝ)
  let x := quadUnivX B f df0 df γ (5 / 2) 1 0
  let y := fun k ↦ quadUnivY γ 0 (x k) k
  let i_seq := fun k ↦ quadUnivIdx f 1 (y k)
  let a := fun k ↦ quadUnivA B df0 df γ (5 / 2) (i_seq k) (y k) k
  have hg1_ne : innerSL ℝ (1 : ℝ) ≠ 0 := by
    intro h0; have := congrArg (fun g : StrongDual ℝ ℝ ↦ g 1) h0; simp at this
  have hgm1_ne : innerSL ℝ (-1 : ℝ) ≠ 0 := by
    intro h0; have := congrArg (fun g : StrongDual ℝ ℝ ↦ g 1) h0; simp at this
  have hdf_ne : ∀ (i : Fin 2) (u : ℝ), df i u ≠ 0 := fun i _ ↦ by
    fin_cases i <;> [exact hgm1_ne; exact hg1_ne]
  have htraj_B := isMethodSGM5Traj_quadUniv B f df0 df γ (5 / 2) 1 0
    isIncreasingNonnegSeq_natCast (by norm_num) (fun _ ↦ hg1_ne) hdf_ne
  have hy0 : y 0 = 0 := by simp [y, quadUnivY, x, quadUnivX, γ]
  have hi0 : i_seq 0 = some 0 :=
    quadUnivIdx_eq_some_of_unique (by simp [f, hy0]) fun j hj ↦ by
      fin_cases j
      · rfl
      · simp [f, hy0] at hj; linarith
  have hdnorm1 : B.dualNorm (innerSL ℝ (1 : ℝ)) = 1 := by
    rw [SelfAdjointPosDefOp.ofHilbert_dualNorm, innerSL_apply_norm]; norm_num
  have hsymm1 : B.equiv.symm (innerSL ℝ (1 : ℝ)) = 1 := by
    rw [← SelfAdjointPosDefOp.ofHilbert_equiv_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hx1 : x 1 = Real.sqrt 5 := by
    have ha0 : a 0 = Real.sqrt 5 := by
      dsimp only [a, quadUnivA, γ]
      rw [hi0, activeSubgrad_some]
      simp only [df, Matrix.cons_val_zero, map_neg, B.dualNorm_neg, hdnorm1]
      norm_num
    change y 0 - (a 0 / γ 1) • B.equiv.symm (activeSubgrad df0 df (i_seq 0) (y 0)) = _
    rw [hy0, hi0, activeSubgrad_some, ha0]
    simp [df, hsymm1, γ]
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt5_lt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hy1 : y 1 = Real.sqrt 5 / 2 := by
    dsimp only [y, quadUnivY]
    rw [hx1]; simp [γ]; ring
  have hi1 : i_seq 1 = none :=
    quadUnivIdx_eq_none fun j ↦ by
      fin_cases j
      · simp [f, hy1]
      · simp [f, hy1]; linarith
  have hx2 : x 2 = Real.sqrt 5 / 2 - Real.sqrt 10 / 2 := by
    have ha1 : a 1 = Real.sqrt 10 := by
      dsimp only [a, quadUnivA, γ]
      rw [hi1, activeSubgrad_none]
      simp only [df0, hdnorm1]
      norm_num
    change y 1 - (a 1 / γ 2) • B.equiv.symm (activeSubgrad df0 df (i_seq 1) (y 1)) = _
    rw [hy1, hi1, activeSubgrad_none, ha1]; simp [df0, hsymm1, γ]
  have hy2 : y 2 = (Real.sqrt 5 - Real.sqrt 10) / 3 := by
    dsimp only [y, quadUnivY]
    rw [hx2]; simp [γ]; ring
  have hi2 : i_seq 2 = some 0 := by
    have hlt10 : Real.sqrt 5 < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact quadUnivIdx_eq_some_of_unique (by simp [f, hy2]; linarith) fun j hj ↦ by
      fin_cases j
      · rfl
      · simp [f, hy2] at hj; linarith
  refine ⟨f0, f, df0, df, x, y, i_seq, a, ?_, ?_, ?_, ?_, ?_, ?_,
    isIncreasingNonnegSeq_natCast, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd_norm : d = fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      ext z; simp [d, Real.norm_eq_abs, sq_abs]
    change StrongConvexOn Set.univ 1 d
    rw [hd_norm]
    exact strongConvexOn_half_norm_sq convex_univ
  · change IsFirstArgBregmanConvex Set.univ d
    rw [← hd_eq]
    exact B.isFirstArgBregmanConvex_quadProx convex_univ
  · intro u _; rw [isSubgradOn_iff]; intro v _; simp [f0, df0]
  · intro i u _; rw [isSubgradOn_iff]; intro v _
    fin_cases i
    · simp [f, df]
    · simp [f, df]
  · intro _; simp [df0, innerSL_apply_norm]
  · intro i _; fin_cases i <;> simp [df, innerSL_apply_norm]
  · change IsMethodSGM5Traj Set.univ d f df0 df γ (5 / 2) 1 x y i_seq a
    rw [← hd_eq]
    exact htraj_B
  · ext u; simp only [Set.mem_ofPred, Set.mem_singleton_iff, Fin.forall_fin_two]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; constructor
    · intro h; linarith
    · rintro rfl; norm_num
  · change nesterovBregman d (x 0) 1 = 1 / 2
    rw [← hd_eq, B.nesterovBregman_quadProx, SelfAdjointPosDefOp.ofHilbert_norm]
    simp [x, quadUnivX]
  · rw [sigmaGrowth_natCast_three]
    have h5 : (223 / 100 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h10 : (316 / 100 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h15 : (387 / 100 : ℝ) < Real.sqrt 15 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hrt5_pos : 0 < Real.sqrt 5 := by positivity
    have h25 : Real.sqrt (2 * (5 / 2 : ℝ)) = Real.sqrt 5 := by norm_num
    rw [h25]
    have hprod : 9 < (1 + Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5 := by
      have hm : (1 + Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5 =
          Real.sqrt 5 + Real.sqrt 10 + Real.sqrt 15 := by
        have h2_5 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
          rw [← Real.sqrt_mul zero_le_two]; norm_num
        have h3_5 : Real.sqrt 3 * Real.sqrt 5 = Real.sqrt 15 := by
          rw [← Real.sqrt_mul (by norm_num)]; norm_num
        calc
          (1 + Real.sqrt 2 + Real.sqrt 3) * Real.sqrt 5 =
              Real.sqrt 5 + Real.sqrt 2 * Real.sqrt 5 + Real.sqrt 3 * Real.sqrt 5 := by ring
          _ = Real.sqrt 5 + Real.sqrt 10 + Real.sqrt 15 := by rw [h2_5, h3_5]
      linarith
    rw [show (1 / 2 + 5 / 2 : ℝ) / Real.sqrt 5 * (1 / 1) = 3 / Real.sqrt 5 by ring]
    exact (div_lt_div_iff₀ hrt5_pos (by norm_num)).mpr (by linarith)
  · ext k; rw [mem_unboundedActiveObjSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hk3, hnone⟩
      interval_cases k
      · simp [hi0] at hnone
      · rfl
      · simp [hi2] at hnone
    · rintro rfl; exact ⟨by omega, hi1⟩
  · simp [f0, hx1]; linarith
  · simp [f, hx1]; linarith

/-- Counterexample showing that bounding only the constraint subgradient norms `‖df i (y k)‖ ≤ M`
without bounding the objective subgradient norm `‖df0 (y k)‖ ≤ M` allows `bestTestObjVal - f0 x*`
to exceed `ε` even when `sigmaGrowth γ N` satisfies the threshold inequality. -/
theorem exists_th_Main4_unbounded_f0_subgrad_counterexample :
    ∃ (f0 : ℝ → ℝ) (f : Fin 1 → ℝ → ℝ) (df0 : ℝ → StrongDual ℝ ℝ)
      (df : Fin 1 → ℝ → StrongDual ℝ ℝ) (x y : ℕ → ℝ) (i_seq : ℕ → Option (Fin 1)) (a : ℕ → ℝ),
      let d : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2
      let γ : ℕ → ℝ := fun k ↦ (k : ℝ)
      StrongConvexOn Set.univ 1 d ∧
      IsFirstArgBregmanConvex Set.univ d ∧
      (∀ u ∈ (Set.univ : Set ℝ), IsSubgradOn Set.univ f0 (df0 u) u) ∧
      (∀ (i : Fin 1) (u : ℝ), u ∈ (Set.univ : Set ℝ) → IsSubgradOn Set.univ (f i) (df i u) u) ∧
      (∀ (i : Fin 1) (u : ℝ), ‖df i u‖ ≤ (1 : ℝ)) ∧
      IsIncreasingNonnegSeq γ ∧
      IsMethodSGM5Traj Set.univ d f df0 df γ (1 / 2) 1 x y i_seq a ∧
      IsMinOn f0 {u : ℝ | ∀ i : Fin 1, f i u ≤ 0} 0 ∧
      nesterovBregman d (x 0) 0 = 1 / 2 ∧
      (((1 / 2 + 1 / 2 : ℝ) / Real.sqrt (2 * (1 / 2))) * (1 / 1) < sigmaGrowth γ 3) ∧
      (unboundedActiveObjSet i_seq 3).Nonempty ∧
      (1 : ℝ) < bestTestObjVal f0 y i_seq 3 - f0 0 := by
  let B := SelfAdjointPosDefOp.ofHilbert ℝ
  let d : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2
  have hd_eq : B.quadProx = d := real_quadProx_eq
  let f0 : ℝ → ℝ := fun u ↦ 10 * u
  let f : Fin 1 → ℝ → ℝ := ![fun u ↦ -u]
  let df0 : ℝ → StrongDual ℝ ℝ := fun _ ↦ innerSL ℝ (10 : ℝ)
  let df : Fin 1 → ℝ → StrongDual ℝ ℝ := ![fun _ ↦ innerSL ℝ (-1 : ℝ)]
  let γ : ℕ → ℝ := fun k ↦ (k : ℝ)
  let x := quadUnivX B f df0 df γ (1 / 2) 1 1
  let y := fun k ↦ quadUnivY γ 1 (x k) k
  let i_seq := fun k ↦ quadUnivIdx f 1 (y k)
  let a := fun k ↦ quadUnivA B df0 df γ (1 / 2) (i_seq k) (y k) k
  have hg10_ne : innerSL ℝ (10 : ℝ) ≠ 0 := by
    intro h0; have := congrArg (fun g : StrongDual ℝ ℝ ↦ g 1) h0; simp at this
  have hgm1_ne : innerSL ℝ (-1 : ℝ) ≠ 0 := by
    intro h0; have := congrArg (fun g : StrongDual ℝ ℝ ↦ g 1) h0; simp at this
  have htraj_B := isMethodSGM5Traj_quadUniv B f df0 df γ (1 / 2) 1 1
    isIncreasingNonnegSeq_natCast (by norm_num) (fun _ ↦ hg10_ne)
    (fun i _ ↦ by fin_cases i; exact hgm1_ne)
  have hdnorm10 : B.dualNorm (innerSL ℝ (10 : ℝ)) = 10 := by
    rw [SelfAdjointPosDefOp.ofHilbert_dualNorm, innerSL_apply_norm]; norm_num
  have hsymm10 : B.equiv.symm (innerSL ℝ (10 : ℝ)) = 10 := by
    rw [← SelfAdjointPosDefOp.ofHilbert_equiv_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hy0 : y 0 = 1 := by simp [y, quadUnivY, x, quadUnivX, γ]
  have hi0 : i_seq 0 = none :=
    quadUnivIdx_eq_none fun i ↦ by fin_cases i; simp [f, hy0]
  have hx1 : x 1 = 0 := by
    have ha0 : a 0 = 1 / 10 := by
      dsimp only [a, quadUnivA, γ]
      rw [hi0, activeSubgrad_none]
      simp only [df0, hdnorm10]
      norm_num
    change y 0 - (a 0 / γ 1) • B.equiv.symm (activeSubgrad df0 df (i_seq 0) (y 0)) = _
    rw [hy0, hi0, activeSubgrad_none, ha0]; simp [df0, hsymm10, γ]
  have hy1 : y 1 = 1 / 2 := by
    dsimp only [y, quadUnivY]
    rw [hx1]; simp [γ]; norm_num
  have hi1 : i_seq 1 = none :=
    quadUnivIdx_eq_none fun i ↦ by fin_cases i; simp [f, hy1]; linarith
  have hx2 : x 2 = 1 / 2 - Real.sqrt 2 / 2 := by
    have ha1 : a 1 = Real.sqrt 2 / 10 := by
      dsimp only [a, quadUnivA, γ]
      rw [hi1, activeSubgrad_none]
      simp only [df0, hdnorm10]
      norm_num
    change y 1 - (a 1 / γ 2) • B.equiv.symm (activeSubgrad df0 df (i_seq 1) (y 1)) = _
    rw [hy1, hi1, activeSubgrad_none, ha1]; simp [df0, hsymm10, γ]; ring
  have hy2 : y 2 = (2 - Real.sqrt 2) / 3 := by
    dsimp only [y, quadUnivY]
    rw [hx2]; simp [γ]; ring
  have hrt2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hS0_ne : (unboundedActiveObjSet i_seq 3).Nonempty :=
    ⟨0, mem_unboundedActiveObjSet_iff.mpr ⟨by omega, hi0⟩⟩
  refine ⟨f0, f, df0, df, x, y, i_seq, a, ?_, ?_, ?_, ?_, ?_,
    isIncreasingNonnegSeq_natCast, ?_, ?_, ?_, ?_, hS0_ne, ?_⟩
  · have hd_norm : d = fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      ext z; simp [d, Real.norm_eq_abs, sq_abs]
    change StrongConvexOn Set.univ 1 d
    rw [hd_norm]
    exact strongConvexOn_half_norm_sq convex_univ
  · change IsFirstArgBregmanConvex Set.univ d
    rw [← hd_eq]
    exact B.isFirstArgBregmanConvex_quadProx convex_univ
  · intro u _; rw [isSubgradOn_iff]; intro v _; simp [f0, df0]; linarith
  · intro i u _; rw [isSubgradOn_iff]; intro v _; fin_cases i; simp [f, df]
  · intro i _; fin_cases i; simp [df, innerSL_apply_norm]
  · change IsMethodSGM5Traj Set.univ d f df0 df γ (1 / 2) 1 x y i_seq a
    rw [← hd_eq]
    exact htraj_B
  · intro u hu; have h0 := hu 0; simp [f, f0] at h0 ⊢; linarith
  · change nesterovBregman d (x 0) 0 = 1 / 2
    rw [← hd_eq, B.nesterovBregman_quadProx, SelfAdjointPosDefOp.ofHilbert_norm]
    simp [x, quadUnivX]
  · rw [sigmaGrowth_natCast_three]
    have h2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    have h3 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    have h1 : ((1 / 2 + 1 / 2 : ℝ) / Real.sqrt (2 * (1 / 2))) * (1 / 1) = 1 := by norm_num
    rw [h1]; linarith
  · obtain ⟨k, hk, hmin⟩ := exists_mem_bestTestObjVal_eq f0 y i_seq hS0_ne
    rw [← hmin]
    have hk3 := (mem_unboundedActiveObjSet_iff.mp hk).1
    interval_cases k
    · simp [f0, hy0]
    · simp [f0, hy1]; norm_num
    · simp [f0, hy2]; linarith

/-- Concrete two-dimensional unbounded-domain witness on `EuclideanSpace ℝ (Fin 2)` with
`Q = Set.univ` (`¬ Bornology.IsBounded Q`), Euclidean quadratic prox-function, square-root
scaling schedule `sqrtGammaSeq`, non-axis-aligned unit-slope objective, and two quadrant
constraints, jointly satisfying all convergence hypotheses at horizon `N = 5`. -/
theorem exists_unbounded_plane_sgm5_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let B := SelfAdjointPosDefOp.ofHilbert E₂
    ∃ (f0 : E₂ → ℝ) (f : Fin 2 → E₂ → ℝ) (df0 : E₂ → StrongDual ℝ E₂)
      (df : Fin 2 → E₂ → StrongDual ℝ E₂) (x y : ℕ → E₂) (i_seq : ℕ → Option (Fin 2))
      (a : ℕ → ℝ),
      ¬ Bornology.IsBounded (Set.univ : Set E₂) ∧
      StrongConvexOn Set.univ 1 B.quadProx ∧
      IsFirstArgBregmanConvex Set.univ B.quadProx ∧
      IsMethodSGM5Traj Set.univ B.quadProx f df0 df sqrtGammaSeq (1 / 2) 1 x y i_seq a ∧
      (unboundedActiveObjSet i_seq 5).Nonempty ∧
      0 < unboundedAccumWeight i_seq a none 5 ∧
      bestTestObjVal f0 y i_seq 5 - f0 0 ≤
        bestTestObjVal f0 y i_seq 5 -
          restrictedDualFunc Set.univ B.quadProx (x 0) (1 / 2) f0 f
            (unboundedApproxDual i_seq a 5) ∧
      bestTestObjVal f0 y i_seq 5 -
          restrictedDualFunc Set.univ B.quadProx (x 0) (1 / 2) f0 f
            (unboundedApproxDual i_seq a 5) ≤ 1 := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let B := SelfAdjointPosDefOp.ofHilbert E₂
  let u0 : E₂ := WithLp.toLp 2 ![3 / 5, 4 / 5]
  let u1 : E₂ := WithLp.toLp 2 ![-1, 0]
  let u2 : E₂ := WithLp.toLp 2 ![0, -1]
  let x0 : E₂ := WithLp.toLp 2 ![1, 0]
  let f0 : E₂ → ℝ := fun z ↦ inner ℝ u0 z
  let f : Fin 2 → E₂ → ℝ := ![fun z ↦ inner ℝ u1 z, fun z ↦ inner ℝ u2 z]
  let df0 : E₂ → StrongDual ℝ E₂ := fun _ ↦ innerSL ℝ u0
  let df : Fin 2 → E₂ → StrongDual ℝ E₂ := ![fun _ ↦ innerSL ℝ u1, fun _ ↦ innerSL ℝ u2]
  let x := quadUnivX B f df0 df sqrtGammaSeq (1 / 2) 1 x0
  let y := fun k ↦ quadUnivY sqrtGammaSeq x0 (x k) k
  let i_seq := fun k ↦ quadUnivIdx f 1 (y k)
  let a := fun k ↦ quadUnivA B df0 df sqrtGammaSeq (1 / 2) (i_seq k) (y k) k
  have hu0_norm : ‖u0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [u0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hu1_norm : ‖u1‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [u1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hu2_norm : ‖u2‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [u2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hx0_norm : ‖x0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [x0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hdf0_ne : ∀ u : E₂, df0 u ≠ 0 := fun _ h0 ↦ by
    have := congrArg norm h0; simp [df0, innerSL_apply_norm, hu0_norm] at this
  have hdf_ne : ∀ (i : Fin 2) (u : E₂), df i u ≠ 0 := fun i _ h0 ↦ by
    have := congrArg norm h0
    fin_cases i <;> simp [df, innerSL_apply_norm, hu1_norm, hu2_norm] at this
  have htraj := isMethodSGM5Traj_quadUniv B f df0 df sqrtGammaSeq (1 / 2) 1 x0
    isIncreasingNonnegSeq_sqrtGammaSeq (by norm_num) hdf0_ne hdf_ne
  have hd_sc : StrongConvexOn (Set.univ : Set E₂) 1 B.quadProx := by
    have heq : B.quadProx = fun z : E₂ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      ext z; exact SelfAdjointPosDefOp.ofHilbert_quadProx z
    rw [heq]; exact strongConvexOn_half_norm_sq convex_univ
  have hbconv : IsFirstArgBregmanConvex Set.univ B.quadProx :=
    B.isFirstArgBregmanConvex_quadProx convex_univ
  have hdiff : ∀ u ∈ (Set.univ : Set E₂), DifferentiableAt ℝ B.quadProx u :=
    fun u _ ↦ B.differentiable_quadProx u
  have hf0_sub : ∀ u ∈ (Set.univ : Set E₂), IsSubgradOn Set.univ f0 (df0 u) u := fun u _ ↦ by
    rw [isSubgradOn_iff]; intro v _; simp [f0, df0, inner_sub_right]
  have hf_sub : ∀ (i : Fin 2) (u : E₂),
      u ∈ (Set.univ : Set E₂) → IsSubgradOn Set.univ (f i) (df i u) u := fun i u _ ↦ by
    rw [isSubgradOn_iff]; intro v _; fin_cases i <;> simp [f, df, inner_sub_right]
  have hdf0_bnd : ∀ k < 5, ‖df0 (y k)‖ ≤ (1 : ℝ) := fun _ _ ↦ by
    simp [df0, innerSL_apply_norm, hu0_norm]
  have hdf_bnd : ∀ (i : Fin 2) (k : ℕ), k < 5 → ‖df i (y k)‖ ≤ (1 : ℝ) := fun i _ _ ↦ by
    fin_cases i <;> simp [df, innerSL_apply_norm, hu1_norm, hu2_norm]
  have hD : nesterovBregman B.quadProx (x 0) 0 ≤ (1 / 2 : ℝ) := by
    rw [B.nesterovBregman_quadProx, SelfAdjointPosDefOp.ofHilbert_norm, sub_zero]
    change (1 / 2 : ℝ) * ‖x0‖ ^ 2 ≤ 1 / 2
    rw [hx0_norm]; norm_num
  have hSigma : (((1 / 2 + 1 / 2 : ℝ) / Real.sqrt (2 * (1 / 2))) * (1 / 1) <
      sigmaGrowth sqrtGammaSeq 5) := by
    have hge := sigmaGrowth_sqrtGammaSeq_ge (N := 5) (by omega)
    have h1 : (((1 / 2 + 1 / 2 : ℝ) / Real.sqrt (2 * (1 / 2))) * (1 / 1)) = 1 := by norm_num
    have hgt : (1 : ℝ) < Real.sqrt ((5 : ℝ) / 2) := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  have hfeas0 : ∀ i : Fin 2, f i 0 ≤ 0 := fun i ↦ by fin_cases i <;> simp [f]
  obtain ⟨hS0, hσ0⟩ := unboundedActiveObjSet_nonempty_and_pos hd_sc hbconv hdiff hf_sub hdf_bnd
    isIncreasingNonnegSeq_sqrtGammaSeq (by norm_num) zero_lt_one zero_lt_one htraj
    (Set.mem_univ 0) hfeas0 hD hSigma
  obtain ⟨hgap1, hgap2⟩ := bestTestObjVal_sub_restrictedDualFunc_le hd_sc hbconv hdiff hf0_sub
    hf_sub hdf0_bnd hdf_bnd isIncreasingNonnegSeq_sqrtGammaSeq (by norm_num) zero_lt_one
    zero_lt_one htraj (Set.mem_univ 0) hfeas0 hD hSigma
  have hunbdd : ¬ Bornology.IsBounded (Set.univ : Set E₂) := by
    have : Nontrivial E₂ :=
      ⟨0, x0, fun h ↦ by have := congrArg norm h.symm; simp [hx0_norm] at this⟩
    exact NormedSpace.unbounded_univ ℝ E₂
  exact ⟨f0, f, df0, df, x, y, i_seq, a, hunbdd, hd_sc, hbconv, htraj, hS0, hσ0, hgap1, hgap2⟩

end CounterexamplesAndWitness

end Papers.arxiv_2311_13838
