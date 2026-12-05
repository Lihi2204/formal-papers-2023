module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Apostolos I. Rikos, Wei Jiang, Themistoklis Charalambous, and Karl H. Johansson,
"Asynchronous Distributed Optimization via ADMM with Efficient Communication", arXiv:2309.04585
(staged 2023-09-08), https://arxiv.org/abs/2309.04585. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Optimization.ADMM.Convergence
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2309_04585.Preliminaries

/-!
# Errata and Counterexamples for Quantized Asynchronous Distributed ADMM

Formalized counterexamples to three claims in `arXiv:2309.04585`:

1. **Linear drift for fixed quantization level $\Delta = \epsilon / 3$**: on `V = Fin 2` and
   `E = EuclideanSpace ℝ (Fin 1)` with convex piecewise-linear costs `driftCost0`, `driftCost1`,
   `ε = 3`, `Δ = 1 = ε / 3`, and `ρ = 1`, the saddle-point condition `IsDistSaddlePoint` holds,
   yet the exact ADMM + quantized-averaging trajectory (`driftX`, `driftZ`, `driftLam`) exhibits
   linearly growing ergodic Lagrangian gap `≥ k / 100`, refuting the uniform
   `O(2 * Δ * √n)` error floor claimed in `\label{converge_Alg1}`.
2. **$O(\varepsilon)$ gap floor as $\Delta \to 0^+$ with fixed $\varepsilon > 0$**: on `V = Fin 2`
   and `E = EuclideanSpace ℝ (Fin 1)` with strictly convex quadratic costs `quadGapCost` and
   `ε = 1`, the saddle point `(quadGapXStar, quadGapZStar, quadGapLamStar)` of the
   $\varepsilon$-tolerance problem has strictly lower cost than the exact-consensus problem. For
   any sequence `z` in `exactConsensusSet` (even with zero quantization error), the ergodic
   Lagrangian gap is bounded below by `19`, exceeding the `O(1/k) + O(2 * Δ * √n)` bound of
   `\label{converge_Alg1}` for sufficiently small `Δ > 0` (`2 * Δ < ε`) and large `k`.
3. **Algorithm 2 control-flow discrepancies**: when `D.diam * B = 1` (e.g. a complete strongly
   connected digraph on `Fin 2` with `B = 1`), the Step 1 trigger `η % (D.diam * B) = 1` never
   fires; and placing Step 4.4 (receiving messages) inside the `while d_i > 1` loop prevents any
   node whose weight drops to `ξ_i = 1` from receiving delayed messages in subsequent iterations.

## Main declarations

- `Papers.arxiv_2309_04585.completeLooplessFinTwo`,
  `Papers.arxiv_2309_04585.isLoopless_completeLooplessFinTwo`,
  `Papers.arxiv_2309_04585.isStronglyConnected_completeLooplessFinTwo`,
  `Papers.arxiv_2309_04585.diam_completeLooplessFinTwo`.
- `Papers.arxiv_2309_04585.driftCost0`, `Papers.arxiv_2309_04585.driftCost1`,
  `Papers.arxiv_2309_04585.driftCost`, `Papers.arxiv_2309_04585.convexOn_driftCost`,
  `Papers.arxiv_2309_04585.driftXStar`, `Papers.arxiv_2309_04585.driftZStar`,
  `Papers.arxiv_2309_04585.driftLamStar`, `Papers.arxiv_2309_04585.isDistSaddlePoint_driftCost`,
  `Papers.arxiv_2309_04585.driftXStep0`, `Papers.arxiv_2309_04585.driftXStep1`,
  `Papers.arxiv_2309_04585.driftNextX`, `Papers.arxiv_2309_04585.driftNextZ`,
  `Papers.arxiv_2309_04585.driftState`, `Papers.arxiv_2309_04585.driftX`,
  `Papers.arxiv_2309_04585.driftZ`, `Papers.arxiv_2309_04585.driftLam`,
  `Papers.arxiv_2309_04585.driftTraj_zero`, `Papers.arxiv_2309_04585.driftX_succ_isMin`,
  `Papers.arxiv_2309_04585.driftZ_succ_eq`, `Papers.arxiv_2309_04585.driftLam_succ_eq`,
  `Papers.arxiv_2309_04585.driftTraj_closed_form`,
  `Papers.arxiv_2309_04585.counterexample_theorem1_linear_drift`.
- `Papers.arxiv_2309_04585.quadGapCost`, `Papers.arxiv_2309_04585.convexOn_quadGapCost`,
  `Papers.arxiv_2309_04585.quadGapXStar`, `Papers.arxiv_2309_04585.quadGapZStar`,
  `Papers.arxiv_2309_04585.quadGapLamStar`, `Papers.arxiv_2309_04585.isDistSaddlePoint_quadGapCost`,
  `Papers.arxiv_2309_04585.quadGap_exactConsensus_ergodic_gap_ge`,
  `Papers.arxiv_2309_04585.counterexample_theorem1_ceps_vs_c0`.
- `Papers.arxiv_2309_04585.alg2_step1_never_triggers_of_diam_mul_delay_eq_one`,
  `Papers.arxiv_2309_04585.counterexample_alg2_diam_delay_one`,
  `Papers.arxiv_2309_04585.alg2Step4NodeUpdate`,
  `Papers.arxiv_2309_04585.alg2Step4NodeUpdate_def`,
  `Papers.arxiv_2309_04585.alg2_while_loop_skips_of_weight_one`,
  `Papers.arxiv_2309_04585.counterexample_alg2_while_skips_receive`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2309.04585`):

- Theorem 1 (`\label{converge_Alg1}`), Algorithm 1 (`\label{alg1}`), and Assumptions
  `\label{assup_convex}` and `\label{assup_saddel_point}` together with updates `\eqref{dadmm_x}`
  and `\eqref{dadmm_lamda}`: `Papers.arxiv_2309_04585.counterexample_theorem1_linear_drift`.
- Theorem 1 (`\label{converge_Alg1}`) and Remark 1 (`\label{epsilon_choice}`):
  `Papers.arxiv_2309_04585.counterexample_theorem1_ceps_vs_c0`.
- Algorithm 2 (`\label{alg2}`) Iteration Step 1 and Step 4 / Step 4.4:
  `Papers.arxiv_2309_04585.alg2_step1_never_triggers_of_diam_mul_delay_eq_one`,
  `Papers.arxiv_2309_04585.counterexample_alg2_diam_delay_one`,
  `Papers.arxiv_2309_04585.alg2_while_loop_skips_of_weight_one`,
  `Papers.arxiv_2309_04585.counterexample_alg2_while_skips_receive`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2309_04585

private lemma norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  rw [← sq_abs (v 0)] at hsq
  nlinarith [norm_nonneg v, abs_nonneg (v 0)]

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, Real.inner_apply, mul_comm]

private lemma fin1_norm_sq_eq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]

private lemma networkVec_fin2_fin1_inner (u v : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1))) :
    ⟪u, v⟫_ℝ = (u 0) 0 * (v 0) 0 + (u 1) 0 * (v 1) 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, inner_fin1, inner_fin1]

private lemma toLp_fin1_apply (r : ℝ) : (!₂[r] : EuclideanSpace ℝ (Fin 1)) 0 = r := rfl

section NetworkDigraph

/-- The loopless complete digraph on `Fin 2`, strongly connected with directed diameter `1`. -/
def completeLooplessFinTwo : Digraph (Fin 2) where
  Adj u v := u ≠ v

/-- Adjacency characterization for `DistributedADMM.completeLooplessFinTwo`. -/
@[simp] theorem completeLooplessFinTwo_adj (u v : Fin 2) :
    completeLooplessFinTwo.Adj u v ↔ u ≠ v :=
  Iff.rfl

/-- `completeLooplessFinTwo` is loopless (every vertex has no self-loop). -/
theorem isLoopless_completeLooplessFinTwo :
    ∀ v : Fin 2, ¬ completeLooplessFinTwo.Adj v v := fun _ hv ↦
  hv rfl

/-- `completeLooplessFinTwo` is strongly connected (`∀ u v, ReflTransGen Adj u v` and
`1`-arc-strong). -/
theorem isStronglyConnected_completeLooplessFinTwo :
    (∀ u v : Fin 2, Relation.ReflTransGen completeLooplessFinTwo.Adj u v) ∧
      TauCeti.IsArcStrong completeLooplessFinTwo.AdjHom 1 := by
  have hreach : ∀ u v : Fin 2, Relation.ReflTransGen completeLooplessFinTwo.Adj u v := by
    intro u v
    rcases eq_or_ne u v with rfl | hne
    · exact .refl
    · exact .single ((completeLooplessFinTwo_adj u v).mpr hne)
  exact ⟨hreach, Digraph.isArcStrong_one_iff.mpr hreach⟩

end NetworkDigraph

/-! ### 1. Linear Drift Under Fixed Quantization (`Δ = ε / 3`) -/

section LinearDrift

/-- Local cost at node `0` for the fixed-quantization linear-drift counterexample:
`f₀(x) = (1 / 10) * x 0 + max 0 (-(1 / 100) * x 0)`. -/
noncomputable def driftCost0 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 10 : ℝ) * x 0 + max 0 (-(1 / 100 : ℝ) * x 0)

/-- Definitional unfolding of `DistributedADMM.driftCost0`. -/
theorem driftCost0_def (x : EuclideanSpace ℝ (Fin 1)) :
    driftCost0 x = (1 / 10 : ℝ) * x 0 + max 0 (-(1 / 100 : ℝ) * x 0) := rfl

/-- Local cost at node `1` for the fixed-quantization linear-drift counterexample:
`f₁(x) = -(1 / 10) * x 0 + max 0 (-(1 / 100) * x 0)`. -/
noncomputable def driftCost1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(1 / 10 : ℝ) * x 0 + max 0 (-(1 / 100 : ℝ) * x 0)

/-- Definitional unfolding of `DistributedADMM.driftCost1`. -/
theorem driftCost1_def (x : EuclideanSpace ℝ (Fin 1)) :
    driftCost1 x = -(1 / 10 : ℝ) * x 0 + max 0 (-(1 / 100 : ℝ) * x 0) := rfl

/-- Node-indexed local cost family `(driftCost0, driftCost1)` on `Fin 2`. -/
noncomputable def driftCost (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if i = 0 then driftCost0 x else driftCost1 x

/-- Evaluation of `driftCost` at node `0`. -/
@[simp] theorem driftCost_zero (x : EuclideanSpace ℝ (Fin 1)) :
    driftCost 0 x = driftCost0 x := rfl

/-- Evaluation of `driftCost` at node `1`. -/
@[simp] theorem driftCost_one (x : EuclideanSpace ℝ (Fin 1)) :
    driftCost 1 x = driftCost1 x := rfl

private lemma convexOn_hinge_fin1 :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ max 0 (-(1 / 100 : ℝ) * x 0)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  have hlin : (a • x + b • y) 0 = a * x 0 + b * y 0 := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  dsimp only
  rw [hlin, smul_eq_mul, smul_eq_mul]
  refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
  have h1 : -(1 / 100 : ℝ) * x 0 ≤ max 0 (-(1 / 100 : ℝ) * x 0) := le_max_right _ _
  have h2 : -(1 / 100 : ℝ) * y 0 ≤ max 0 (-(1 / 100 : ℝ) * y 0) := le_max_right _ _
  nlinarith

/-- `driftCost0` is convex on `Set.univ`. -/
theorem convexOn_driftCost0 : ConvexOn ℝ Set.univ driftCost0 := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hmax := convexOn_hinge_fin1.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hlin : (a • x + b • y) 0 = a * x 0 + b * y 0 := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have hid : (1 / 10 : ℝ) * (a * x 0 + b * y 0) =
      a * ((1 / 10 : ℝ) * x 0) + b * ((1 / 10 : ℝ) * y 0) := by ring
  calc
    driftCost0 (a • x + b • y)
        = (1 / 10 : ℝ) * (a * x 0 + b * y 0) +
            max 0 (-(1 / 100 : ℝ) * (a • x + b • y) 0) := by
          rw [driftCost0_def, hlin]
    _ ≤ (a * ((1 / 10 : ℝ) * x 0) + b * ((1 / 10 : ℝ) * y 0)) +
          (a * max 0 (-(1 / 100 : ℝ) * x 0) + b * max 0 (-(1 / 100 : ℝ) * y 0)) := by
          exact add_le_add hid.le (by simpa only [smul_eq_mul] using hmax)
    _ = a • driftCost0 x + b • driftCost0 y := by
          rw [driftCost0_def, driftCost0_def, smul_eq_mul, smul_eq_mul]
          ring

/-- `driftCost1` is convex on `Set.univ`. -/
theorem convexOn_driftCost1 : ConvexOn ℝ Set.univ driftCost1 := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hmax := convexOn_hinge_fin1.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hlin : (a • x + b • y) 0 = a * x 0 + b * y 0 := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have hid : -(1 / 10 : ℝ) * (a * x 0 + b * y 0) =
      a * (-(1 / 10 : ℝ) * x 0) + b * (-(1 / 10 : ℝ) * y 0) := by ring
  calc
    driftCost1 (a • x + b • y)
        = -(1 / 10 : ℝ) * (a * x 0 + b * y 0) +
            max 0 (-(1 / 100 : ℝ) * (a • x + b • y) 0) := by
          rw [driftCost1_def, hlin]
    _ ≤ (a * (-(1 / 10 : ℝ) * x 0) + b * (-(1 / 10 : ℝ) * y 0)) +
          (a * max 0 (-(1 / 100 : ℝ) * x 0) + b * max 0 (-(1 / 100 : ℝ) * y 0)) := by
          exact add_le_add hid.le (by simpa only [smul_eq_mul] using hmax)
    _ = a • driftCost1 x + b • driftCost1 y := by
          rw [driftCost1_def, driftCost1_def, smul_eq_mul, smul_eq_mul]
          ring

/-- Every node's local cost `driftCost i` is convex on `Set.univ`. -/
theorem convexOn_driftCost : ∀ i : Fin 2, ConvexOn ℝ Set.univ (driftCost i) := fun i ↦ by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [show driftCost 0 = driftCost0 from funext driftCost_zero]
    exact convexOn_driftCost0
  · rw [show driftCost 1 = driftCost1 from funext driftCost_one]
    exact convexOn_driftCost1

/-- Optimal primal `X`-point for `driftCost` at tolerance `ε = 3`: `X*_0 = [0]`, `X*_1 = [3]`. -/
noncomputable def driftXStar : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)) :=
  WithLp.toLp 2 ![!₂[0], !₂[3]]

/-- Optimal primal `z`-point for `driftCost` at tolerance `ε = 3`, equal to `driftXStar`. -/
noncomputable def driftZStar : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)) := driftXStar

/-- Optimal Lagrange multiplier for `driftCost` at tolerance `ε = 3`:
`λ*_0 = [-1 / 10]`, `λ*_1 = [1 / 10]`. -/
noncomputable def driftLamStar : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)) :=
  WithLp.toLp 2 ![!₂[-(1 / 10 : ℝ)], !₂[(1 / 10 : ℝ)]]

private lemma driftZStar_mem_tolerance :
    driftZStar ∈ consensusToleranceSet (Fin 2) (EuclideanSpace ℝ (Fin 1)) 3 := by
  intro i j
  have h01 : ‖driftZStar 0 - driftZStar 1‖ = 3 := by
    rw [norm_fin1_eq_abs, PiLp.sub_apply]
    simp only [driftZStar, driftXStar, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, toLp_fin1_apply]
    norm_num
  fin_cases i <;> fin_cases j
  · simp
  · exact h01.le
  · rw [norm_sub_rev]; exact h01.le
  · simp

/-- `(driftXStar, driftZStar, driftLamStar)` is a distributed Lagrangian saddle point for
`driftCost` at consensus tolerance `ε = 3`. -/
theorem isDistSaddlePoint_driftCost :
    IsDistSaddlePoint driftCost (3 : ℝ) driftXStar driftZStar driftLamStar := by
  rw [isDistSaddlePoint_iff]
  refine ⟨fun lam ↦ ?_, fun X z ↦ ?_⟩
  · rw [distLagrangian_eq_of_mem driftCost driftXStar lam driftZStar_mem_tolerance,
      distLagrangian_eq_of_mem driftCost driftXStar driftLamStar driftZStar_mem_tolerance]
    simp [driftZStar]
  · by_cases hz : z ∈ consensusToleranceSet (Fin 2) (EuclideanSpace ℝ (Fin 1)) 3
    · rw [distLagrangian_eq_of_mem driftCost driftXStar driftLamStar driftZStar_mem_tolerance,
        distLagrangian_eq_of_mem driftCost X driftLamStar hz, EReal.coe_le_coe_iff]
      have hdiff : driftXStar - driftZStar = 0 := sub_self _
      rw [hdiff, inner_zero_right, add_zero]
      have hcoord : (z 1) 0 - (z 0) 0 ≤ 3 := by
        have hz10 : ‖z 1 - z 0‖ ≤ 3 := hz 1 0
        rw [norm_fin1_eq_abs, PiLp.sub_apply] at hz10
        exact (le_abs_self _).trans hz10
      have hstar0 : driftCost 0 (driftXStar 0) = 0 := by
        simp [driftCost_zero, driftCost0_def, driftXStar]
      have hstar1 : driftCost 1 (driftXStar 1) = -(3 / 10 : ℝ) := by
        simp [driftCost_one, driftCost1_def, driftXStar]
        norm_num
      have hsumStar : sumLocalCost driftCost driftXStar = -(3 / 10 : ℝ) := by
        rw [sumLocalCost_def, Fin.sum_univ_two, hstar0, hstar1]
        norm_num
      have hsumX : sumLocalCost driftCost X = driftCost0 (X 0) + driftCost1 (X 1) := by
        rw [sumLocalCost_def, Fin.sum_univ_two, driftCost_zero, driftCost_one]
      have hin : ⟪driftLamStar, X - z⟫_ℝ =
          -(1 / 10 : ℝ) * ((X 0) 0 - (z 0) 0) + (1 / 10 : ℝ) * ((X 1) 0 - (z 1) 0) := by
        rw [networkVec_fin2_fin1_inner]
        simp only [driftLamStar, PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, toLp_fin1_apply]
      rw [hsumStar, hsumX, hin, driftCost0_def, driftCost1_def]
      linarith [le_max_left (0 : ℝ) (-(1 / 100 : ℝ) * (X 0) 0),
        le_max_left (0 : ℝ) (-(1 / 100 : ℝ) * (X 1) 0)]
    · rw [distLagrangian_of_notMem driftCost X driftLamStar hz]
      exact le_top

/-- Closed-form `x`-subproblem minimizer step for node `0` (`driftCost0`). -/
noncomputable def driftXStep0 (z lam : ℝ) : ℝ :=
  let c : ℝ := z - lam - 1 / 10
  if 0 ≤ c then c else if -(1 / 100 : ℝ) ≤ c then 0 else c + 1 / 100

/-- Closed-form `x`-subproblem minimizer step for node `1` (`driftCost1`). -/
noncomputable def driftXStep1 (z lam : ℝ) : ℝ :=
  let c : ℝ := z - lam + 1 / 10
  if 0 ≤ c then c else if -(1 / 100 : ℝ) ≤ c then 0 else c + 1 / 100

private lemma driftXStep0_isMin (z lam u : ℝ) :
    (1 / 10 : ℝ) * driftXStep0 z lam + max 0 (-(1 / 100 : ℝ) * driftXStep0 z lam) +
        lam * driftXStep0 z lam + (1 / 2 : ℝ) * (driftXStep0 z lam - z) ^ 2 ≤
      (1 / 10 : ℝ) * u + max 0 (-(1 / 100 : ℝ) * u) +
        lam * u + (1 / 2 : ℝ) * (u - z) ^ 2 := by
  dsimp only [driftXStep0]
  set c : ℝ := z - lam - 1 / 10
  have hc : c = z - lam - 1 / 10 := rfl
  split_ifs with h1 h2
  · have hmax0 : max (0 : ℝ) (-(1 / 100 : ℝ) * c) = 0 := max_eq_left (by linarith)
    have hid : (1 / 10 : ℝ) * u + lam * u + (1 / 2 : ℝ) * (u - z) ^ 2 -
        ((1 / 10 : ℝ) * c + lam * c + (1 / 2 : ℝ) * (c - z) ^ 2) =
        (1 / 2 : ℝ) * (u - c) ^ 2 := by
      rw [hc]; ring
    rw [hmax0]
    linarith [hid, sq_nonneg (u - c), le_max_left (0 : ℝ) (-(1 / 100 : ℝ) * u)]
  · have hmax0 : max (0 : ℝ) (-(1 / 100 : ℝ) * 0) = 0 := by norm_num
    rw [hmax0]
    rcases le_or_gt 0 u with hu | hu
    · have hcu : 0 ≤ (-c) * u := mul_nonneg (by linarith) hu
      nlinarith [hc, sq_nonneg u, hcu, le_max_left (0 : ℝ) (-(1 / 100 : ℝ) * u)]
    · have hcu : 0 ≤ (c + 1 / 100) * (-u) := mul_nonneg (by linarith) (by linarith)
      nlinarith [hc, sq_nonneg u, hcu, le_max_right (0 : ℝ) (-(1 / 100 : ℝ) * u)]
  · have hneg : c + 1 / 100 < 0 := by linarith
    have hmax0 : max (0 : ℝ) (-(1 / 100 : ℝ) * (c + 1 / 100)) = -(1 / 100 : ℝ) * (c + 1 / 100) :=
      max_eq_right (by linarith)
    have hid : (1 / 10 : ℝ) * u - (1 / 100 : ℝ) * u + lam * u + (1 / 2 : ℝ) * (u - z) ^ 2 -
        ((1 / 10 : ℝ) * (c + 1 / 100) - (1 / 100 : ℝ) * (c + 1 / 100) +
          lam * (c + 1 / 100) + (1 / 2 : ℝ) * (c + 1 / 100 - z) ^ 2) =
        (1 / 2 : ℝ) * (u - (c + 1 / 100)) ^ 2 := by
      rw [hc]; ring
    rw [hmax0]
    linarith [hid, sq_nonneg (u - (c + 1 / 100)), le_max_right (0 : ℝ) (-(1 / 100 : ℝ) * u)]

private lemma driftXStep1_isMin (z lam u : ℝ) :
    -(1 / 10 : ℝ) * driftXStep1 z lam + max 0 (-(1 / 100 : ℝ) * driftXStep1 z lam) +
        lam * driftXStep1 z lam + (1 / 2 : ℝ) * (driftXStep1 z lam - z) ^ 2 ≤
      -(1 / 10 : ℝ) * u + max 0 (-(1 / 100 : ℝ) * u) +
        lam * u + (1 / 2 : ℝ) * (u - z) ^ 2 := by
  dsimp only [driftXStep1]
  set c : ℝ := z - lam + 1 / 10
  have hc : c = z - lam + 1 / 10 := rfl
  split_ifs with h1 h2
  · have hmax0 : max (0 : ℝ) (-(1 / 100 : ℝ) * c) = 0 := max_eq_left (by linarith)
    have hid : -(1 / 10 : ℝ) * u + lam * u + (1 / 2 : ℝ) * (u - z) ^ 2 -
        (-(1 / 10 : ℝ) * c + lam * c + (1 / 2 : ℝ) * (c - z) ^ 2) =
        (1 / 2 : ℝ) * (u - c) ^ 2 := by
      rw [hc]; ring
    rw [hmax0]
    linarith [hid, sq_nonneg (u - c), le_max_left (0 : ℝ) (-(1 / 100 : ℝ) * u)]
  · have hmax0 : max (0 : ℝ) (-(1 / 100 : ℝ) * 0) = 0 := by norm_num
    rw [hmax0]
    rcases le_or_gt 0 u with hu | hu
    · have hcu : 0 ≤ (-c) * u := mul_nonneg (by linarith) hu
      nlinarith [hc, sq_nonneg u, hcu, le_max_left (0 : ℝ) (-(1 / 100 : ℝ) * u)]
    · have hcu : 0 ≤ (c + 1 / 100) * (-u) := mul_nonneg (by linarith) (by linarith)
      nlinarith [hc, sq_nonneg u, hcu, le_max_right (0 : ℝ) (-(1 / 100 : ℝ) * u)]
  · have hneg : c + 1 / 100 < 0 := by linarith
    have hmax0 : max (0 : ℝ) (-(1 / 100 : ℝ) * (c + 1 / 100)) = -(1 / 100 : ℝ) * (c + 1 / 100) :=
      max_eq_right (by linarith)
    have hid : -(1 / 10 : ℝ) * u - (1 / 100 : ℝ) * u + lam * u + (1 / 2 : ℝ) * (u - z) ^ 2 -
        (-(1 / 10 : ℝ) * (c + 1 / 100) - (1 / 100 : ℝ) * (c + 1 / 100) +
          lam * (c + 1 / 100) + (1 / 2 : ℝ) * (c + 1 / 100 - z) ^ 2) =
        (1 / 2 : ℝ) * (u - (c + 1 / 100)) ^ 2 := by
      rw [hc]; ring
    rw [hmax0]
    linarith [hid, sq_nonneg (u - (c + 1 / 100)), le_max_right (0 : ℝ) (-(1 / 100 : ℝ) * u)]

/-- Next primal `X`-update map `(z, lam) ↦ X⁺` for the linear-drift trajectory. -/
noncomputable def driftNextX
    (z lam : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1))) :
    NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)) :=
  WithLp.toLp 2 ![!₂[driftXStep0 ((z 0) 0) ((lam 0) 0)], !₂[driftXStep1 ((z 1) 0) ((lam 1) 0)]]

/-- Next quantized consensus `z`-update map `(x, lam) ↦ z⁺` (`Δ = 1`, `ρ = 1`) for the
linear-drift trajectory. -/
noncomputable def driftNextZ
    (x lam : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1))) :
    NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)) :=
  constNetworkVec (Fin 2)
    ((WithLp.equiv 2 (Fin 1 → ℝ)).symm
      ![((1 : ℚ) : ℝ) * (Int.floor (((asymQuant (1 : ℚ)
          ((x 0 + (1 : ℝ)⁻¹ • lam 0) 0) +
            asymQuant (1 : ℚ) ((x 1 + (1 : ℝ)⁻¹ • lam 1) 0) : ℤ) : ℝ) / 2) : ℝ)])

/-- Recursive state sequence `k ↦ (z^{[k]}, λ^{[k]})` starting from `(0, 0)`. -/
noncomputable def driftState :
    ℕ → NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)) ×
      NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1))
  | 0 => (0, 0)
  | k + 1 =>
      let z := (driftState k).1
      let lam := (driftState k).2
      let xNext := driftNextX z lam
      let zNext := driftNextZ xNext lam
      (zNext, lam + (1 : ℝ) • (xNext - zNext))

/-- Explicit `z`-iterate sequence starting at `0` for the fixed-quantization linear-drift
trajectory. -/
noncomputable def driftZ (k : ℕ) : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)) :=
  (driftState k).1

/-- Explicit dual-multiplier sequence starting at `0` for the fixed-quantization linear-drift
trajectory. -/
noncomputable def driftLam (k : ℕ) : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)) :=
  (driftState k).2

/-- Explicit `x`-iterate sequence starting at `0` solving the local ADMM `x`-subproblems along
`(driftZ, driftLam)`. -/
noncomputable def driftX : ℕ → NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1))
  | 0 => 0
  | k + 1 => driftNextX (driftZ k) (driftLam k)

private lemma driftLam_zero_coord (i : Fin 2) : (driftLam 0 i) 0 = 0 := by
  simp [driftLam, driftState]

private lemma driftX_succ_zero_coord (k : ℕ) :
    (driftX (k + 1) 0) 0 = driftXStep0 ((driftZ k 0) 0) ((driftLam k 0) 0) := by
  simp [driftX, driftNextX, toLp_fin1_apply]

private lemma driftX_succ_one_coord (k : ℕ) :
    (driftX (k + 1) 1) 0 = driftXStep1 ((driftZ k 1) 0) ((driftLam k 1) 0) := by
  simp [driftX, driftNextX, toLp_fin1_apply]

/-- Initial values of the linear-drift trajectory are zero: `driftX 0 = 0`, `driftZ 0 = 0`, and
`driftLam 0 = 0`. -/
theorem driftTraj_zero : driftX 0 = 0 ∧ driftZ 0 = 0 ∧ driftLam 0 = 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [driftZ, driftState]
  · simp [driftLam, driftState]

/-- Exact quantized average consensus update law for `driftZ (k + 1)` with `Δ = 1` and `ρ = 1`. -/
theorem driftZ_succ_eq (k : ℕ) :
    driftZ (k + 1) = constNetworkVec (Fin 2)
      ((WithLp.equiv 2 (Fin 1 → ℝ)).symm
        ![((1 : ℚ) : ℝ) * (Int.floor (((asymQuant (1 : ℚ)
          ((driftX (k + 1) 0 + (1 : ℝ)⁻¹ • driftLam k 0) 0) +
            asymQuant (1 : ℚ)
              ((driftX (k + 1) 1 + (1 : ℝ)⁻¹ • driftLam k 1) 0) : ℤ) : ℝ) / 2) : ℝ)]) := by
  simp only [driftZ, driftState, driftNextZ, driftX, driftLam]

/-- Dual ascent update law for `driftLam (k + 1)` with `ρ = 1`. -/
theorem driftLam_succ_eq (k : ℕ) :
    driftLam (k + 1) = driftLam k + (1 : ℝ) • (driftX (k + 1) - driftZ (k + 1)) := by
  simp only [driftLam, driftState, driftX, driftZ]

/-- Every iterate `driftX (k + 1) i` globally minimizes the local ADMM `x`-subproblem
`u ↦ driftCost i u + ⟪driftLam k i, u⟫_ℝ + (1 / 2) * ‖u - driftZ k i‖ ^ 2`. -/
theorem driftX_succ_isMin (k : ℕ) (i : Fin 2) (u : EuclideanSpace ℝ (Fin 1)) :
    driftCost i (driftX (k + 1) i) + ⟪driftLam k i, driftX (k + 1) i⟫_ℝ +
        ((1 : ℝ) / 2) * ‖driftX (k + 1) i - driftZ k i‖ ^ 2 ≤
      driftCost i u + ⟪driftLam k i, u⟫_ℝ + ((1 : ℝ) / 2) * ‖u - driftZ k i‖ ^ 2 := by
  have hx0 := driftX_succ_zero_coord k
  have hx1 := driftX_succ_one_coord k
  rw [inner_fin1, inner_fin1, fin1_norm_sq_eq, fin1_norm_sq_eq, PiLp.sub_apply, PiLp.sub_apply]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [driftCost_zero, driftCost_zero, driftCost0_def, driftCost0_def, hx0]
    exact driftXStep0_isMin ((driftZ k 0) 0) ((driftLam k 0) 0) (u 0)
  · rw [driftCost_one, driftCost_one, driftCost1_def, driftCost1_def, hx1]
    exact driftXStep1_isMin ((driftZ k 1) 0) ((driftLam k 1) 0) (u 0)

private lemma asymQuant_one_eq_floor (r : ℝ) : asymQuant (1 : ℚ) r = Int.floor r := by
  rw [asymQuant_def, Rat.cast_one, div_one]

private lemma driftTraj_step_one :
    (driftX 1 0) 0 = -(9 / 100 : ℝ) ∧ (driftX 1 1) 0 = (1 / 10 : ℝ) ∧
      (driftZ 1 0) 0 = -1 ∧ (driftZ 1 1) 0 = -1 ∧
      (driftLam 1 0) 0 = 91 / 100 ∧ (driftLam 1 1) 0 = 11 / 10 := by
  have hz0_coord : (driftZ 0 0) 0 = 0 := by simp [driftTraj_zero.2.1]
  have hz1_coord : (driftZ 0 1) 0 = 0 := by simp [driftTraj_zero.2.1]
  have hl0_coord := driftLam_zero_coord 0
  have hl1_coord := driftLam_zero_coord 1
  have hx0 : (driftX 1 0) 0 = -(9 / 100 : ℝ) := by
    rw [driftX_succ_zero_coord 0, hz0_coord, hl0_coord]
    norm_num [driftXStep0]
  have hx1 : (driftX 1 1) 0 = (1 / 10 : ℝ) := by
    rw [driftX_succ_one_coord 0, hz1_coord, hl1_coord]
    norm_num [driftXStep1]
  have hq0 : asymQuant (1 : ℚ) ((driftX (0 + 1) 0 + (1 : ℝ)⁻¹ • driftLam 0 0) 0) = -1 := by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0, hl0_coord, mul_zero, add_zero,
      asymQuant_one_eq_floor]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hq1 : asymQuant (1 : ℚ) ((driftX (0 + 1) 1 + (1 : ℝ)⁻¹ • driftLam 0 1) 0) = 0 := by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx1, hl1_coord, mul_zero, add_zero,
      asymQuant_one_eq_floor]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hz : driftZ 1 = constNetworkVec (Fin 2) ((WithLp.equiv 2 (Fin 1 → ℝ)).symm ![-1]) := by
    rw [driftZ_succ_eq 0, hq0, hq1]
    congr 1
    have hfl : Int.floor ((((-1 + 0 : ℤ) : ℝ) / 2)) = -1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl]
    simp
  have hz0 : (driftZ 1 0) 0 = -1 := by rw [hz, constNetworkVec_apply]; rfl
  have hz1 : (driftZ 1 1) 0 = -1 := by rw [hz, constNetworkVec_apply]; rfl
  have hlam0 : (driftLam 1 0) 0 = 91 / 100 := by
    simp only [driftLam_succ_eq 0, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hl0_coord, hx0, hz0]
    norm_num
  have hlam1 : (driftLam 1 1) 0 = 11 / 10 := by
    simp only [driftLam_succ_eq 0, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hl1_coord, hx1, hz1]
    norm_num
  exact ⟨hx0, hx1, hz0, hz1, hlam0, hlam1⟩

private lemma driftTraj_step_two :
    (driftX 2 0) 0 = -2 ∧ (driftX 2 1) 0 = -(199 / 100 : ℝ) ∧
      (driftZ 2 0) 0 = -2 ∧ (driftZ 2 1) 0 = -2 ∧
      (driftLam 2 0) 0 = 91 / 100 ∧ (driftLam 2 1) 0 = 111 / 100 := by
  obtain ⟨_, _, hz10, hz11, hlam10, hlam11⟩ := driftTraj_step_one
  have hx0 : (driftX 2 0) 0 = -2 := by
    rw [driftX_succ_zero_coord 1, hz10, hlam10]
    norm_num [driftXStep0]
  have hx1 : (driftX 2 1) 0 = -(199 / 100 : ℝ) := by
    rw [driftX_succ_one_coord 1, hz11, hlam11]
    norm_num [driftXStep1]
  have hq0 : asymQuant (1 : ℚ) ((driftX (1 + 1) 0 + (1 : ℝ)⁻¹ • driftLam 1 0) 0) = -2 := by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change asymQuant 1 ((driftX 2 0) 0 + 1⁻¹ * (driftLam 1 0) 0) = -2
    rw [hx0, hlam10, asymQuant_one_eq_floor]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hq1 : asymQuant (1 : ℚ) ((driftX (1 + 1) 1 + (1 : ℝ)⁻¹ • driftLam 1 1) 0) = -1 := by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change asymQuant 1 ((driftX 2 1) 0 + 1⁻¹ * (driftLam 1 1) 0) = -1
    rw [hx1, hlam11, asymQuant_one_eq_floor]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hz : driftZ 2 = constNetworkVec (Fin 2) ((WithLp.equiv 2 (Fin 1 → ℝ)).symm ![-2]) := by
    rw [driftZ_succ_eq 1, hq0, hq1]
    congr 1
    have hfl : Int.floor ((((-2 + -1 : ℤ) : ℝ) / 2)) = -2 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl]
    simp
  have hz0 : (driftZ 2 0) 0 = -2 := by rw [hz, constNetworkVec_apply]; rfl
  have hz1 : (driftZ 2 1) 0 = -2 := by rw [hz, constNetworkVec_apply]; rfl
  have hlam0 : (driftLam 2 0) 0 = 91 / 100 := by
    simp only [driftLam_succ_eq 1, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hx0, hz0, hlam10]
    norm_num
  have hlam1 : (driftLam 2 1) 0 = 111 / 100 := by
    simp only [driftLam_succ_eq 1, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hx1, hz1, hlam11]
    norm_num
  exact ⟨hx0, hx1, hz0, hz1, hlam0, hlam1⟩

private lemma driftTraj_succ_of_ge_two {k : ℕ}
    (hz0 : (driftZ k 0) 0 = -(k : ℝ)) (hz1 : (driftZ k 1) 0 = -(k : ℝ))
    (hlam0 : (driftLam k 0) 0 = 91 / 100) (hlam1 : (driftLam k 1) 0 = 111 / 100) :
    (driftX (k + 1) 0) 0 = -((k + 1 : ℕ) : ℝ) ∧
      (driftX (k + 1) 1) 0 = -((k + 1 : ℕ) : ℝ) ∧
      (driftZ (k + 1) 0) 0 = -((k + 1 : ℕ) : ℝ) ∧
      (driftZ (k + 1) 1) 0 = -((k + 1 : ℕ) : ℝ) ∧
      (driftLam (k + 1) 0) 0 = 91 / 100 ∧
      (driftLam (k + 1) 1) 0 = 111 / 100 := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hx0 : (driftX (k + 1) 0) 0 = -((k + 1 : ℕ) : ℝ) := by
    rw [driftX_succ_zero_coord k, hz0, hlam0]
    dsimp only [driftXStep0]
    have hc1 : ¬ (0 : ℝ) ≤ -(k : ℝ) - 91 / 100 - 1 / 10 := by linarith
    have hc2 : ¬ -(1 / 100 : ℝ) ≤ -(k : ℝ) - 91 / 100 - 1 / 10 := by linarith
    split_ifs <;> try contradiction
    push_cast
    ring
  have hx1 : (driftX (k + 1) 1) 0 = -((k + 1 : ℕ) : ℝ) := by
    rw [driftX_succ_one_coord k, hz1, hlam1]
    dsimp only [driftXStep1]
    have hc1 : ¬ (0 : ℝ) ≤ -(k : ℝ) - 111 / 100 + 1 / 10 := by linarith
    have hc2 : ¬ -(1 / 100 : ℝ) ≤ -(k : ℝ) - 111 / 100 + 1 / 10 := by linarith
    split_ifs <;> try contradiction
    push_cast
    ring
  have hq0 : asymQuant (1 : ℚ) ((driftX (k + 1) 0 + (1 : ℝ)⁻¹ • driftLam k 0) 0) =
      -((k + 1 : ℕ) : ℤ) := by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0, hlam0, asymQuant_one_eq_floor]
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  have hq1 : asymQuant (1 : ℚ) ((driftX (k + 1) 1 + (1 : ℝ)⁻¹ • driftLam k 1) 0) = -(k : ℤ) := by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx1, hlam1, asymQuant_one_eq_floor]
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  have hfl : Int.floor ((((-((k + 1 : ℕ) : ℤ) + -(k : ℤ) : ℤ) : ℝ) / 2)) =
      -((k + 1 : ℕ) : ℤ) := by
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  have hz : driftZ (k + 1) = constNetworkVec (Fin 2)
      ((WithLp.equiv 2 (Fin 1 → ℝ)).symm ![-((k + 1 : ℕ) : ℝ)]) := by
    rw [driftZ_succ_eq k, hq0, hq1, hfl]
    congr 1
    simp
  have hz0' : (driftZ (k + 1) 0) 0 = -((k + 1 : ℕ) : ℝ) := by
    rw [hz, constNetworkVec_apply]; rfl
  have hz1' : (driftZ (k + 1) 1) 0 = -((k + 1 : ℕ) : ℝ) := by
    rw [hz, constNetworkVec_apply]; rfl
  have hlam0' : (driftLam (k + 1) 0) 0 = 91 / 100 := by
    simp only [driftLam_succ_eq k, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      hx0, hz0', hlam0]
    ring
  have hlam1' : (driftLam (k + 1) 1) 0 = 111 / 100 := by
    simp only [driftLam_succ_eq k, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      hx1, hz1', hlam1]
    ring
  exact ⟨hx0, hx1, hz0', hz1', hlam0', hlam1'⟩

/-- Closed form for `driftZ`, `driftX`, and `driftLam` for all `k ≥ 2`:
`driftZ k` and `driftX (k + 1)` drift linearly at `-(k : ℝ)` and `-((k + 1 : ℕ) : ℝ)`, while the
dual multiplier freezes at `(91 / 100, 111 / 100)`. -/
theorem driftTraj_closed_form {k : ℕ} (hk : 2 ≤ k) :
    (driftZ k 0) 0 = -(k : ℝ) ∧ (driftZ k 1) 0 = -(k : ℝ) ∧
      (driftX (k + 1) 0) 0 = -((k + 1 : ℕ) : ℝ) ∧
      (driftX (k + 1) 1) 0 = -((k + 1 : ℕ) : ℝ) ∧
      (driftLam k 0) 0 = 91 / 100 ∧ (driftLam k 1) 0 = 111 / 100 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hbase : ∀ n : ℕ,
      (driftZ (n + 2) 0) 0 = -((n + 2 : ℕ) : ℝ) ∧
        (driftZ (n + 2) 1) 0 = -((n + 2 : ℕ) : ℝ) ∧
        (driftLam (n + 2) 0) 0 = 91 / 100 ∧ (driftLam (n + 2) 1) 0 = 111 / 100 := by
    intro n
    induction n with
    | zero =>
        obtain ⟨_, _, hz0, hz1, hlam0, hlam1⟩ := driftTraj_step_two
        exact ⟨by simpa using hz0, by simpa using hz1, hlam0, hlam1⟩
    | succ n ih =>
        obtain ⟨_, _, hz0', hz1', hlam0', hlam1'⟩ :=
          driftTraj_succ_of_ge_two ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
        exact ⟨hz0', hz1', hlam0', hlam1'⟩
  obtain ⟨hz0, hz1, hlam0, hlam1⟩ := hbase m
  obtain ⟨hx0, hx1, _, _, _, _⟩ := driftTraj_succ_of_ge_two hz0 hz1 hlam0 hlam1
  exact ⟨hz0, hz1, hx0, hx1, hlam0, hlam1⟩

private lemma driftZ_mem_exactConsensus (k : ℕ) :
    driftZ k ∈ exactConsensusSet (Fin 2) (EuclideanSpace ℝ (Fin 1)) := by
  cases k with
  | zero =>
      rw [driftTraj_zero.2.1]
      intro i j
      rfl
  | succ k =>
      rw [driftZ_succ_eq k]
      exact constNetworkVec_mem_exactConsensusSet (Fin 2) _

private lemma driftZ_coord_all (k : ℕ) (i : Fin 2) : (driftZ k i) 0 = -(k : ℝ) := by
  rcases Nat.lt_trichotomy k 2 with hk2 | rfl | hk2
  · interval_cases k
    · have hz0 : driftZ 0 = 0 := driftTraj_zero.2.1
      rw [hz0]
      simp
    · obtain ⟨_, _, hz10, hz11, _, _⟩ := driftTraj_step_one
      fin_cases i
      · simpa using hz10
      · simpa using hz11
  · obtain ⟨_, _, hz20, hz21, _, _⟩ := driftTraj_step_two
    fin_cases i
    · simpa using hz20
    · simpa using hz21
  · obtain ⟨hz0, hz1, _⟩ := driftTraj_closed_form hk2.le
    fin_cases i
    · exact hz0
    · exact hz1

private lemma piLp_fin1_sum_apply
    (f : ℕ → NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1))) (k : ℕ) (i : Fin 2) :
    ((∑ s ∈ Finset.range k, f s) i) 0 = ∑ s ∈ Finset.range k, (f s i) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, PiLp.add_apply, PiLp.add_apply, ih]

private lemma sum_neg_succ_eq (k : ℕ) :
    ∑ s ∈ Finset.range k, -((s + 1 : ℕ) : ℝ) = -((k : ℝ) * ((k : ℝ) + 1) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma driftAvg_coords {k : ℕ} (hk : 2 ≤ k) :
    (ADMM.ergodicAvg driftZ k 0) 0 = -((k : ℝ) + 1) / 2 ∧
      (ADMM.ergodicAvg driftZ k 1) 0 = -((k : ℝ) + 1) / 2 ∧
      (ADMM.ergodicAvg driftX k 0) 0 = -((k : ℝ) + 1) / 2 + (91 / 100 : ℝ) / (k : ℝ) ∧
      (ADMM.ergodicAvg driftX k 1) 0 = -((k : ℝ) + 1) / 2 + (111 / 100 : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hk)
  have hz_eval : ∀ i : Fin 2, (ADMM.ergodicAvg driftZ k i) 0 = -((k : ℝ) + 1) / 2 := fun i ↦ by
    rw [ADMM.ergodicAvg_def, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      piLp_fin1_sum_apply]
    simp_rw [driftZ_coord_all _ i]
    rw [sum_neg_succ_eq k]
    field_simp [hk_pos.ne']
  have hsum_diff : ∑ s ∈ Finset.range k, (driftX (s + 1) - driftZ (s + 1)) = driftLam k := by
    have hstep : ∀ s : ℕ, driftX (s + 1) - driftZ (s + 1) = driftLam (s + 1) - driftLam s :=
      fun s ↦ by rw [driftLam_succ_eq s, one_smul, add_sub_cancel_left]
    simp_rw [hstep, Finset.sum_range_sub]
    rw [driftTraj_zero.2.2, sub_zero]
  have hdiff_avg : ADMM.ergodicAvg driftX k - ADMM.ergodicAvg driftZ k =
      (k : ℝ)⁻¹ • driftLam k := by
    rw [← ADMM.ergodicAvg_sub, ADMM.ergodicAvg_def, hsum_diff]
  obtain ⟨_, _, _, _, hlam0, hlam1⟩ := driftTraj_closed_form hk
  have hx0 : (ADMM.ergodicAvg driftX k 0) 0 =
      -((k : ℝ) + 1) / 2 + (91 / 100 : ℝ) / (k : ℝ) := by
    have hsub := congrArg (fun v : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)) ↦ (v 0) 0)
      hdiff_avg
    rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      hz_eval 0, hlam0] at hsub
    linarith [div_eq_inv_mul (91 / 100 : ℝ) (k : ℝ)]
  have hx1 : (ADMM.ergodicAvg driftX k 1) 0 =
      -((k : ℝ) + 1) / 2 + (111 / 100 : ℝ) / (k : ℝ) := by
    have hsub := congrArg (fun v : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)) ↦ (v 1) 0)
      hdiff_avg
    rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      hz_eval 1, hlam1] at hsub
    linarith [div_eq_inv_mul (111 / 100 : ℝ) (k : ℝ)]
  exact ⟨hz_eval 0, hz_eval 1, hx0, hx1⟩

private lemma driftTraj_gap_ge {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) / 100 ≤
      (distLagrangian driftCost (3 : ℝ) (ADMM.ergodicAvg driftX k)
          (ADMM.ergodicAvg driftZ k) driftLamStar).toReal -
        (distLagrangian driftCost (3 : ℝ) driftXStar driftZStar driftLamStar).toReal := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hk)
  have hk_pos_nat : 0 < k := lt_of_lt_of_le (by omega) hk
  have hz_mem : ADMM.ergodicAvg driftZ k ∈
      consensusToleranceSet (Fin 2) (EuclideanSpace ℝ (Fin 1)) 3 := by
    refine exactConsensusSet_subset_consensusToleranceSet _ _ (by norm_num) ?_
    exact ADMM.ergodicAvg_mem_of_convex (convex_exactConsensusSet _ _) hk_pos_nat
      fun s _ ↦ driftZ_mem_exactConsensus (s + 1)
  rw [distLagrangian_eq_of_mem driftCost _ driftLamStar hz_mem,
    distLagrangian_eq_of_mem driftCost _ driftLamStar driftZStar_mem_tolerance,
    EReal.toReal_coe, EReal.toReal_coe]
  have hstar : sumLocalCost driftCost driftXStar + ⟪driftLamStar, driftXStar - driftZStar⟫_ℝ =
      -(3 / 10 : ℝ) := by
    rw [show driftXStar - driftZStar = 0 by exact sub_self _, inner_zero_right, add_zero,
      sumLocalCost_def, Fin.sum_univ_two, driftCost_zero, driftCost_one,
      driftCost0_def, driftCost1_def]
    simp only [driftXStar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      toLp_fin1_apply]
    norm_num
  obtain ⟨hz0, hz1, hx0, hx1⟩ := driftAvg_coords hk
  have hsumX : sumLocalCost driftCost (ADMM.ergodicAvg driftX k) ≥
      (9 / 100 : ℝ) * (ADMM.ergodicAvg driftX k 0) 0 -
        (11 / 100 : ℝ) * (ADMM.ergodicAvg driftX k 1) 0 := by
    rw [sumLocalCost_def, Fin.sum_univ_two, driftCost_zero, driftCost_one,
      driftCost0_def, driftCost1_def]
    linarith [le_max_right (0 : ℝ) (-(1 / 100 : ℝ) * (ADMM.ergodicAvg driftX k 0) 0),
      le_max_right (0 : ℝ) (-(1 / 100 : ℝ) * (ADMM.ergodicAvg driftX k 1) 0)]
  have hin : ⟪driftLamStar, ADMM.ergodicAvg driftX k - ADMM.ergodicAvg driftZ k⟫_ℝ =
      -(1 / 10 : ℝ) * ((ADMM.ergodicAvg driftX k 0) 0 - (ADMM.ergodicAvg driftZ k 0) 0) +
        (1 / 10 : ℝ) * ((ADMM.ergodicAvg driftX k 1) 0 - (ADMM.ergodicAvg driftZ k 1) 0) := by
    rw [networkVec_fin2_fin1_inner]
    simp only [driftLamStar, PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, toLp_fin1_apply]
  have hrem_le : (202 / 10000 : ℝ) / (k : ℝ) ≤ 31 / 100 := by
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_le_iff₀ hk_pos]
    linarith
  rw [hstar, hin, hx0, hx1, hz0, hz1] at *
  have halg : (9 / 100 : ℝ) * (-((k : ℝ) + 1) / 2 + (91 / 100 : ℝ) / (k : ℝ)) -
      (11 / 100 : ℝ) * (-((k : ℝ) + 1) / 2 + (111 / 100 : ℝ) / (k : ℝ)) +
      (-(1 / 10 : ℝ) * (-((k : ℝ) + 1) / 2 + (91 / 100 : ℝ) / (k : ℝ) - -((k : ℝ) + 1) / 2) +
        (1 / 10 : ℝ) * (-((k : ℝ) + 1) / 2 + (111 / 100 : ℝ) / (k : ℝ) - -((k : ℝ) + 1) / 2)) -
      -(3 / 10 : ℝ) =
      (k : ℝ) / 100 + (31 / 100 : ℝ) - (202 / 10000 : ℝ) / (k : ℝ) := by
    ring
  linarith

/-- **Linear-drift counterexample under fixed quantization $\Delta = \epsilon / 3$**:
on the strongly connected digraph `completeLooplessFinTwo` over `Fin 2` with
`E = EuclideanSpace ℝ (Fin 1)`, `ε = 3`, `Δ = 1 = ε / 3`, and `ρ = 1`, all local costs are convex
on `Set.univ`, `(driftXStar, driftZStar, driftLamStar)` is a distributed Lagrangian saddle point,
and the trajectory `(driftX, driftZ, driftLam)` satisfies the exact nodewise `x`-minimization,
quantized average consensus, and dual ascent updates while drifting linearly (`driftZ k 0 0 = -k`
for `k ≥ 2`) so that its ergodic Lagrangian gap exceeds the `1/k + C * (2 * Δ * √n)` bound for
every constant `C : ℝ` at sufficiently large `k`. -/
theorem counterexample_theorem1_linear_drift :
    let V := Fin 2
    let E := EuclideanSpace ℝ (Fin 1)
    let D := completeLooplessFinTwo
    let ε : ℚ := 3
    let Δ : ℚ := 1
    let ρ : ℝ := 1
    (∀ v : V, ¬ D.Adj v v) ∧
      (∀ u v : V, Relation.ReflTransGen D.Adj u v) ∧
      Δ = ε / 3 ∧
      (∀ i : V, ConvexOn ℝ Set.univ (driftCost i)) ∧
      IsDistSaddlePoint driftCost (ε : ℝ) driftXStar driftZStar driftLamStar ∧
      (∀ k : ℕ, ∀ i : V, ∀ u : E,
        driftCost i (driftX (k + 1) i) + ⟪driftLam k i, driftX (k + 1) i⟫_ℝ +
            (ρ / 2) * ‖driftX (k + 1) i - driftZ k i‖ ^ 2 ≤
          driftCost i u + ⟪driftLam k i, u⟫_ℝ + (ρ / 2) * ‖u - driftZ k i‖ ^ 2) ∧
      (∀ k : ℕ, driftZ (k + 1) = constNetworkVec V
        ((WithLp.equiv 2 (Fin 1 → ℝ)).symm
          ![(Δ : ℝ) * (Int.floor (((asymQuant Δ
            ((driftX (k + 1) 0 + ρ⁻¹ • driftLam k 0) 0) +
              asymQuant Δ
                ((driftX (k + 1) 1 + ρ⁻¹ • driftLam k 1) 0) : ℤ) : ℝ) / 2) : ℝ)])) ∧
      (∀ k : ℕ, driftLam (k + 1) = driftLam k + ρ • (driftX (k + 1) - driftZ (k + 1))) ∧
      (∀ k : ℕ, 2 ≤ k →
        (driftZ k 0) 0 = -(k : ℝ) ∧ (driftZ k 1) 0 = -(k : ℝ) ∧
          (driftX (k + 1) 0) 0 = -((k + 1 : ℕ) : ℝ) ∧
          (driftX (k + 1) 1) 0 = -((k + 1 : ℕ) : ℝ) ∧
          (driftLam k 0) 0 = 91 / 100 ∧ (driftLam k 1) 0 = 111 / 100) ∧
      (∀ C : ℝ, ∃ k : ℕ, 0 < k ∧
        (distLagrangian driftCost (ε : ℝ) (ADMM.ergodicAvg driftX k)
            (ADMM.ergodicAvg driftZ k) driftLamStar).toReal -
          (distLagrangian driftCost (ε : ℝ) driftXStar driftZStar driftLamStar).toReal >
          (1 / (k : ℝ)) * ((1 / (2 * ρ)) * ‖driftLamStar - driftLam 0‖ ^ 2 +
            (ρ / 2) * ‖driftXStar - driftZ 0‖ ^ 2) +
            C * (2 * (Δ : ℝ) * Real.sqrt (Fintype.card V))) := by
  dsimp only
  refine ⟨isLoopless_completeLooplessFinTwo, isStronglyConnected_completeLooplessFinTwo.1,
    by norm_num, convexOn_driftCost, isDistSaddlePoint_driftCost, driftX_succ_isMin, driftZ_succ_eq,
    driftLam_succ_eq, fun _ hk ↦ driftTraj_closed_form hk, fun C ↦ ?_⟩
  set D₀ : ℝ := (1 / (2 * (1 : ℝ))) * ‖driftLamStar - driftLam 0‖ ^ 2 +
    ((1 : ℝ) / 2) * ‖driftXStar - driftZ 0‖ ^ 2
  set errTerm : ℝ := 2 * ((1 : ℚ) : ℝ) * Real.sqrt (Fintype.card (Fin 2))
  set B₀ : ℝ := D₀ + max 0 C * errTerm
  set k : ℕ := max 2 (Nat.ceil (100 * B₀) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_pos_nat : 0 < k := lt_of_lt_of_le (by omega) hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hD₀_nonneg : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have herr_nonneg : 0 ≤ errTerm := by dsimp only [errTerm]; positivity
  have hk_gt : 100 * B₀ < (k : ℝ) := by
    have hceil : 100 * B₀ ≤ (Nat.ceil (100 * B₀) : ℝ) := Nat.le_ceil _
    have hk_le : ((Nat.ceil (100 * B₀) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (100 * B₀) + 1)
    push_cast at hk_le
    linarith
  have hdiv_le : (1 / (k : ℝ)) * D₀ ≤ D₀ := by
    rw [one_div]
    exact mul_le_of_le_one_left hD₀_nonneg (inv_le_one_of_one_le₀ hk_ge_one)
  have hC_le : C * errTerm ≤ max 0 C * errTerm :=
    mul_le_mul_of_nonneg_right (le_max_right 0 C) herr_nonneg
  have hgap := driftTraj_gap_ge hk2
  have h1 : (1 / (k : ℝ)) * D₀ + C * errTerm ≤ B₀ := by
    dsimp only [B₀]
    linarith [hdiv_le, hC_le]
  have h2 : B₀ < (k : ℝ) / 100 := by linarith [hk_gt]
  refine ⟨k, hk_pos_nat, ?_⟩
  change (1 / (k : ℝ)) * D₀ + C * errTerm < _
  linarith [h1, h2, hgap]

end LinearDrift

/-! ### 2. `C_ε` vs `C_0` Mismatch as `Δ → 0⁺` with Fixed `ε > 0` -/

section CepsVsC0

/-- Smooth strictly convex quadratic local cost family on `Fin 2`:
`f₀(x) = (x 0 - 10) ^ 2` and `f₁(x) = (x 0 + 10) ^ 2`. -/
def quadGapCost (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if i = 0 then (x 0 - 10) ^ 2 else (x 0 + 10) ^ 2

/-- Evaluation of `quadGapCost` at node `0`. -/
@[simp] theorem quadGapCost_zero (x : EuclideanSpace ℝ (Fin 1)) :
    quadGapCost 0 x = (x 0 - 10) ^ 2 := rfl

/-- Evaluation of `quadGapCost` at node `1`. -/
@[simp] theorem quadGapCost_one (x : EuclideanSpace ℝ (Fin 1)) :
    quadGapCost 1 x = (x 0 + 10) ^ 2 := rfl

/-- Every node's local cost `quadGapCost i` is convex on `Set.univ`. -/
theorem convexOn_quadGapCost : ∀ i : Fin 2, ConvexOn ℝ Set.univ (quadGapCost i) := by
  intro i
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : (a • x + b • y) 0 = a * x 0 + b * y 0 := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  fin_cases i
  · simp only [smul_eq_mul]
    change ((a • x + b • y) 0 - 10) ^ 2 ≤ a * (x 0 - 10) ^ 2 + b * (y 0 - 10) ^ 2
    rw [hlin]
    have hshift : a * x 0 + b * y 0 - 10 = a * (x 0 - 10) + b * (y 0 - 10) := by
      calc a * x 0 + b * y 0 - 10 = a * x 0 + b * y 0 - (a + b) * 10 := by rw [hab, one_mul]
        _ = a * (x 0 - 10) + b * (y 0 - 10) := by ring
    rw [hshift]
    nlinarith [sq_nonneg ((x 0 - 10) - (y 0 - 10)), mul_nonneg ha hb]
  · simp only [smul_eq_mul]
    change ((a • x + b • y) 0 + 10) ^ 2 ≤ a * (x 0 + 10) ^ 2 + b * (y 0 + 10) ^ 2
    rw [hlin]
    have hshift : a * x 0 + b * y 0 + 10 = a * (x 0 + 10) + b * (y 0 + 10) := by
      calc a * x 0 + b * y 0 + 10 = a * x 0 + b * y 0 + (a + b) * 10 := by rw [hab, one_mul]
        _ = a * (x 0 + 10) + b * (y 0 + 10) := by ring
    rw [hshift]
    nlinarith [sq_nonneg ((x 0 + 10) - (y 0 + 10)), mul_nonneg ha hb]

/-- Optimal primal `X`-point for `quadGapCost` at tolerance `ε = 1`:
`X*_0 = [1 / 2]`, `X*_1 = [-1 / 2]`. -/
noncomputable def quadGapXStar : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)) :=
  WithLp.toLp 2 ![!₂[(1 / 2 : ℝ)], !₂[-(1 / 2 : ℝ)]]

/-- Optimal primal `z`-point for `quadGapCost` at tolerance `ε = 1`, equal to `quadGapXStar`. -/
noncomputable def quadGapZStar : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)) := quadGapXStar

/-- Optimal Lagrange multiplier for `quadGapCost` at tolerance `ε = 1`:
`λ*_0 = [19]`, `λ*_1 = [-19]`. -/
noncomputable def quadGapLamStar : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)) :=
  WithLp.toLp 2 ![!₂[(19 : ℝ)], !₂[-(19 : ℝ)]]

private lemma quadGapZStar_mem_tolerance :
    quadGapZStar ∈ consensusToleranceSet (Fin 2) (EuclideanSpace ℝ (Fin 1)) 1 := by
  intro i j
  have h01 : ‖quadGapZStar 0 - quadGapZStar 1‖ = 1 := by
    rw [norm_fin1_eq_abs, PiLp.sub_apply]
    simp only [quadGapZStar, quadGapXStar, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, toLp_fin1_apply]
    norm_num
  fin_cases i <;> fin_cases j
  · simp
  · exact h01.le
  · rw [norm_sub_rev]; exact h01.le
  · simp

/-- `(quadGapXStar, quadGapZStar, quadGapLamStar)` is a distributed Lagrangian saddle point for
`quadGapCost` at consensus tolerance `ε = 1`. -/
theorem isDistSaddlePoint_quadGapCost :
    IsDistSaddlePoint quadGapCost (1 : ℝ) quadGapXStar quadGapZStar quadGapLamStar := by
  rw [isDistSaddlePoint_iff]
  refine ⟨fun lam ↦ ?_, fun X z ↦ ?_⟩
  · rw [distLagrangian_eq_of_mem quadGapCost quadGapXStar lam quadGapZStar_mem_tolerance,
      distLagrangian_eq_of_mem quadGapCost quadGapXStar quadGapLamStar quadGapZStar_mem_tolerance]
    simp [quadGapZStar]
  · by_cases hz : z ∈ consensusToleranceSet (Fin 2) (EuclideanSpace ℝ (Fin 1)) 1
    · rw [distLagrangian_eq_of_mem quadGapCost quadGapXStar quadGapLamStar
          quadGapZStar_mem_tolerance,
        distLagrangian_eq_of_mem quadGapCost X quadGapLamStar hz, EReal.coe_le_coe_iff]
      have hdiff : quadGapXStar - quadGapZStar = 0 := sub_self _
      rw [hdiff, inner_zero_right, add_zero]
      have hcoord : (z 0) 0 - (z 1) 0 ≤ 1 := by
        have hz01 : ‖z 0 - z 1‖ ≤ 1 := hz 0 1
        rw [norm_fin1_eq_abs, PiLp.sub_apply] at hz01
        exact (le_abs_self _).trans hz01
      have hstar : sumLocalCost quadGapCost quadGapXStar = 361 / 2 := by
        rw [sumLocalCost_def, Fin.sum_univ_two, quadGapCost_zero, quadGapCost_one]
        simp only [quadGapXStar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          toLp_fin1_apply]
        norm_num
      have hsumX : sumLocalCost quadGapCost X =
          ((X 0) 0 - 10) ^ 2 + ((X 1) 0 + 10) ^ 2 := by
        rw [sumLocalCost_def, Fin.sum_univ_two, quadGapCost_zero, quadGapCost_one]
      have hin : ⟪quadGapLamStar, X - z⟫_ℝ =
          19 * ((X 0) 0 - (z 0) 0) - 19 * ((X 1) 0 - (z 1) 0) := by
        rw [networkVec_fin2_fin1_inner]
        simp only [quadGapLamStar, PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, toLp_fin1_apply]
        ring
      rw [hstar, hsumX, hin]
      nlinarith [sq_nonneg ((X 0) 0 - 1 / 2), sq_nonneg ((X 1) 0 + 1 / 2)]
    · rw [distLagrangian_of_notMem quadGapCost X quadGapLamStar hz]
      exact le_top

/-- For ANY primal sequence `X`, ANY sequence `z` taking values in `exactConsensusSet (Fin 2) E`,
and ANY horizon `k > 0`, the ergodic Lagrangian gap at `(quadGapXStar, quadGapZStar,
quadGapLamStar)` is bounded below by `19`. -/
theorem quadGap_exactConsensus_ergodic_gap_ge
    (X z : ℕ → NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 1)))
    (hz_exact : ∀ s : ℕ, z s ∈ exactConsensusSet (Fin 2) (EuclideanSpace ℝ (Fin 1)))
    {k : ℕ} (hk : 0 < k) :
    (19 : ℝ) ≤
      (distLagrangian quadGapCost (1 : ℝ) (ADMM.ergodicAvg X k)
          (ADMM.ergodicAvg z k) quadGapLamStar).toReal -
        (distLagrangian quadGapCost (1 : ℝ) quadGapXStar quadGapZStar quadGapLamStar).toReal := by
  have hz_avg_exact : ADMM.ergodicAvg z k ∈
      exactConsensusSet (Fin 2) (EuclideanSpace ℝ (Fin 1)) :=
    ADMM.ergodicAvg_mem_of_convex (convex_exactConsensusSet _ _) hk fun s _ ↦ hz_exact (s + 1)
  have hz_avg_mem : ADMM.ergodicAvg z k ∈
      consensusToleranceSet (Fin 2) (EuclideanSpace ℝ (Fin 1)) 1 :=
    exactConsensusSet_subset_consensusToleranceSet _ _ (by norm_num) hz_avg_exact
  have hz_eq : ADMM.ergodicAvg z k 0 = ADMM.ergodicAvg z k 1 := hz_avg_exact 0 1
  rw [distLagrangian_eq_of_mem quadGapCost _ quadGapLamStar hz_avg_mem,
    distLagrangian_eq_of_mem quadGapCost _ quadGapLamStar quadGapZStar_mem_tolerance,
    EReal.toReal_coe, EReal.toReal_coe]
  have hstar : sumLocalCost quadGapCost quadGapXStar +
      ⟪quadGapLamStar, quadGapXStar - quadGapZStar⟫_ℝ = 361 / 2 := by
    rw [show quadGapXStar - quadGapZStar = 0 by exact sub_self _, inner_zero_right, add_zero,
      sumLocalCost_def, Fin.sum_univ_two, quadGapCost_zero, quadGapCost_one]
    simp only [quadGapXStar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      toLp_fin1_apply]
    norm_num
  have hsumX : sumLocalCost quadGapCost (ADMM.ergodicAvg X k) =
      ((ADMM.ergodicAvg X k 0) 0 - 10) ^ 2 + ((ADMM.ergodicAvg X k 1) 0 + 10) ^ 2 := by
    rw [sumLocalCost_def, Fin.sum_univ_two, quadGapCost_zero, quadGapCost_one]
  have hin : ⟪quadGapLamStar, ADMM.ergodicAvg X k - ADMM.ergodicAvg z k⟫_ℝ =
      19 * (ADMM.ergodicAvg X k 0) 0 - 19 * (ADMM.ergodicAvg X k 1) 0 := by
    rw [networkVec_fin2_fin1_inner]
    simp only [quadGapLamStar, PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, toLp_fin1_apply, hz_eq]
    ring
  rw [hstar, hsumX, hin]
  nlinarith [sq_nonneg ((ADMM.ergodicAvg X k 0) 0 - 1 / 2),
    sq_nonneg ((ADMM.ergodicAvg X k 1) 0 + 1 / 2)]

/-- **Exact-consensus vs $\varepsilon$-tolerance gap floor as $\Delta \to 0^+$**: for `V = Fin 2`,
`E = EuclideanSpace ℝ (Fin 1)`, `ε = 1`, `ρ = 1`, and strictly convex quadratic costs
`quadGapCost`, `(quadGapXStar, quadGapZStar, quadGapLamStar)` is a saddle point of
`distLagrangian`, every exact-consensus sequence `z` has ergodic Lagrangian gap `≥ 19` for every
`k > 0`, and for every `C : ℝ` and initial state `(X₀, z₀, lam₀)` there exist `Δ : ℚ`
(`0 < Δ` and `2 * (Δ : ℝ) < ε`) and `k > 0` such that the `1/k + max 0 C * (2 * Δ * √n)` upper
bound is strictly below `19` (and hence strictly below the ergodic Lagrangian gap). -/
theorem counterexample_theorem1_ceps_vs_c0 :
    let V := Fin 2
    let E := EuclideanSpace ℝ (Fin 1)
    let ε : ℝ := 1
    let ρ : ℝ := 1
    (∀ i : V, ConvexOn ℝ Set.univ (quadGapCost i)) ∧
      IsDistSaddlePoint quadGapCost ε quadGapXStar quadGapZStar quadGapLamStar ∧
      (∀ (X z : ℕ → NetworkVec V E),
        (∀ s : ℕ, z s ∈ exactConsensusSet V E) →
        ∀ k : ℕ, 0 < k →
          19 ≤ (distLagrangian quadGapCost ε (ADMM.ergodicAvg X k)
              (ADMM.ergodicAvg z k) quadGapLamStar).toReal -
            (distLagrangian quadGapCost ε quadGapXStar quadGapZStar quadGapLamStar).toReal) ∧
      (∀ (C : ℝ) (X₀ z₀ lam₀ : NetworkVec V E),
        ∃ (Δ : ℚ) (k : ℕ), 0 < Δ ∧ 2 * (Δ : ℝ) < ε ∧ 0 < k ∧
          (1 / (k : ℝ)) * ((1 / (2 * ρ)) * ‖quadGapLamStar - lam₀‖ ^ 2 +
            (ρ / 2) * ‖quadGapXStar - z₀‖ ^ 2) +
            max 0 C * (2 * (Δ : ℝ) * Real.sqrt (Fintype.card V)) < 19 ∧
          ∀ (X z : ℕ → NetworkVec V E),
            X 0 = X₀ → (∀ s : ℕ, z s ∈ exactConsensusSet V E) →
              (1 / (k : ℝ)) * ((1 / (2 * ρ)) * ‖quadGapLamStar - lam₀‖ ^ 2 +
                (ρ / 2) * ‖quadGapXStar - z₀‖ ^ 2) +
                max 0 C * (2 * (Δ : ℝ) * Real.sqrt (Fintype.card V)) <
                (distLagrangian quadGapCost ε (ADMM.ergodicAvg X k)
                    (ADMM.ergodicAvg z k) quadGapLamStar).toReal -
                  (distLagrangian quadGapCost ε quadGapXStar quadGapZStar
                    quadGapLamStar).toReal) := by
  dsimp only
  refine ⟨convexOn_quadGapCost, isDistSaddlePoint_quadGapCost,
    fun X z hz _ hk ↦ quadGap_exactConsensus_ergodic_gap_ge X z hz hk, fun C X₀ z₀ lam₀ ↦ ?_⟩
  set M : ℕ := Nat.ceil (max 0 C) + 4
  set Δ : ℚ := (1 : ℚ) / (M : ℚ)
  have hM_ge : (4 : ℝ) ≤ (M : ℝ) := by
    have h0 : 0 ≤ Nat.ceil (max 0 C) := Nat.zero_le _
    exact_mod_cast (show 4 ≤ Nat.ceil (max 0 C) + 4 by omega)
  have hM_pos_rat : (0 : ℚ) < (M : ℚ) := by
    exact_mod_cast (show 0 < M by omega)
  have hΔ_pos : (0 : ℚ) < Δ := div_pos zero_lt_one hM_pos_rat
  have hΔ_real : (Δ : ℝ) = 1 / (M : ℝ) := by push_cast [Δ]; rfl
  have hΔ_eps : 2 * (Δ : ℝ) < 1 := by
    rw [hΔ_real]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
    rw [mul_one_div, div_lt_one hM_pos]
    linarith
  have hsqrt2 : Real.sqrt (Fintype.card (Fin 2)) < 2 := by
    rw [Fintype.card_fin]
    have hsq : Real.sqrt (2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [Nat.cast_ofNat]
    nlinarith [Real.sqrt_nonneg 2]
  have hC_bound : max 0 C * (2 * (Δ : ℝ) * Real.sqrt (Fintype.card (Fin 2))) < 4 := by
    have hC_nonneg : 0 ≤ max 0 C := le_max_left 0 C
    have hC_le_M : max 0 C < (M : ℝ) := by
      have hceil : max 0 C ≤ (Nat.ceil (max 0 C) : ℝ) := Nat.le_ceil _
      push_cast [M]
      linarith
    have hprod_lt : max 0 C * (2 * (Δ : ℝ) * 2) ≤ 4 := by
      rw [hΔ_real]
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      rw [show max 0 C * (2 * (1 / (M : ℝ)) * 2) = 4 * max 0 C / (M : ℝ) by ring,
        div_le_iff₀ hM_pos]
      linarith
    have h_or : max 0 C = 0 ∨ 0 < max 0 C := (eq_or_lt_of_le hC_nonneg).imp Eq.symm id
    rcases h_or with h0 | hpos
    · rw [h0]; norm_num
    · have hΔ_pos_r : (0 : ℝ) < (Δ : ℝ) := Rat.cast_pos.mpr hΔ_pos
      have hstrict : max 0 C * (2 * (Δ : ℝ) * Real.sqrt (Fintype.card (Fin 2))) <
          max 0 C * (2 * (Δ : ℝ) * 2) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsqrt2 (by linarith)) hpos
      linarith
  set D₀ : ℝ := (1 / (2 * (1 : ℝ))) * ‖quadGapLamStar - lam₀‖ ^ 2 +
    ((1 : ℝ) / 2) * ‖quadGapXStar - z₀‖ ^ 2
  have hD₀_nonneg : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  set k : ℕ := Nat.ceil D₀ + 1
  have hk_pos_nat : 0 < k := Nat.succ_pos _
  have hk_gt_D₀ : D₀ < (k : ℝ) := by
    have hceil : D₀ ≤ (Nat.ceil D₀ : ℝ) := Nat.le_ceil _
    push_cast [k]
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  have hdiv_lt : (1 / (k : ℝ)) * D₀ < 1 := by
    rw [one_div_mul_eq_div, div_lt_one hk_pos]
    exact hk_gt_D₀
  have hlt19 : (1 / (k : ℝ)) * ((1 / (2 * (1 : ℝ))) * ‖quadGapLamStar - lam₀‖ ^ 2 +
      ((1 : ℝ) / 2) * ‖quadGapXStar - z₀‖ ^ 2) +
      max 0 C * (2 * (Δ : ℝ) * Real.sqrt (Fintype.card (Fin 2))) < 19 := by
    dsimp only [D₀] at hdiv_lt
    linarith
  refine ⟨Δ, k, hΔ_pos, hΔ_eps, hk_pos_nat, hlt19, fun X z _ hz ↦ ?_⟩
  exact hlt19.trans_le (quadGap_exactConsensus_ergodic_gap_ge X z hz hk_pos_nat)

end CepsVsC0

/-! ### 3. Quantized Averaging Control-Flow Discrepancies -/

section Alg2ControlFlow

/-- `completeLooplessFinTwo` has `Digraph.diam = 1` (and underlying simple graph
`⊤ : SimpleGraph (Fin 2)` with `SimpleGraph.diam = 1`). -/
theorem diam_completeLooplessFinTwo :
    completeLooplessFinTwo.diam = 1 ∧
      completeLooplessFinTwo.toSimpleGraphInclusive = (⊤ : SimpleGraph (Fin 2)) ∧
      (⊤ : SimpleGraph (Fin 2)).diam = 1 := by
  have hsc : completeLooplessFinTwo.IsStronglyConnected :=
    isStronglyConnected_completeLooplessFinTwo.1
  have hle : completeLooplessFinTwo.diam ≤ 1 := by
    rw [hsc.diam_le_iff]
    intro u v
    rcases eq_or_ne u v with rfl | hne
    · simp
    · exact hsc.dist_le_of_adj ((completeLooplessFinTwo_adj u v).mpr hne)
  have hge : 1 ≤ completeLooplessFinTwo.diam := by
    have hpos : 0 < completeLooplessFinTwo.dist 0 1 :=
      hsc.dist_pos_of_ne Fin.zero_ne_one
    exact hpos.trans_le (hsc.dist_le_diam 0 1)
  have hsg : completeLooplessFinTwo.toSimpleGraphInclusive = (⊤ : SimpleGraph (Fin 2)) := by
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      completeLooplessFinTwo_adj, SimpleGraph.top_adj]
    tauto
  exact ⟨le_antisymm hle hge, hsg, SimpleGraph.diam_top⟩

/-- **Modular trigger non-firing when `D.diam * B = 1`**: whenever `D.diam = 1` and
processing-delay bound `B = 1`, the modular guard `η % (D.diam * B) = 1` never holds for any
iteration index `η : ℕ`. -/
theorem alg2_step1_never_triggers_of_diam_mul_delay_eq_one {V : Type*} {D : Digraph V}
    (hdiam : D.diam = 1) {B : ℕ} (hB : B = 1) (η : ℕ) :
    η % (D.diam * B) ≠ 1 := by
  rw [hdiam, hB, mul_one, Nat.mod_one]
  exact zero_ne_one

/-- Concrete witness on `completeLooplessFinTwo` (`Fin 2`, loopless and strongly connected with
`D.diam = 1`) and `B = 1` showing that `η % (D.diam * B) = 1` never holds while
`η % (D.diam * B) = 0` holds at every iteration index `η`. -/
theorem counterexample_alg2_diam_delay_one :
    let D := completeLooplessFinTwo
    let B : ℕ := 1
    (∀ v : Fin 2, ¬ D.Adj v v) ∧
      D.IsStronglyConnected ∧
      TauCeti.IsArcStrong D.AdjHom 1 ∧
      D.diam = 1 ∧ 0 < B ∧
      ∀ η : ℕ, η % (D.diam * B) ≠ 1 ∧ η % (D.diam * B) = 0 := by
  dsimp only
  obtain ⟨hdiam, _, _⟩ := diam_completeLooplessFinTwo
  refine ⟨isLoopless_completeLooplessFinTwo, isStronglyConnected_completeLooplessFinTwo.1,
    isStronglyConnected_completeLooplessFinTwo.2, hdiam, one_pos, fun η ↦ ?_⟩
  refine ⟨alg2_step1_never_triggers_of_diam_mul_delay_eq_one hdiam rfl η, ?_⟩
  rw [hdiam, mul_one, Nat.mod_one]

/-- Single-iteration node update for a node holding mass `y`, weight `xi`, and incoming delayed
payload `(recvY, recvXi)` when message reception is gated inside the `1 < xi` splitting guard:
whenever `¬ (1 < xi)`, both splitting and message reception are skipped. -/
noncomputable def alg2Step4NodeUpdate (y : ℤ) (xi : ℕ) (recvY : ℤ) (recvXi : ℕ) : ℤ × ℕ :=
  if 1 < xi then
    let c : ℤ := Int.floor ((y : ℝ) / (xi : ℝ))
    (y - c + recvY, xi - 1 + recvXi)
  else
    (y, xi)

/-- Definitional unfolding of `DistributedADMM.alg2Step4NodeUpdate`. -/
theorem alg2Step4NodeUpdate_def (y : ℤ) (xi : ℕ) (recvY : ℤ) (recvXi : ℕ) :
    alg2Step4NodeUpdate y xi recvY recvXi =
      if 1 < xi then
        let c : ℤ := Int.floor ((y : ℝ) / (xi : ℝ))
        (y - c + recvY, xi - 1 + recvXi)
      else
        (y, xi) :=
  rfl

/-- **Skipped message reception at unit weight**: when `d = xi = 1`, the loop guard `1 < d` is
false, so `alg2Step4NodeUpdate` leaves `(y, xi)` unchanged regardless of `(recvY, recvXi)`. -/
theorem alg2_while_loop_skips_of_weight_one (y : ℤ) {xi d : ℕ} (hd : d = xi)
    (hxi : xi = 1) (recvY : ℤ) (recvXi : ℕ) :
    ¬ (1 < d) ∧ alg2Step4NodeUpdate y xi recvY recvXi = (y, xi) := by
  subst hd
  subst hxi
  refine ⟨Nat.lt_irrefl 1, ?_⟩
  rw [alg2Step4NodeUpdate_def]
  split_ifs with h
  · exact absurd h (Nat.lt_irrefl 1)
  · rfl

/-- Concrete 2-node execution witness on `completeLooplessFinTwo` (`Fin 2`) with delay bound
`B = 1` and initial quantized values `q 0 = 0`, `q 1 = 2` (initialized with `y₀ i = 2 * q i`,
`xi₀ i = 2`, total weight `4`, exact average `1`): after `η = 1` sends each node's split piece
`c i` across `completeLooplessFinTwo` with processing delay `r = 1 ≤ B` (receiving `(0, 0)` at
`η = 1`), both nodes reach weight `xi₁ i = 1`; at `η = 2`, `¬ (1 < xi₁ i)` holds at both nodes, so
`alg2Step4NodeUpdate` skips message reception, leaving both arriving payloads unincorporated
(`xi₂ 0 + xi₂ 1 = 2 < 4`) and preserving a ratio spread `2 - 0 > 1`. -/
theorem counterexample_alg2_while_skips_receive :
    let D := completeLooplessFinTwo
    let y0 : Fin 2 → ℤ := fun i ↦ if i = 0 then 0 else 4
    let xi0 : Fin 2 → ℕ := fun _ ↦ 2
    let c1 : Fin 2 → ℤ := fun i ↦ Int.floor (((y0 i : ℝ) / (xi0 i : ℝ)))
    let s1 : Fin 2 → ℤ × ℕ := fun i ↦ alg2Step4NodeUpdate (y0 i) (xi0 i) 0 0
    let s20 : ℤ × ℕ := alg2Step4NodeUpdate (s1 0).1 (s1 0).2 (c1 1) 1
    let s21 : ℤ × ℕ := alg2Step4NodeUpdate (s1 1).1 (s1 1).2 (c1 0) 1
    D.Adj 0 1 ∧ D.Adj 1 0 ∧
      c1 0 = 0 ∧ c1 1 = 2 ∧
      s1 0 = (0, 1) ∧ s1 1 = (2, 1) ∧
      ¬ (1 < (s1 0).2) ∧ ¬ (1 < (s1 1).2) ∧
      s20 = (0, 1) ∧ s21 = (2, 1) ∧
      s20.2 + s21.2 < xi0 0 + xi0 1 ∧
      ¬ (s21.1 / (s21.2 : ℤ) - s20.1 / (s20.2 : ℤ) ≤ 1) := by
  dsimp only
  have hc0 : Int.floor (((0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) = 0 := by norm_num
  have hc1 : Int.floor (((4 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) = 2 := by norm_num
  have hc0' : Int.floor ((0 : ℝ) / 2) = 0 := by norm_num
  have hc1' : Int.floor ((4 : ℝ) / 2) = 2 := by norm_num
  have hs10 : alg2Step4NodeUpdate 0 2 0 0 = (0, 1) := by
    rw [alg2Step4NodeUpdate_def]
    split_ifs with h
    · simp only [Int.cast_zero, Nat.cast_ofNat, hc0', sub_zero, add_zero, Nat.reduceSub]
    · exact absurd (by omega) h
  have hs11 : alg2Step4NodeUpdate 4 2 0 0 = (2, 1) := by
    rw [alg2Step4NodeUpdate_def]
    split_ifs with h
    · simp only [Int.cast_ofNat, Nat.cast_ofNat, hc1', add_zero, Nat.reduceSub, Prod.mk.injEq,
        and_true]
      norm_num
    · exact absurd (by omega) h
  have hs20 := alg2_while_loop_skips_of_weight_one 0 rfl rfl 2 1
  have hs21 := alg2_while_loop_skips_of_weight_one 2 rfl rfl 0 1
  refine ⟨(completeLooplessFinTwo_adj 0 1).mpr Fin.zero_ne_one,
    (completeLooplessFinTwo_adj 1 0).mpr Fin.zero_ne_one.symm,
    hc0, hc1, hs10, hs11, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hs10]
  · simp [hs11]
  · change alg2Step4NodeUpdate (alg2Step4NodeUpdate 0 2 0 0).1 (alg2Step4NodeUpdate 0 2 0 0).2
      (Int.floor (((4 : ℤ) : ℝ) / ((2 : ℕ) : ℝ))) 1 = (0, 1)
    rw [hs10, hc1]
    exact hs20.2
  · change alg2Step4NodeUpdate (alg2Step4NodeUpdate 4 2 0 0).1 (alg2Step4NodeUpdate 4 2 0 0).2
      (Int.floor (((0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ))) 1 = (2, 1)
    rw [hs11, hc0]
    exact hs21.2
  · change (alg2Step4NodeUpdate (alg2Step4NodeUpdate 0 2 0 0).1
        (alg2Step4NodeUpdate 0 2 0 0).2 (Int.floor (((4 : ℤ) : ℝ) / ((2 : ℕ) : ℝ))) 1).2 +
      (alg2Step4NodeUpdate (alg2Step4NodeUpdate 4 2 0 0).1
        (alg2Step4NodeUpdate 4 2 0 0).2 (Int.floor (((0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ))) 1).2 <
      2 + 2
    rw [hs10, hs11, hc0, hc1, hs20.2, hs21.2]
    norm_num
  · change ¬ ((alg2Step4NodeUpdate (alg2Step4NodeUpdate 4 2 0 0).1
        (alg2Step4NodeUpdate 4 2 0 0).2 (Int.floor (((0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ))) 1).1 /
      ((alg2Step4NodeUpdate (alg2Step4NodeUpdate 4 2 0 0).1
        (alg2Step4NodeUpdate 4 2 0 0).2 (Int.floor (((0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ))) 1).2 : ℤ) -
      (alg2Step4NodeUpdate (alg2Step4NodeUpdate 0 2 0 0).1
        (alg2Step4NodeUpdate 0 2 0 0).2 (Int.floor (((4 : ℤ) : ℝ) / ((2 : ℕ) : ℝ))) 1).1 /
      ((alg2Step4NodeUpdate (alg2Step4NodeUpdate 0 2 0 0).1
        (alg2Step4NodeUpdate 0 2 0 0).2 (Int.floor (((4 : ℤ) : ℝ) / ((2 : ℕ) : ℝ))) 1).2 : ℤ) ≤
      1)
    rw [hs10, hs11, hc0, hc1, hs20.2, hs21.2]
    norm_num

end Alg2ControlFlow

end Papers.arxiv_2309_04585
