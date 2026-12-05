module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Huang, Ziyang Meng, Jian Sun, Wei Ren,
   "A Unified Distributed Method for Constrained Networked Optimization via Saddle-Point
   Dynamics", arXiv:2307.07318, https://arxiv.org/abs/2307.07318. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07318.LagrangianDuality
public import Papers.arxiv_2307_07318.SaddleConvergence

/-!
# Distributed Constrained Optimal Consensus via Primal-Dual OGDA and EG Dynamics

Formalization of Section IV.A (`\eqref{d3}`, `\eqref{d5}`, Lipschitz constant $\kappa_c$,
Corollary 1, and Remark 2 `\eqref{hy1}`–`\eqref{hy2}`) of Yi Huang, Ziyang Meng, Jian Sun, and
Wei Ren, *A Unified Distributed Method for Constrained Networked Optimization via Saddle-Point
Dynamics* (`arXiv:2307.07318`).

## Main declarations

- **Distributed OGDA (`\eqref{d3}`) and stacked operator (`\eqref{d5}`)**:
  `distConsensusOgdaPair`, `distConsensusOgdaPair_def`, `distConsensusOgdaX`,
  `distConsensusOgdaX_def`, `distConsensusOgdaV`, `distConsensusOgdaV_def`,
  `distConsensusOgdaX_zero`, `distConsensusOgdaV_zero`, `distConsensusOgdaX_one`,
  `distConsensusOgdaV_one`, `distConsensusOgdaX_succ_succ`, `distConsensusOgdaV_succ_succ`,
  `distConsensusOgdaX_mem_of_pos`, `distConsensusOgdaX_mem`, `distConsensusOperator`,
  `distConsensusOperator_def`, `distConsensusOperator_fst`, `distConsensusOperator_snd`,
  `distConsensusOperator_eq_saddleOperator_consensusAugLag`,
  `distConsensusOgdaPair_eq_primalDualOgdaPair`, `distConsensusOgdaX_eq_primalDualOgdaX`,
  `distConsensusOgdaV_eq_primalDualOgdaV`, `distConsensusOgdaPair_eq_optimisticGradPairSeq`.
- **Consensus Lipschitz constant $\kappa_c$ and block bounds**: `consensusLipConst`,
  `consensusLipConst_def`, `consensusLipConst_nonneg`, `saddleBlockLipConst_consensusAugLag`,
  `norm_gradient_consensusAugLag_fst_sub_fst_le`, `norm_gradient_consensusAugLag_fst_sub_snd_le`,
  `norm_gradient_consensusAugLag_snd_sub_fst_le`,
  `norm_gradient_consensusAugLag_snd_sub_snd_eq_zero`, `norm_distConsensusOperator_sub_le`.
- **Corollary 1 convergence**: `dist_consensus_ogda_convergence`,
  `dist_consensus_ogda_convergence_of_slater`.
- **Remark 2 distributed EG (`\eqref{hy1}`–`\eqref{hy2}`)**: `distConsensusEgPair`,
  `distConsensusEgPair_def`, `distConsensusEgX`, `distConsensusEgX_def`, `distConsensusEgV`,
  `distConsensusEgV_def`, `distConsensusEgMidX`, `distConsensusEgMidX_def`, `distConsensusEgMidV`,
  `distConsensusEgMidV_def`, `distConsensusEgX_zero`, `distConsensusEgV_zero`,
  `distConsensusEgX_succ`, `distConsensusEgV_succ`, `distConsensusEgX_mem_of_pos`,
  `distConsensusEgX_mem`, `distConsensusEgMidX_mem`, `distConsensusEgPair_eq_primalDualEgPair`,
  `distConsensusEgX_eq_primalDualEgX`, `distConsensusEgV_eq_primalDualEgV`,
  `distConsensusEgMidX_eq_primalDualEgMidX`, `distConsensusEgMidV_eq_primalDualEgMidY`,
  `dist_consensus_eg_convergence`, `dist_consensus_eg_convergence_of_slater`.

## Source correspondence

Anchored to `Saddle_point_TAC_7r.tex` (`arXiv:2307.07318`), Section IV.A (lines 454–507):
`\eqref{d3}` (`distConsensusOgdaPair`, `distConsensusOgdaX`, `distConsensusOgdaV`), `\eqref{d5}`
(`distConsensusOperator`, `distConsensusOgdaPair_eq_primalDualOgdaPair`,
`distConsensusOgdaPair_eq_optimisticGradPairSeq`), $\kappa_c$ (`consensusLipConst`), Corollary 1
(`dist_consensus_ogda_convergence`, `dist_consensus_ogda_convergence_of_slater`), and Remark 2
`\eqref{hy1}`–`\eqref{hy2}` (`distConsensusEgPair`, `distConsensusEgMidX`, `distConsensusEgMidV`,
`dist_consensus_eg_convergence`, `dist_consensus_eg_convergence_of_slater`).

## Formalization Notes

- **Corollary 1 and Remark 2 (lines 474–500 in `arXiv:2307.07318`)**: Corollary 1 (line 475)
  inherits both the Slater interior qualification note from Section II.A (requiring an interior
  consensus point or an assumed saddle point of $L_1$; see
  `exists_isSaddlePointOn_consensusAugLag_of_slater` and
  `erratum2_consensus_no_saddle_without_slater`) and the finite-$T$ ergodic $|\cdot|$ note from
  Theorem 1 (see `erratum1_ogda_ergodic_abs_counterexample` and
  `erratum1_eg_ergodic_abs_counterexample`). The formalized theorems repair this via sharp
  $O(1/T)$ primal-dual and one-sided Lagrangian gap bounds and
  $L_1(\hat{x}_T, \hat{v}_T) \to L_1(x^*, v^*)$.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2307_07318

open Filter Set Topology Optimization
open scoped InnerProductSpace Gradient Matrix

section PrivateHelpers
private lemma hilbertProjection_univ_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hne : (Set.univ : Set E).Nonempty) (hcomp : IsComplete (Set.univ : Set E))
    (hconv : Convex ℝ (Set.univ : Set E)) (u : E) :
    GameTheory.hilbertProjection Set.univ hne hcomp hconv u = u :=
  GameTheory.hilbertProjection_eq_self hne hcomp hconv (Set.mem_univ u)
private lemma lapMatrix_kronIdMap_coord {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x v : ConsensusSpace N m) (i : Fin N) :
    Matrix.kronIdMap (G.lapMatrix ℝ) (x + v) i =
      ∑ j ∈ G.neighborFinset i, (x i - x j + v i - v j) := by
  rw [kronIdMap_lapMatrix_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (x i + v i) - (x j + v j) = x i - x j + v i - v j; abel
private lemma distConsensus_ogda_x_step_eq {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m))) (hne : ∀ i, (Ω i).Nonempty)
    (hcomp : ∀ i, IsComplete (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ) (hf : ∀ i, Differentiable ℝ (f i))
    (α : ℝ) (x xPrev v vPrev : ConsensusSpace N m) :
    WithLp.toLp 2 (fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
        (x i - (2 * α) • ∇ (f i) (x i) + α • ∇ (f i) (xPrev i) -
          (2 * α) • ∑ j ∈ G.neighborFinset i, (x i - x j + v i - v j) +
          α • ∑ j ∈ G.neighborFinset i, (xPrev i - xPrev j + vPrev i - vPrev j))) =
      GameTheory.hilbertProjection (piSetLp _ Ω) (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
        (convex_piSetLp hconv) (x - α • ∇ (fun x' ↦ consensusAugLag G f x' v) x -
          α • (∇ (fun x' ↦ consensusAugLag G f x' v) x -
            ∇ (fun x' ↦ consensusAugLag G f x' vPrev) xPrev)) := by
  rw [hilbertProjection_piSetLp hne hcomp hconv]; congr 1; funext i; congr 1
  rw [gradient_consensusAugLag_fst G (fun j ↦ (hf j).differentiableAt),
    gradient_consensusAugLag_fst G (fun j ↦ (hf j).differentiableAt)]
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, lapMatrix_kronIdMap_coord]
  change x i - (2 * α) • ∇ (f i) (x i) + α • ∇ (f i) (xPrev i) -
      (2 * α) • ∑ j ∈ G.neighborFinset i, (x i - x j + v i - v j) +
      α • ∑ j ∈ G.neighborFinset i, (xPrev i - xPrev j + vPrev i - vPrev j) =
    x i - α • (∇ (f i) (x i) + ∑ j ∈ G.neighborFinset i, (x i - x j + v i - v j)) -
      α • ((∇ (f i) (x i) + ∑ j ∈ G.neighborFinset i, (x i - x j + v i - v j)) -
        (∇ (f i) (xPrev i) + ∑ j ∈ G.neighborFinset i, (xPrev i - xPrev j + vPrev i - vPrev j)))
  module
private lemma distConsensus_ogda_v_step_eq {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ) (α : ℝ)
    (x xPrev v vPrev : ConsensusSpace N m) :
    WithLp.toLp 2 (fun i ↦ v i + (2 * α) • ∑ j ∈ G.neighborFinset i, (x i - x j) -
        α • ∑ j ∈ G.neighborFinset i, (xPrev i - xPrev j)) =
      GameTheory.hilbertProjection Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (v + α • ∇ (fun v' ↦ consensusAugLag G f x v') v +
          α • (∇ (fun v' ↦ consensusAugLag G f x v') v -
            ∇ (fun v' ↦ consensusAugLag G f xPrev v') vPrev)) := by
  rw [hilbertProjection_univ_eq, gradient_consensusAugLag_snd, gradient_consensusAugLag_snd]
  refine PiLp.ext fun i ↦ ?_
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, kronIdMap_lapMatrix_apply]
  change v i + (2 * α) • ∑ j ∈ G.neighborFinset i, (x i - x j) -
      α • ∑ j ∈ G.neighborFinset i, (xPrev i - xPrev j) =
    v i + α • ∑ j ∈ G.neighborFinset i, (x i - x j) +
      α • (∑ j ∈ G.neighborFinset i, (x i - x j) - ∑ j ∈ G.neighborFinset i, (xPrev i - xPrev j))
  module
private lemma distConsensus_eg_x_step_eq {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m))) (hne : ∀ i, (Ω i).Nonempty)
    (hcomp : ∀ i, IsComplete (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ) (hf : ∀ i, Differentiable ℝ (f i))
    (α : ℝ) (xBase xEval vEval : ConsensusSpace N m) :
    WithLp.toLp 2 (fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
        (xBase i - α • ∇ (f i) (xEval i) -
          α • ∑ j ∈ G.neighborFinset i, (xEval i - xEval j + vEval i - vEval j))) =
      GameTheory.hilbertProjection (piSetLp _ Ω) (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
        (convex_piSetLp hconv) (xBase - α • ∇ (fun x' ↦ consensusAugLag G f x' vEval) xEval) := by
  rw [hilbertProjection_piSetLp hne hcomp hconv]; congr 1; funext i; congr 1
  rw [gradient_consensusAugLag_fst G (fun j ↦ (hf j).differentiableAt)]
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, lapMatrix_kronIdMap_coord]
  change xBase i - α • ∇ (f i) (xEval i) -
      α • ∑ j ∈ G.neighborFinset i, (xEval i - xEval j + vEval i - vEval j) =
    xBase i - α • (∇ (f i) (xEval i) +
      ∑ j ∈ G.neighborFinset i, (xEval i - xEval j + vEval i - vEval j))
  module
private lemma distConsensus_eg_v_step_eq {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ) (α : ℝ)
    (vBase xEval vEval : ConsensusSpace N m) :
    WithLp.toLp 2 (fun i ↦ vBase i + α • ∑ j ∈ G.neighborFinset i, (xEval i - xEval j)) =
      GameTheory.hilbertProjection Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (vBase + α • ∇ (fun v' ↦ consensusAugLag G f xEval v') vEval) := by
  rw [hilbertProjection_univ_eq, gradient_consensusAugLag_snd]
  refine PiLp.ext fun i ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, kronIdMap_lapMatrix_apply]
private lemma largestEigenvalue_lapMatrix_nonneg {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] [NeZero N] :
    0 ≤ Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian := by
  let x : PiLp 2 fun _ : Fin N ↦ ℝ := WithLp.toLp 2 fun _ ↦ 1
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ by
    have h0 := congrArg (fun z : PiLp 2 fun _ : Fin N ↦ ℝ ↦ z 0) h; simp [x] at h0
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm (E := ℝ) (G.posSemidef_lapMatrix ℝ) x)) hx
private lemma norm_toLp_grad_sub_le {N m : ℕ} {Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m))}
    {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ} {l_f : ℝ}
    (hf_lip : ∀ i, ∀ u ∈ Ω i, ∀ w ∈ Ω i, ‖∇ (f i) u - ∇ (f i) w‖ ≤ l_f * ‖u - w‖)
    {x₁ x₂ : ConsensusSpace N m} (hx₁ : x₁ ∈ piSetLp _ Ω) (hx₂ : x₂ ∈ piSetLp _ Ω) :
    ‖WithLp.toLp 2 (fun i ↦ ∇ (f i) (x₁ i)) - WithLp.toLp 2 (fun i ↦ ∇ (f i) (x₂ i))‖ ≤
      max l_f 0 * ‖x₁ - x₂‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (le_max_right l_f 0) (norm_nonneg _))
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : ‖∇ (f i) (x₁ i) - ∇ (f i) (x₂ i)‖ ≤ max l_f 0 * ‖(x₁ - x₂) i‖ :=
    (hf_lip i (x₁ i) (mem_piSetLp_iff.mp hx₁ i) (x₂ i) (mem_piSetLp_iff.mp hx₂ i)).trans
      (mul_le_mul_of_nonneg_right (le_max_left l_f 0) (norm_nonneg _))
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hi 2
end PrivateHelpers

/-! ### 1. Distributed OGDA and Stacked Operator for Constrained Optimal Consensus -/

section DistributedConsensusOgda
variable {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m)))
  (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsComplete (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
  (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ) (α : ℝ)
/-- Auxiliary pair recurrence `((x_k, v_k), (x_{k-1}, v_{k-1}))` for distributed OGDA consensus. -/
def distConsensusOgdaPair (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) :
    ℕ → (ConsensusSpace N m × ConsensusSpace N m) × (ConsensusSpace N m × ConsensusSpace N m)
  | 0 => ((x₀, v₀), (xPrev₀, vPrev₀))
  | k + 1 =>
      let p := distConsensusOgdaPair x₀ xPrev₀ v₀ vPrev₀ k
      ((WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
          (p.1.1 i - (2 * α) • ∇ (f i) (p.1.1 i) + α • ∇ (f i) (p.2.1 i) -
            (2 * α) • ∑ j ∈ G.neighborFinset i, (p.1.1 i - p.1.1 j + p.1.2 i - p.1.2 j) +
            α • ∑ j ∈ G.neighborFinset i, (p.2.1 i - p.2.1 j + p.2.2 i - p.2.2 j)),
        WithLp.toLp 2 fun i ↦ p.1.2 i +
          (2 * α) • ∑ j ∈ G.neighborFinset i, (p.1.1 i - p.1.1 j) -
          α • ∑ j ∈ G.neighborFinset i, (p.2.1 i - p.2.1 j)), (p.1.1, p.1.2))
/-- Definitional unfolding of `distConsensusOgdaPair`. -/
theorem distConsensusOgdaPair_def (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusOgdaPair G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ k =
      match k with
      | 0 => ((x₀, v₀), (xPrev₀, vPrev₀))
      | r + 1 =>
          let p := distConsensusOgdaPair G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ r
          ((WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
              (p.1.1 i - (2 * α) • ∇ (f i) (p.1.1 i) + α • ∇ (f i) (p.2.1 i) -
                (2 * α) • ∑ j ∈ G.neighborFinset i, (p.1.1 i - p.1.1 j + p.1.2 i - p.1.2 j) +
                α • ∑ j ∈ G.neighborFinset i, (p.2.1 i - p.2.1 j + p.2.2 i - p.2.2 j)),
            WithLp.toLp 2 fun i ↦ p.1.2 i +
              (2 * α) • ∑ j ∈ G.neighborFinset i, (p.1.1 i - p.1.1 j) -
              α • ∑ j ∈ G.neighborFinset i, (p.2.1 i - p.2.1 j)), (p.1.1, p.1.2)) := by
  cases k <;> rfl
/-- Primal sequence `x_k` generated by the distributed primal-dual OGDA consensus algorithm. -/
def distConsensusOgdaX (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) (k : ℕ) : ConsensusSpace N m :=
  (distConsensusOgdaPair G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ k).1.1
/-- Definitional unfolding of `distConsensusOgdaX`. -/
theorem distConsensusOgdaX_def (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) :
    distConsensusOgdaX G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ = fun k ↦
      (distConsensusOgdaPair G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ k).1.1 := rfl
/-- Dual sequence `v_k` generated by the distributed primal-dual OGDA consensus algorithm. -/
def distConsensusOgdaV (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) (k : ℕ) : ConsensusSpace N m :=
  (distConsensusOgdaPair G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ k).1.2
/-- Definitional unfolding of `distConsensusOgdaV`. -/
theorem distConsensusOgdaV_def (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) :
    distConsensusOgdaV G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ = fun k ↦
      (distConsensusOgdaPair G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ k).1.2 := rfl
/-- Initial value `x_0` of `distConsensusOgdaX`. -/
@[simp, grind =] theorem distConsensusOgdaX_zero (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) :
    distConsensusOgdaX G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ 0 = x₀ := rfl
/-- Initial value `v_0` of `distConsensusOgdaV`. -/
@[simp, grind =] theorem distConsensusOgdaV_zero (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) :
    distConsensusOgdaV G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ 0 = v₀ := rfl
/-- First-step update `x_1` of `distConsensusOgdaX`. -/
theorem distConsensusOgdaX_one (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) :
    distConsensusOgdaX G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ 1 =
      WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
        (x₀ i - (2 * α) • ∇ (f i) (x₀ i) + α • ∇ (f i) (xPrev₀ i) -
          (2 * α) • ∑ j ∈ G.neighborFinset i, (x₀ i - x₀ j + v₀ i - v₀ j) +
          α • ∑ j ∈ G.neighborFinset i, (xPrev₀ i - xPrev₀ j + vPrev₀ i - vPrev₀ j)) := rfl
/-- First-step update `v_1` of `distConsensusOgdaV`. -/
theorem distConsensusOgdaV_one (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) :
    distConsensusOgdaV G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ 1 = WithLp.toLp 2 fun i ↦
      v₀ i + (2 * α) • ∑ j ∈ G.neighborFinset i, (x₀ i - x₀ j) -
        α • ∑ j ∈ G.neighborFinset i, (xPrev₀ i - xPrev₀ j) := rfl
/-- Two-step recurrence `x_{k+2}` for `distConsensusOgdaX`. -/
@[simp, grind =] theorem distConsensusOgdaX_succ_succ
    (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusOgdaX G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ (k + 2) =
      let xSeq := distConsensusOgdaX G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀
      let vSeq := distConsensusOgdaV G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀
      WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
        (xSeq (k + 1) i - (2 * α) • ∇ (f i) (xSeq (k + 1) i) + α • ∇ (f i) (xSeq k i) -
          (2 * α) • ∑ j ∈ G.neighborFinset i,
            (xSeq (k + 1) i - xSeq (k + 1) j + vSeq (k + 1) i - vSeq (k + 1) j) +
          α • ∑ j ∈ G.neighborFinset i, (xSeq k i - xSeq k j + vSeq k i - vSeq k j)) := rfl
/-- Two-step recurrence `v_{k+2}` for `distConsensusOgdaV`. -/
@[simp, grind =] theorem distConsensusOgdaV_succ_succ
    (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusOgdaV G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ (k + 2) =
      let xSeq := distConsensusOgdaX G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀
      let vSeq := distConsensusOgdaV G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀
      WithLp.toLp 2 fun i ↦ vSeq (k + 1) i +
        (2 * α) • ∑ j ∈ G.neighborFinset i, (xSeq (k + 1) i - xSeq (k + 1) j) -
        α • ∑ j ∈ G.neighborFinset i, (xSeq k i - xSeq k j) := rfl
/-- Every positive-index iterate `distConsensusOgdaX ... k` (`1 ≤ k`) lies in `piSetLp _ Ω`. -/
theorem distConsensusOgdaX_mem_of_pos (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) {k : ℕ}
    (hk : 1 ≤ k) :
    distConsensusOgdaX G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ k ∈ piSetLp _ Ω := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [hr, distConsensusOgdaX_def]; dsimp only; rw [distConsensusOgdaPair_def, mem_piSetLp_iff]
  exact fun i ↦ GameTheory.hilbertProjection_mem (Ω i) (hne i) (hcomp i) (hconv i) _
/-- Membership of `distConsensusOgdaX ... k` in `piSetLp _ Ω` when `x₀ ∈ piSetLp _ Ω`. -/
theorem distConsensusOgdaX_mem {x₀ : ConsensusSpace N m} (hx₀ : x₀ ∈ piSetLp _ Ω)
    (xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusOgdaX G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ k ∈ piSetLp _ Ω :=
  k.rec hx₀ fun r _ ↦
    distConsensusOgdaX_mem_of_pos G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ (Nat.succ_pos r)
end DistributedConsensusOgda

section StackedConsensusOperator
variable {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ)
/-- Stacked saddle-point operator `Φ(x, v) = (∇ f(x) + (L ⊗ I_m)(x + v), -(L ⊗ I_m) x)`. -/
def distConsensusOperator (ϖ : WithLp 2 (ConsensusSpace N m × ConsensusSpace N m)) :
    WithLp 2 (ConsensusSpace N m × ConsensusSpace N m) :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (f i) (ϖ.fst i)) +
    Matrix.kronIdMap (G.lapMatrix ℝ) (ϖ.fst + ϖ.snd), -Matrix.kronIdMap (G.lapMatrix ℝ) ϖ.fst)
/-- Definitional unfolding of `distConsensusOperator`. -/
theorem distConsensusOperator_def (ϖ : WithLp 2 (ConsensusSpace N m × ConsensusSpace N m)) :
    distConsensusOperator G f ϖ = WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (f i) (ϖ.fst i)) +
      Matrix.kronIdMap (G.lapMatrix ℝ) (ϖ.fst + ϖ.snd),
      -Matrix.kronIdMap (G.lapMatrix ℝ) ϖ.fst) := rfl
/-- Primal coordinate component of `distConsensusOperator`. -/
@[simp, grind =] theorem distConsensusOperator_fst
    (ϖ : WithLp 2 (ConsensusSpace N m × ConsensusSpace N m)) :
    (distConsensusOperator G f ϖ).fst = WithLp.toLp 2 (fun i ↦ ∇ (f i) (ϖ.fst i)) +
      Matrix.kronIdMap (G.lapMatrix ℝ) (ϖ.fst + ϖ.snd) := rfl
/-- Dual coordinate component of `distConsensusOperator`. -/
@[simp, grind =] theorem distConsensusOperator_snd
    (ϖ : WithLp 2 (ConsensusSpace N m × ConsensusSpace N m)) :
    (distConsensusOperator G f ϖ).snd = -Matrix.kronIdMap (G.lapMatrix ℝ) ϖ.fst := rfl
/-- Pointwise equality `distConsensusOperator G f ϖ = saddleOperator (consensusAugLag G f) ϖ`. -/
theorem distConsensusOperator_eq_saddleOperator_consensusAugLag {f}
    {ϖ : WithLp 2 (ConsensusSpace N m × ConsensusSpace N m)}
    (hf : ∀ i, DifferentiableAt ℝ (f i) (ϖ.fst i)) :
    distConsensusOperator G f ϖ = saddleOperator (consensusAugLag G f) ϖ := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (distConsensusOperator G f ϖ).fst = (saddleOperator (consensusAugLag G f) ϖ).fst
    rw [distConsensusOperator_fst, saddleOperator_fst, gradient_consensusAugLag_fst G hf]
  · change (distConsensusOperator G f ϖ).snd = (saddleOperator (consensusAugLag G f) ϖ).snd
    rw [distConsensusOperator_snd, saddleOperator_snd, gradient_consensusAugLag_snd]
end StackedConsensusOperator

section ConsensusOgdaEquiv
variable {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m)))
  (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsComplete (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
  (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ) (α : ℝ)
private lemma distConsensus_ogda_op_x_step_eq (x xPrev v vPrev : ConsensusSpace N m) :
    WithLp.toLp 2 (fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
        (x i - (2 * α) • ∇ (f i) (x i) + α • ∇ (f i) (xPrev i) -
          (2 * α) • ∑ j ∈ G.neighborFinset i, (x i - x j + v i - v j) +
          α • ∑ j ∈ G.neighborFinset i, (xPrev i - xPrev j + vPrev i - vPrev j))) =
      GameTheory.hilbertProjection (piSetLp _ Ω) (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
        (convex_piSetLp hconv) (WithLp.toLp 2 (x, v) -
          α • distConsensusOperator G f (WithLp.toLp 2 (x, v)) -
          α • (distConsensusOperator G f (WithLp.toLp 2 (x, v)) -
            distConsensusOperator G f (WithLp.toLp 2 (xPrev, vPrev)))).fst := by
  rw [hilbertProjection_piSetLp hne hcomp hconv]; congr 1; funext i; congr 1
  simp only [WithLp.sub_fst, WithLp.smul_fst, distConsensusOperator_fst, WithLp.toLp_fst,
    WithLp.toLp_snd, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, lapMatrix_kronIdMap_coord]
  change x i - (2 * α) • ∇ (f i) (x i) + α • ∇ (f i) (xPrev i) -
      (2 * α) • ∑ j ∈ G.neighborFinset i, (x i - x j + v i - v j) +
      α • ∑ j ∈ G.neighborFinset i, (xPrev i - xPrev j + vPrev i - vPrev j) =
    x i - α • (∇ (f i) (x i) + ∑ j ∈ G.neighborFinset i, (x i - x j + v i - v j)) -
      α • ((∇ (f i) (x i) + ∑ j ∈ G.neighborFinset i, (x i - x j + v i - v j)) -
        (∇ (f i) (xPrev i) + ∑ j ∈ G.neighborFinset i, (xPrev i - xPrev j + vPrev i - vPrev j)))
  module
private lemma distConsensus_ogda_op_v_step_eq (x xPrev v vPrev : ConsensusSpace N m) :
    WithLp.toLp 2 (fun i ↦ v i + (2 * α) • ∑ j ∈ G.neighborFinset i, (x i - x j) -
        α • ∑ j ∈ G.neighborFinset i, (xPrev i - xPrev j)) =
      GameTheory.hilbertProjection Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (WithLp.toLp 2 (x, v) - α • distConsensusOperator G f (WithLp.toLp 2 (x, v)) -
          α • (distConsensusOperator G f (WithLp.toLp 2 (x, v)) -
            distConsensusOperator G f (WithLp.toLp 2 (xPrev, vPrev)))).snd := by
  rw [hilbertProjection_univ_eq]; refine PiLp.ext fun i ↦ ?_
  simp only [WithLp.sub_snd, WithLp.smul_snd, distConsensusOperator_snd, WithLp.toLp_fst,
    WithLp.toLp_snd, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, kronIdMap_lapMatrix_apply]
  change v i + (2 * α) • ∑ j ∈ G.neighborFinset i, (x i - x j) -
      α • ∑ j ∈ G.neighborFinset i, (xPrev i - xPrev j) =
    v i - α • -∑ j ∈ G.neighborFinset i, (x i - x j) -
      α • (-∑ j ∈ G.neighborFinset i, (x i - x j) - -∑ j ∈ G.neighborFinset i, (xPrev i - xPrev j))
  module
/-- Equivalence between `distConsensusOgdaPair` and `primalDualOgdaPair` of `consensusAugLag`. -/
theorem distConsensusOgdaPair_eq_primalDualOgdaPair (hf : ∀ i, Differentiable ℝ (f i))
    (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusOgdaPair G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ k =
      primalDualOgdaPair (piSetLp _ Ω) (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
        (convex_piSetLp hconv) Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (consensusAugLag G f) α x₀ xPrev₀ v₀ vPrev₀ k := by
  induction k with
  | zero => rfl
  | succ r hr =>
      rw [distConsensusOgdaPair_def, primalDualOgdaPair_def]; dsimp only; rw [hr]
      exact Prod.ext (Prod.ext (distConsensus_ogda_x_step_eq G Ω hne hcomp hconv f hf α _ _ _ _)
        (distConsensus_ogda_v_step_eq G f α _ _ _ _)) rfl
/-- Equivalence between `distConsensusOgdaX` and `primalDualOgdaX` of `consensusAugLag`. -/
theorem distConsensusOgdaX_eq_primalDualOgdaX (hf : ∀ i, Differentiable ℝ (f i))
    (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusOgdaX G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ k =
      primalDualOgdaX (piSetLp _ Ω) (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
        (convex_piSetLp hconv) Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (consensusAugLag G f) α x₀ xPrev₀ v₀ vPrev₀ k := by
  rw [distConsensusOgdaX_def, primalDualOgdaX_def]; dsimp only
  rw [distConsensusOgdaPair_eq_primalDualOgdaPair G Ω hne hcomp hconv f α hf]
/-- Equivalence between `distConsensusOgdaV` and `primalDualOgdaY` of `consensusAugLag`. -/
theorem distConsensusOgdaV_eq_primalDualOgdaV (hf : ∀ i, Differentiable ℝ (f i))
    (x₀ xPrev₀ v₀ vPrev₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusOgdaV G Ω hne hcomp hconv f α x₀ xPrev₀ v₀ vPrev₀ k =
      primalDualOgdaY (piSetLp _ Ω) (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
        (convex_piSetLp hconv) Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (consensusAugLag G f) α x₀ xPrev₀ v₀ vPrev₀ k := by
  rw [distConsensusOgdaV_def, primalDualOgdaY_def]; dsimp only
  rw [distConsensusOgdaPair_eq_primalDualOgdaPair G Ω hne hcomp hconv f α hf]
private lemma distConsensusOgdaPair_eq_optimisticGradPairSeq_aux
    (K : Set (WithLp 2 (ConsensusSpace N m × ConsensusSpace N m)))
    (hK : K = prodSetLp (piSetLp _ Ω) Set.univ)
    (hneK : K.Nonempty) (hcompK : IsComplete K) (hconvK : Convex ℝ K)
    (x₀ v₀ : ConsensusSpace N m) (k : ℕ) :
    let p := distConsensusOgdaPair G Ω hne hcomp hconv f α x₀ x₀ v₀ v₀ k
    let q := optimisticGradPairSeq K hneK hcompK hconvK
      (distConsensusOperator G f) α (WithLp.toLp 2 (x₀, v₀)) k
    WithLp.toLp 2 p.1 = q.1 ∧ WithLp.toLp 2 p.2 = q.2 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ r hr =>
      obtain ⟨hr1, hr2⟩ := hr
      rw [optimisticGradPairSeq_def K hneK hcompK hconvK _ _ _ (r + 1), distConsensusOgdaPair_def]
      dsimp only
      refine ⟨?_, hr1⟩
      rw [optimisticGradStep_apply]
      have hproj : GameTheory.hilbertProjection K hneK hcompK hconvK
          (WithLp.toLp 2 (x₀, v₀) - α • distConsensusOperator G f (WithLp.toLp 2 (x₀, v₀)) -
            α • (distConsensusOperator G f (WithLp.toLp 2 (x₀, v₀)) -
              distConsensusOperator G f (WithLp.toLp 2 (x₀, v₀)))) =
          GameTheory.hilbertProjection K hneK hcompK hconvK
            (WithLp.toLp 2 (x₀, v₀) - α • distConsensusOperator G f (WithLp.toLp 2 (x₀, v₀)) -
              α • (distConsensusOperator G f (WithLp.toLp 2 (x₀, v₀)) -
                distConsensusOperator G f (WithLp.toLp 2 (x₀, v₀)))) := rfl
      clear hproj
      subst hK
      rw [hilbertProjection_prodSetLp (nonempty_piSetLp hne)
        (isComplete_piSetLp hcomp) (convex_piSetLp hconv) Set.univ_nonempty
        isClosed_univ.isComplete convex_univ, ← hr1, ← hr2]
      exact WithLp.ofLp_injective 2 (Prod.ext
        (distConsensus_ogda_op_x_step_eq G Ω hne hcomp hconv f α _ _ _ _)
        (distConsensus_ogda_op_v_step_eq G f α _ _ _ _))

/-- Equivalence between `distConsensusOgdaPair` (with `xPrev₀ = x₀`, `vPrev₀ = v₀`) and
`optimisticGradPairSeq` for the stacked operator `distConsensusOperator G f`. -/
theorem distConsensusOgdaPair_eq_optimisticGradPairSeq (x₀ v₀ : ConsensusSpace N m) (k : ℕ) :
    let p := distConsensusOgdaPair G Ω hne hcomp hconv f α x₀ x₀ v₀ v₀ k
    let q := optimisticGradPairSeq (prodSetLp (piSetLp _ Ω) Set.univ)
      (nonempty_prodSetLp (E₁ := ConsensusSpace N m) (E₂ := ConsensusSpace N m)
        (nonempty_piSetLp hne) Set.univ_nonempty)
      (isComplete_prodSetLp (E₁ := ConsensusSpace N m) (E₂ := ConsensusSpace N m)
        (isComplete_piSetLp hcomp) isClosed_univ.isComplete)
      (convex_prodSetLp (E₁ := ConsensusSpace N m) (E₂ := ConsensusSpace N m)
        (convex_piSetLp hconv) convex_univ)
      (distConsensusOperator G f) α (WithLp.toLp 2 (x₀, v₀)) k
    WithLp.toLp 2 p.1 = q.1 ∧ WithLp.toLp 2 p.2 = q.2 :=
  distConsensusOgdaPair_eq_optimisticGradPairSeq_aux G Ω hne hcomp hconv f α
    (prodSetLp (piSetLp _ Ω) Set.univ) rfl
    (nonempty_prodSetLp (E₁ := ConsensusSpace N m) (E₂ := ConsensusSpace N m)
      (nonempty_piSetLp hne) Set.univ_nonempty)
    (isComplete_prodSetLp (E₁ := ConsensusSpace N m) (E₂ := ConsensusSpace N m)
      (isComplete_piSetLp hcomp) isClosed_univ.isComplete)
    (convex_prodSetLp (E₁ := ConsensusSpace N m) (E₂ := ConsensusSpace N m)
      (convex_piSetLp hconv) convex_univ) x₀ v₀ k
end ConsensusOgdaEquiv

/-! ### 2. Explicit Consensus Lipschitz Constant $\kappa_c$ and Block-Lipschitz Bounds -/

section ConsensusLipschitz
variable {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
/-- Explicit stacked Lipschitz constant `κ_c = 2 * (max l_f 0 + λ_max(L))`. -/
def consensusLipConst [NeZero N] (l_f : ℝ) : ℝ :=
  2 * (max l_f 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)
/-- Definitional unfolding of `consensusLipConst`. -/
theorem consensusLipConst_def [NeZero N] (l_f : ℝ) :
    consensusLipConst G l_f =
      2 * (max l_f 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian) := rfl
/-- Nonnegativity of `consensusLipConst`. -/
theorem consensusLipConst_nonneg [NeZero N] (l_f : ℝ) : 0 ≤ consensusLipConst G l_f :=
  mul_nonneg zero_le_two (add_nonneg (le_max_right l_f 0) (largestEigenvalue_lapMatrix_nonneg G))
/-- Identification of `saddleBlockLipConst` on consensus block bounds with `consensusLipConst`. -/
theorem saddleBlockLipConst_consensusAugLag [NeZero N] (l_f : ℝ) :
    saddleBlockLipConst
        (max l_f 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)
        (Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)
        (Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian) 0 =
      consensusLipConst G l_f := by
  have hlam := largestEigenvalue_lapMatrix_nonneg G; have hmf := le_max_right l_f 0
  rw [saddleBlockLipConst_def, consensusLipConst_def,
    max_eq_left (by linarith : Matrix.largestEigenvalue _ ≤ max l_f 0 + Matrix.largestEigenvalue _),
    max_eq_left hlam, max_eq_left (by linarith : Matrix.largestEigenvalue _ ≤ max l_f 0 + _)]
/-- Block-Lipschitz bound in `x` for `∇_x L_1(·, v)` (`l_{xx} = max l_f 0 + λ_max(L)`). -/
theorem norm_gradient_consensusAugLag_fst_sub_fst_le [NeZero N]
    {Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m))}
    {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ} {l_f : ℝ}
    (hf_lip : ∀ i, ∀ u ∈ Ω i, ∀ w ∈ Ω i, ‖∇ (f i) u - ∇ (f i) w‖ ≤ l_f * ‖u - w‖)
    {x₁ x₂ : ConsensusSpace N m} (hx₁ : x₁ ∈ piSetLp _ Ω) (hx₂ : x₂ ∈ piSetLp _ Ω)
    (hf₁ : ∀ i, DifferentiableAt ℝ (f i) (x₁ i))
    (hf₂ : ∀ i, DifferentiableAt ℝ (f i) (x₂ i)) (v : ConsensusSpace N m) :
    ‖∇ (fun x' ↦ consensusAugLag G f x' v) x₁ - ∇ (fun x' ↦ consensusAugLag G f x' v) x₂‖ ≤
      (max l_f 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian) *
        ‖x₁ - x₂‖ := by
  rw [gradient_consensusAugLag_fst G hf₁, gradient_consensusAugLag_fst G hf₂]
  have hsplit : (WithLp.toLp 2 (fun i ↦ ∇ (f i) (x₁ i)) +
        Matrix.kronIdMap (G.lapMatrix ℝ) (x₁ + v)) -
      (WithLp.toLp 2 (fun i ↦ ∇ (f i) (x₂ i)) + Matrix.kronIdMap (G.lapMatrix ℝ) (x₂ + v)) =
      (WithLp.toLp 2 (fun i ↦ ∇ (f i) (x₁ i)) - WithLp.toLp 2 (fun i ↦ ∇ (f i) (x₂ i))) +
        Matrix.kronIdMap (G.lapMatrix ℝ) (x₁ - x₂) := by rw [map_add, map_add, map_sub]; abel
  rw [hsplit]
  have h1 := norm_toLp_grad_sub_le hf_lip hx₁ hx₂
  have h2 := Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm (E := EuclideanSpace ℝ (Fin m))
    (G.posSemidef_lapMatrix ℝ) (x₁ - x₂)
  exact (norm_add_le _ _).trans (by linarith)
/-- Cross-block Lipschitz bound in `v` for `∇_x L_1(x, ·)` (`l_{xy} = λ_max(L)`). -/
theorem norm_gradient_consensusAugLag_fst_sub_snd_le [NeZero N]
    {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ}
    {x : ConsensusSpace N m} (hf : ∀ i, DifferentiableAt ℝ (f i) (x i))
    (v₁ v₂ : ConsensusSpace N m) :
    ‖∇ (fun x' ↦ consensusAugLag G f x' v₁) x - ∇ (fun x' ↦ consensusAugLag G f x' v₂) x‖ ≤
      Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian * ‖v₁ - v₂‖ := by
  rw [gradient_consensusAugLag_fst G hf, gradient_consensusAugLag_fst G hf]
  have hsplit : (WithLp.toLp 2 (fun i ↦ ∇ (f i) (x i)) +
        Matrix.kronIdMap (G.lapMatrix ℝ) (x + v₁)) -
      (WithLp.toLp 2 (fun i ↦ ∇ (f i) (x i)) + Matrix.kronIdMap (G.lapMatrix ℝ) (x + v₂)) =
      Matrix.kronIdMap (G.lapMatrix ℝ) (v₁ - v₂) := by rw [map_add, map_add, map_sub]; abel
  rw [hsplit]; exact Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm
    (E := EuclideanSpace ℝ (Fin m)) (G.posSemidef_lapMatrix ℝ) (v₁ - v₂)
/-- Cross-block Lipschitz bound in `x` for `∇_v L_1(·, v)` (`l_{yx} = λ_max(L)`). -/
theorem norm_gradient_consensusAugLag_snd_sub_fst_le [NeZero N]
    (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ) (x₁ x₂ v : ConsensusSpace N m) :
    ‖∇ (fun v' ↦ consensusAugLag G f x₁ v') v - ∇ (fun v' ↦ consensusAugLag G f x₂ v') v‖ ≤
      Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian * ‖x₁ - x₂‖ := by
  rw [gradient_consensusAugLag_snd, gradient_consensusAugLag_snd, ← map_sub]
  exact Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm (E := EuclideanSpace ℝ (Fin m))
    (G.posSemidef_lapMatrix ℝ) (x₁ - x₂)
/-- Dual block Lipschitz constant in `v` for `∇_v L_1(x, ·)` is zero (`l_{yy} = 0`). -/
theorem norm_gradient_consensusAugLag_snd_sub_snd_eq_zero
    (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ) (x v₁ v₂ : ConsensusSpace N m) :
    ‖∇ (fun v' ↦ consensusAugLag G f x v') v₁ - ∇ (fun v' ↦ consensusAugLag G f x v') v₂‖ =
      0 := by
  rw [gradient_consensusAugLag_snd, gradient_consensusAugLag_snd, sub_self, norm_zero]
/-- Stacked operator Lipschitz bound on `prodSetLp (piSetLp _ Ω) Set.univ` with constant
`consensusLipConst G l_f`. -/
theorem norm_distConsensusOperator_sub_le [NeZero N]
    {Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m))}
    {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ} {l_f : ℝ}
    (hf_lip : ∀ i, ∀ u ∈ Ω i, ∀ w ∈ Ω i, ‖∇ (f i) u - ∇ (f i) w‖ ≤ l_f * ‖u - w‖)
    {ϖ₁ ϖ₂ : WithLp 2 (ConsensusSpace N m × ConsensusSpace N m)}
    (hϖ₁ : ϖ₁ ∈ prodSetLp (piSetLp _ Ω) Set.univ)
    (hϖ₂ : ϖ₂ ∈ prodSetLp (piSetLp _ Ω) Set.univ) :
    ‖distConsensusOperator G f ϖ₁ - distConsensusOperator G f ϖ₂‖ ≤
      consensusLipConst G l_f * ‖ϖ₁ - ϖ₂‖ := by
  let gx : ConsensusSpace N m → ConsensusSpace N m → ConsensusSpace N m := fun x v ↦
    WithLp.toLp 2 (fun i ↦ ∇ (f i) (x i)) + Matrix.kronIdMap (G.lapMatrix ℝ) (x + v)
  let gy : ConsensusSpace N m → ConsensusSpace N m → ConsensusSpace N m := fun x _ ↦
    Matrix.kronIdMap (G.lapMatrix ℝ) x
  have hhop : distConsensusOperator G f = saddleGradOp gx gy := by
    ext ϖ : 1; rw [distConsensusOperator_def, saddleGradOp_def]
  rw [hhop, ← saddleBlockLipConst_consensusAugLag G l_f]
  refine norm_saddleGradOp_sub_le
    (lxx := max l_f 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)
    (lxy := Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)
    (lyx := Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian) (lyy := 0)
    (fun x₁ hx₁ x₂ hx₂ v _ ↦ by
      have hsplit : gx x₁ v - gx x₂ v =
          (WithLp.toLp 2 (fun i ↦ ∇ (f i) (x₁ i)) - WithLp.toLp 2 (fun i ↦ ∇ (f i) (x₂ i))) +
            Matrix.kronIdMap (G.lapMatrix ℝ) (x₁ - x₂) := by
        dsimp only [gx]; rw [map_add, map_add, map_sub]; abel
      rw [hsplit]
      have h1 := norm_toLp_grad_sub_le hf_lip hx₁ hx₂
      have h2 := Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm
        (E := EuclideanSpace ℝ (Fin m)) (G.posSemidef_lapMatrix ℝ) (x₁ - x₂)
      exact (norm_add_le _ _).trans (by linarith))
    (fun x _ v₁ _ v₂ _ ↦ by
      have hsplit : gx x v₁ - gx x v₂ = Matrix.kronIdMap (G.lapMatrix ℝ) (v₁ - v₂) := by
        dsimp only [gx]; rw [map_add, map_add, map_sub]; abel
      rw [hsplit]; exact Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm
        (E := EuclideanSpace ℝ (Fin m)) (G.posSemidef_lapMatrix ℝ) (v₁ - v₂))
    (fun x₁ _ x₂ _ v _ ↦ by
      dsimp only [gy]; rw [← map_sub]; exact Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm
        (E := EuclideanSpace ℝ (Fin m)) (G.posSemidef_lapMatrix ℝ) (x₁ - x₂))
    (fun x _ v₁ _ v₂ _ ↦ by dsimp only [gy]; rw [sub_self, norm_zero, zero_mul]) hϖ₁ hϖ₂
end ConsensusLipschitz

/-! ### 3. Convergence and Sharp Ergodic Rates for Distributed Consensus OGDA -/

section DistributedConsensusOgdaConvergence
variable {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
/-- Convergence and sharp $O(1/T)$ ergodic Lagrangian gap bounds for distributed consensus OGDA
under `2 * α * consensusLipConst G l_f < 1` and saddle-point existence for `consensusAugLag`. -/
theorem dist_consensus_ogda_convergence [NeZero N]
    {Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m))}
    (hne : ∀ i, (Ω i).Nonempty) (hcl : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ (Ω i) (f i)) (hf_diff : ∀ i, Differentiable ℝ (f i))
    {l_f : ℝ} (hf_lip : ∀ i, ∀ u ∈ Ω i, ∀ w ∈ Ω i, ‖∇ (f i) u - ∇ (f i) w‖ ≤ l_f * ‖u - w‖)
    (hex : ∃ xStar ∈ piSetLp _ Ω, ∃ vStar,
      IsSaddlePointOn (piSetLp _ Ω) Set.univ (consensusAugLag G f) xStar vStar)
    {α : ℝ} (hα : 0 < α) (hstep : 2 * α * consensusLipConst G l_f < 1)
    {x₀ : ConsensusSpace N m} (hx₀ : x₀ ∈ piSetLp _ Ω) (v₀ : ConsensusSpace N m) :
    (let xSeq := distConsensusOgdaX G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α x₀ x₀ v₀ v₀
    let vSeq := distConsensusOgdaV G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α x₀ x₀ v₀ v₀
    let xHat := ergodicAvg fun k ↦ xSeq (k + 1); let vHat := ergodicAvg fun k ↦ vSeq (k + 1)
    (∃ xInf, ∃ vInf, IsOptimalConsensusSol G Ω f xInf ∧
      IsSaddlePointOn (piSetLp _ Ω) Set.univ (consensusAugLag G f) xInf vInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto vSeq atTop (𝓝 vInf)) ∧
    (∀ xStar ∈ piSetLp _ Ω, ∀ vStar,
      IsSaddlePointOn (piSetLp _ Ω) Set.univ (consensusAugLag G f) xStar vStar →
      IsOptimalConsensusSol G Ω f xStar ∧
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖v₀ - vStar‖ ^ 2)
        (0 ≤ consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar (vHat T) ∧
          consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar (vHat T) ≤ B) ∧
        (0 ≤ consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar vStar ∧
          consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar vStar ≤ B) ∧
        (0 ≤ consensusAugLag G f xStar vStar - consensusAugLag G f xStar (vHat T) ∧
          consensusAugLag G f xStar vStar - consensusAugLag G f xStar (vHat T) ≤ B)) ∧
      Tendsto (fun T ↦ consensusAugLag G f (xHat T) (vHat T)) atTop
        (𝓝 (consensusAugLag G f xStar vStar)))) := by
  let ⟨xS, hxS, vS, hvS⟩ := hex
  have hmain := ogda_saddle_convergence (nonempty_piSetLp hne) (isClosed_piSetLp hcl)
    (convex_piSetLp hconv) Set.univ_nonempty isClosed_univ convex_univ (f := consensusAugLag G f)
    (fun v _ ↦ convexOn_consensusAugLag_fst G hconv hf_conv v)
    (fun x _ ↦ concaveOn_consensusAugLag_snd G f x)
    (fun x _ v _ ↦ (hasFDerivAt_consensusAugLag_fst G (fun i ↦ (hf_diff i).differentiableAt)
      v).differentiableAt)
    (fun x _ v _ ↦ (hasFDerivAt_consensusAugLag_snd G f x v).differentiableAt)
    (fun x₁ hx₁ x₂ hx₂ v _ ↦ norm_gradient_consensusAugLag_fst_sub_fst_le G hf_lip hx₁ hx₂
      (fun i ↦ (hf_diff i).differentiableAt) (fun i ↦ (hf_diff i).differentiableAt) v)
    (fun x _ v₁ _ v₂ _ ↦ norm_gradient_consensusAugLag_fst_sub_snd_le G
      (fun i ↦ (hf_diff i).differentiableAt) v₁ v₂)
    (fun x₁ _ x₂ _ v _ ↦ norm_gradient_consensusAugLag_snd_sub_fst_le G f x₁ x₂ v)
    (fun x _ v₁ _ v₂ _ ↦ by rw [norm_gradient_consensusAugLag_snd_sub_snd_eq_zero, zero_mul])
    ⟨xS, hxS, vS, Set.mem_univ _, hvS⟩ hα
    (by rwa [saddleBlockLipConst_consensusAugLag]) hx₀ (Set.mem_univ v₀)
  dsimp only
  rw [funext (distConsensusOgdaX_eq_primalDualOgdaX G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α
      hf_diff x₀ x₀ v₀ v₀),
    funext (distConsensusOgdaV_eq_primalDualOgdaV G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α
      hf_diff x₀ x₀ v₀ v₀)]
  refine ⟨?_, fun xStar hxStar vStar hsaddle ↦
    ⟨(isOptimalConsensusSol_of_isSaddlePointOn_consensusAugLag hxStar hsaddle).1,
      hmain.2 xStar hxStar vStar (Set.mem_univ _) hsaddle⟩⟩
  obtain ⟨xInf, hxInf, vInf, _, hInf_sad, hlimX, hlimV⟩ := hmain.1
  exact ⟨xInf, vInf, (isOptimalConsensusSol_of_isSaddlePointOn_consensusAugLag hxInf hInf_sad).1,
    hInf_sad, hlimX, hlimV⟩
/-- Slater-qualified convergence and sharp $O(1/T)$ ergodic Lagrangian gap bounds for distributed
consensus OGDA under `2 * α * consensusLipConst G l_f < 1`. -/
theorem dist_consensus_ogda_convergence_of_slater [NeZero N]
    {Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m))}
    (hne : ∀ i, (Ω i).Nonempty) (hcl : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ (Ω i) (f i)) (hf_diff : ∀ i, Differentiable ℝ (f i))
    {l_f : ℝ} (hf_lip : ∀ i, ∀ u ∈ Ω i, ∀ w ∈ Ω i, ‖∇ (f i) u - ∇ (f i) w‖ ≤ l_f * ‖u - w‖)
    (hopt : ∃ xStar, IsOptimalConsensusSol G Ω f xStar)
    (hslater : ∃ xBar ∈ interior (piSetLp _ Ω), Matrix.kronIdMap (G.lapMatrix ℝ) xBar = 0)
    {α : ℝ} (hα : 0 < α) (hstep : 2 * α * consensusLipConst G l_f < 1)
    {x₀ : ConsensusSpace N m} (hx₀ : x₀ ∈ piSetLp _ Ω) (v₀ : ConsensusSpace N m) :
    (let xSeq := distConsensusOgdaX G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α x₀ x₀ v₀ v₀
    let vSeq := distConsensusOgdaV G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α x₀ x₀ v₀ v₀
    let xHat := ergodicAvg fun k ↦ xSeq (k + 1); let vHat := ergodicAvg fun k ↦ vSeq (k + 1)
    (∃ xInf, ∃ vInf, IsOptimalConsensusSol G Ω f xInf ∧
      IsSaddlePointOn (piSetLp _ Ω) Set.univ (consensusAugLag G f) xInf vInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto vSeq atTop (𝓝 vInf)) ∧
    (∀ xStar ∈ piSetLp _ Ω, ∀ vStar,
      IsSaddlePointOn (piSetLp _ Ω) Set.univ (consensusAugLag G f) xStar vStar →
      IsOptimalConsensusSol G Ω f xStar ∧
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖v₀ - vStar‖ ^ 2)
        (0 ≤ consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar (vHat T) ∧
          consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar (vHat T) ≤ B) ∧
        (0 ≤ consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar vStar ∧
          consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar vStar ≤ B) ∧
        (0 ≤ consensusAugLag G f xStar vStar - consensusAugLag G f xStar (vHat T) ∧
          consensusAugLag G f xStar vStar - consensusAugLag G f xStar (vHat T) ≤ B)) ∧
      Tendsto (fun T ↦ consensusAugLag G f (xHat T) (vHat T)) atTop
        (𝓝 (consensusAugLag G f xStar vStar)))) := by
  obtain ⟨xStar, hxOpt⟩ := hopt
  obtain ⟨vStar, hvStar⟩ :=
    exists_isSaddlePointOn_consensusAugLag_of_slater hconv hf_conv hxOpt hslater
  exact dist_consensus_ogda_convergence G hne hcl hconv hf_conv hf_diff hf_lip
    ⟨xStar, hxOpt.1, vStar, hvStar⟩ hα hstep hx₀ v₀
end DistributedConsensusOgdaConvergence

/-! ### 4. Distributed Extragradient Consensus Method and Convergence -/

section DistributedConsensusEg
variable {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m)))
  (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsComplete (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
  (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ) (α : ℝ)
/-- Pair recurrence `(x_k, v_k)` for the distributed primal-dual EG consensus algorithm. -/
def distConsensusEgPair (x₀ v₀ : ConsensusSpace N m) :
    ℕ → ConsensusSpace N m × ConsensusSpace N m
  | 0 => (x₀, v₀)
  | k + 1 =>
      let p := distConsensusEgPair x₀ v₀ k
      let xMid : ConsensusSpace N m := WithLp.toLp 2 fun i ↦
        GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
          (p.1 i - α • ∇ (f i) (p.1 i) -
            α • ∑ j ∈ G.neighborFinset i, (p.1 i - p.1 j + p.2 i - p.2 j))
      let vMid : ConsensusSpace N m := WithLp.toLp 2 fun i ↦
        p.2 i + α • ∑ j ∈ G.neighborFinset i, (p.1 i - p.1 j)
      (WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
          (p.1 i - α • ∇ (f i) (xMid i) -
            α • ∑ j ∈ G.neighborFinset i, (xMid i - xMid j + vMid i - vMid j)),
        WithLp.toLp 2 fun i ↦ p.2 i + α • ∑ j ∈ G.neighborFinset i, (xMid i - xMid j))
/-- Definitional unfolding of `distConsensusEgPair`. -/
theorem distConsensusEgPair_def (x₀ v₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusEgPair G Ω hne hcomp hconv f α x₀ v₀ k =
      match k with
      | 0 => (x₀, v₀)
      | r + 1 =>
          let p := distConsensusEgPair G Ω hne hcomp hconv f α x₀ v₀ r
          let xMid : ConsensusSpace N m := WithLp.toLp 2 fun i ↦
            GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
              (p.1 i - α • ∇ (f i) (p.1 i) -
                α • ∑ j ∈ G.neighborFinset i, (p.1 i - p.1 j + p.2 i - p.2 j))
          let vMid : ConsensusSpace N m := WithLp.toLp 2 fun i ↦
            p.2 i + α • ∑ j ∈ G.neighborFinset i, (p.1 i - p.1 j)
          (WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
              (p.1 i - α • ∇ (f i) (xMid i) -
                α • ∑ j ∈ G.neighborFinset i, (xMid i - xMid j + vMid i - vMid j)),
            WithLp.toLp 2 fun i ↦ p.2 i + α • ∑ j ∈ G.neighborFinset i, (xMid i - xMid j)) := by
  cases k <;> rfl
/-- Primal sequence `x_k` generated by the distributed primal-dual EG consensus algorithm. -/
def distConsensusEgX (x₀ v₀ : ConsensusSpace N m) (k : ℕ) : ConsensusSpace N m :=
  (distConsensusEgPair G Ω hne hcomp hconv f α x₀ v₀ k).1
/-- Definitional unfolding of `distConsensusEgX`. -/
theorem distConsensusEgX_def (x₀ v₀ : ConsensusSpace N m) :
    distConsensusEgX G Ω hne hcomp hconv f α x₀ v₀ =
      fun k ↦ (distConsensusEgPair G Ω hne hcomp hconv f α x₀ v₀ k).1 := rfl
/-- Dual sequence `v_k` generated by the distributed primal-dual EG consensus algorithm. -/
def distConsensusEgV (x₀ v₀ : ConsensusSpace N m) (k : ℕ) : ConsensusSpace N m :=
  (distConsensusEgPair G Ω hne hcomp hconv f α x₀ v₀ k).2
/-- Definitional unfolding of `distConsensusEgV`. -/
theorem distConsensusEgV_def (x₀ v₀ : ConsensusSpace N m) :
    distConsensusEgV G Ω hne hcomp hconv f α x₀ v₀ =
      fun k ↦ (distConsensusEgPair G Ω hne hcomp hconv f α x₀ v₀ k).2 := rfl
/-- Primal midpoint sequence `x_{k+1/2}` generated by distributed primal-dual EG consensus. -/
def distConsensusEgMidX (x₀ v₀ : ConsensusSpace N m) (k : ℕ) : ConsensusSpace N m :=
  let x := distConsensusEgX G Ω hne hcomp hconv f α x₀ v₀ k
  let v := distConsensusEgV G Ω hne hcomp hconv f α x₀ v₀ k
  WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
    (x i - α • ∇ (f i) (x i) - α • ∑ j ∈ G.neighborFinset i, (x i - x j + v i - v j))
/-- Definitional unfolding of `distConsensusEgMidX`. -/
theorem distConsensusEgMidX_def (x₀ v₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusEgMidX G Ω hne hcomp hconv f α x₀ v₀ k =
      let x := distConsensusEgX G Ω hne hcomp hconv f α x₀ v₀ k
      let v := distConsensusEgV G Ω hne hcomp hconv f α x₀ v₀ k
      WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
        (x i - α • ∇ (f i) (x i) - α • ∑ j ∈ G.neighborFinset i, (x i - x j + v i - v j)) := rfl
/-- Dual midpoint sequence `v_{k+1/2}` generated by distributed primal-dual EG consensus. -/
def distConsensusEgMidV (x₀ v₀ : ConsensusSpace N m) (k : ℕ) : ConsensusSpace N m :=
  let x := distConsensusEgX G Ω hne hcomp hconv f α x₀ v₀ k
  WithLp.toLp 2 fun i ↦ distConsensusEgV G Ω hne hcomp hconv f α x₀ v₀ k i +
    α • ∑ j ∈ G.neighborFinset i, (x i - x j)
/-- Definitional unfolding of `distConsensusEgMidV`. -/
theorem distConsensusEgMidV_def (x₀ v₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusEgMidV G Ω hne hcomp hconv f α x₀ v₀ k =
      let x := distConsensusEgX G Ω hne hcomp hconv f α x₀ v₀ k
      WithLp.toLp 2 fun i ↦ distConsensusEgV G Ω hne hcomp hconv f α x₀ v₀ k i +
        α • ∑ j ∈ G.neighborFinset i, (x i - x j) := rfl
/-- Initial value `x_0` of `distConsensusEgX`. -/
@[simp, grind =] theorem distConsensusEgX_zero (x₀ v₀ : ConsensusSpace N m) :
    distConsensusEgX G Ω hne hcomp hconv f α x₀ v₀ 0 = x₀ := rfl
/-- Initial value `v_0` of `distConsensusEgV`. -/
@[simp, grind =] theorem distConsensusEgV_zero (x₀ v₀ : ConsensusSpace N m) :
    distConsensusEgV G Ω hne hcomp hconv f α x₀ v₀ 0 = v₀ := rfl
/-- Successor update `x_{k+1}` of `distConsensusEgX`. -/
@[simp, grind =] theorem distConsensusEgX_succ (x₀ v₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusEgX G Ω hne hcomp hconv f α x₀ v₀ (k + 1) =
      let xMid := distConsensusEgMidX G Ω hne hcomp hconv f α x₀ v₀ k
      let vMid := distConsensusEgMidV G Ω hne hcomp hconv f α x₀ v₀ k
      WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
        (distConsensusEgX G Ω hne hcomp hconv f α x₀ v₀ k i - α • ∇ (f i) (xMid i) -
          α • ∑ j ∈ G.neighborFinset i, (xMid i - xMid j + vMid i - vMid j)) := rfl
/-- Successor update `v_{k+1}` of `distConsensusEgV`. -/
@[simp, grind =] theorem distConsensusEgV_succ (x₀ v₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusEgV G Ω hne hcomp hconv f α x₀ v₀ (k + 1) =
      let xMid := distConsensusEgMidX G Ω hne hcomp hconv f α x₀ v₀ k
      WithLp.toLp 2 fun i ↦ distConsensusEgV G Ω hne hcomp hconv f α x₀ v₀ k i +
        α • ∑ j ∈ G.neighborFinset i, (xMid i - xMid j) := rfl
/-- Every positive-index iterate `distConsensusEgX ... k` (`1 ≤ k`) lies in `piSetLp _ Ω`. -/
theorem distConsensusEgX_mem_of_pos (x₀ v₀ : ConsensusSpace N m) {k : ℕ} (hk : 1 ≤ k) :
    distConsensusEgX G Ω hne hcomp hconv f α x₀ v₀ k ∈ piSetLp _ Ω := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [hr, distConsensusEgX_succ, mem_piSetLp_iff]
  exact fun i ↦ GameTheory.hilbertProjection_mem (Ω i) (hne i) (hcomp i) (hconv i) _
/-- Membership of `distConsensusEgX ... k` in `piSetLp _ Ω` when `x₀ ∈ piSetLp _ Ω`. -/
theorem distConsensusEgX_mem {x₀ : ConsensusSpace N m} (hx₀ : x₀ ∈ piSetLp _ Ω)
    (v₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusEgX G Ω hne hcomp hconv f α x₀ v₀ k ∈ piSetLp _ Ω :=
  k.rec hx₀ fun r _ ↦
    distConsensusEgX_mem_of_pos G Ω hne hcomp hconv f α x₀ v₀ (Nat.succ_pos r)
/-- Every primal midpoint iterate `distConsensusEgMidX ... k` lies in `piSetLp _ Ω`. -/
theorem distConsensusEgMidX_mem (x₀ v₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusEgMidX G Ω hne hcomp hconv f α x₀ v₀ k ∈ piSetLp _ Ω := by
  rw [distConsensusEgMidX_def, mem_piSetLp_iff]
  exact fun i ↦ GameTheory.hilbertProjection_mem (Ω i) (hne i) (hcomp i) (hconv i) _
/-- Equivalence between `distConsensusEgPair` and `primalDualEgPair` of `consensusAugLag`. -/
theorem distConsensusEgPair_eq_primalDualEgPair (hf : ∀ i, Differentiable ℝ (f i))
    (x₀ v₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusEgPair G Ω hne hcomp hconv f α x₀ v₀ k =
      primalDualEgPair (piSetLp _ Ω) (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
        (convex_piSetLp hconv) Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (consensusAugLag G f) α x₀ v₀ k := by
  induction k with
  | zero => rfl
  | succ r hr =>
      have hx : distConsensusEgX G Ω hne hcomp hconv f α x₀ v₀ r = _ := congrArg Prod.fst hr
      have hv : distConsensusEgV G Ω hne hcomp hconv f α x₀ v₀ r = _ := congrArg Prod.snd hr
      have hmx : distConsensusEgMidX G Ω hne hcomp hconv f α x₀ v₀ r =
          primalDualEgMidX (piSetLp _ Ω) (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
            (convex_piSetLp hconv) Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
            (consensusAugLag G f) α x₀ v₀ r := by
        rw [distConsensusEgMidX_def, primalDualEgMidX_def, hx, hv]
        exact distConsensus_eg_x_step_eq G Ω hne hcomp hconv f hf α _ _ _
      have hmv : distConsensusEgMidV G Ω hne hcomp hconv f α x₀ v₀ r =
          primalDualEgMidY (piSetLp _ Ω) (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
            (convex_piSetLp hconv) Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
            (consensusAugLag G f) α x₀ v₀ r := by
        rw [distConsensusEgMidV_def, primalDualEgMidY_def, hx, hv]
        exact distConsensus_eg_v_step_eq G f α _ _ _
      refine Prod.ext ?_ ?_
      · change distConsensusEgX G Ω hne hcomp hconv f α x₀ v₀ (r + 1) =
          primalDualEgX _ _ _ _ _ _ _ _ _ _ _ _ (r + 1)
        rw [distConsensusEgX_succ, primalDualEgX_succ]; dsimp only
        rw [hx, hmx, hmv]; exact distConsensus_eg_x_step_eq G Ω hne hcomp hconv f hf α _ _ _
      · change distConsensusEgV G Ω hne hcomp hconv f α x₀ v₀ (r + 1) =
          primalDualEgY _ _ _ _ _ _ _ _ _ _ _ _ (r + 1)
        rw [distConsensusEgV_succ, primalDualEgY_succ]; dsimp only
        rw [hv, hmx]; exact distConsensus_eg_v_step_eq G f α _ _ _
/-- Equivalence between `distConsensusEgX` and `primalDualEgX` of `consensusAugLag`. -/
theorem distConsensusEgX_eq_primalDualEgX (hf : ∀ i, Differentiable ℝ (f i))
    (x₀ v₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusEgX G Ω hne hcomp hconv f α x₀ v₀ k =
      primalDualEgX (piSetLp _ Ω) (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
        (convex_piSetLp hconv) Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (consensusAugLag G f) α x₀ v₀ k := by
  rw [distConsensusEgX_def, primalDualEgX_def]; dsimp only
  rw [distConsensusEgPair_eq_primalDualEgPair G Ω hne hcomp hconv f α hf]
/-- Equivalence between `distConsensusEgV` and `primalDualEgY` of `consensusAugLag`. -/
theorem distConsensusEgV_eq_primalDualEgV (hf : ∀ i, Differentiable ℝ (f i))
    (x₀ v₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusEgV G Ω hne hcomp hconv f α x₀ v₀ k =
      primalDualEgY (piSetLp _ Ω) (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
        (convex_piSetLp hconv) Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (consensusAugLag G f) α x₀ v₀ k := by
  rw [distConsensusEgV_def, primalDualEgY_def]; dsimp only
  rw [distConsensusEgPair_eq_primalDualEgPair G Ω hne hcomp hconv f α hf]
/-- Equivalence between `distConsensusEgMidX` and `primalDualEgMidX` of `consensusAugLag`. -/
theorem distConsensusEgMidX_eq_primalDualEgMidX (hf : ∀ i, Differentiable ℝ (f i))
    (x₀ v₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusEgMidX G Ω hne hcomp hconv f α x₀ v₀ k =
      primalDualEgMidX (piSetLp _ Ω) (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
        (convex_piSetLp hconv) Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (consensusAugLag G f) α x₀ v₀ k := by
  rw [distConsensusEgMidX_def, primalDualEgMidX_def,
    distConsensusEgX_eq_primalDualEgX G Ω hne hcomp hconv f α hf,
    distConsensusEgV_eq_primalDualEgV G Ω hne hcomp hconv f α hf]
  exact distConsensus_eg_x_step_eq G Ω hne hcomp hconv f hf α _ _ _
/-- Equivalence between `distConsensusEgMidV` and `primalDualEgMidY` of `consensusAugLag`. -/
theorem distConsensusEgMidV_eq_primalDualEgMidY (hf : ∀ i, Differentiable ℝ (f i))
    (x₀ v₀ : ConsensusSpace N m) (k : ℕ) :
    distConsensusEgMidV G Ω hne hcomp hconv f α x₀ v₀ k =
      primalDualEgMidY (piSetLp _ Ω) (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
        (convex_piSetLp hconv) Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (consensusAugLag G f) α x₀ v₀ k := by
  rw [distConsensusEgMidV_def, primalDualEgMidY_def,
    distConsensusEgX_eq_primalDualEgX G Ω hne hcomp hconv f α hf,
    distConsensusEgV_eq_primalDualEgV G Ω hne hcomp hconv f α hf]
  exact distConsensus_eg_v_step_eq G f α _ _ _
end DistributedConsensusEg

section DistributedConsensusEgConvergence
variable {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
/-- Convergence and sharp $O(1/T)$ midpoint ergodic Lagrangian gap bounds for distributed
consensus EG under `α * consensusLipConst G l_f < 1` and saddle-point existence. -/
theorem dist_consensus_eg_convergence [NeZero N]
    {Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m))}
    (hne : ∀ i, (Ω i).Nonempty) (hcl : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ (Ω i) (f i)) (hf_diff : ∀ i, Differentiable ℝ (f i))
    {l_f : ℝ} (hf_lip : ∀ i, ∀ u ∈ Ω i, ∀ w ∈ Ω i, ‖∇ (f i) u - ∇ (f i) w‖ ≤ l_f * ‖u - w‖)
    (hex : ∃ xStar ∈ piSetLp _ Ω, ∃ vStar,
      IsSaddlePointOn (piSetLp _ Ω) Set.univ (consensusAugLag G f) xStar vStar)
    {α : ℝ} (hα : 0 < α) (hstep : α * consensusLipConst G l_f < 1)
    {x₀ : ConsensusSpace N m} (hx₀ : x₀ ∈ piSetLp _ Ω) (v₀ : ConsensusSpace N m) :
    (let xSeq := distConsensusEgX G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α x₀ v₀
    let vSeq := distConsensusEgV G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α x₀ v₀
    let xHat := ergodicAvg (distConsensusEgMidX G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α
      x₀ v₀)
    let vHat := ergodicAvg (distConsensusEgMidV G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α
      x₀ v₀)
    (∃ xInf, ∃ vInf, IsOptimalConsensusSol G Ω f xInf ∧
      IsSaddlePointOn (piSetLp _ Ω) Set.univ (consensusAugLag G f) xInf vInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto vSeq atTop (𝓝 vInf)) ∧
    (∀ xStar ∈ piSetLp _ Ω, ∀ vStar,
      IsSaddlePointOn (piSetLp _ Ω) Set.univ (consensusAugLag G f) xStar vStar →
      IsOptimalConsensusSol G Ω f xStar ∧
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖v₀ - vStar‖ ^ 2)
        (0 ≤ consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar (vHat T) ∧
          consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar (vHat T) ≤ B) ∧
        (0 ≤ consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar vStar ∧
          consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar vStar ≤ B) ∧
        (0 ≤ consensusAugLag G f xStar vStar - consensusAugLag G f xStar (vHat T) ∧
          consensusAugLag G f xStar vStar - consensusAugLag G f xStar (vHat T) ≤ B)) ∧
      Tendsto (fun T ↦ consensusAugLag G f (xHat T) (vHat T)) atTop
        (𝓝 (consensusAugLag G f xStar vStar)))) := by
  let ⟨xS, hxS, vS, hvS⟩ := hex
  have hmain := eg_saddle_convergence (nonempty_piSetLp hne) (isClosed_piSetLp hcl)
    (convex_piSetLp hconv) Set.univ_nonempty isClosed_univ convex_univ (f := consensusAugLag G f)
    (fun v _ ↦ convexOn_consensusAugLag_fst G hconv hf_conv v)
    (fun x _ ↦ concaveOn_consensusAugLag_snd G f x)
    (fun x _ v _ ↦ (hasFDerivAt_consensusAugLag_fst G (fun i ↦ (hf_diff i).differentiableAt)
      v).differentiableAt)
    (fun x _ v _ ↦ (hasFDerivAt_consensusAugLag_snd G f x v).differentiableAt)
    (fun x₁ hx₁ x₂ hx₂ v _ ↦ norm_gradient_consensusAugLag_fst_sub_fst_le G hf_lip hx₁ hx₂
      (fun i ↦ (hf_diff i).differentiableAt) (fun i ↦ (hf_diff i).differentiableAt) v)
    (fun x _ v₁ _ v₂ _ ↦ norm_gradient_consensusAugLag_fst_sub_snd_le G
      (fun i ↦ (hf_diff i).differentiableAt) v₁ v₂)
    (fun x₁ _ x₂ _ v _ ↦ norm_gradient_consensusAugLag_snd_sub_fst_le G f x₁ x₂ v)
    (fun x _ v₁ _ v₂ _ ↦ by rw [norm_gradient_consensusAugLag_snd_sub_snd_eq_zero, zero_mul])
    ⟨xS, hxS, vS, Set.mem_univ _, hvS⟩ hα
    (by rwa [saddleBlockLipConst_consensusAugLag]) hx₀ (Set.mem_univ v₀)
  dsimp only
  rw [funext (distConsensusEgX_eq_primalDualEgX G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α
      hf_diff x₀ v₀),
    funext (distConsensusEgV_eq_primalDualEgV G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α
      hf_diff x₀ v₀),
    funext (distConsensusEgMidX_eq_primalDualEgMidX G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α
      hf_diff x₀ v₀),
    funext (distConsensusEgMidV_eq_primalDualEgMidY G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α
      hf_diff x₀ v₀)]
  refine ⟨?_, fun xStar hxStar vStar hsaddle ↦
    ⟨(isOptimalConsensusSol_of_isSaddlePointOn_consensusAugLag hxStar hsaddle).1,
      hmain.2 xStar hxStar vStar (Set.mem_univ _) hsaddle⟩⟩
  obtain ⟨xInf, hxInf, vInf, _, hInf_sad, hlimX, hlimV⟩ := hmain.1
  exact ⟨xInf, vInf, (isOptimalConsensusSol_of_isSaddlePointOn_consensusAugLag hxInf hInf_sad).1,
    hInf_sad, hlimX, hlimV⟩
/-- Slater-qualified convergence and sharp $O(1/T)$ midpoint ergodic Lagrangian gap bounds for
distributed consensus EG under `α * consensusLipConst G l_f < 1`. -/
theorem dist_consensus_eg_convergence_of_slater [NeZero N]
    {Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m))}
    (hne : ∀ i, (Ω i).Nonempty) (hcl : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ (Ω i) (f i)) (hf_diff : ∀ i, Differentiable ℝ (f i))
    {l_f : ℝ} (hf_lip : ∀ i, ∀ u ∈ Ω i, ∀ w ∈ Ω i, ‖∇ (f i) u - ∇ (f i) w‖ ≤ l_f * ‖u - w‖)
    (hopt : ∃ xStar, IsOptimalConsensusSol G Ω f xStar)
    (hslater : ∃ xBar ∈ interior (piSetLp _ Ω), Matrix.kronIdMap (G.lapMatrix ℝ) xBar = 0)
    {α : ℝ} (hα : 0 < α) (hstep : α * consensusLipConst G l_f < 1)
    {x₀ : ConsensusSpace N m} (hx₀ : x₀ ∈ piSetLp _ Ω) (v₀ : ConsensusSpace N m) :
    (let xSeq := distConsensusEgX G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α x₀ v₀
    let vSeq := distConsensusEgV G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α x₀ v₀
    let xHat := ergodicAvg (distConsensusEgMidX G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α
      x₀ v₀)
    let vHat := ergodicAvg (distConsensusEgMidV G Ω hne (fun i ↦ (hcl i).isComplete) hconv f α
      x₀ v₀)
    (∃ xInf, ∃ vInf, IsOptimalConsensusSol G Ω f xInf ∧
      IsSaddlePointOn (piSetLp _ Ω) Set.univ (consensusAugLag G f) xInf vInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto vSeq atTop (𝓝 vInf)) ∧
    (∀ xStar ∈ piSetLp _ Ω, ∀ vStar,
      IsSaddlePointOn (piSetLp _ Ω) Set.univ (consensusAugLag G f) xStar vStar →
      IsOptimalConsensusSol G Ω f xStar ∧
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖v₀ - vStar‖ ^ 2)
        (0 ≤ consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar (vHat T) ∧
          consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar (vHat T) ≤ B) ∧
        (0 ≤ consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar vStar ∧
          consensusAugLag G f (xHat T) vStar - consensusAugLag G f xStar vStar ≤ B) ∧
        (0 ≤ consensusAugLag G f xStar vStar - consensusAugLag G f xStar (vHat T) ∧
          consensusAugLag G f xStar vStar - consensusAugLag G f xStar (vHat T) ≤ B)) ∧
      Tendsto (fun T ↦ consensusAugLag G f (xHat T) (vHat T)) atTop
        (𝓝 (consensusAugLag G f xStar vStar)))) := by
  obtain ⟨xStar, hxOpt⟩ := hopt
  obtain ⟨vStar, hvStar⟩ :=
    exists_isSaddlePointOn_consensusAugLag_of_slater hconv hf_conv hxOpt hslater
  exact dist_consensus_eg_convergence G hne hcl hconv hf_conv hf_diff hf_lip
    ⟨xStar, hxOpt.1, vStar, hvStar⟩ hα hstep hx₀ v₀
end DistributedConsensusEgConvergence

end Papers.arxiv_2307_07318
