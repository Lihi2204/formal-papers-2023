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
# Distributed Primal-Dual Algorithms for Resource Allocation

Formalization of Section IV.B (`(18a)`–`(18c)`, `\eqref{d8}`, $\kappa_s$, Corollary 2, and
Remark 4 `\eqref{hy3}`–`\eqref{hy4}`) of Yi Huang, Ziyang Meng, Jian Sun, and Wei Ren, *A Unified
Distributed Method for Constrained Networked Optimization via Saddle-Point Dynamics*
(`arXiv:2307.07318`, `Saddle_point_TAC_7r.tex`, lines 510–568).

## Main declarations

- **Distributed OGDA `(18a)`–`(18c)` (`Papers.arxiv_2307_07318`)**: `distResourceOgdaTriple`,
  `distResourceOgdaTriple_def`, `distResourceOgdaY`, `distResourceOgdaY_def`, `distResourceOgdaZ`,
  `distResourceOgdaZ_def`, `distResourceOgdaLam`, `distResourceOgdaLam_def`,
  `distResourceOgdaY_zero`, `distResourceOgdaZ_zero`, `distResourceOgdaLam_zero`,
  `distResourceOgdaY_one`, `distResourceOgdaZ_one`, `distResourceOgdaLam_one`,
  `distResourceOgdaY_succ_succ`, `distResourceOgdaZ_succ_succ`, `distResourceOgdaLam_succ_succ`,
  `distResourceOgdaY_mem_of_pos`, `distResourceOgdaY_mem`.
- **Stacked operator `\eqref{d8}` and OGDA equivalence (`Papers.arxiv_2307_07318`)**:
  `distResourceOperator`, `distResourceOperator_def`, `distResourceOperator_fst`,
  `distResourceOperator_snd`, `distResourceOperator_eq_saddleOperator_resourceModLag`,
  `distResourceOgdaTriple_eq_primalDualOgdaPair`, `distResourceOgdaY_eq_primalDualOgdaX_fst`,
  `distResourceOgdaZ_eq_primalDualOgdaX_snd`, `distResourceOgdaLam_eq_primalDualOgdaY`,
  `distResourceOgda_eq_optimisticGradPairSeq`.
- **Lipschitz constant $\kappa_s$ and block bounds (`Papers.arxiv_2307_07318`)**:
  `resourceLipConst`, `resourceLipConst_def`, `resourceLipConst_nonneg`,
  `norm_gradient_resourceModLag_fst_sub_fst_le`, `norm_gradient_resourceModLag_fst_sub_snd_le`,
  `norm_gradient_resourceModLag_snd_sub_fst_le`, `norm_gradient_resourceModLag_snd_sub_snd_le`,
  `saddleBlockLipConst_resourceModLag`, `norm_distResourceOperator_sub_le`.
- **Corollary 2 (`Papers.arxiv_2307_07318`)**: `dist_resource_ogda_convergence`,
  `dist_resource_ogda_convergence_of_slater`.
- **Remark 4 distributed EG `\eqref{hy3}`–`\eqref{hy4}` (`Papers.arxiv_2307_07318`)**:
  `distResourceEgTriple`, `distResourceEgTriple_def`, `distResourceEgY`, `distResourceEgY_def`,
  `distResourceEgZ`, `distResourceEgZ_def`, `distResourceEgLam`, `distResourceEgLam_def`,
  `distResourceEgMidY`, `distResourceEgMidY_def`, `distResourceEgMidZ`, `distResourceEgMidZ_def`,
  `distResourceEgMidLam`, `distResourceEgMidLam_def`, `distResourceEgY_zero`,
  `distResourceEgZ_zero`, `distResourceEgLam_zero`, `distResourceEgY_succ`,
  `distResourceEgZ_succ`, `distResourceEgLam_succ`, `distResourceEgY_mem_of_pos`,
  `distResourceEgY_mem`, `distResourceEgMidY_mem`, `distResourceEg_eq_primalDualEg`,
  `dist_resource_eg_convergence`, `dist_resource_eg_convergence_of_slater`.

## Source correspondence

Anchored to `Saddle_point_TAC_7r.tex` (`arXiv:2307.07318`), Section IV.B (lines 510–537, 562–568):
distributed OGDA `(18a)`–`(18c)`, stacked form `\eqref{d8}`, Lipschitz bound $\kappa_s$, and
Corollary 2 (lines 535–537).

## Formalization Notes

- **Corollary 2 (line 536 in `arXiv:2307.07318`)**: Inherits the Slater interior qualification note
  from Section II.A (`exists_isSaddlePointOn_resourceModLag_of_slater` and
  `erratum2_resource_no_saddle_without_slater`), inherits the finite-$T$ ergodic $|\cdot|$ note
  from Theorem 1 (repaired here via the primal-dual gap, both one-sided ergodic gaps, and ergodic
  limit convergence), and has a minor notation typo writing $L_2(x^*, z^*, \lambda^*)$ for
  $L_2(y^*, z^*, \lambda^*)$ in line 536.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Optimization
open scoped InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2307_07318

/-- Nonemptiness of the product primal feasible domain `prodSetLp (piSetLp _ Ω) Set.univ`. -/
theorem nonempty_res {N m : ℕ} {q : Fin N → ℕ}
    {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))} (hne : ∀ i, (Ω i).Nonempty) :
    (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m))).Nonempty :=
  nonempty_prodSetLp (nonempty_piSetLp hne) Set.univ_nonempty

/-- Closedness of the product primal feasible domain `prodSetLp (piSetLp _ Ω) Set.univ`. -/
theorem isClosed_res {N m : ℕ} {q : Fin N → ℕ}
    {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))} (hcl : ∀ i, IsClosed (Ω i)) :
    IsClosed (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m))) :=
  isClosed_prodSetLp (isClosed_piSetLp hcl) isClosed_univ

/-- Completeness of the product primal feasible domain `prodSetLp (piSetLp _ Ω) Set.univ`. -/
theorem complete_res {N m : ℕ} {q : Fin N → ℕ}
    {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))} (hcomp : ∀ i, IsComplete (Ω i)) :
    IsComplete (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m))) :=
  isComplete_prodSetLp (isComplete_piSetLp hcomp) isClosed_univ.isComplete

/-- Convexity of the product primal feasible domain `prodSetLp (piSetLp _ Ω) Set.univ`. -/
theorem convex_res {N m : ℕ} {q : Fin N → ℕ}
    {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))} (hconv : ∀ i, Convex ℝ (Ω i)) :
    Convex ℝ (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m))) :=
  convex_prodSetLp (convex_piSetLp hconv) convex_univ

/-! ### 1. Distributed OGDA for Resource Allocation `(18a)`–`(18c)` -/

section DistributedResourceOgda

variable {N m : ℕ} {q : Fin N → ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i))))
  (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsComplete (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
  (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ)
  (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m) (α : ℝ)

/-- Auxiliary pair recurrence `((y_k, z_k, λ_k), (y_{k-1}, z_{k-1}, λ_{k-1}))` implementing
distributed resource-allocation OGDA. -/
def distResourceOgdaTriple (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) :
    ℕ → (ResourceSpace q × ConsensusSpace N m × ConsensusSpace N m) ×
      (ResourceSpace q × ConsensusSpace N m × ConsensusSpace N m)
  | 0 => ((y₀, z₀, lam₀), (yPrev₀, zPrev₀, lamPrev₀))
  | k + 1 =>
      let p := distResourceOgdaTriple y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k
      ((WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
          (p.1.1 i - (2 * α) • (∇ (h i) (p.1.1 i) + Matrix.toEuclideanLin (W i)ᵀ (p.1.2.2 i)) +
            α • (∇ (h i) (p.2.1 i) + Matrix.toEuclideanLin (W i)ᵀ (p.2.2.2 i))),
        WithLp.toLp 2 fun i ↦ p.1.2.1 i +
            (2 * α) • ∑ j ∈ G.neighborFinset i, (p.1.2.2 i - p.1.2.2 j) -
          α • ∑ j ∈ G.neighborFinset i, (p.2.2.2 i - p.2.2.2 j),
        WithLp.toLp 2 fun i ↦ p.1.2.2 i + (2 * α) • (Matrix.toEuclideanLin (W i) (p.1.1 i) -
            d i - ∑ j ∈ G.neighborFinset i, (p.1.2.1 i - p.1.2.1 j + p.1.2.2 i - p.1.2.2 j)) -
          α • (Matrix.toEuclideanLin (W i) (p.2.1 i) - d i -
            ∑ j ∈ G.neighborFinset i, (p.2.2.1 i - p.2.2.1 j + p.2.2.2 i - p.2.2.2 j))),
        p.1)

/-- Definitional unfolding of `distResourceOgdaTriple`. -/
theorem distResourceOgdaTriple_def (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) (k : ℕ) :
    distResourceOgdaTriple G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k =
      match k with
      | 0 => ((y₀, z₀, lam₀), (yPrev₀, zPrev₀, lamPrev₀))
      | n + 1 =>
          let p := distResourceOgdaTriple G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀
            lamPrev₀ n
          ((WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
              (p.1.1 i - (2 * α) • (∇ (h i) (p.1.1 i) +
                  Matrix.toEuclideanLin (W i)ᵀ (p.1.2.2 i)) +
                α • (∇ (h i) (p.2.1 i) + Matrix.toEuclideanLin (W i)ᵀ (p.2.2.2 i))),
            WithLp.toLp 2 fun i ↦ p.1.2.1 i +
                (2 * α) • ∑ j ∈ G.neighborFinset i, (p.1.2.2 i - p.1.2.2 j) -
              α • ∑ j ∈ G.neighborFinset i, (p.2.2.2 i - p.2.2.2 j),
            WithLp.toLp 2 fun i ↦ p.1.2.2 i + (2 * α) • (Matrix.toEuclideanLin (W i) (p.1.1 i) -
                d i - ∑ j ∈ G.neighborFinset i,
                  (p.1.2.1 i - p.1.2.1 j + p.1.2.2 i - p.1.2.2 j)) -
              α • (Matrix.toEuclideanLin (W i) (p.2.1 i) - d i -
                ∑ j ∈ G.neighborFinset i, (p.2.2.1 i - p.2.2.1 j + p.2.2.2 i - p.2.2.2 j))),
            p.1) := by cases k <;> rfl

/-- Primal decision iterate `y_k` generated by distributed resource-allocation OGDA. -/
def distResourceOgdaY (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) (k : ℕ) : ResourceSpace q :=
  (distResourceOgdaTriple G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k).1.1

/-- Definitional unfolding of `distResourceOgdaY`. -/
theorem distResourceOgdaY_def (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) :
    distResourceOgdaY G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ = fun k ↦
      (distResourceOgdaTriple G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k).1.1
    := rfl

/-- Auxiliary consensus iterate `z_k` generated by distributed resource-allocation OGDA. -/
def distResourceOgdaZ (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) (k : ℕ) : ConsensusSpace N m :=
  (distResourceOgdaTriple G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k).1.2.1

/-- Definitional unfolding of `distResourceOgdaZ`. -/
theorem distResourceOgdaZ_def (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) :
    distResourceOgdaZ G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ = fun k ↦
      (distResourceOgdaTriple G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀
        lamPrev₀ k).1.2.1 := rfl

/-- Dual multiplier iterate `λ_k` generated by distributed resource-allocation OGDA. -/
def distResourceOgdaLam (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) (k : ℕ) : ConsensusSpace N m :=
  (distResourceOgdaTriple G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k).1.2.2

/-- Definitional unfolding of `distResourceOgdaLam`. -/
theorem distResourceOgdaLam_def (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) :
    distResourceOgdaLam G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ = fun k ↦
      (distResourceOgdaTriple G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀
        lamPrev₀ k).1.2.2 := rfl

/-- Initial value `distResourceOgdaY ... 0 = y₀`. -/
@[simp, grind =] theorem distResourceOgdaY_zero (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) :
    distResourceOgdaY G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ 0 = y₀ := rfl

/-- Initial value `distResourceOgdaZ ... 0 = z₀`. -/
@[simp, grind =] theorem distResourceOgdaZ_zero (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) :
    distResourceOgdaZ G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ 0 = z₀ := rfl

/-- Initial value `distResourceOgdaLam ... 0 = lam₀`. -/
@[simp, grind =] theorem distResourceOgdaLam_zero (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) :
    distResourceOgdaLam G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ 0 = lam₀ :=
  rfl

/-- First-step update `distResourceOgdaY ... 1`. -/
theorem distResourceOgdaY_one (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) :
    distResourceOgdaY G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ 1 =
      WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
        (y₀ i - (2 * α) • (∇ (h i) (y₀ i) + Matrix.toEuclideanLin (W i)ᵀ (lam₀ i)) +
          α • (∇ (h i) (yPrev₀ i) + Matrix.toEuclideanLin (W i)ᵀ (lamPrev₀ i))) := rfl

/-- First-step update `distResourceOgdaZ ... 1`. -/
theorem distResourceOgdaZ_one (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) :
    distResourceOgdaZ G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ 1 =
      WithLp.toLp 2 fun i ↦ z₀ i + (2 * α) • ∑ j ∈ G.neighborFinset i, (lam₀ i - lam₀ j) -
        α • ∑ j ∈ G.neighborFinset i, (lamPrev₀ i - lamPrev₀ j) := rfl

/-- First-step update `distResourceOgdaLam ... 1`. -/
theorem distResourceOgdaLam_one (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) :
    distResourceOgdaLam G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ 1 =
      WithLp.toLp 2 fun i ↦ lam₀ i + (2 * α) • (Matrix.toEuclideanLin (W i) (y₀ i) - d i -
          ∑ j ∈ G.neighborFinset i, (z₀ i - z₀ j + lam₀ i - lam₀ j)) -
        α • (Matrix.toEuclideanLin (W i) (yPrev₀ i) - d i -
          ∑ j ∈ G.neighborFinset i, (zPrev₀ i - zPrev₀ j + lamPrev₀ i - lamPrev₀ j)) := rfl

/-- Two-step recurrence for `distResourceOgdaY ... (k + 2)`. -/
theorem distResourceOgdaY_succ_succ (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) (k : ℕ) :
    let y := distResourceOgdaY G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀
    let lam := distResourceOgdaLam G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀
    y (k + 2) = WithLp.toLp 2 fun i ↦
      GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
        (y (k + 1) i - (2 * α) • (∇ (h i) (y (k + 1) i) + Matrix.toEuclideanLin (W i)ᵀ
            (lam (k + 1) i)) +
          α • (∇ (h i) (y k i) + Matrix.toEuclideanLin (W i)ᵀ (lam k i))) := rfl

/-- Two-step recurrence for `distResourceOgdaZ ... (k + 2)`. -/
theorem distResourceOgdaZ_succ_succ (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) (k : ℕ) :
    let z := distResourceOgdaZ G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀
    let lam := distResourceOgdaLam G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀
    z (k + 2) = WithLp.toLp 2 fun i ↦ z (k + 1) i +
      (2 * α) • ∑ j ∈ G.neighborFinset i, (lam (k + 1) i - lam (k + 1) j) -
      α • ∑ j ∈ G.neighborFinset i, (lam k i - lam k j) := rfl

/-- Two-step recurrence for `distResourceOgdaLam ... (k + 2)`. -/
theorem distResourceOgdaLam_succ_succ (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) (k : ℕ) :
    let y := distResourceOgdaY G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀
    let z := distResourceOgdaZ G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀
    let lam := distResourceOgdaLam G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀
    lam (k + 2) = WithLp.toLp 2 fun i ↦ lam (k + 1) i +
      (2 * α) • (Matrix.toEuclideanLin (W i) (y (k + 1) i) - d i -
        ∑ j ∈ G.neighborFinset i, (z (k + 1) i - z (k + 1) j + lam (k + 1) i - lam (k + 1) j)) -
      α • (Matrix.toEuclideanLin (W i) (y k i) - d i -
        ∑ j ∈ G.neighborFinset i, (z k i - z k j + lam k i - lam k j)) := rfl

/-- Every positive-index primal iterate `distResourceOgdaY ... k` (`1 ≤ k`) belongs to
`piSetLp _ Ω`. -/
theorem distResourceOgdaY_mem_of_pos (y₀ yPrev₀ : ResourceSpace q)
    (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) {k : ℕ} (hk : 1 ≤ k) :
    distResourceOgdaY G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k ∈
      piSetLp _ Ω := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [distResourceOgdaY_def]; dsimp only
  rw [distResourceOgdaTriple_def, mem_piSetLp_iff]
  exact fun i ↦ GameTheory.hilbertProjection_mem (Ω i) (hne i) (hcomp i) (hconv i) _

/-- Membership of `distResourceOgdaY ... k` in `piSetLp _ Ω` when `y₀ ∈ piSetLp _ Ω`. -/
theorem distResourceOgdaY_mem {y₀ : ResourceSpace q} (hy₀ : y₀ ∈ piSetLp _ Ω)
    (yPrev₀ : ResourceSpace q) (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) (k : ℕ) :
    distResourceOgdaY G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k ∈
      piSetLp _ Ω :=
  k.rec hy₀ fun n _ ↦
    distResourceOgdaY_mem_of_pos G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀
      (Nat.succ_pos n)

end DistributedResourceOgda

/-! ### 2. Stacked Operator and Primal-Dual / OGDA Equivalence -/

section StackedOperator

variable {N m : ℕ} {q : Fin N → ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- Stacked monotone saddle-point operator `Ψ(y, z, λ)` for distributed resource allocation. -/
def distResourceOperator (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ)
    (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m)
    (ξ : WithLp 2 (WithLp 2 (ResourceSpace q × ConsensusSpace N m) × ConsensusSpace N m)) :
    WithLp 2 (WithLp 2 (ResourceSpace q × ConsensusSpace N m) × ConsensusSpace N m) :=
  WithLp.toLp 2
    (WithLp.toLp 2
      (WithLp.toLp 2 (fun i ↦ ∇ (h i) (ξ.fst.fst i)) + blockDiagTransposeVec W ξ.snd,
        -Matrix.kronIdMap (G.lapMatrix ℝ) ξ.snd),
      -(blockDiagVec W ξ.fst.fst - d - Matrix.kronIdMap (G.lapMatrix ℝ) (ξ.fst.snd + ξ.snd)))

/-- Definitional unfolding of `distResourceOperator`. -/
theorem distResourceOperator_def (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ)
    (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m)
    (ξ : WithLp 2 (WithLp 2 (ResourceSpace q × ConsensusSpace N m) × ConsensusSpace N m)) :
    distResourceOperator G h W d ξ = WithLp.toLp 2 (WithLp.toLp 2
      (WithLp.toLp 2 (fun i ↦ ∇ (h i) (ξ.fst.fst i)) + blockDiagTransposeVec W ξ.snd,
        -Matrix.kronIdMap (G.lapMatrix ℝ) ξ.snd),
      -(blockDiagVec W ξ.fst.fst - d - Matrix.kronIdMap (G.lapMatrix ℝ) (ξ.fst.snd + ξ.snd))) :=
  rfl

/-- Primal `(y, z)` block of `distResourceOperator`. -/
@[simp, grind =] theorem distResourceOperator_fst
    (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ)
    (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m)
    (ξ : WithLp 2 (WithLp 2 (ResourceSpace q × ConsensusSpace N m) × ConsensusSpace N m)) :
    (distResourceOperator G h W d ξ).fst = WithLp.toLp 2
      (WithLp.toLp 2 (fun i ↦ ∇ (h i) (ξ.fst.fst i)) + blockDiagTransposeVec W ξ.snd,
        -Matrix.kronIdMap (G.lapMatrix ℝ) ξ.snd) := rfl

/-- Dual `λ` block of `distResourceOperator`. -/
@[simp, grind =] theorem distResourceOperator_snd
    (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ)
    (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m)
    (ξ : WithLp 2 (WithLp 2 (ResourceSpace q × ConsensusSpace N m) × ConsensusSpace N m)) :
    (distResourceOperator G h W d ξ).snd = -(blockDiagVec W ξ.fst.fst - d -
      Matrix.kronIdMap (G.lapMatrix ℝ) (ξ.fst.snd + ξ.snd)) := rfl

/-- Identification of `distResourceOperator` with `saddleOperator (resourceModLag G h W d)`. -/
theorem distResourceOperator_eq_saddleOperator_resourceModLag
    {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m)
    {ξ : WithLp 2 (WithLp 2 (ResourceSpace q × ConsensusSpace N m) × ConsensusSpace N m)}
    (hh : ∀ i, DifferentiableAt ℝ (h i) (ξ.fst.fst i)) :
    distResourceOperator G h W d ξ = saddleOperator (resourceModLag G h W d) ξ := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (distResourceOperator G h W d ξ).fst = (saddleOperator (resourceModLag G h W d) ξ).fst
    rw [distResourceOperator_fst, saddleOperator_fst, gradient_resourceModLag_fst G W d hh ξ.snd]
  · change (distResourceOperator G h W d ξ).snd = (saddleOperator (resourceModLag G h W d) ξ).snd
    rw [distResourceOperator_snd, saddleOperator_snd, gradient_resourceModLag_snd]

private lemma optimisticGradPairSeq_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    {F₁ F₂ : H → H} (hF : ∀ z, F₁ z = F₂ z) (α : ℝ) (z₀ : H) (k : ℕ) :
    optimisticGradPairSeq K hne hcomp hconv F₁ α z₀ k =
      optimisticGradPairSeq K hne hcomp hconv F₂ α z₀ k := by
  induction k with
  | zero => rfl
  | succ n hn =>
      rw [optimisticGradPairSeq_def _ _ _ _ _ _ _ (n + 1),
        optimisticGradPairSeq_def _ _ _ _ _ _ _ (n + 1)]
      dsimp only; rw [hn]; simp only [optimisticGradStep_apply, hF]

variable (Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i))))
  (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsComplete (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
  (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ)
  (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m) (α : ℝ)

/-- Equivalence between `distResourceOgdaTriple` and `primalDualOgdaPair` applied to
`resourceModLag G h W d`. -/
theorem distResourceOgdaTriple_eq_primalDualOgdaPair (hh : ∀ i, Differentiable ℝ (h i))
    (y₀ yPrev₀ : ResourceSpace q) (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) (k : ℕ) :
    let p := distResourceOgdaTriple G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k
    let r := primalDualOgdaPair (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
      (nonempty_res hne) (complete_res hcomp) (convex_res hconv)
      (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (resourceModLag G h W d) α
      (WithLp.toLp 2 (y₀, z₀)) (WithLp.toLp 2 (yPrev₀, zPrev₀)) lam₀ lamPrev₀ k
    ((WithLp.toLp 2 (p.1.1, p.1.2.1), p.1.2.2), (WithLp.toLp 2 (p.2.1, p.2.2.1), p.2.2.2)) = r := by
  induction k with
  | zero => rfl
  | succ n hn =>
      rw [distResourceOgdaTriple_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (n + 1),
        primalDualOgdaPair_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ (n + 1)]
      dsimp only
      set p := distResourceOgdaTriple G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀
        lamPrev₀ n
      have h1 : (WithLp.toLp 2 (p.1.1, p.1.2.1), p.1.2.2) =
          (primalDualOgdaPair (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
            (nonempty_res hne) (complete_res hcomp) (convex_res hconv)
            (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty isClosed_univ.isComplete
            convex_univ (resourceModLag G h W d) α (WithLp.toLp 2 (y₀, z₀))
            (WithLp.toLp 2 (yPrev₀, zPrev₀)) lam₀ lamPrev₀ n).1 := congrArg Prod.fst hn
      have h2 : (WithLp.toLp 2 (p.2.1, p.2.2.1), p.2.2.2) =
          (primalDualOgdaPair (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
            (nonempty_res hne) (complete_res hcomp) (convex_res hconv)
            (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty isClosed_univ.isComplete
            convex_univ (resourceModLag G h W d) α (WithLp.toLp 2 (y₀, z₀))
            (WithLp.toLp 2 (yPrev₀, zPrev₀)) lam₀ lamPrev₀ n).2 := congrArg Prod.snd hn
      refine Prod.ext ?_ h1
      refine Prod.ext ?_ ?_
      · rw [← h1, ← h2,
          hilbertProjection_prodSetLp (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
            (convex_piSetLp hconv) Set.univ_nonempty isClosed_univ.isComplete convex_univ]
        refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
        · rw [hilbertProjection_piSetLp hne hcomp hconv]
          refine congrArg (WithLp.toLp 2) (funext fun i ↦
            congrArg (GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)) ?_)
          dsimp only
          rw [WithLp.sub_fst, WithLp.sub_fst, WithLp.smul_fst, WithLp.smul_fst, WithLp.sub_fst,
            gradient_resourceModLag_fst G W d (fun j ↦ hh j _) p.1.2.2,
            gradient_resourceModLag_fst G W d (fun j ↦ hh j _) p.2.2.2]
          simp only [WithLp.toLp_fst, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            blockDiagTransposeVec_apply]
          change p.1.1 i -
              (2 * α) • (∇ (h i) (p.1.1 i) + Matrix.toEuclideanLin (W i)ᵀ (p.1.2.2 i)) +
              α • (∇ (h i) (p.2.1 i) + Matrix.toEuclideanLin (W i)ᵀ (p.2.2.2 i)) =
            p.1.1 i - α • (∇ (h i) (p.1.1 i) + Matrix.toEuclideanLin (W i)ᵀ (p.1.2.2 i)) -
              α • ((∇ (h i) (p.1.1 i) + Matrix.toEuclideanLin (W i)ᵀ (p.1.2.2 i)) -
                (∇ (h i) (p.2.1 i) + Matrix.toEuclideanLin (W i)ᵀ (p.2.2.2 i)))
          module
        · rw [GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _), WithLp.sub_snd,
            WithLp.sub_snd, WithLp.smul_snd, WithLp.smul_snd, WithLp.sub_snd,
            gradient_resourceModLag_fst G W d (fun j ↦ hh j _) p.1.2.2,
            gradient_resourceModLag_fst G W d (fun j ↦ hh j _) p.2.2.2]
          dsimp only
          refine PiLp.ext fun i ↦ ?_
          simp only [WithLp.toLp_snd, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
            kronIdMap_lapMatrix_apply]
          change p.1.2.1 i + (2 * α) • ∑ j ∈ G.neighborFinset i, (p.1.2.2 i - p.1.2.2 j) -
              α • ∑ j ∈ G.neighborFinset i, (p.2.2.2 i - p.2.2.2 j) =
            p.1.2.1 i - α • -∑ j ∈ G.neighborFinset i, (p.1.2.2 i - p.1.2.2 j) -
              α • (-∑ j ∈ G.neighborFinset i, (p.1.2.2 i - p.1.2.2 j) -
                -∑ j ∈ G.neighborFinset i, (p.2.2.2 i - p.2.2.2 j))
          module
      · rw [← h1, ← h2, GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _),
          gradient_resourceModLag_snd, gradient_resourceModLag_snd]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd]
        have hlin : p.1.2.2 + α • (blockDiagVec W p.1.1 - d -
              Matrix.kronIdMap (G.lapMatrix ℝ) (p.1.2.1 + p.1.2.2)) +
            α • ((blockDiagVec W p.1.1 - d -
                Matrix.kronIdMap (G.lapMatrix ℝ) (p.1.2.1 + p.1.2.2)) -
              (blockDiagVec W p.2.1 - d -
                Matrix.kronIdMap (G.lapMatrix ℝ) (p.2.2.1 + p.2.2.2))) =
            p.1.2.2 + (2 * α) • (blockDiagVec W p.1.1 - d -
                Matrix.kronIdMap (G.lapMatrix ℝ) (p.1.2.1 + p.1.2.2)) -
              α • (blockDiagVec W p.2.1 - d -
                Matrix.kronIdMap (G.lapMatrix ℝ) (p.2.2.1 + p.2.2.2)) := by module
        rw [hlin]; refine PiLp.ext fun i ↦ ?_
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, blockDiagVec_apply,
          kronIdMap_lapMatrix_apply]
        congr 1
        · congr 3
          exact Finset.sum_congr rfl fun j _ ↦ by abel
        · congr 3
          funext j; abel

/-- Coordinate identification of `distResourceOgdaY` with `(primalDualOgdaX ...).fst`. -/
theorem distResourceOgdaY_eq_primalDualOgdaX_fst (hh : ∀ i, Differentiable ℝ (h i))
    (y₀ yPrev₀ : ResourceSpace q) (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) (k : ℕ) :
    distResourceOgdaY G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k =
      (primalDualOgdaX (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
        (nonempty_res hne) (complete_res hcomp) (convex_res hconv)
        (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (resourceModLag G h W d) α (WithLp.toLp 2 (y₀, z₀)) (WithLp.toLp 2 (yPrev₀, zPrev₀))
        lam₀ lamPrev₀ k).fst := by
  have hpair := congrArg (fun u ↦ u.1.1.fst) (distResourceOgdaTriple_eq_primalDualOgdaPair G Ω hne
    hcomp hconv h W d α hh y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k)
  simpa only [distResourceOgdaY_def, primalDualOgdaX_def, WithLp.toLp_fst] using hpair

/-- Coordinate identification of `distResourceOgdaZ` with `(primalDualOgdaX ...).snd`. -/
theorem distResourceOgdaZ_eq_primalDualOgdaX_snd (hh : ∀ i, Differentiable ℝ (h i))
    (y₀ yPrev₀ : ResourceSpace q) (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) (k : ℕ) :
    distResourceOgdaZ G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k =
      (primalDualOgdaX (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
        (nonempty_res hne) (complete_res hcomp) (convex_res hconv)
        (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (resourceModLag G h W d) α (WithLp.toLp 2 (y₀, z₀)) (WithLp.toLp 2 (yPrev₀, zPrev₀))
        lam₀ lamPrev₀ k).snd := by
  have hpair := congrArg (fun u ↦ u.1.1.snd) (distResourceOgdaTriple_eq_primalDualOgdaPair G Ω hne
    hcomp hconv h W d α hh y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k)
  simpa only [distResourceOgdaZ_def, primalDualOgdaX_def, WithLp.toLp_snd] using hpair

/-- Coordinate identification of `distResourceOgdaLam` with `primalDualOgdaY`. -/
theorem distResourceOgdaLam_eq_primalDualOgdaY (hh : ∀ i, Differentiable ℝ (h i))
    (y₀ yPrev₀ : ResourceSpace q) (z₀ zPrev₀ lam₀ lamPrev₀ : ConsensusSpace N m) (k : ℕ) :
    distResourceOgdaLam G Ω hne hcomp hconv h W d α y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k =
      primalDualOgdaY (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
        (nonempty_res hne) (complete_res hcomp) (convex_res hconv)
        (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (resourceModLag G h W d) α (WithLp.toLp 2 (y₀, z₀)) (WithLp.toLp 2 (yPrev₀, zPrev₀))
        lam₀ lamPrev₀ k := by
  have hpair := congrArg (fun u ↦ u.1.2) (distResourceOgdaTriple_eq_primalDualOgdaPair G Ω hne
    hcomp hconv h W d α hh y₀ yPrev₀ z₀ zPrev₀ lam₀ lamPrev₀ k)
  simpa only [distResourceOgdaLam_def, primalDualOgdaY_def] using hpair

/-- Equivalence between distributed resource-allocation OGDA and `optimisticGradPairSeq`
for `distResourceOperator` on `prodSetLp (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ`. -/
theorem distResourceOgda_eq_optimisticGradPairSeq (hh : ∀ i, Differentiable ℝ (h i))
    (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    let p := distResourceOgdaTriple G Ω hne hcomp hconv h W d α y₀ y₀ z₀ z₀ lam₀ lam₀ k
    let r := optimisticGradPairSeq
      (prodSetLp (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m))) Set.univ)
      (nonempty_prodSetLp (E₁ := WithLp 2 (ResourceSpace q × ConsensusSpace N m))
        (E₂ := ConsensusSpace N m) (nonempty_res hne) Set.univ_nonempty)
      (isComplete_prodSetLp (E₁ := WithLp 2 (ResourceSpace q × ConsensusSpace N m))
        (E₂ := ConsensusSpace N m) (complete_res hcomp) isClosed_univ.isComplete)
      (convex_prodSetLp (E₁ := WithLp 2 (ResourceSpace q × ConsensusSpace N m))
        (E₂ := ConsensusSpace N m) (convex_res hconv) convex_univ)
      (distResourceOperator G h W d) α (WithLp.toLp 2 (WithLp.toLp 2 (y₀, z₀), lam₀)) k
    WithLp.toLp 2 (WithLp.toLp 2 (p.1.1, p.1.2.1), p.1.2.2) = r.1 ∧
      WithLp.toLp 2 (WithLp.toLp 2 (p.2.1, p.2.2.1), p.2.2.2) = r.2 := by
  let K := prodSetLp (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
    (Set.univ : Set (ConsensusSpace N m))
  have hneK : K.Nonempty := nonempty_prodSetLp
    (E₁ := WithLp 2 (ResourceSpace q × ConsensusSpace N m)) (E₂ := ConsensusSpace N m)
    (nonempty_res hne) Set.univ_nonempty
  have hcompK : IsComplete K := isComplete_prodSetLp
    (E₁ := WithLp 2 (ResourceSpace q × ConsensusSpace N m)) (E₂ := ConsensusSpace N m)
    (complete_res hcomp) isClosed_univ.isComplete
  have hconvK : Convex ℝ K := convex_prodSetLp
    (E₁ := WithLp 2 (ResourceSpace q × ConsensusSpace N m)) (E₂ := ConsensusSpace N m)
    (convex_res hconv) convex_univ
  have hpd := distResourceOgdaTriple_eq_primalDualOgdaPair G Ω hne hcomp hconv h W d α hh
    y₀ y₀ z₀ z₀ lam₀ lam₀ k
  have hop := primalDualOgdaPair_eq_optimisticGradPairSeq
    (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
    (nonempty_res hne) (complete_res hcomp) (convex_res hconv)
    (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty isClosed_univ.isComplete convex_univ
    (resourceModLag G h W d) α (WithLp.toLp 2 (y₀, z₀)) lam₀ k
  have hcongr := optimisticGradPairSeq_congr K hneK hcompK hconvK
    (fun ξ ↦ (distResourceOperator_eq_saddleOperator_resourceModLag G W d
      (fun i ↦ hh i (ξ.fst.fst i))).symm) α (WithLp.toLp 2 (WithLp.toLp 2 (y₀, z₀), lam₀)) k
  dsimp only [K] at hcongr
  exact ⟨(congrArg (WithLp.toLp 2) (congrArg Prod.fst hpd)).trans
      (hop.1.trans (congrArg Prod.fst hcongr)),
    (congrArg (WithLp.toLp 2) (congrArg Prod.snd hpd)).trans
      (hop.2.trans (congrArg Prod.snd hcongr))⟩

end StackedOperator

/-! ### 3. Explicit Lipschitz Constant `κ_s` and Block-Lipschitz Bounds -/

section ResourceLipschitz

variable {N m : ℕ} {q : Fin N → ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- Explicit operator Lipschitz constant `κ_s` for distributed resource-allocation saddle-point
dynamics, defined via `l_h`, `σ_W`, and `Matrix.largestEigenvalue` of `G.lapMatrix ℝ`. -/
def resourceLipConst [NeZero N] (l_h σ_W : ℝ) : ℝ :=
  2 * max (max l_h 0)
    (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)

/-- Definitional unfolding of `resourceLipConst`. -/
theorem resourceLipConst_def [NeZero N] (l_h σ_W : ℝ) :
    resourceLipConst G l_h σ_W = 2 * max (max l_h 0)
      (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian) := rfl

private lemma largestEigenvalue_lapMatrix_nonneg [NeZero N] :
    0 ≤ Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian := by
  let u : ConsensusSpace N 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h00 := congrArg (fun x : ConsensusSpace N 1 ↦ x 0 0) h0; simp [u] at h00
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm (G.posSemidef_lapMatrix ℝ) u)) hu

/-- Nonnegativity of `resourceLipConst G l_h σ_W`. -/
theorem resourceLipConst_nonneg [NeZero N] (l_h σ_W : ℝ) : 0 ≤ resourceLipConst G l_h σ_W := by
  rw [resourceLipConst_def]
  exact mul_nonneg zero_le_two (le_trans (le_max_right l_h 0) (le_max_left _ _))

private lemma norm_fst_le_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (z : WithLp 2 (E₁ × E₂)) : ‖z.fst‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)

private lemma norm_snd_le_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (z : WithLp 2 (E₁ × E₂)) : ‖z.snd‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)

private lemma norm_prod_le_add {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (z : WithLp 2 (E₁ × E₂)) : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [norm_nonneg z.fst, norm_nonneg z.snd]

/-- Block `(y, z)–(y, z)` Lipschitz bound `l_{11} = max l_h 0` for `resourceModLag G h W d`
on `prodSetLp (piSetLp _ Ω) Set.univ`. -/
theorem norm_gradient_resourceModLag_fst_sub_fst_le
    {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))}
    {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ} (hh_diff : ∀ i, Differentiable ℝ (h i))
    {l_h : ℝ} (hh_lip : ∀ i, ∀ u ∈ Ω i, ∀ v ∈ Ω i, ‖∇ (h i) u - ∇ (h i) v‖ ≤ l_h * ‖u - v‖)
    (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m)
    {yz₁ yz₂ : WithLp 2 (ResourceSpace q × ConsensusSpace N m)}
    (hyz₁ : yz₁ ∈ prodSetLp (piSetLp _ Ω) Set.univ)
    (hyz₂ : yz₂ ∈ prodSetLp (piSetLp _ Ω) Set.univ) (lam : ConsensusSpace N m) :
    ‖∇ (fun yz' ↦ resourceModLag G h W d yz' lam) yz₁ -
        ∇ (fun yz' ↦ resourceModLag G h W d yz' lam) yz₂‖ ≤ max l_h 0 * ‖yz₁ - yz₂‖ := by
  rw [gradient_resourceModLag_fst G W d (fun i ↦ hh_diff i _) lam,
    gradient_resourceModLag_fst G W d (fun i ↦ hh_diff i _) lam]
  have hf : (WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (h i) (yz₁.fst i)) +
        blockDiagTransposeVec W lam, -Matrix.kronIdMap (G.lapMatrix ℝ) lam) -
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (h i) (yz₂.fst i)) +
        blockDiagTransposeVec W lam, -Matrix.kronIdMap (G.lapMatrix ℝ) lam)).fst =
      WithLp.toLp 2 (fun i ↦ ∇ (h i) (yz₁.fst i) - ∇ (h i) (yz₂.fst i)) := by
    rw [WithLp.sub_fst]; change (WithLp.toLp 2 (fun i ↦ ∇ (h i) (yz₁.fst i)) +
      blockDiagTransposeVec W lam) - (WithLp.toLp 2 (fun i ↦ ∇ (h i) (yz₂.fst i)) +
      blockDiagTransposeVec W lam) = _; rw [add_sub_add_right_eq_sub]; rfl
  have hs : (WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (h i) (yz₁.fst i)) +
        blockDiagTransposeVec W lam, -Matrix.kronIdMap (G.lapMatrix ℝ) lam) -
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (h i) (yz₂.fst i)) +
        blockDiagTransposeVec W lam, -Matrix.kronIdMap (G.lapMatrix ℝ) lam)).snd = 0 := by
    rw [WithLp.sub_snd]; change -Matrix.kronIdMap (G.lapMatrix ℝ) lam -
      -Matrix.kronIdMap (G.lapMatrix ℝ) lam = 0; exact sub_self _
  refine le_of_sq_le_sq ?_ (mul_nonneg (le_max_right l_h 0) (norm_nonneg _))
  rw [WithLp.prod_norm_sq_eq_of_L2, hf, hs, norm_zero, zero_pow two_ne_zero, add_zero, mul_pow,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    mul_add, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hi := (hh_lip i _ (hyz₁.1 i) _ (hyz₂.1 i)).trans
    (mul_le_mul_of_nonneg_right (le_max_left l_h 0) (norm_nonneg _))
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hi 2

/-- Block `(y, z)–λ` Lipschitz bound `l_{12} = max σ_W 0 + λ_max(L)` for
`resourceModLag G h W d`. -/
theorem norm_gradient_resourceModLag_fst_sub_snd_le [NeZero N]
    {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ} (hh_diff : ∀ i, Differentiable ℝ (h i))
    {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ} {σ_W : ℝ}
    (hW : ∀ i, ‖(Matrix.toEuclideanLin (W i)).toContinuousLinearMap‖ ≤ σ_W)
    (d : ConsensusSpace N m) (yz : WithLp 2 (ResourceSpace q × ConsensusSpace N m))
    (lam₁ lam₂ : ConsensusSpace N m) :
    ‖∇ (fun yz' ↦ resourceModLag G h W d yz' lam₁) yz -
        ∇ (fun yz' ↦ resourceModLag G h W d yz' lam₂) yz‖ ≤
      (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian) *
        ‖lam₁ - lam₂‖ := by
  rw [gradient_resourceModLag_fst G W d (fun i ↦ hh_diff i _) lam₁,
    gradient_resourceModLag_fst G W d (fun i ↦ hh_diff i _) lam₂]
  have h1 : ‖(WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (h i) (yz.fst i)) +
        blockDiagTransposeVec W lam₁, -Matrix.kronIdMap (G.lapMatrix ℝ) lam₁) -
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (h i) (yz.fst i)) +
        blockDiagTransposeVec W lam₂, -Matrix.kronIdMap (G.lapMatrix ℝ) lam₂)).fst‖ ≤
      max σ_W 0 * ‖lam₁ - lam₂‖ := by
    rw [WithLp.sub_fst]; change ‖(WithLp.toLp 2 (fun i ↦ ∇ (h i) (yz.fst i)) +
      blockDiagTransposeVec W lam₁) - (WithLp.toLp 2 (fun i ↦ ∇ (h i) (yz.fst i)) +
      blockDiagTransposeVec W lam₂)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← blockDiagTransposeVec_sub]
    exact norm_blockDiagTransposeVec_le (le_max_right σ_W 0)
      (fun i ↦ (hW i).trans (le_max_left σ_W 0)) (lam₁ - lam₂)
  have h2 : ‖(WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (h i) (yz.fst i)) +
        blockDiagTransposeVec W lam₁, -Matrix.kronIdMap (G.lapMatrix ℝ) lam₁) -
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (h i) (yz.fst i)) +
        blockDiagTransposeVec W lam₂, -Matrix.kronIdMap (G.lapMatrix ℝ) lam₂)).snd‖ ≤
      Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian * ‖lam₁ - lam₂‖ := by
    rw [WithLp.sub_snd]; change ‖-Matrix.kronIdMap (G.lapMatrix ℝ) lam₁ -
      -Matrix.kronIdMap (G.lapMatrix ℝ) lam₂‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev, ← map_sub]
    exact Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm (G.posSemidef_lapMatrix ℝ) _
  exact (norm_prod_le_add _).trans (by linarith)

/-- Block `λ–(y, z)` Lipschitz bound `l_{21} = max σ_W 0 + λ_max(L)` for
`resourceModLag G h W d`. -/
theorem norm_gradient_resourceModLag_snd_sub_fst_le [NeZero N]
    (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ)
    {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ} {σ_W : ℝ}
    (hW : ∀ i, ‖(Matrix.toEuclideanLin (W i)).toContinuousLinearMap‖ ≤ σ_W)
    (d : ConsensusSpace N m) (yz₁ yz₂ : WithLp 2 (ResourceSpace q × ConsensusSpace N m))
    (lam : ConsensusSpace N m) :
    ‖∇ (fun lam' ↦ resourceModLag G h W d yz₁ lam') lam -
        ∇ (fun lam' ↦ resourceModLag G h W d yz₂ lam') lam‖ ≤
      (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian) *
        ‖yz₁ - yz₂‖ := by
  rw [gradient_resourceModLag_snd, gradient_resourceModLag_snd]
  have heq : (blockDiagVec W yz₁.fst - d - Matrix.kronIdMap (G.lapMatrix ℝ) (yz₁.snd + lam)) -
      (blockDiagVec W yz₂.fst - d - Matrix.kronIdMap (G.lapMatrix ℝ) (yz₂.snd + lam)) =
      (blockDiagVec W yz₁.fst - blockDiagVec W yz₂.fst) -
        (Matrix.kronIdMap (G.lapMatrix ℝ) (yz₁.snd + lam) -
          Matrix.kronIdMap (G.lapMatrix ℝ) (yz₂.snd + lam)) := by abel
  rw [heq, ← blockDiagVec_sub, ← map_sub,
    show (yz₁.snd + lam) - (yz₂.snd + lam) = yz₁.snd - yz₂.snd by abel]
  have h1 := (norm_blockDiagVec_le (le_max_right σ_W 0)
    (fun i ↦ (hW i).trans (le_max_left σ_W 0)) (yz₁.fst - yz₂.fst)).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le_prod (yz₁ - yz₂)) (le_max_right σ_W 0))
  have h2 := (Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm (G.posSemidef_lapMatrix ℝ)
    (yz₁.snd - yz₂.snd)).trans (mul_le_mul_of_nonneg_left (norm_snd_le_prod (yz₁ - yz₂))
    (largestEigenvalue_lapMatrix_nonneg G))
  exact (norm_sub_le _ _).trans (by linarith)

/-- Block `λ–λ` Lipschitz bound `l_{22} = λ_max(L)` for `resourceModLag G h W d`. -/
theorem norm_gradient_resourceModLag_snd_sub_snd_le [NeZero N]
    (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ)
    (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m)
    (yz : WithLp 2 (ResourceSpace q × ConsensusSpace N m)) (lam₁ lam₂ : ConsensusSpace N m) :
    ‖∇ (fun lam' ↦ resourceModLag G h W d yz lam') lam₁ -
        ∇ (fun lam' ↦ resourceModLag G h W d yz lam') lam₂‖ ≤
      Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian * ‖lam₁ - lam₂‖ := by
  rw [gradient_resourceModLag_snd, gradient_resourceModLag_snd]
  have heq : (blockDiagVec W yz.fst - d - Matrix.kronIdMap (G.lapMatrix ℝ) (yz.snd + lam₁)) -
      (blockDiagVec W yz.fst - d - Matrix.kronIdMap (G.lapMatrix ℝ) (yz.snd + lam₂)) =
      -(Matrix.kronIdMap (G.lapMatrix ℝ) (yz.snd + lam₁) -
        Matrix.kronIdMap (G.lapMatrix ℝ) (yz.snd + lam₂)) := by abel
  rw [heq, ← map_sub, show (yz.snd + lam₁) - (yz.snd + lam₂) = lam₁ - lam₂ by abel, norm_neg]
  exact Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm (G.posSemidef_lapMatrix ℝ) _

/-- Exact equality between `saddleBlockLipConst` on the four `resourceModLag` block bounds and
`resourceLipConst G l_h σ_W`. -/
theorem saddleBlockLipConst_resourceModLag [NeZero N] (l_h σ_W : ℝ) :
    saddleBlockLipConst (max l_h 0)
        (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)
        (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)
        (Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian) =
      resourceLipConst G l_h σ_W := by
  have hmax : max (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)
      (Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian) =
      max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian :=
    max_eq_left (le_add_of_nonneg_left (le_max_right σ_W 0))
  rw [saddleBlockLipConst_def, resourceLipConst_def, hmax]
  congr 1; exact max_eq_left (le_max_right _ _)

private lemma norm_distResourceOperator_sub_fst_le [NeZero N]
    {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))}
    {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    {l_h : ℝ} (hh_lip : ∀ i, ∀ u ∈ Ω i, ∀ v ∈ Ω i, ‖∇ (h i) u - ∇ (h i) v‖ ≤ l_h * ‖u - v‖)
    {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ} {σ_W : ℝ}
    (hW : ∀ i, ‖(Matrix.toEuclideanLin (W i)).toContinuousLinearMap‖ ≤ σ_W)
    (d : ConsensusSpace N m)
    {ξ₁ ξ₂ : WithLp 2 (WithLp 2 (ResourceSpace q × ConsensusSpace N m) × ConsensusSpace N m)}
    (hξ₁ : ξ₁ ∈ prodSetLp (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ)
    (hξ₂ : ξ₂ ∈ prodSetLp (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ) :
    ‖(distResourceOperator G h W d ξ₁ - distResourceOperator G h W d ξ₂).fst‖ ≤
      max (max l_h 0)
        (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian) *
        (‖ξ₁.fst - ξ₂.fst‖ + ‖ξ₁.snd - ξ₂.snd‖) := by
  set lamL := Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian
  set M := max (max l_h 0) (max σ_W 0 + lamL)
  have hgrad : ‖WithLp.toLp 2 (fun i ↦ ∇ (h i) (ξ₁.fst.fst i) - ∇ (h i) (ξ₂.fst.fst i))‖ ≤
      max l_h 0 * ‖ξ₁.fst.fst - ξ₂.fst.fst‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (le_max_right l_h 0) (norm_nonneg _))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (hh_lip i _ (hξ₁.1.1 i) _ (hξ₂.1.1 i)).trans
      (mul_le_mul_of_nonneg_right (le_max_left l_h 0) (norm_nonneg _))
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hi 2
  have hW_tr := norm_blockDiagTransposeVec_le (le_max_right σ_W 0)
    (fun i ↦ (hW i).trans (le_max_left σ_W 0)) (ξ₁.snd - ξ₂.snd)
  rw [WithLp.sub_fst, distResourceOperator_fst, distResourceOperator_fst]
  refine (norm_prod_le_add _).trans ?_
  have h1 : ‖(WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (h i) (ξ₁.fst.fst i)) +
        blockDiagTransposeVec W ξ₁.snd, -Matrix.kronIdMap (G.lapMatrix ℝ) ξ₁.snd) -
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (h i) (ξ₂.fst.fst i)) +
        blockDiagTransposeVec W ξ₂.snd, -Matrix.kronIdMap (G.lapMatrix ℝ) ξ₂.snd)).fst‖ ≤
      max l_h 0 * ‖ξ₁.fst - ξ₂.fst‖ + max σ_W 0 * ‖ξ₁.snd - ξ₂.snd‖ := by
    rw [WithLp.sub_fst]; change ‖(WithLp.toLp 2 (fun i ↦ ∇ (h i) (ξ₁.fst.fst i)) +
      blockDiagTransposeVec W ξ₁.snd) - (WithLp.toLp 2 (fun i ↦ ∇ (h i) (ξ₂.fst.fst i)) +
      blockDiagTransposeVec W ξ₂.snd)‖ ≤ _
    have heq : (WithLp.toLp 2 (fun i ↦ ∇ (h i) (ξ₁.fst.fst i)) +
          blockDiagTransposeVec W ξ₁.snd) - (WithLp.toLp 2 (fun i ↦ ∇ (h i) (ξ₂.fst.fst i)) +
          blockDiagTransposeVec W ξ₂.snd) =
        WithLp.toLp 2 (fun i ↦ ∇ (h i) (ξ₁.fst.fst i) - ∇ (h i) (ξ₂.fst.fst i)) +
          blockDiagTransposeVec W (ξ₁.snd - ξ₂.snd) := by
      rw [blockDiagTransposeVec_sub]; ext i k; simp; ring
    rw [heq]; refine (norm_add_le _ _).trans ?_
    have hf := hgrad.trans (mul_le_mul_of_nonneg_left (norm_fst_le_prod (ξ₁.fst - ξ₂.fst))
      (le_max_right l_h 0))
    linarith
  have h2 : ‖(WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (h i) (ξ₁.fst.fst i)) +
        blockDiagTransposeVec W ξ₁.snd, -Matrix.kronIdMap (G.lapMatrix ℝ) ξ₁.snd) -
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ ∇ (h i) (ξ₂.fst.fst i)) +
        blockDiagTransposeVec W ξ₂.snd, -Matrix.kronIdMap (G.lapMatrix ℝ) ξ₂.snd)).snd‖ ≤
      lamL * ‖ξ₁.snd - ξ₂.snd‖ := by
    rw [WithLp.sub_snd]; change ‖-Matrix.kronIdMap (G.lapMatrix ℝ) ξ₁.snd -
      -Matrix.kronIdMap (G.lapMatrix ℝ) ξ₂.snd‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev, ← map_sub]
    exact Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm
      (E := EuclideanSpace ℝ (Fin m)) (G.posSemidef_lapMatrix ℝ) (ξ₁.snd - ξ₂.snd)
  have hm1 : max l_h 0 ≤ M := le_max_left _ _; have hm2 : max σ_W 0 + lamL ≤ M := le_max_right _ _
  nlinarith [norm_nonneg (ξ₁.fst - ξ₂.fst), norm_nonneg (ξ₁.snd - ξ₂.snd)]

private lemma norm_distResourceOperator_sub_snd_le [NeZero N]
    {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    {l_h : ℝ} {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ} {σ_W : ℝ}
    (hW : ∀ i, ‖(Matrix.toEuclideanLin (W i)).toContinuousLinearMap‖ ≤ σ_W)
    (d : ConsensusSpace N m)
    (ξ₁ ξ₂ : WithLp 2 (WithLp 2 (ResourceSpace q × ConsensusSpace N m) × ConsensusSpace N m)) :
    ‖(distResourceOperator G h W d ξ₁ - distResourceOperator G h W d ξ₂).snd‖ ≤
      max (max l_h 0)
        (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian) *
        (‖ξ₁.fst - ξ₂.fst‖ + ‖ξ₁.snd - ξ₂.snd‖) := by
  set lamL := Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian
  set M := max (max l_h 0) (max σ_W 0 + lamL)
  have hlamL_nn : 0 ≤ lamL := largestEigenvalue_lapMatrix_nonneg G
  have hW_pr := norm_blockDiagVec_le (le_max_right σ_W 0)
    (fun i ↦ (hW i).trans (le_max_left σ_W 0)) (ξ₁.fst.fst - ξ₂.fst.fst)
  rw [WithLp.sub_snd, distResourceOperator_snd, distResourceOperator_snd]
  have heq : -(blockDiagVec W ξ₁.fst.fst - d -
        Matrix.kronIdMap (G.lapMatrix ℝ) (ξ₁.fst.snd + ξ₁.snd)) -
      -(blockDiagVec W ξ₂.fst.fst - d -
        Matrix.kronIdMap (G.lapMatrix ℝ) (ξ₂.fst.snd + ξ₂.snd)) =
      -(blockDiagVec W ξ₁.fst.fst - blockDiagVec W ξ₂.fst.fst) +
        (Matrix.kronIdMap (G.lapMatrix ℝ) (ξ₁.fst.snd + ξ₁.snd) -
          Matrix.kronIdMap (G.lapMatrix ℝ) (ξ₂.fst.snd + ξ₂.snd)) := by abel
  rw [heq, ← blockDiagVec_sub, ← map_sub,
    show (ξ₁.fst.snd + ξ₁.snd) - (ξ₂.fst.snd + ξ₂.snd) =
      ξ₁.fst.snd - ξ₂.fst.snd + (ξ₁.snd - ξ₂.snd) by abel]
  have h1 := (norm_neg _).trans_le (hW_pr.trans
    (mul_le_mul_of_nonneg_left (norm_fst_le_prod (ξ₁.fst - ξ₂.fst)) (le_max_right σ_W 0)))
  have hsnd_le : ‖ξ₁.fst.snd - ξ₂.fst.snd‖ ≤ ‖ξ₁.fst - ξ₂.fst‖ := by
    simpa only [WithLp.sub_snd] using norm_snd_le_prod (ξ₁.fst - ξ₂.fst)
  have h2 := (Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm
    (E := EuclideanSpace ℝ (Fin m)) (G.posSemidef_lapMatrix ℝ)
    (ξ₁.fst.snd - ξ₂.fst.snd + (ξ₁.snd - ξ₂.snd))).trans
    (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add_left hsnd_le (‖ξ₁.snd - ξ₂.snd‖))) hlamL_nn)
  have hm : max σ_W 0 + lamL ≤ M := le_max_right _ _
  have hlamM : lamL ≤ M := (le_add_of_nonneg_left (le_max_right σ_W 0)).trans hm
  exact (norm_add_le _ _).trans (by
    nlinarith [norm_nonneg (ξ₁.fst - ξ₂.fst), norm_nonneg (ξ₁.snd - ξ₂.snd)])

/-- Lipschitz continuity of `distResourceOperator G h W d` on
`prodSetLp (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ` with constant
`resourceLipConst G l_h σ_W`. -/
theorem norm_distResourceOperator_sub_le [NeZero N]
    {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))}
    {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    {l_h : ℝ} (hh_lip : ∀ i, ∀ u ∈ Ω i, ∀ v ∈ Ω i, ‖∇ (h i) u - ∇ (h i) v‖ ≤ l_h * ‖u - v‖)
    {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ} {σ_W : ℝ}
    (hW : ∀ i, ‖(Matrix.toEuclideanLin (W i)).toContinuousLinearMap‖ ≤ σ_W)
    (d : ConsensusSpace N m)
    {ξ₁ ξ₂ : WithLp 2 (WithLp 2 (ResourceSpace q × ConsensusSpace N m) × ConsensusSpace N m)}
    (hξ₁ : ξ₁ ∈ prodSetLp (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ)
    (hξ₂ : ξ₂ ∈ prodSetLp (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ) :
    ‖distResourceOperator G h W d ξ₁ - distResourceOperator G h W d ξ₂‖ ≤
      resourceLipConst G l_h σ_W * ‖ξ₁ - ξ₂‖ := by
  set M := max (max l_h 0)
    (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)
  have hM_nn : 0 ≤ M := le_trans (le_max_right l_h 0) (le_max_left _ _)
  have hf2 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_distResourceOperator_sub_fst_le G hh_lip hW d hξ₁ hξ₂) 2
  have hs2 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_distResourceOperator_sub_snd_le (h := h) (l_h := l_h) G hW d ξ₁ ξ₂) 2
  refine le_of_sq_le_sq ?_
    (mul_nonneg (resourceLipConst_nonneg G l_h σ_W) (norm_nonneg (ξ₁ - ξ₂)))
  rw [WithLp.prod_norm_sq_eq_of_L2
      (x := distResourceOperator G h W d ξ₁ - distResourceOperator G h W d ξ₂),
    mul_pow, WithLp.prod_norm_sq_eq_of_L2 (x := ξ₁ - ξ₂),
    WithLp.sub_fst ξ₁ ξ₂, WithLp.sub_snd ξ₁ ξ₂, resourceLipConst_def]
  have hquad : (‖ξ₁.fst - ξ₂.fst‖ + ‖ξ₁.snd - ξ₂.snd‖) ^ 2 ≤
      2 * (‖ξ₁.fst - ξ₂.fst‖ ^ 2 + ‖ξ₁.snd - ξ₂.snd‖ ^ 2) := by
    nlinarith [sq_nonneg (‖ξ₁.fst - ξ₂.fst‖ - ‖ξ₁.snd - ξ₂.snd‖)]
  change _ ^ 2 + _ ^ 2 ≤ (2 * M) ^ 2 * (_ ^ 2 + _ ^ 2); nlinarith [sq_nonneg M]

end ResourceLipschitz

/-! ### 4. Convergence of Distributed Resource-Allocation OGDA -/

section ResourceConvergenceHelpers

/-- Existence of a saddle point for `resourceModLag` from primal solvability and Slater interior
feasibility. -/
theorem exists_resource_saddle_of_slater {N m : ℕ} {q : Fin N → ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hG : G.Connected) {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))}
    (hconv : ∀ i, Convex ℝ (Ω i)) {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ (Ω i) (h i)) {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ}
    {d : ConsensusSpace N m} (hopt : ∃ yStar, IsResourceAllocSol Ω h W d yStar)
    (hslater : ∃ yBar ∈ interior (piSetLp _ Ω),
      ∑ i : Fin N, Matrix.toEuclideanLin (W i) (yBar i) = ∑ i : Fin N, d i)
    (hsurj : Function.Surjective
      (fun y : ResourceSpace q ↦ ∑ i : Fin N, Matrix.toEuclideanLin (W i) (y i))) :
    ∃ yzStar ∈ prodSetLp (piSetLp _ Ω) Set.univ, ∃ lamStar,
      IsSaddlePointOn (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ
        (resourceModLag G h W d) yzStar lamStar := by
  obtain ⟨yStar, hyStar⟩ := hopt
  obtain ⟨zStar, lamStar, hsad⟩ := exists_isSaddlePointOn_resourceModLag_of_slater hG hconv hh_conv
    hyStar (zero_mem_interior_resourceConstraint_of_slater hslater hsurj)
  exact ⟨WithLp.toLp 2 (yStar, zStar), ⟨hyStar.1, Set.mem_univ _⟩, lamStar, hsad⟩

/-- Lift product saddle-point convergence and ergodic gap bounds to componentwise resource
allocation iterates. -/
theorem distResource_conv_from_saddle_prod {N m : ℕ} {q : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))}
    {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ} {d : ConsensusSpace N m} {α : ℝ}
    {y₀ : ResourceSpace q} {z₀ lam₀ : ConsensusSpace N m}
    {ySeq yEval : ℕ → ResourceSpace q} {zSeq zEval lamSeq lamEval : ℕ → ConsensusSpace N m}
    {yzSeq yzEval : ℕ → WithLp 2 (ResourceSpace q × ConsensusSpace N m)}
    {lamPSeq lamPEval : ℕ → ConsensusSpace N m}
    (hy : ySeq = fun k ↦ (yzSeq k).fst) (hz : zSeq = fun k ↦ (yzSeq k).snd)
    (hl : lamSeq = lamPSeq)
    (hyE : yEval = fun k ↦ (yzEval k).fst) (hzE : zEval = fun k ↦ (yzEval k).snd)
    (hlE : lamEval = lamPEval)
    (hprod : (∃ yzInf ∈ prodSetLp (piSetLp _ Ω) Set.univ, ∃ lamInf ∈ Set.univ,
        IsSaddlePointOn (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ
          (resourceModLag G h W d) yzInf lamInf ∧
        Tendsto yzSeq atTop (𝓝 yzInf) ∧ Tendsto lamPSeq atTop (𝓝 lamInf)) ∧
      (∀ yzStar ∈ prodSetLp (piSetLp _ Ω) Set.univ,
        ∀ lamStar ∈ (Set.univ : Set (ConsensusSpace N m)),
        IsSaddlePointOn (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ
          (resourceModLag G h W d) yzStar lamStar →
        (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ *
            (‖WithLp.toLp 2 (y₀, z₀) - yzStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2)
          (0 ≤ resourceModLag G h W d (ergodicAvg yzEval T) lamStar -
              resourceModLag G h W d yzStar (ergodicAvg lamPEval T) ∧
            resourceModLag G h W d (ergodicAvg yzEval T) lamStar -
              resourceModLag G h W d yzStar (ergodicAvg lamPEval T) ≤ B) ∧
          (0 ≤ resourceModLag G h W d (ergodicAvg yzEval T) lamStar -
              resourceModLag G h W d yzStar lamStar ∧
            resourceModLag G h W d (ergodicAvg yzEval T) lamStar -
              resourceModLag G h W d yzStar lamStar ≤ B) ∧
          (0 ≤ resourceModLag G h W d yzStar lamStar -
              resourceModLag G h W d yzStar (ergodicAvg lamPEval T) ∧
            resourceModLag G h W d yzStar lamStar -
              resourceModLag G h W d yzStar (ergodicAvg lamPEval T) ≤ B)) ∧
        Tendsto (fun T ↦ resourceModLag G h W d (ergodicAvg yzEval T) (ergodicAvg lamPEval T))
          atTop (𝓝 (resourceModLag G h W d yzStar lamStar)))) :
    let yHat := ergodicAvg yEval; let zHat := ergodicAvg zEval; let lamHat := ergodicAvg lamEval
    (∃ yInf zInf lamInf, yInf ∈ piSetLp _ Ω ∧
      IsSaddlePointOn (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ (resourceModLag G h W d)
        (WithLp.toLp 2 (yInf, zInf)) lamInf ∧
      (G.Connected → IsResourceAllocSol Ω h W d yInf) ∧
      Tendsto ySeq atTop (𝓝 yInf) ∧ Tendsto zSeq atTop (𝓝 zInf) ∧
      Tendsto lamSeq atTop (𝓝 lamInf)) ∧
    (∀ yzStar ∈ prodSetLp (piSetLp _ Ω) Set.univ, ∀ lamStar : ConsensusSpace N m,
      IsSaddlePointOn (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ
        (resourceModLag G h W d) yzStar lamStar →
      (G.Connected → IsResourceAllocSol Ω h W d yzStar.fst) ∧
      (∀ T : ℕ, 1 ≤ T →
        let B := (2 * α * (T : ℝ))⁻¹ *
          (‖y₀ - yzStar.fst‖ ^ 2 + ‖z₀ - yzStar.snd‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2)
        (0 ≤ resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) lamStar -
            resourceModLag G h W d yzStar (lamHat T) ∧
          resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) lamStar -
            resourceModLag G h W d yzStar (lamHat T) ≤ B) ∧
        (0 ≤ resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) lamStar -
            resourceModLag G h W d yzStar lamStar ∧
          resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) lamStar -
            resourceModLag G h W d yzStar lamStar ≤ B) ∧
        (0 ≤ resourceModLag G h W d yzStar lamStar -
            resourceModLag G h W d yzStar (lamHat T) ∧
          resourceModLag G h W d yzStar lamStar -
            resourceModLag G h W d yzStar (lamHat T) ≤ B)) ∧
      Tendsto (fun T ↦ resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) (lamHat T))
        atTop (𝓝 (resourceModLag G h W d yzStar lamStar))) := by
  obtain ⟨⟨yzInf, hyzInf, lamInf, -, hsadInf, hyzLim, hlamLim⟩, hstar⟩ := hprod
  refine ⟨⟨yzInf.fst, yzInf.snd, lamInf, hyzInf.1, hsadInf,
    fun hG ↦ (isResourceAllocSol_of_isSaddlePointOn_resourceModLag hG hyzInf hsadInf).2.2.1,
    hy ▸ (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).continuousAt.tendsto.comp
      hyzLim,
    hz ▸ (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).continuousAt.tendsto.comp
      hyzLim,
    hl ▸ hlamLim⟩, fun yzStar hyzStar lamStar hs ↦ ?_⟩
  obtain ⟨hbd, hlim⟩ := hstar yzStar hyzStar lamStar (Set.mem_univ _) hs
  have hhat : ∀ T, WithLp.toLp 2 (ergodicAvg yEval T, ergodicAvg zEval T) =
      ergodicAvg yzEval T := fun T ↦ by
    rw [hyE, hzE, ← ergodicAvg_prod_fst, ← ergodicAvg_prod_snd]; rfl
  have hnorm : ‖WithLp.toLp 2 (y₀, z₀) - yzStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2 =
      ‖y₀ - yzStar.fst‖ ^ 2 + ‖z₀ - yzStar.snd‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  refine ⟨fun hG ↦ (isResourceAllocSol_of_isSaddlePointOn_resourceModLag hG hyzStar hs).2.2.1,
    fun T hT ↦ ?_, ?_⟩
  · simpa only [hhat T, hlE, hnorm] using hbd T hT
  · simpa only [hhat, hlE] using hlim

end ResourceConvergenceHelpers

section ResourceOgdaConvergence

/-- Convergence and sharp $O(1/T)$ ergodic Lagrangian gap bounds for distributed
resource-allocation OGDA under saddle-point existence and `2 * α * resourceLipConst G l_h σ_W < 1`.
-/
theorem dist_resource_ogda_convergence {N m : ℕ} {q : Fin N → ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] [NeZero N] {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))}
    (hne : ∀ i, (Ω i).Nonempty) (hcl : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ (Ω i) (h i)) (hh_diff : ∀ i, Differentiable ℝ (h i))
    {l_h : ℝ} (hh_lip : ∀ i, ∀ u ∈ Ω i, ∀ v ∈ Ω i, ‖∇ (h i) u - ∇ (h i) v‖ ≤ l_h * ‖u - v‖)
    {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ} {σ_W : ℝ}
    (hW : ∀ i, ‖(Matrix.toEuclideanLin (W i)).toContinuousLinearMap‖ ≤ σ_W)
    (d : ConsensusSpace N m)
    (hex : ∃ yzStar ∈ prodSetLp (piSetLp _ Ω) Set.univ, ∃ lamStar,
      IsSaddlePointOn (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ
        (resourceModLag G h W d) yzStar lamStar)
    {α : ℝ} (hα : 0 < α) (hstep : 2 * α * resourceLipConst G l_h σ_W < 1)
    {y₀ : ResourceSpace q} (hy₀ : y₀ ∈ piSetLp _ Ω) (z₀ lam₀ : ConsensusSpace N m) :
    (let ySeq := distResourceOgdaY G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α
      y₀ y₀ z₀ z₀ lam₀ lam₀
    let zSeq := distResourceOgdaZ G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α
      y₀ y₀ z₀ z₀ lam₀ lam₀
    let lamSeq := distResourceOgdaLam G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α
      y₀ y₀ z₀ z₀ lam₀ lam₀
    let yHat := ergodicAvg fun k ↦ ySeq (k + 1)
    let zHat := ergodicAvg fun k ↦ zSeq (k + 1)
    let lamHat := ergodicAvg fun k ↦ lamSeq (k + 1)
    (∃ yInf zInf lamInf, yInf ∈ piSetLp _ Ω ∧
      IsSaddlePointOn (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ (resourceModLag G h W d)
        (WithLp.toLp 2 (yInf, zInf)) lamInf ∧
      (G.Connected → IsResourceAllocSol Ω h W d yInf) ∧
      Tendsto ySeq atTop (𝓝 yInf) ∧ Tendsto zSeq atTop (𝓝 zInf) ∧
      Tendsto lamSeq atTop (𝓝 lamInf)) ∧
    (∀ yzStar ∈ prodSetLp (piSetLp _ Ω) Set.univ, ∀ lamStar : ConsensusSpace N m,
      IsSaddlePointOn (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ
        (resourceModLag G h W d) yzStar lamStar →
      (G.Connected → IsResourceAllocSol Ω h W d yzStar.fst) ∧
      (∀ T : ℕ, 1 ≤ T →
        let B := (2 * α * (T : ℝ))⁻¹ *
          (‖y₀ - yzStar.fst‖ ^ 2 + ‖z₀ - yzStar.snd‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2)
        (0 ≤ resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) lamStar -
            resourceModLag G h W d yzStar (lamHat T) ∧
          resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) lamStar -
            resourceModLag G h W d yzStar (lamHat T) ≤ B) ∧
        (0 ≤ resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) lamStar -
            resourceModLag G h W d yzStar lamStar ∧
          resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) lamStar -
            resourceModLag G h W d yzStar lamStar ≤ B) ∧
        (0 ≤ resourceModLag G h W d yzStar lamStar -
            resourceModLag G h W d yzStar (lamHat T) ∧
          resourceModLag G h W d yzStar lamStar -
            resourceModLag G h W d yzStar (lamHat T) ≤ B)) ∧
      Tendsto (fun T ↦ resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) (lamHat T))
        atTop (𝓝 (resourceModLag G h W d yzStar lamStar)))) := by
  have hstep' : 2 * α * saddleBlockLipConst (max l_h 0)
      (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)
      (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)
      (Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian) < 1 := by
    rwa [saddleBlockLipConst_resourceModLag]
  obtain ⟨yzS, hyzS, lamS, hsS⟩ := hex
  have hprod := ogda_saddle_convergence (nonempty_res hne) (isClosed_res hcl) (convex_res hconv)
    Set.univ_nonempty isClosed_univ convex_univ
    (fun lam _ ↦ convexOn_resourceModLag_fst G hconv hh_conv W d lam)
    (fun yz _ ↦ concaveOn_resourceModLag_snd G h W d yz)
    (fun _ _ lam _ ↦
      (hasFDerivAt_resourceModLag_fst G W d (fun i ↦ hh_diff i _) lam).differentiableAt)
    (fun yz _ lam _ ↦ (hasFDerivAt_resourceModLag_snd G h W d yz lam).differentiableAt)
    (fun _ hz₁ _ hz₂ lam _ ↦ norm_gradient_resourceModLag_fst_sub_fst_le G hh_diff hh_lip W d
      hz₁ hz₂ lam)
    (fun yz _ lam₁ _ lam₂ _ ↦ norm_gradient_resourceModLag_fst_sub_snd_le G hh_diff hW d yz
      lam₁ lam₂)
    (fun yz₁ _ yz₂ _ lam _ ↦ norm_gradient_resourceModLag_snd_sub_fst_le G h hW d yz₁ yz₂ lam)
    (fun yz _ lam₁ _ lam₂ _ ↦ norm_gradient_resourceModLag_snd_sub_snd_le G h W d yz lam₁ lam₂)
    ⟨yzS, hyzS, lamS, Set.mem_univ _, hsS⟩ hα hstep'
    (show WithLp.toLp 2 (y₀, z₀) ∈ prodSetLp (piSetLp _ Ω) Set.univ from ⟨hy₀, Set.mem_univ _⟩)
    (Set.mem_univ lam₀)
  exact distResource_conv_from_saddle_prod G
    (funext (distResourceOgdaY_eq_primalDualOgdaX_fst G Ω hne (fun i ↦ (hcl i).isComplete) hconv
      h W d α hh_diff y₀ y₀ z₀ z₀ lam₀ lam₀))
    (funext (distResourceOgdaZ_eq_primalDualOgdaX_snd G Ω hne (fun i ↦ (hcl i).isComplete) hconv
      h W d α hh_diff y₀ y₀ z₀ z₀ lam₀ lam₀))
    (funext (distResourceOgdaLam_eq_primalDualOgdaY G Ω hne (fun i ↦ (hcl i).isComplete) hconv
      h W d α hh_diff y₀ y₀ z₀ z₀ lam₀ lam₀))
    (funext fun k ↦ distResourceOgdaY_eq_primalDualOgdaX_fst G Ω hne (fun i ↦ (hcl i).isComplete)
      hconv h W d α hh_diff y₀ y₀ z₀ z₀ lam₀ lam₀ (k + 1))
    (funext fun k ↦ distResourceOgdaZ_eq_primalDualOgdaX_snd G Ω hne (fun i ↦ (hcl i).isComplete)
      hconv h W d α hh_diff y₀ y₀ z₀ z₀ lam₀ lam₀ (k + 1))
    (funext fun k ↦ distResourceOgdaLam_eq_primalDualOgdaY G Ω hne (fun i ↦ (hcl i).isComplete)
      hconv h W d α hh_diff y₀ y₀ z₀ z₀ lam₀ lam₀ (k + 1))
    hprod

/-- Slater-qualified convergence theorem for distributed resource-allocation OGDA on a
connected graph `G`. -/
theorem dist_resource_ogda_convergence_of_slater {N m : ℕ} {q : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] [NeZero N] (hG : G.Connected)
    {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))}
    (hne : ∀ i, (Ω i).Nonempty) (hcl : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    (hh_conv : ∀ i, ConvexOn ℝ (Ω i) (h i)) (hh_diff : ∀ i, Differentiable ℝ (h i))
    {l_h : ℝ} (hh_lip : ∀ i, ∀ u ∈ Ω i, ∀ v ∈ Ω i, ‖∇ (h i) u - ∇ (h i) v‖ ≤ l_h * ‖u - v‖)
    {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ} {σ_W : ℝ}
    (hW : ∀ i, ‖(Matrix.toEuclideanLin (W i)).toContinuousLinearMap‖ ≤ σ_W)
    (d : ConsensusSpace N m) (hopt : ∃ yStar, IsResourceAllocSol Ω h W d yStar)
    (hslater : ∃ yBar ∈ interior (piSetLp _ Ω),
      ∑ i : Fin N, Matrix.toEuclideanLin (W i) (yBar i) = ∑ i : Fin N, d i)
    (hsurj : Function.Surjective
      (fun y : ResourceSpace q ↦ ∑ i : Fin N, Matrix.toEuclideanLin (W i) (y i)))
    {α : ℝ} (hα : 0 < α) (hstep : 2 * α * resourceLipConst G l_h σ_W < 1)
    {y₀ : ResourceSpace q} (hy₀ : y₀ ∈ piSetLp _ Ω) (z₀ lam₀ : ConsensusSpace N m) :
    (let ySeq := distResourceOgdaY G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α
      y₀ y₀ z₀ z₀ lam₀ lam₀
    let zSeq := distResourceOgdaZ G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α
      y₀ y₀ z₀ z₀ lam₀ lam₀
    let lamSeq := distResourceOgdaLam G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α
      y₀ y₀ z₀ z₀ lam₀ lam₀
    let yHat := ergodicAvg fun k ↦ ySeq (k + 1)
    let zHat := ergodicAvg fun k ↦ zSeq (k + 1)
    let lamHat := ergodicAvg fun k ↦ lamSeq (k + 1)
    (∃ yInf zInf lamInf, yInf ∈ piSetLp _ Ω ∧
      IsSaddlePointOn (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ (resourceModLag G h W d)
        (WithLp.toLp 2 (yInf, zInf)) lamInf ∧
      IsResourceAllocSol Ω h W d yInf ∧
      Tendsto ySeq atTop (𝓝 yInf) ∧ Tendsto zSeq atTop (𝓝 zInf) ∧
      Tendsto lamSeq atTop (𝓝 lamInf)) ∧
    (∀ yzStar ∈ prodSetLp (piSetLp _ Ω) Set.univ, ∀ lamStar : ConsensusSpace N m,
      IsSaddlePointOn (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ
        (resourceModLag G h W d) yzStar lamStar →
      IsResourceAllocSol Ω h W d yzStar.fst ∧
      (∀ T : ℕ, 1 ≤ T →
        let B := (2 * α * (T : ℝ))⁻¹ *
          (‖y₀ - yzStar.fst‖ ^ 2 + ‖z₀ - yzStar.snd‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2)
        (0 ≤ resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) lamStar -
            resourceModLag G h W d yzStar (lamHat T) ∧
          resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) lamStar -
            resourceModLag G h W d yzStar (lamHat T) ≤ B) ∧
        (0 ≤ resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) lamStar -
            resourceModLag G h W d yzStar lamStar ∧
          resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) lamStar -
            resourceModLag G h W d yzStar lamStar ≤ B) ∧
        (0 ≤ resourceModLag G h W d yzStar lamStar -
            resourceModLag G h W d yzStar (lamHat T) ∧
          resourceModLag G h W d yzStar lamStar -
            resourceModLag G h W d yzStar (lamHat T) ≤ B)) ∧
      Tendsto (fun T ↦ resourceModLag G h W d (WithLp.toLp 2 (yHat T, zHat T)) (lamHat T))
        atTop (𝓝 (resourceModLag G h W d yzStar lamStar)))) := by
  obtain ⟨⟨yInf, zInf, lamInf, hyInf, hs, hsol, hty, htz, htl⟩, hbd⟩ :=
    dist_resource_ogda_convergence G hne hcl hconv hh_conv hh_diff hh_lip hW d
      (exists_resource_saddle_of_slater G hG hconv hh_conv hopt hslater hsurj)
      hα hstep hy₀ z₀ lam₀
  exact ⟨⟨yInf, zInf, lamInf, hyInf, hs, hsol hG, hty, htz, htl⟩,
    fun yzS hyzS lamS hsS ↦ ⟨(hbd yzS hyzS lamS hsS).1 hG, (hbd yzS hyzS lamS hsS).2⟩⟩

end ResourceOgdaConvergence

end Papers.arxiv_2307_07318
