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

public import Papers.arxiv_2307_07318.DistributedResource

/-!
# Distributed Extragradient Algorithm for Resource Allocation

Formalization of Remark 4 (`\eqref{hy3}`–`\eqref{hy4}`) of Yi Huang, Ziyang Meng, Jian Sun, and
Wei Ren, *A Unified Distributed Method for Constrained Networked Optimization via Saddle-Point
Dynamics* (`arXiv:2307.07318`, `Saddle_point_TAC_7r.tex`, lines 538–561).

## Main declarations

- **Distributed EG `\eqref{hy3}`–`\eqref{hy4}` (`Papers.arxiv_2307_07318`)**:
  `distResourceEgTriple`, `distResourceEgTriple_def`, `distResourceEgY`, `distResourceEgY_def`,
  `distResourceEgZ`, `distResourceEgZ_def`, `distResourceEgLam`, `distResourceEgLam_def`,
  `distResourceEgMidY`, `distResourceEgMidY_def`, `distResourceEgMidZ`, `distResourceEgMidZ_def`,
  `distResourceEgMidLam`, `distResourceEgMidLam_def`, `distResourceEgY_zero`,
  `distResourceEgZ_zero`, `distResourceEgLam_zero`, `distResourceEgY_succ`,
  `distResourceEgZ_succ`, `distResourceEgLam_succ`, `distResourceEgY_mem_of_pos`,
  `distResourceEgY_mem`, `distResourceEgMidY_mem`, `distResourceEg_eq_primalDualEg`,
  `dist_resource_eg_convergence`, `dist_resource_eg_convergence_of_slater`.

## Source correspondence

Anchored to `Saddle_point_TAC_7r.tex` (`arXiv:2307.07318`), Section IV.B, Remark 4
(`\eqref{hy3}`–`\eqref{hy4}`, lines 538–561).

## Formalization Notes

- **Remark 4 (`\eqref{hy4}`, line 554 in `arXiv:2307.07318`)**: The printed $y^{k+1}_i$ update in
  line 554 writes $y^{k+\frac{1}{2}}_i$ instead of $y^k_i$ in the projection argument, inconsistent
  with `\eqref{g2}`, `\eqref{hy2}`, lines 555–556, and line 560; we formalize the intended
  Korpelevich extragradient update projecting from $y^k_i$.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Optimization
open scoped InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2307_07318

/-! ### Distributed Extragradient for Resource Allocation `\eqref{hy3}`–`\eqref{hy4}` -/

section DistributedResourceEg

variable {N m : ℕ} {q : Fin N → ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i))))
  (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsComplete (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
  (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ)
  (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m) (α : ℝ)

/-- Triple recurrence `(y_k, z_k, λ_k)` implementing distributed resource-allocation EG. -/
def distResourceEgTriple (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) :
    ℕ → ResourceSpace q × ConsensusSpace N m × ConsensusSpace N m
  | 0 => (y₀, z₀, lam₀)
  | k + 1 =>
      let p := distResourceEgTriple y₀ z₀ lam₀ k
      let yMid : ResourceSpace q := WithLp.toLp 2 fun i ↦
        GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
          (p.1 i - α • (∇ (h i) (p.1 i) + Matrix.toEuclideanLin (W i)ᵀ (p.2.2 i)))
      let zMid : ConsensusSpace N m := WithLp.toLp 2 fun i ↦
        p.2.1 i + α • ∑ j ∈ G.neighborFinset i, (p.2.2 i - p.2.2 j)
      let lamMid : ConsensusSpace N m := WithLp.toLp 2 fun i ↦
        p.2.2 i + α • (Matrix.toEuclideanLin (W i) (p.1 i) - d i -
          ∑ j ∈ G.neighborFinset i, (p.2.1 i - p.2.1 j + p.2.2 i - p.2.2 j))
      (WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
          (p.1 i - α • (∇ (h i) (yMid i) + Matrix.toEuclideanLin (W i)ᵀ (lamMid i))),
        WithLp.toLp 2 fun i ↦ p.2.1 i + α • ∑ j ∈ G.neighborFinset i, (lamMid i - lamMid j),
        WithLp.toLp 2 fun i ↦ p.2.2 i + α • (Matrix.toEuclideanLin (W i) (yMid i) - d i -
          ∑ j ∈ G.neighborFinset i, (zMid i - zMid j + lamMid i - lamMid j)))

/-- Definitional unfolding of `distResourceEgTriple`. -/
theorem distResourceEgTriple_def (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k =
      match k with
      | 0 => (y₀, z₀, lam₀)
      | n + 1 =>
          let p := distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ n
          let yMid : ResourceSpace q := WithLp.toLp 2 fun i ↦
            GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
              (p.1 i - α • (∇ (h i) (p.1 i) + Matrix.toEuclideanLin (W i)ᵀ (p.2.2 i)))
          let zMid : ConsensusSpace N m := WithLp.toLp 2 fun i ↦
            p.2.1 i + α • ∑ j ∈ G.neighborFinset i, (p.2.2 i - p.2.2 j)
          let lamMid : ConsensusSpace N m := WithLp.toLp 2 fun i ↦
            p.2.2 i + α • (Matrix.toEuclideanLin (W i) (p.1 i) - d i -
              ∑ j ∈ G.neighborFinset i, (p.2.1 i - p.2.1 j + p.2.2 i - p.2.2 j))
          (WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
              (p.1 i - α • (∇ (h i) (yMid i) + Matrix.toEuclideanLin (W i)ᵀ (lamMid i))),
            WithLp.toLp 2 fun i ↦ p.2.1 i + α • ∑ j ∈ G.neighborFinset i, (lamMid i - lamMid j),
            WithLp.toLp 2 fun i ↦ p.2.2 i + α • (Matrix.toEuclideanLin (W i) (yMid i) - d i -
              ∑ j ∈ G.neighborFinset i, (zMid i - zMid j + lamMid i - lamMid j))) := by
  cases k <;> rfl

/-- Primal decision iterate `y_k` generated by distributed resource-allocation EG. -/
def distResourceEgY (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    ResourceSpace q := (distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k).1

/-- Definitional unfolding of `distResourceEgY`. -/
theorem distResourceEgY_def (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) :
    distResourceEgY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ =
      fun k ↦ (distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k).1 := rfl

/-- Auxiliary consensus iterate `z_k` generated by distributed resource-allocation EG. -/
def distResourceEgZ (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    ConsensusSpace N m := (distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k).2.1

/-- Definitional unfolding of `distResourceEgZ`. -/
theorem distResourceEgZ_def (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) :
    distResourceEgZ G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ =
      fun k ↦ (distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k).2.1 := rfl

/-- Dual multiplier iterate `λ_k` generated by distributed resource-allocation EG. -/
def distResourceEgLam (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    ConsensusSpace N m := (distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k).2.2

/-- Definitional unfolding of `distResourceEgLam`. -/
theorem distResourceEgLam_def (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) :
    distResourceEgLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ =
      fun k ↦ (distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k).2.2 := rfl

/-- Primal midpoint iterate `y_{k+1/2}` generated by distributed resource-allocation EG. -/
def distResourceEgMidY (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    ResourceSpace q :=
  let y := distResourceEgY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
  let lam := distResourceEgLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
  WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
    (y i - α • (∇ (h i) (y i) + Matrix.toEuclideanLin (W i)ᵀ (lam i)))

/-- Definitional unfolding of `distResourceEgMidY`. -/
theorem distResourceEgMidY_def (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    distResourceEgMidY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k =
      let y := distResourceEgY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
      let lam := distResourceEgLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
      WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
        (y i - α • (∇ (h i) (y i) + Matrix.toEuclideanLin (W i)ᵀ (lam i))) := rfl

/-- Auxiliary midpoint iterate `z_{k+1/2}` generated by distributed resource-allocation EG. -/
def distResourceEgMidZ (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    ConsensusSpace N m :=
  let z := distResourceEgZ G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
  let lam := distResourceEgLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
  WithLp.toLp 2 fun i ↦ z i + α • ∑ j ∈ G.neighborFinset i, (lam i - lam j)

/-- Definitional unfolding of `distResourceEgMidZ`. -/
theorem distResourceEgMidZ_def (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    distResourceEgMidZ G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k =
      let z := distResourceEgZ G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
      let lam := distResourceEgLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
      WithLp.toLp 2 fun i ↦ z i + α • ∑ j ∈ G.neighborFinset i, (lam i - lam j) := rfl

/-- Dual midpoint iterate `λ_{k+1/2}` generated by distributed resource-allocation EG. -/
def distResourceEgMidLam (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    ConsensusSpace N m :=
  let y := distResourceEgY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
  let z := distResourceEgZ G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
  let lam := distResourceEgLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
  WithLp.toLp 2 fun i ↦ lam i + α • (Matrix.toEuclideanLin (W i) (y i) - d i -
    ∑ j ∈ G.neighborFinset i, (z i - z j + lam i - lam j))

/-- Definitional unfolding of `distResourceEgMidLam`. -/
theorem distResourceEgMidLam_def (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    distResourceEgMidLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k =
      let y := distResourceEgY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
      let z := distResourceEgZ G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
      let lam := distResourceEgLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
      WithLp.toLp 2 fun i ↦ lam i + α • (Matrix.toEuclideanLin (W i) (y i) - d i -
        ∑ j ∈ G.neighborFinset i, (z i - z j + lam i - lam j)) := rfl

/-- Initial value `distResourceEgY ... 0 = y₀`. -/
@[simp, grind =] theorem distResourceEgY_zero (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m)
    : distResourceEgY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ 0 = y₀ := rfl

/-- Initial value `distResourceEgZ ... 0 = z₀`. -/
@[simp, grind =] theorem distResourceEgZ_zero (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m)
    : distResourceEgZ G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ 0 = z₀ := rfl

/-- Initial value `distResourceEgLam ... 0 = lam₀`. -/
@[simp, grind =] theorem distResourceEgLam_zero (y₀ : ResourceSpace q)
    (z₀ lam₀ : ConsensusSpace N m) :
    distResourceEgLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ 0 = lam₀ := rfl

/-- Successor update `distResourceEgY ... (k + 1)`. -/
theorem distResourceEgY_succ (y₀ : ResourceSpace q)
    (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    let y := distResourceEgY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
    let yM := distResourceEgMidY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
    let lamM := distResourceEgMidLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
    distResourceEgY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ (k + 1) = WithLp.toLp 2 fun i ↦
      GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
        (y i - α • (∇ (h i) (yM i) + Matrix.toEuclideanLin (W i)ᵀ (lamM i))) := rfl

/-- Successor update `distResourceEgZ ... (k + 1)`. -/
theorem distResourceEgZ_succ (y₀ : ResourceSpace q)
    (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    let z := distResourceEgZ G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
    let lamM := distResourceEgMidLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
    distResourceEgZ G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ (k + 1) =
      WithLp.toLp 2 fun i ↦ z i + α • ∑ j ∈ G.neighborFinset i, (lamM i - lamM j) := rfl

/-- Successor update `distResourceEgLam ... (k + 1)`. -/
theorem distResourceEgLam_succ (y₀ : ResourceSpace q)
    (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    let lam := distResourceEgLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
    let yM := distResourceEgMidY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
    let zM := distResourceEgMidZ G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
    let lamM := distResourceEgMidLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
    distResourceEgLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ (k + 1) = WithLp.toLp 2 fun i ↦
      lam i + α • (Matrix.toEuclideanLin (W i) (yM i) - d i -
        ∑ j ∈ G.neighborFinset i, (zM i - zM j + lamM i - lamM j)) := rfl

/-- Every positive-index EG primal iterate `distResourceEgY ... k` (`1 ≤ k`) belongs to
`piSetLp _ Ω`. -/
theorem distResourceEgY_mem_of_pos (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m)
    {k : ℕ} (hk : 1 ≤ k) :
    distResourceEgY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k ∈ piSetLp _ Ω := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [distResourceEgY_succ, mem_piSetLp_iff]
  exact fun i ↦ GameTheory.hilbertProjection_mem (Ω i) (hne i) (hcomp i) (hconv i) _

/-- Membership of `distResourceEgY ... k` in `piSetLp _ Ω` when `y₀ ∈ piSetLp _ Ω`. -/
theorem distResourceEgY_mem {y₀ : ResourceSpace q} (hy₀ : y₀ ∈ piSetLp _ Ω)
    (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    distResourceEgY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k ∈ piSetLp _ Ω :=
  k.rec hy₀ fun r _ ↦
    distResourceEgY_mem_of_pos G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ (Nat.succ_pos r)

/-- Every EG midpoint primal iterate `distResourceEgMidY ... k` belongs to `piSetLp _ Ω`. -/
theorem distResourceEgMidY_mem (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    distResourceEgMidY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k ∈ piSetLp _ Ω := by
  rw [distResourceEgMidY_def, mem_piSetLp_iff]
  exact fun i ↦ GameTheory.hilbertProjection_mem (Ω i) (hne i) (hcomp i) (hconv i) _

private lemma resourceModLag_eg_step_eq (hh : ∀ i, Differentiable ℝ (h i))
    (y yM : ResourceSpace q) (z zM lam lamM : ConsensusSpace N m) :
    WithLp.toLp 2 (WithLp.toLp 2 fun i ↦ GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i)
          (hconv i) (y i - α • (∇ (h i) (yM i) + Matrix.toEuclideanLin (W i)ᵀ (lamM i))),
        WithLp.toLp 2 fun i ↦ z i + α • ∑ j ∈ G.neighborFinset i, (lamM i - lamM j)) =
      GameTheory.hilbertProjection (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
        (nonempty_res hne) (complete_res hcomp) (convex_res hconv) (WithLp.toLp 2 (y, z) -
          α • ∇ (fun yz' ↦ resourceModLag G h W d yz' lamM) (WithLp.toLp 2 (yM, zM))) ∧
      (WithLp.toLp 2 fun i ↦ lam i + α • (Matrix.toEuclideanLin (W i) (yM i) - d i -
          ∑ j ∈ G.neighborFinset i, (zM i - zM j + lamM i - lamM j))) =
      GameTheory.hilbertProjection (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty
        isClosed_univ.isComplete convex_univ
        (lam + α • ∇ (fun lam' ↦ resourceModLag G h W d (WithLp.toLp 2 (yM, zM)) lam') lamM) := by
  constructor
  · rw [hilbertProjection_prodSetLp (nonempty_piSetLp hne) (isComplete_piSetLp hcomp)
      (convex_piSetLp hconv) Set.univ_nonempty isClosed_univ.isComplete convex_univ]
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
    · rw [hilbertProjection_piSetLp hne hcomp hconv]
      refine congrArg (WithLp.toLp 2) (funext fun i ↦
        congrArg (GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)) ?_)
      dsimp only
      rw [WithLp.sub_fst, WithLp.smul_fst,
        gradient_resourceModLag_fst G W d (fun j ↦ hh j _) lamM]
      simp only [WithLp.toLp_fst, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        blockDiagTransposeVec_apply]
    · rw [GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _), WithLp.sub_snd,
        WithLp.smul_snd, gradient_resourceModLag_fst G W d (fun j ↦ hh j _) lamM]
      dsimp only
      refine PiLp.ext fun i ↦ ?_
      simp only [WithLp.toLp_snd, PiLp.add_apply, PiLp.smul_apply,
        smul_neg, sub_neg_eq_add, kronIdMap_lapMatrix_apply]
  · rw [GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _), gradient_resourceModLag_snd]
    dsimp only
    refine PiLp.ext fun i ↦ ?_
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, blockDiagVec_apply, kronIdMap_lapMatrix_apply]
    congr 3
    exact Finset.sum_congr rfl fun j _ ↦ by abel

/-- Equivalence between distributed resource-allocation EG (iterates and midpoints) and
`primalDualEgPair` / `primalDualEgMidX` / `primalDualEgMidY` for `resourceModLag G h W d`. -/
theorem distResourceEg_eq_primalDualEg (hh : ∀ i, Differentiable ℝ (h i))
    (y₀ : ResourceSpace q) (z₀ lam₀ : ConsensusSpace N m) (k : ℕ) :
    let p := distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
    let q := primalDualEgPair (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
      (nonempty_res hne) (complete_res hcomp) (convex_res hconv)
      (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (resourceModLag G h W d) α (WithLp.toLp 2 (y₀, z₀)) lam₀ k
    (WithLp.toLp 2 (p.1, p.2.1), p.2.2) = q ∧
      WithLp.toLp 2 (distResourceEgMidY G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k,
          distResourceEgMidZ G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k) =
        primalDualEgMidX (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
          (nonempty_res hne) (complete_res hcomp) (convex_res hconv)
          (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty isClosed_univ.isComplete
          convex_univ (resourceModLag G h W d) α (WithLp.toLp 2 (y₀, z₀)) lam₀ k ∧
      distResourceEgMidLam G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k =
        primalDualEgMidY (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
          (nonempty_res hne) (complete_res hcomp) (convex_res hconv)
          (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty isClosed_univ.isComplete
          convex_univ (resourceModLag G h W d) α (WithLp.toLp 2 (y₀, z₀)) lam₀ k := by
  have hiter : ∀ n,
      (WithLp.toLp 2 ((distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ n).1,
          (distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ n).2.1),
        (distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ n).2.2) =
      primalDualEgPair (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
        (nonempty_res hne) (complete_res hcomp) (convex_res hconv)
        (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (resourceModLag G h W d) α (WithLp.toLp 2 (y₀, z₀)) lam₀ n := by
    intro n; induction n with
    | zero => rfl
    | succ r hr =>
        rw [distResourceEgTriple_def G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ (r + 1),
          primalDualEgPair_def _ _ _ _ _ _ _ _ _ _ _ _ (r + 1)]
        set p := distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ r
        have h1 : WithLp.toLp 2 (p.1, p.2.1) = (primalDualEgPair
            (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
            (nonempty_res hne) (complete_res hcomp) (convex_res hconv)
            (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty isClosed_univ.isComplete
            convex_univ (resourceModLag G h W d) α (WithLp.toLp 2 (y₀, z₀)) lam₀ r).1 :=
          congrArg Prod.fst hr
        have h2 : p.2.2 = (primalDualEgPair
            (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
            (nonempty_res hne) (complete_res hcomp) (convex_res hconv)
            (Set.univ : Set (ConsensusSpace N m)) Set.univ_nonempty isClosed_univ.isComplete
            convex_univ (resourceModLag G h W d) α (WithLp.toLp 2 (y₀, z₀)) lam₀ r).2 :=
          congrArg Prod.snd hr
        let yM : ResourceSpace q := WithLp.toLp 2 fun i ↦
          GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i) (hconv i)
            (p.1 i - α • (∇ (h i) (p.1 i) + Matrix.toEuclideanLin (W i)ᵀ (p.2.2 i)))
        let zM : ConsensusSpace N m := WithLp.toLp 2 fun i ↦
          p.2.1 i + α • ∑ j ∈ G.neighborFinset i, (p.2.2 i - p.2.2 j)
        let lamM : ConsensusSpace N m := WithLp.toLp 2 fun i ↦
          p.2.2 i + α • (Matrix.toEuclideanLin (W i) (p.1 i) - d i -
            ∑ j ∈ G.neighborFinset i, (p.2.1 i - p.2.1 j + p.2.2 i - p.2.2 j))
        have hmid := resourceModLag_eg_step_eq G Ω hne hcomp hconv h W d α hh p.1 p.1 p.2.1 p.2.1
          p.2.2 p.2.2
        have hnext := resourceModLag_eg_step_eq G Ω hne hcomp hconv h W d α hh p.1 yM p.2.1 zM
          p.2.2 lamM
        dsimp only; rw [← h1, ← h2, ← hmid.1, ← hmid.2]
        exact Prod.ext hnext.1 hnext.2
  set p := distResourceEgTriple G Ω hne hcomp hconv h W d α y₀ z₀ lam₀ k
  refine ⟨hiter k, ?_, ?_⟩
  · rw [distResourceEgMidY_def, distResourceEgMidZ_def, primalDualEgMidX_def,
      distResourceEgY_def, distResourceEgZ_def, distResourceEgLam_def, primalDualEgX_def,
      primalDualEgY_def]
    dsimp only
    rw [← congrArg Prod.fst (hiter k), ← congrArg Prod.snd (hiter k)]
    exact (resourceModLag_eg_step_eq G Ω hne hcomp hconv h W d α hh p.1 p.1 p.2.1 p.2.1
      p.2.2 p.2.2).1
  · rw [distResourceEgMidLam_def, primalDualEgMidY_def, distResourceEgY_def, distResourceEgZ_def,
      distResourceEgLam_def, primalDualEgX_def, primalDualEgY_def]
    dsimp only
    rw [← congrArg Prod.fst (hiter k), ← congrArg Prod.snd (hiter k)]
    exact (resourceModLag_eg_step_eq G Ω hne hcomp hconv h W d α hh p.1 p.1 p.2.1 p.2.1
      p.2.2 p.2.2).2

end DistributedResourceEg

section DistributedResourceEgConvergence

/-- Convergence and sharp $O(1/T)$ midpoint ergodic Lagrangian gap bounds for distributed
resource-allocation EG under saddle-point existence and `α * resourceLipConst G l_h σ_W < 1`. -/
theorem dist_resource_eg_convergence {N m : ℕ} {q : Fin N → ℕ} (G : SimpleGraph (Fin N))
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
    {α : ℝ} (hα : 0 < α) (hstep : α * resourceLipConst G l_h σ_W < 1)
    {y₀ : ResourceSpace q} (hy₀ : y₀ ∈ piSetLp _ Ω) (z₀ lam₀ : ConsensusSpace N m) :
    (let ySeq := distResourceEgY G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α y₀ z₀ lam₀
    let zSeq := distResourceEgZ G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α y₀ z₀ lam₀
    let lamSeq := distResourceEgLam G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α y₀ z₀ lam₀
    let yHat := ergodicAvg
      (distResourceEgMidY G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α y₀ z₀ lam₀)
    let zHat := ergodicAvg
      (distResourceEgMidZ G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α y₀ z₀ lam₀)
    let lamHat := ergodicAvg
      (distResourceEgMidLam G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α y₀ z₀ lam₀)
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
  have hstep' : α * saddleBlockLipConst (max l_h 0)
      (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)
      (max σ_W 0 + Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian)
      (Matrix.largestEigenvalue (G.posSemidef_lapMatrix ℝ).isHermitian) < 1 := by
    rwa [saddleBlockLipConst_resourceModLag]
  obtain ⟨yzS, hyzS, lamS, hsS⟩ := hex
  have hprod := eg_saddle_convergence (nonempty_res hne) (isClosed_res hcl) (convex_res hconv)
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
  have heq := distResourceEg_eq_primalDualEg G Ω hne (fun i ↦ (hcl i).isComplete) hconv
    h W d α hh_diff y₀ z₀ lam₀
  exact distResource_conv_from_saddle_prod G
    (funext fun k ↦ by rw [distResourceEgY_def, primalDualEgX_def,
      ← congrArg (fun u ↦ u.1.fst) (heq k).1]; rfl)
    (funext fun k ↦ by rw [distResourceEgZ_def, primalDualEgX_def,
      ← congrArg (fun u ↦ u.1.snd) (heq k).1]; rfl)
    (funext fun k ↦ congrArg (fun u ↦ u.2) (heq k).1)
    (funext fun k ↦ by rw [← (heq k).2.1]; rfl)
    (funext fun k ↦ by rw [← (heq k).2.1]; rfl)
    (funext fun k ↦ (heq k).2.2) hprod

/-- Slater-qualified convergence theorem for distributed resource-allocation EG on a
connected graph `G`. -/
theorem dist_resource_eg_convergence_of_slater {N m : ℕ} {q : Fin N → ℕ}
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
    {α : ℝ} (hα : 0 < α) (hstep : α * resourceLipConst G l_h σ_W < 1)
    {y₀ : ResourceSpace q} (hy₀ : y₀ ∈ piSetLp _ Ω) (z₀ lam₀ : ConsensusSpace N m) :
    (let ySeq := distResourceEgY G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α y₀ z₀ lam₀
    let zSeq := distResourceEgZ G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α y₀ z₀ lam₀
    let lamSeq := distResourceEgLam G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α y₀ z₀ lam₀
    let yHat := ergodicAvg
      (distResourceEgMidY G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α y₀ z₀ lam₀)
    let zHat := ergodicAvg
      (distResourceEgMidZ G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α y₀ z₀ lam₀)
    let lamHat := ergodicAvg
      (distResourceEgMidLam G Ω hne (fun i ↦ (hcl i).isComplete) hconv h W d α y₀ z₀ lam₀)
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
    dist_resource_eg_convergence G hne hcl hconv hh_conv hh_diff hh_lip hW d
      (exists_resource_saddle_of_slater G hG hconv hh_conv hopt hslater hsurj)
      hα hstep hy₀ z₀ lam₀
  exact ⟨⟨yInf, zInf, lamInf, hyInf, hs, hsol hG, hty, htz, htl⟩,
    fun yzS hyzS lamS hsS ↦ ⟨(hbd yzS hyzS lamS hsS).1 hG, (hbd yzS hyzS lamS hsS).2⟩⟩

end DistributedResourceEgConvergence

end Papers.arxiv_2307_07318
