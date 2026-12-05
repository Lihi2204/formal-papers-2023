module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Binghui Peng, "Memory-Query
   Tradeoffs for Randomized Convex Optimization", arXiv:2306.12534v1,
   https://arxiv.org/abs/2306.12534v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.Lipschitz
public import PaperLib.Statistics.HighDimensional.SpherePacking
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Core Definitions for Memory-Query Tradeoffs in Randomized Convex Optimization

This module defines the mathematical models and objects of Xi Chen and Binghui Peng,
*Memory-Query Tradeoffs for Randomized Convex Optimization* (`arXiv:2306.12534`):

- First-order subgradient oracles on the Euclidean unit ball `Metric.closedBall 0 1` via
  `TauCeti.subdifferential`, together with deterministic and randomized `S`-bit, `T`-query
  convex optimization algorithms (`DetConvexOptAlg`, `RandConvexOptAlg`) and Yao's minimax
  averaging reduction over finite families of instances.
- Sign matrices `SignMatrix m d`, row vectors (`rowVec`), infinity-norm matrix-vector products
  (`matMulInfNorm`), and deterministic `(k, n)`-communication protocols for the
  `(s, ξ)`-correlated orthogonal vector game (`DetCOVGProtocol`).
- Answer tables (`answerTable`), orthogonal entry sets (`orthEntries`), maximum `α`-separated
  subsets (`alphaCover`), `γ`-robustly linearly independent sequences (`IsRLI`), and three-way
  row partitions (`RowPartition`, `reassemble`).
-/

public section

noncomputable section

open MeasureTheory Metric Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2306_12534

/-! ### 0. Uniform Finite Counting Helpers -/

/-- The cardinality of `{x : ι | p x}` for any predicate `p` on a finite type `ι`. -/
def countPred {ι : Type*} [Fintype ι] (p : ι → Prop) : ℕ :=
  let _ : DecidablePred p := Classical.decPred p
  (Finset.univ.filter p).card

/-- Evaluation of `countPred` for any decidable predicate `p`. -/
theorem countPred_eq_card_filter {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    countPred p = (Finset.univ.filter p).card := by
  unfold countPred
  dsimp only
  congr 1
  ext x
  simp

/-- Equivalence congruence for `countPred`. -/
theorem countPred_congr {ι : Type*} [Fintype ι] {p q : ι → Prop} (h : ∀ x, p x ↔ q x) :
    countPred p = countPred q := by
  classical
  rw [countPred_eq_card_filter, countPred_eq_card_filter]
  congr 1
  ext x
  simp [h x]

/-- Monotonicity of `countPred`. -/
theorem countPred_mono {ι : Type*} [Fintype ι] {p q : ι → Prop} (h : ∀ x, p x → q x) :
    countPred p ≤ countPred q := by
  classical
  rw [countPred_eq_card_filter, countPred_eq_card_filter]
  exact Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx

/-- Uniform probability of a predicate `p` on a finite type `ι`: `countPred p / |ι|`. -/
def uniformProb {ι : Type*} [Fintype ι] (p : ι → Prop) : ℝ :=
  (countPred p : ℝ) / (Fintype.card ι : ℝ)

/-- Explicit formula for `uniformProb` in terms of `countPred`. -/
theorem uniformProb_eq_div {ι : Type*} [Fintype ι] (p : ι → Prop) :
    uniformProb p = (countPred p : ℝ) / (Fintype.card ι : ℝ) := by
  rfl

/-- `uniformProb` of the constantly true predicate on a nonempty finite type is `1`. -/
theorem uniformProb_const_true {ι : Type*} [Fintype ι] [Nonempty ι] :
    uniformProb (fun _ : ι => True) = 1 := by
  unfold uniformProb
  rw [countPred_eq_card_filter]
  have hpos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hpos]

/-- `uniformProb` of the constantly false predicate is `0`. -/
theorem uniformProb_const_false {ι : Type*} [Fintype ι] :
    uniformProb (fun _ : ι => False) = 0 := by
  unfold uniformProb
  rw [countPred_eq_card_filter]
  simp

/-- `uniformProb` is at most `1`. -/
theorem uniformProb_le_one {ι : Type*} [Fintype ι] (p : ι → Prop) :
    uniformProb p ≤ 1 := by
  classical
  unfold uniformProb
  rw [countPred_eq_card_filter]
  by_cases h0 : Fintype.card ι = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast (Finset.card_filter_le Finset.univ p).trans_eq Finset.card_univ

/-- Congruence for `uniformProb`. -/
theorem uniformProb_congr {ι : Type*} [Fintype ι] {p q : ι → Prop} (h : ∀ x, p x ↔ q x) :
    uniformProb p = uniformProb q := by
  simp only [uniformProb, countPred_congr h]

/-- Monotonicity for `uniformProb`. -/
theorem uniformProb_mono {ι : Type*} [Fintype ι] {p q : ι → Prop} (h : ∀ x, p x → q x) :
    uniformProb p ≤ uniformProb q := by
  unfold uniformProb
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (countPred_mono h)) (Nat.cast_nonneg _)

/-- `uniformProb` is always nonnegative. -/
theorem uniformProb_nonneg {ι : Type*} [Fintype ι] (p : ι → Prop) :
    0 ≤ uniformProb p := by
  unfold uniformProb
  positivity

/-- Complement identity `uniformProb p + uniformProb (fun x => ¬ p x) = 1` on a nonempty
finite type. -/
theorem uniformProb_add_compl {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → Prop) :
    uniformProb p + uniformProb (fun x => ¬ p x) = 1 := by
  classical
  unfold uniformProb
  rw [countPred_eq_card_filter, countPred_eq_card_filter, ← add_div, ← Nat.cast_add]
  have hsum : (Finset.univ.filter p).card + (Finset.univ.filter fun x => ¬ p x).card =
      Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp),
      Finset.filter_union_filter_not_eq, Finset.card_univ]
  rw [hsum]
  have hpos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact div_self hpos

/-- Union bound for `uniformProb` of a disjunction. -/
theorem uniformProb_or_le {ι : Type*} [Fintype ι] (p q : ι → Prop) :
    uniformProb (fun x => p x ∨ q x) ≤ uniformProb p + uniformProb q := by
  classical
  unfold uniformProb
  rw [countPred_eq_card_filter, countPred_eq_card_filter, countPred_eq_card_filter, ← add_div,
    ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun x : ι => p x ∨ q x) ⊆
      Finset.univ.filter p ∪ Finset.univ.filter q := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact hx
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Finite union bound for `uniformProb` of an existential over a `Finset`. -/
theorem uniformProb_exists_le {ι κ : Type*} [Fintype ι] (s : Finset κ) (p : κ → ι → Prop) :
    uniformProb (fun x => ∃ k ∈ s, p k x) ≤ ∑ k ∈ s, uniformProb (p k) := by
  classical
  unfold uniformProb
  rw [countPred_eq_card_filter, ← Finset.sum_div]
  simp_rw [countPred_eq_card_filter]
  rw [← Nat.cast_sum]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun x : ι => ∃ k ∈ s, p k x) ⊆
      s.biUnion (fun k => Finset.univ.filter (p k)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-! ### 1. Euclidean Ball, Subdifferentials, and First-Order Convex Optimization -/

/-- The `d`-dimensional closed Euclidean unit ball $\mathbb{B}^d$. -/
abbrev unitBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 1

/-- Membership in `unitBall d` is equivalent to `‖x‖ ≤ 1`. -/
theorem mem_unitBall_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitBall d ↔ ‖x‖ ≤ 1 := by
  simp [unitBall, Metric.mem_closedBall, dist_zero_right]

/-- The origin belongs to `unitBall d`. -/
theorem zero_mem_unitBall (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitBall d := by
  rw [mem_unitBall_iff, norm_zero]
  norm_num

/-- The `d`-dimensional Euclidean unit sphere $\mathbb{S}^{d-1}$. -/
abbrev unitSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.sphere 0 1

/-- The inner-product bilinear pairing on `EuclideanSpace ℝ (Fin d)` used with
`TauCeti.subdifferential`. -/
def euclidInnerPairing (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
  innerₗ (EuclideanSpace ℝ (Fin d))

/-- The subdifferential $\partial F(x)$ of a function $F : \mathbb{B}^d \to \mathbb{R}$ at $x$,
defined via `TauCeti.subdifferential` on the extended function taking value $\top$ outside
$\mathbb{B}^d$. -/
def subdifferentialOnBall {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  let _ : DecidablePred (· ∈ unitBall d) := Classical.decPred _
  TauCeti.subdifferential (euclidInnerPairing d)
    (fun z => if z ∈ unitBall d then (F z : EReal) else ⊤) x

/-- Characterization of `subdifferentialOnBall` at a point `x ∈ unitBall d`. -/
theorem mem_subdifferentialOnBall_iff {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitBall d) :
    g ∈ subdifferentialOnBall F x ↔
      ∀ y ∈ unitBall d, F x + ⟪y - x, g⟫_ℝ ≤ F y := by
  classical
  have h := TauCeti.mem_subdifferential_ite_iff (euclidInnerPairing d) (u := F) (y := g) hx
  simpa [subdifferentialOnBall, euclidInnerPairing, inner_sub_left] using h

/-- Any global subgradient in `TauCeti.subdifferential` of `F : ℝ^d → ℝ` is a subgradient on
`unitBall d`. -/
theorem mem_subdifferentialOnBall_of_global {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitBall d)
    (hg : g ∈ TauCeti.subdifferential (euclidInnerPairing d) (fun z => (F z : EReal)) x) :
    g ∈ subdifferentialOnBall F x := by
  rw [mem_subdifferentialOnBall_iff hx]
  have hglob := (TauCeti.mem_subdifferential_coe_iff (euclidInnerPairing d) F).mp hg
  exact fun y _ => hglob y

/-- A valid first-order instance on $\mathbb{B}^d$: a convex, $1$-Lipschitz function together
with a subgradient oracle returning a subgradient at every point of $\mathbb{B}^d$. -/
@[ext]
structure ValidFirstOrderInstance (d : ℕ) where
  /-- Objective function $F : \mathbb{R}^d \to \mathbb{R}$ evaluated on $\mathbb{B}^d$. -/
  obj : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Subgradient oracle $\mathbf{g} : \mathbb{R}^d \to \mathbb{R}^d$. -/
  subgrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Convexity of `obj` on the closed unit ball $\mathbb{B}^d$. -/
  convexOn_ball : ConvexOn ℝ (unitBall d) obj
  /-- `1`-Lipschitz continuity of `obj` on the closed unit ball $\mathbb{B}^d$. -/
  lipschitzOn_ball : LipschitzOnWith 1 obj (unitBall d)
  /-- Oracle soundness: `subgrad x ∈ ∂ obj(x)` for every $x \in \mathbb{B}^d$. -/
  subgrad_mem : ∀ x ∈ unitBall d, subgrad x ∈ subdifferentialOnBall obj x

/-- A deterministic `S`-bit memory, `T`-query convex optimization algorithm with first-order
oracle access (Definition in Section 3 / Preliminaries of `arXiv:2306.12534`). Query and memory
transition functions may depend on the round index `t : Fin T`, generalizing time-homogeneous
algorithms. -/
@[ext]
structure DetConvexOptAlg (d S T : ℕ) where
  /-- Initial memory state $\mathbf{M}_0 \in \{0, 1\}^S$. -/
  initMem : Fin S → Bool
  /-- Query selected at iteration `t` from the current `S`-bit memory state. -/
  query : Fin T → (Fin S → Bool) → EuclideanSpace ℝ (Fin d)
  /-- Every query point lies in the unit ball $\mathbb{B}^d$. -/
  query_mem_ball : ∀ t M, query t M ∈ unitBall d
  /-- Memory transition updating the `S`-bit state from the oracle answer `(F(x_t), g(x_t))`. -/
  update : Fin T → (Fin S → Bool) → ℝ → EuclideanSpace ℝ (Fin d) → (Fin S → Bool)
  /-- Final output point selected from the memory state after `T` queries. -/
  output : (Fin S → Bool) → EuclideanSpace ℝ (Fin d)
  /-- The final output point lies in the unit ball $\mathbb{B}^d$. -/
  output_mem_ball : ∀ M, output M ∈ unitBall d

namespace DetConvexOptAlg

variable {d S T : ℕ}

/-- Memory state of `alg` after `k` completed iterations (`0 ≤ k ≤ T`) when interacting with
oracle `(F, g)`. -/
def memAt (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (k : ℕ) → (hk : k ≤ T) → (Fin S → Bool)
  | 0, _ => alg.initMem
  | k + 1, hk =>
      let M := alg.memAt F g k (Nat.le_of_succ_le hk)
      let t : Fin T := ⟨k, hk⟩
      let x := alg.query t M
      alg.update t M (F x) (g x)

/-- Query submitted by `alg` at iteration `t : Fin T`. -/
def queryAt (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin T) : EuclideanSpace ℝ (Fin d) :=
  alg.query t (alg.memAt F g t.1 (Nat.le_of_lt t.2))

/-- `queryAt` evaluates `alg.query` on the `t`-th memory state. -/
theorem queryAt_eq (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin T) :
    alg.queryAt F g t = alg.query t (alg.memAt F g t.1 (Nat.le_of_lt t.2)) := by
  rfl

/-- Every query submitted during execution lies in `unitBall d`. -/
theorem queryAt_mem_ball (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : Fin T) : alg.queryAt F g t ∈ unitBall d :=
  alg.query_mem_ball t _

/-- Final output point produced by `alg` after `T` queries. -/
def outputOn (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  alg.output (alg.memAt F g T le_rfl)

/-- `outputOn` evaluates `alg.output` on the final memory state. -/
theorem outputOn_eq (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    alg.outputOn F g = alg.output (alg.memAt F g T le_rfl) := by
  rfl

/-- The output point always lies in `unitBall d`. -/
theorem outputOn_mem_ball (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    alg.outputOn F g ∈ unitBall d :=
  alg.output_mem_ball _

/-- Predicate asserting that `alg` outputs an `ε`-optimal point of `F` on `unitBall d`. -/
def IsEpsOptimal (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) : Prop :=
  F (alg.outputOn F g) - sInf (F '' unitBall d) ≤ ε

/-- Characterization of `IsEpsOptimal`. -/
theorem isEpsOptimal_iff (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) :
    alg.IsEpsOptimal F g ε ↔ F (alg.outputOn F g) - sInf (F '' unitBall d) ≤ ε := by
  rfl

/-- Initial memory state at step `0`. -/
theorem memAt_zero (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    alg.memAt F g 0 (Nat.zero_le T) = alg.initMem := by
  rfl

/-- Step identity for `memAt` at `k + 1`. -/
theorem memAt_succ (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k + 1 ≤ T) :
    alg.memAt F g (k + 1) hk =
      alg.update ⟨k, hk⟩ (alg.memAt F g k (Nat.le_of_succ_le hk))
        (F (alg.queryAt F g ⟨k, hk⟩)) (g (alg.queryAt F g ⟨k, hk⟩)) := by
  rfl

/-- If two oracles agree on all queries made by `alg` before round `k`, then `alg` reaches the
same memory state after `k` rounds. -/
theorem memAt_congr (alg : DetConvexOptAlg d S T)
    {F₁ F₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (k : ℕ) (hk : k ≤ T)
    (hagree : ∀ (j : Fin T), j.1 < k →
      F₁ (alg.queryAt F₁ g₁ j) = F₂ (alg.queryAt F₁ g₁ j) ∧
      g₁ (alg.queryAt F₁ g₁ j) = g₂ (alg.queryAt F₁ g₁ j)) :
    alg.memAt F₁ g₁ k hk = alg.memAt F₂ g₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k ≤ T := Nat.le_of_succ_le hk
      have hM : alg.memAt F₁ g₁ k hk' = alg.memAt F₂ g₂ k hk' :=
        ih hk' fun j hj => hagree j (Nat.lt_succ_of_lt hj)
      have hx : alg.queryAt F₁ g₁ ⟨k, hk⟩ = alg.queryAt F₂ g₂ ⟨k, hk⟩ := by
        simp only [queryAt, hM]
      obtain ⟨hF, hg⟩ := hagree ⟨k, hk⟩ (Nat.lt_succ_self k)
      rw [memAt_succ, memAt_succ, hM, ← hx, hF, hg]

/-- Append one final query equal to `alg.output`, increasing the query budget from `T` to
`T + 1` without changing the memory size or final output (Section 3, WLOG assumption). -/
def appendOutputQuery (alg : DetConvexOptAlg d S T) : DetConvexOptAlg d S (T + 1) where
  initMem := alg.initMem
  query := fun t M =>
    if ht : t.1 < T then alg.query ⟨t.1, ht⟩ M else alg.output M
  query_mem_ball := fun t M => by
    split_ifs with ht
    · exact alg.query_mem_ball ⟨t.1, ht⟩ M
    · exact alg.output_mem_ball M
  update := fun t M val grad =>
    if ht : t.1 < T then alg.update ⟨t.1, ht⟩ M val grad else M
  output := alg.output
  output_mem_ball := alg.output_mem_ball

/-- `appendOutputQuery` preserves `memAt` for all `k ≤ T`. -/
theorem appendOutputQuery_memAt (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k ≤ T) :
    alg.appendOutputQuery.memAt F g k (Nat.le_succ_of_le hk) = alg.memAt F g k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k ≤ T := Nat.le_of_succ_le hk
      have hlt : k < T := hk
      have hM := ih hk'
      rw [memAt_succ, memAt_succ]
      change (if ht : k < T then alg.update ⟨k, ht⟩ _ _ _ else _) = _
      simp only [hlt, ↓reduceDIte]
      have hq : alg.appendOutputQuery.queryAt F g ⟨k, Nat.le_succ_of_le hk⟩ =
          alg.queryAt F g ⟨k, hk⟩ := by
        unfold queryAt
        change (if ht : k < T then alg.query ⟨k, ht⟩ _ else _) = _
        simp only [hlt, ↓reduceDIte, hM]
      rw [hM, hq]

/-- The final query of `appendOutputQuery` equals `alg.outputOn F g`. -/
theorem appendOutputQuery_last_query (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    alg.appendOutputQuery.queryAt F g ⟨T, Nat.lt_succ_self T⟩ = alg.outputOn F g := by
  unfold queryAt outputOn
  change (if ht : T < T then _ else alg.output _) = _
  simp only [lt_irrefl, ↓reduceDIte]
  rw [alg.appendOutputQuery_memAt F g T le_rfl]

/-- `appendOutputQuery` produces the same final output as `alg`. -/
theorem appendOutputQuery_outputOn (alg : DetConvexOptAlg d S T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    alg.appendOutputQuery.outputOn F g = alg.outputOn F g := by
  unfold outputOn
  rw [memAt_succ]
  change alg.output (if ht : T < T then _ else _) = _
  simp only [lt_irrefl, ↓reduceDIte]
  rw [alg.appendOutputQuery_memAt F g T le_rfl]

/-- Simulating `alg` starting from memory state `M₀` at round `start` for `j` steps
given a sequence of oracle return values `vals` and subgradients `grads`. -/
def runFrom (alg : DetConvexOptAlg d S T) (start : ℕ) (M₀ : Fin S → Bool)
    (vals : ℕ → ℝ) (grads : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → (Fin S → Bool)
  | 0 => M₀
  | j + 1 =>
      let M := alg.runFrom start M₀ vals grads j
      if h : start + j < T then
        alg.update ⟨start + j, h⟩ M (vals j) (grads j)
      else
        M

/-- Zero-step evaluation of `runFrom`. -/
@[simp]
theorem runFrom_zero (alg : DetConvexOptAlg d S T) (start : ℕ) (M₀ : Fin S → Bool)
    (vals : ℕ → ℝ) (grads : ℕ → EuclideanSpace ℝ (Fin d)) :
    alg.runFrom start M₀ vals grads 0 = M₀ := by
  rfl

/-- Successor-step evaluation of `runFrom`. -/
theorem runFrom_succ (alg : DetConvexOptAlg d S T) (start : ℕ) (M₀ : Fin S → Bool)
    (vals : ℕ → ℝ) (grads : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    alg.runFrom start M₀ vals grads (j + 1) =
      if h : start + j < T then
        alg.update ⟨start + j, h⟩ (alg.runFrom start M₀ vals grads j) (vals j) (grads j)
      else
        alg.runFrom start M₀ vals grads j := by
  rfl

end DetConvexOptAlg

/-- A randomized `S`-bit, `T`-query convex optimization algorithm: a probability distribution
over deterministic `S`-bit, `T`-query algorithms. -/
structure RandConvexOptAlg.{u} (d S T : ℕ) where
  /-- Probability sample space carrying the algorithm's randomness. -/
  Ω : Type u
  /-- Measurable space structure on `Ω`. -/
  instMeas : MeasurableSpace Ω
  /-- Probability distribution on `Ω`. -/
  μ : @Measure Ω instMeas
  /-- Proof that `μ` is a probability measure. -/
  instProb : @IsProbabilityMeasure Ω instMeas μ
  /-- Deterministic algorithm selected by each random outcome `ω : Ω`. -/
  alg : Ω → DetConvexOptAlg d S T

attribute [instance] RandConvexOptAlg.instMeas RandConvexOptAlg.instProb

/-- A randomized algorithm finds an `ε`-optimal point with probability at least `p` if for every
valid `1`-Lipschitz convex first-order instance on $\mathbb{B}^d$, the success event is
measurable and has probability at least `p`. -/
def RandConvexOptAlg.Succeeds {d S T : ℕ} (R : RandConvexOptAlg d S T) (ε p : ℝ) : Prop :=
  ∀ I : ValidFirstOrderInstance d,
    MeasurableSet {ω : R.Ω | (R.alg ω).IsEpsOptimal I.obj I.subgrad ε} ∧
    p ≤ R.μ.real {ω : R.Ω | (R.alg ω).IsEpsOptimal I.obj I.subgrad ε}

/-- Characterization of `RandConvexOptAlg.Succeeds`. -/
theorem RandConvexOptAlg.succeeds_iff {d S T : ℕ} (R : RandConvexOptAlg d S T) (ε p : ℝ) :
    R.Succeeds ε p ↔
      ∀ I : ValidFirstOrderInstance d,
        MeasurableSet {ω : R.Ω | (R.alg ω).IsEpsOptimal I.obj I.subgrad ε} ∧
        p ≤ R.μ.real {ω : R.Ω | (R.alg ω).IsEpsOptimal I.obj I.subgrad ε} := by
  rfl

/-- **Yao's averaging principle**: if a randomized algorithm succeeds with probability at least
`p` on every valid first-order instance in a nonempty finite family `ι → ValidFirstOrderInstance d`,
then there exists a single deterministic algorithm succeeding on at least a `p`-fraction of
instances in the family. -/
theorem RandConvexOptAlg.exists_det_of_succeeds {d S T : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (R : RandConvexOptAlg d S T) {ε p : ℝ} (hR : R.Succeeds ε p)
    (inst : ι → ValidFirstOrderInstance d) :
    ∃ A : DetConvexOptAlg d S T,
      p ≤ uniformProb (fun i : ι => A.IsEpsOptimal (inst i).obj (inst i).subgrad ε) := by
  classical
  let E : ι → Set R.Ω := fun i =>
    {ω : R.Ω | (R.alg ω).IsEpsOptimal (inst i).obj (inst i).subgrad ε}
  have hmeas : ∀ i, MeasurableSet (E i) := fun i => (hR (inst i)).1
  have hprob : ∀ i, p ≤ R.μ.real (E i) := fun i => (hR (inst i)).2
  let f : ι → R.Ω → ℝ := fun i => (E i).indicator (fun _ => (1 : ℝ))
  have hint : ∀ i, Integrable (f i) R.μ := fun i =>
    (integrable_const (1 : ℝ)).indicator (hmeas i)
  have hint_eq : ∀ i, ∫ ω, f i ω ∂R.μ = R.μ.real (E i) := fun i =>
    integral_indicator_one (hmeas i)
  let g : R.Ω → ℝ := fun ω => ∑ i : ι, f i ω
  have hsum_int : ∫ ω, g ω ∂R.μ = ∑ i : ι, R.μ.real (E i) := by
    simp only [g]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    exact Finset.sum_congr rfl fun i _ => hint_eq i
  have hge : p * (Fintype.card ι : ℝ) ≤ ∫ ω, g ω ∂R.μ := by
    rw [hsum_int]
    calc
      p * (Fintype.card ι : ℝ) = ∑ _i : ι, p := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i : ι, R.μ.real (E i) := Finset.sum_le_sum fun i _ => hprob i
  have hg_int : Integrable g R.μ := integrable_finsetSum _ (fun i _ => hint i)
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_contra hnone
  push Not at hnone
  have hlt : ∀ ω : R.Ω, g ω < p * (Fintype.card ι : ℝ) := fun ω => by
    have hcard : g ω =
        (countPred (fun i : ι => (R.alg ω).IsEpsOptimal (inst i).obj (inst i).subgrad ε) : ℝ) := by
      rw [countPred_eq_card_filter]
      simp only [g, f, E, Set.indicator, Set.mem_ofPred_eq]
      rw [Finset.sum_boole]
    rw [hcard]
    have hlt_u := hnone (R.alg ω)
    unfold uniformProb at hlt_u
    exact (div_lt_iff₀ hcard_pos).mp hlt_u
  have hlt_int : ∫ ω, g ω ∂R.μ < ∫ _ω, (p * (Fintype.card ι : ℝ)) ∂R.μ := by
    have hconst : Integrable (fun _ : R.Ω => p * (Fintype.card ι : ℝ)) R.μ := integrable_const _
    have hsub : ∀ ω, 0 < p * (Fintype.card ι : ℝ) - g ω := fun ω => sub_pos.mpr (hlt ω)
    have hint_pos : 0 < ∫ ω, (p * (Fintype.card ι : ℝ) - g ω) ∂R.μ := by
      rw [integral_pos_iff_support_of_nonneg (fun ω => (hsub ω).le) (hconst.sub hg_int)]
      have hsupp : Function.support (fun ω => p * (Fintype.card ι : ℝ) - g ω) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun ω => (hsub ω).ne'
      rw [hsupp]
      exact pos_iff_ne_zero.mpr (by simp)
    rw [integral_sub hconst hg_int] at hint_pos
    linarith
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hlt_int
  linarith

/-! ### 2. Sign Matrices and the Correlated Orthogonal Vector Game -/

/-- An `m × d` sign matrix with entries in $\{-1, +1\}$, represented canonically as
`Fin m → Fin d → Bool`. -/
abbrev SignMatrix (m d : ℕ) := Fin m → Fin d → Bool

/-- Cardinality of `SignMatrix m d` is `2 ^ (m * d)`. -/
theorem card_signMatrix (m d : ℕ) : Fintype.card (SignMatrix m d) = 2 ^ (m * d) := by
  simp [SignMatrix, Fintype.card_pi, ← pow_mul, mul_comm]

/-- The `i`-th row of a sign matrix `A`, embedded into `EuclideanSpace ℝ (Fin d)` as a vector
in $\{-1, +1\}^d$ via `ProbabilityTheory.rademacherEuclideanVec`. -/
def rowVec {m d : ℕ} (A : SignMatrix m d) (i : Fin m) : EuclideanSpace ℝ (Fin d) :=
  ProbabilityTheory.rademacherEuclideanVec (Fin d) (A i)

/-- Explicit formula for `rowVec` as a Rademacher vector. -/
theorem rowVec_eq_rademacher {m d : ℕ} (A : SignMatrix m d) (i : Fin m) :
    rowVec A i = ProbabilityTheory.rademacherEuclideanVec (Fin d) (A i) := by
  rfl

/-- Every row of a sign matrix has Euclidean norm $\sqrt{d}$. -/
@[simp]
theorem norm_rowVec {m d : ℕ} (A : SignMatrix m d) (i : Fin m) :
    ‖rowVec A i‖ = Real.sqrt d := by
  simp [rowVec]

/-- Scaled Rademacher vector in $\frac{1}{\sqrt{d}}\{-1, 1\}^d \subseteq \mathbb{R}^d$. -/
def rademacherSphereVec (d : ℕ) (v : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (d : ℝ))⁻¹ • ProbabilityTheory.rademacherEuclideanVec (Fin d) v

/-- Explicit scaling formula for `rademacherSphereVec`. -/
theorem rademacherSphereVec_def (d : ℕ) (v : Fin d → Bool) :
    rademacherSphereVec d v =
      (Real.sqrt (d : ℝ))⁻¹ • ProbabilityTheory.rademacherEuclideanVec (Fin d) v := by
  rfl

/-- Coordinatewise evaluation of `rademacherSphereVec`. -/
@[simp]
theorem rademacherSphereVec_apply (d : ℕ) (v : Fin d → Bool) (i : Fin d) :
    rademacherSphereVec d v i = (Real.sqrt (d : ℝ))⁻¹ * if v i then (1 : ℝ) else -1 := by
  simp [rademacherSphereVec, ProbabilityTheory.rademacherEuclideanVec_apply]

/-- Every scaled Rademacher vector in dimension `d ≥ 1` has unit Euclidean norm. -/
theorem norm_rademacherSphereVec {d : ℕ} (hd : 1 ≤ d) (v : Fin d → Bool) :
    ‖rademacherSphereVec d v‖ = 1 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hnorm : ‖ProbabilityTheory.rademacherEuclideanVec (Fin d) v‖ = Real.sqrt (d : ℝ) := by
    simp
  rw [rademacherSphereVec, norm_smul, norm_inv, Real.norm_of_nonneg hsqrt_pos.le, hnorm,
    inv_mul_cancel₀ hsqrt_pos.ne']

/-- The infinity norm $\|\mathbf{A}\mathbf{x}\|_\infty = \max_{i < m} |\langle \mathbf{A}_i,
\mathbf{x} \rangle|$ of a sign matrix applied to a vector `x`. Returns `0` when `m = 0`. -/
def matMulInfNorm {m d : ℕ} (A : SignMatrix m d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : 0 < m then
    Finset.univ.sup' (⟨⟨0, h⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
      (fun i : Fin m => |⟪rowVec A i, x⟫_ℝ|)
  else
    0

/-- `matMulInfNorm` is always nonnegative. -/
theorem matMulInfNorm_nonneg {m d : ℕ} (A : SignMatrix m d) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ matMulInfNorm A x := by
  unfold matMulInfNorm
  split_ifs with h
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i : Fin m => |⟪rowVec A i, x⟫_ℝ|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Characterization of `matMulInfNorm A x ≤ ξ` for `0 ≤ ξ`. -/
theorem matMulInfNorm_le_iff {m d : ℕ} (A : SignMatrix m d) (x : EuclideanSpace ℝ (Fin d))
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    matMulInfNorm A x ≤ ξ ↔ ∀ i : Fin m, |⟪rowVec A i, x⟫_ℝ| ≤ ξ := by
  unfold matMulInfNorm
  split_ifs with h
  · constructor
    · intro hle i
      exact le_trans (Finset.le_sup' (fun j : Fin m => |⟪rowVec A j, x⟫_ℝ|) (Finset.mem_univ i)) hle
    · intro hle
      exact Finset.sup'_le _ _ fun i _ => hle i
  · have hm : m = 0 := Nat.eq_zero_of_not_pos h
    subst hm
    exact ⟨fun _ i => Fin.elim0 i, fun _ => hξ⟩

/-- Entrywise bound from `matMulInfNorm`. -/
theorem abs_inner_rowVec_le_matMulInfNorm {m d : ℕ} (A : SignMatrix m d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    |⟪rowVec A i, x⟫_ℝ| ≤ matMulInfNorm A x := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  unfold matMulInfNorm
  simp only [hm, ↓reduceDIte]
  exact Finset.le_sup' (fun j : Fin m => |⟪rowVec A j, x⟫_ℝ|) (Finset.mem_univ i)

/-- Positive homogeneity of `matMulInfNorm`. -/
theorem matMulInfNorm_smul {m d : ℕ} (A : SignMatrix m d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matMulInfNorm A (c • x) = |c| * matMulInfNorm A x := by
  by_cases hm : 0 < m
  · apply le_antisymm
    · rw [matMulInfNorm_le_iff A (c • x) (mul_nonneg (abs_nonneg c) (matMulInfNorm_nonneg A x))]
      intro i
      rw [inner_smul_right, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_inner_rowVec_le_matMulInfNorm A x i) (abs_nonneg c)
    · by_cases hc : c = 0
      · subst hc
        simp only [zero_smul, abs_zero, zero_mul]
        exact matMulInfNorm_nonneg A 0
      · have hpos : 0 < |c| := abs_pos.mpr hc
        rw [← le_div_iff₀' hpos,
          matMulInfNorm_le_iff A x (div_nonneg (matMulInfNorm_nonneg A (c • x)) hpos.le)]
        intro i
        rw [le_div_iff₀' hpos, ← abs_mul, ← inner_smul_right]
        exact abs_inner_rowVec_le_matMulInfNorm A (c • x) i
  · unfold matMulInfNorm
    simp [hm]

/-- Submatrix extracted from `A : SignMatrix m d` by a row index map `f : Fin m' → Fin m`. -/
def submatrixRows {m m' d : ℕ} (A : SignMatrix m d) (f : Fin m' → Fin m) : SignMatrix m' d :=
  fun i => A (f i)

/-- Entrywise evaluation of `submatrixRows`. -/
@[simp]
theorem submatrixRows_apply {m m' d : ℕ} (A : SignMatrix m d) (f : Fin m' → Fin m) (i : Fin m') :
    submatrixRows A f i = A (f i) := by
  rfl

/-- Restricting rows never increases `matMulInfNorm`. -/
theorem matMulInfNorm_submatrixRows_le {m m' d : ℕ} (A : SignMatrix m d) (f : Fin m' → Fin m)
    (x : EuclideanSpace ℝ (Fin d)) :
    matMulInfNorm (submatrixRows A f) x ≤ matMulInfNorm A x := by
  rw [matMulInfNorm_le_iff _ _ (matMulInfNorm_nonneg A x)]
  intro i
  exact abs_inner_rowVec_le_matMulInfNorm A x (f i)

/-- A deterministic `(k, n)`-communication protocol for the correlated orthogonal vector game
(Definition in Section 2.1 and Section 4 of `arXiv:2306.12534`).
Alice receives $\mathbf{A} \in \{-1, 1\}^{\lfloor d/2 \rfloor \times d}$ and Bob receives
$\mathbf{v} \in \frac{1}{\sqrt{d}}\{-1, 1\}^d$.
Round 1: Alice sends `dk` bits.
Round 2: Bob sends `v`.
Round 3: Alice sends `n` elements of $\mathrm{row}(\mathbf{A}) \cup \{\mathsf{nil}\}$.
Output: Bob outputs a vector in $\mathbb{B}^d$. -/
@[ext]
structure DetCOVGProtocol (d k n : ℕ) where
  /-- Round 1 message of length `d * k` sent by Alice from `A`. -/
  msg : SignMatrix (d / 2) d → (Fin (d * k) → Bool)
  /-- Round 3 message of `n` optional rows sent by Alice from `(A, v)`. -/
  rows : SignMatrix (d / 2) d → (Fin d → Bool) → (Fin n → Option (Fin d → Bool))
  /-- Every non-`none` row sent in Round 3 is a row of `A`. -/
  rows_mem : ∀ A v j r, rows A v j = some r → ∃ i : Fin (d / 2), A i = r
  /-- Bob's output map from Round 1 message, `v`, and Round 3 rows. -/
  bobOut : (Fin (d * k) → Bool) → (Fin d → Bool) →
    (Fin n → Option (Fin d → Bool)) → EuclideanSpace ℝ (Fin d)
  /-- Bob always outputs a vector in the unit ball $\mathbb{B}^d$. -/
  bobOut_mem_ball : ∀ M v R, bobOut M v R ∈ unitBall d

namespace DetCOVGProtocol

variable {d k n : ℕ}

/-- Bob's actual output $\mathbf{x}_{\mathbf{A}, \mathbf{v}}$ on input pair `(A, v)`. -/
def output (P : DetCOVGProtocol d k n) (A : SignMatrix (d / 2) d) (v : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  P.bobOut (P.msg A) v (P.rows A v)

/-- Evaluation formula for `DetCOVGProtocol.output`. -/
theorem output_eq (P : DetCOVGProtocol d k n) (A : SignMatrix (d / 2) d) (v : Fin d → Bool) :
    P.output A v = P.bobOut (P.msg A) v (P.rows A v) := by
  rfl

/-- Bob's output always lies in `unitBall d`. -/
theorem output_mem_ball (P : DetCOVGProtocol d k n) (A : SignMatrix (d / 2) d) (v : Fin d → Bool) :
    P.output A v ∈ unitBall d :=
  P.bobOut_mem_ball _ _ _

/-- Success predicate of `P` on a single input pair `(A, v)` for the `(s, ξ)`-game:
$\|\mathbf{A}\mathbf{x}\|_\infty \le \xi$ and $|\langle \mathbf{v}, \mathbf{x} \rangle| \ge
\sqrt{s / d}$. -/
def SucceedsOn (P : DetCOVGProtocol d k n) (s ξ : ℝ)
    (A : SignMatrix (d / 2) d) (v : Fin d → Bool) : Prop :=
  matMulInfNorm A (P.output A v) ≤ ξ ∧
    Real.sqrt (s / (d : ℝ)) ≤ |⟪rademacherSphereVec d v, P.output A v⟫_ℝ|

/-- Characterization of `DetCOVGProtocol.SucceedsOn`. -/
theorem succeedsOn_iff (P : DetCOVGProtocol d k n) (s ξ : ℝ)
    (A : SignMatrix (d / 2) d) (v : Fin d → Bool) :
    P.SucceedsOn s ξ A v ↔
      matMulInfNorm A (P.output A v) ≤ ξ ∧
        Real.sqrt (s / (d : ℝ)) ≤
          |⟪rademacherSphereVec d v, P.output A v⟫_ℝ| := by
  rfl

/-- The fraction of input pairs `(A, v)` on which `P` succeeds in the `(s, ξ)`-game. -/
def successProb (P : DetCOVGProtocol d k n) (s ξ : ℝ) : ℝ :=
  uniformProb (fun p : SignMatrix (d / 2) d × (Fin d → Bool) => P.SucceedsOn s ξ p.1 p.2)

/-- Uniform-probability formula for `DetCOVGProtocol.successProb`. -/
theorem successProb_eq (P : DetCOVGProtocol d k n) (s ξ : ℝ) :
    P.successProb s ξ =
      uniformProb (fun p : SignMatrix (d / 2) d × (Fin d → Bool) => P.SucceedsOn s ξ p.1 p.2) := by
  rfl

/-- `P` solves the `(s, ξ)`-correlated orthogonal vector game with probability at least `p`. -/
def Succeeds (P : DetCOVGProtocol d k n) (s ξ p : ℝ) : Prop :=
  p ≤ P.successProb s ξ

/-- Characterization of `DetCOVGProtocol.Succeeds`. -/
theorem succeeds_iff (P : DetCOVGProtocol d k n) (s ξ p : ℝ) :
    P.Succeeds s ξ p ↔ p ≤ P.successProb s ξ := by
  rfl

/-- A protocol `P` always outputs unit vectors (`‖bobOut M v R‖ = 1`). -/
def IsUnitOutput (P : DetCOVGProtocol d k n) : Prop :=
  ∀ M v R, ‖P.bobOut M v R‖ = 1

/-- Characterization of `DetCOVGProtocol.IsUnitOutput`. -/
theorem isUnitOutput_iff (P : DetCOVGProtocol d k n) :
    P.IsUnitOutput ↔ ∀ M v R, ‖P.bobOut M v R‖ = 1 := by
  rfl

/-- Padding a `(k, n)`-protocol to a `(k', n)`-protocol when `k ≤ k'`, preserving success
probability identically. -/
def padMsg (P : DetCOVGProtocol d k n) {k' : ℕ} (hk : k ≤ k') : DetCOVGProtocol d k' n where
  msg := fun A i =>
    if hi : i.1 < d * k then P.msg A ⟨i.1, hi⟩ else false
  rows := P.rows
  rows_mem := P.rows_mem
  bobOut := fun M v R =>
    P.bobOut (fun i => M ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.mul_le_mul_left d hk)⟩) v R
  bobOut_mem_ball := fun _M v R => P.bobOut_mem_ball _ v R

/-- `padMsg` produces the exact same output on every `(A, v)`. -/
theorem padMsg_output (P : DetCOVGProtocol d k n) {k' : ℕ} (hk : k ≤ k')
    (A : SignMatrix (d / 2) d) (v : Fin d → Bool) :
    (P.padMsg hk).output A v = P.output A v := by
  simp only [padMsg, output]
  congr 1
  funext i
  simp [i.2]

/-- `padMsg` preserves `Succeeds`. -/
theorem padMsg_succeeds (P : DetCOVGProtocol d k n) {k' : ℕ} (hk : k ≤ k') {s ξ p : ℝ}
    (hP : P.Succeeds s ξ p) : (P.padMsg hk).Succeeds s ξ p := by
  have heq : (P.padMsg hk).successProb s ξ = P.successProb s ξ :=
    uniformProb_congr fun p => by simp only [SucceedsOn, padMsg_output]
  simpa only [Succeeds, heq] using hP

/-- Padding a `(k, n)`-protocol to a `(k, n')`-protocol when `n ≤ n'`. -/
def padRows (P : DetCOVGProtocol d k n) {n' : ℕ} (hn : n ≤ n') : DetCOVGProtocol d k n' where
  msg := P.msg
  rows := fun A v j =>
    if hj : j.1 < n then P.rows A v ⟨j.1, hj⟩ else none
  rows_mem := fun A v j r hr => by
    split_ifs at hr with hj
    exact P.rows_mem A v ⟨j.1, hj⟩ r hr
  bobOut := fun M v R =>
    P.bobOut M v (fun j => R ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩)
  bobOut_mem_ball := fun M v _R => P.bobOut_mem_ball M v _

/-- `padRows` produces the exact same output on every `(A, v)`. -/
theorem padRows_output (P : DetCOVGProtocol d k n) {n' : ℕ} (hn : n ≤ n')
    (A : SignMatrix (d / 2) d) (v : Fin d → Bool) :
    (P.padRows hn).output A v = P.output A v := by
  simp only [padRows, output]
  congr 1
  funext j
  simp [j.2]

/-- `padRows` preserves `Succeeds`. -/
theorem padRows_succeeds (P : DetCOVGProtocol d k n) {n' : ℕ} (hn : n ≤ n') {s ξ p : ℝ}
    (hP : P.Succeeds s ξ p) : (P.padRows hn).Succeeds s ξ p := by
  have heq : (P.padRows hn).successProb s ξ = P.successProb s ξ :=
    uniformProb_congr fun p => by simp only [SucceedsOn, padRows_output]
  simpa only [Succeeds, heq] using hP

end DetCOVGProtocol

/-! ### 3. Tables, Orthogonal Entries, and Maximum `α`-Separated Covers -/

/-- The row-tuple condition $\mathbf{R} \subseteq \mathrm{row}(\mathbf{B}) \cup \{\mathsf{nil}\}$
for a sign matrix `B : SignMatrix m d`. -/
def ValidRowTuple {m d n : ℕ} (B : SignMatrix m d) (R : Fin n → Option (Fin d → Bool)) : Prop :=
  ∀ j : Fin n, ∀ r, R j = some r → ∃ i : Fin m, B i = r

/-- Characterization of `ValidRowTuple`. -/
theorem validRowTuple_iff {m d n : ℕ} (B : SignMatrix m d) (R : Fin n → Option (Fin d → Bool)) :
    ValidRowTuple B R ↔ ∀ j : Fin n, ∀ r, R j = some r → ∃ i : Fin m, B i = r := by
  rfl

/-- The answer table $\mathsf{T}^{\mathbf{M}}(\mathbf{B}, V)$ of all possible outputs of Bob
given Round 1 message `M`, vectors `v ∈ V`, and `n` optional rows drawn from `B`
(Definition \ref{def:table}, `main.tex:1051-1058`). -/
def answerTable {d k n m : ℕ} (P : DetCOVGProtocol d k n)
    (M : Fin (d * k) → Bool) (B : SignMatrix m d) (V : Finset (Fin d → Bool)) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  let _ : DecidableEq (EuclideanSpace ℝ (Fin d)) := Classical.decEq _
  let _ : DecidablePred (ValidRowTuple B : (Fin n → Option (Fin d → Bool)) → Prop) :=
    Classical.decPred _
  (V ×ˢ (Finset.univ.filter (ValidRowTuple B))).image (fun p => P.bobOut M p.1 p.2)

/-- Membership characterization for `answerTable`. -/
theorem mem_answerTable_iff {d k n m : ℕ} (P : DetCOVGProtocol d k n)
    (M : Fin (d * k) → Bool) (B : SignMatrix m d) (V : Finset (Fin d → Bool))
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ answerTable P M B V ↔
      ∃ v ∈ V, ∃ R : Fin n → Option (Fin d → Bool),
        ValidRowTuple B R ∧ P.bobOut M v R = x := by
  classical
  simp only [answerTable, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨v, R, ⟨hv, hR⟩, hx⟩
    exact ⟨v, hv, R, hR, hx⟩
  · rintro ⟨v, hv, R, hR, hx⟩
    exact ⟨v, R, ⟨hv, hR⟩, hx⟩

/-- Every entry of `answerTable` for a unit-output protocol has unit norm. -/
theorem norm_eq_one_of_mem_answerTable {d k n m : ℕ} {P : DetCOVGProtocol d k n}
    (hU : P.IsUnitOutput) (M : Fin (d * k) → Bool) (B : SignMatrix m d)
    (V : Finset (Fin d → Bool)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ answerTable P M B V) : ‖x‖ = 1 := by
  obtain ⟨v, _, R, _, rfl⟩ := (mem_answerTable_iff P M B V).mp hx
  exact hU M v R

/-- Cardinality bound `|T^M(B, V)| ≤ |V| * (m + 1)^n` (used at the end of Lemma
\ref{lem:lower-size}). -/
theorem card_answerTable_le {d k n m : ℕ} (P : DetCOVGProtocol d k n)
    (M : Fin (d * k) → Bool) (B : SignMatrix m d) (V : Finset (Fin d → Bool)) :
    (answerTable P M B V).card ≤ V.card * (m + 1) ^ n := by
  classical
  let φ : (Fin n → Option (Fin m)) → (Fin n → Option (Fin d → Bool)) :=
    fun idx j => (idx j).map (fun i => B i)
  have hsub : Finset.univ.filter (ValidRowTuple B : (Fin n → Option (Fin d → Bool)) → Prop) ⊆
      Finset.univ.image φ := by
    intro R hR
    rw [Finset.mem_filter] at hR
    rw [Finset.mem_image]
    let idx : Fin n → Option (Fin m) := fun j =>
      match h : R j with
      | none => none
      | some r => some (Classical.choose (hR.2 j r h))
    refine ⟨idx, Finset.mem_univ _, ?_⟩
    funext j
    simp only [φ, idx]
    split
    · next h => exact h.symm
    · next r h =>
        simp only [Option.map_some]
        rw [Classical.choose_spec (hR.2 j r h), ← h]
  have hcardR : (Finset.univ.filter (ValidRowTuple B :
      (Fin n → Option (Fin d → Bool)) → Prop)).card ≤ (m + 1) ^ n := by
    calc
      (Finset.univ.filter (ValidRowTuple B :
          (Fin n → Option (Fin d → Bool)) → Prop)).card
          ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n → Option (Fin m))).card := Finset.card_image_le
      _ = (m + 1) ^ n := by simp [Fintype.card_pi]
  let S : Finset (Fin n → Option (Fin d → Bool)) := Finset.univ.filter (ValidRowTuple B)
  have himg : (answerTable P M B V).card ≤ (V ×ˢ S).card := by
    unfold answerTable
    convert Finset.card_image_le (f := fun p : (Fin d → Bool) ×
      (Fin n → Option (Fin d → Bool)) => P.bobOut M p.1 p.2)
  calc
    (answerTable P M B V).card ≤ (V ×ˢ S).card := himg
    _ = V.card * S.card := Finset.card_product _ _
    _ ≤ V.card * (m + 1) ^ n := Nat.mul_le_mul_left V.card hcardR

/-- The orthogonal entries $\mathsf{O}^{\mathbf{M}}(\mathbf{B}, V)$: all vectors in
$\mathsf{T}^{\mathbf{M}}(\mathbf{B}, V)$ satisfying $\|\mathbf{B}\mathbf{x}\|_\infty \le \xi'$
(Definition in Section 4, `main.tex:1061-1066`). -/
def orthEntries {d k n m : ℕ} (P : DetCOVGProtocol d k n) (ξ' : ℝ)
    (M : Fin (d * k) → Bool) (B : SignMatrix m d) (V : Finset (Fin d → Bool)) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  let _ : DecidablePred (fun x : EuclideanSpace ℝ (Fin d) => matMulInfNorm B x ≤ ξ') :=
    Classical.decPred _
  (answerTable P M B V).filter (fun x => matMulInfNorm B x ≤ ξ')

/-- Membership characterization for `orthEntries`. -/
theorem mem_orthEntries_iff {d k n m : ℕ} (P : DetCOVGProtocol d k n) (ξ' : ℝ)
    (M : Fin (d * k) → Bool) (B : SignMatrix m d) (V : Finset (Fin d → Bool))
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ orthEntries P ξ' M B V ↔ x ∈ answerTable P M B V ∧ matMulInfNorm B x ≤ ξ' := by
  classical
  simp [orthEntries]

/-- Predicate asserting that every pair of distinct points in `S` has Euclidean distance at least
`α`. -/
def IsAlphaSeparated {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (α : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → α ≤ ‖x - y‖

/-- Characterization of `IsAlphaSeparated`. -/
theorem isAlphaSeparated_iff {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    IsAlphaSeparated S α ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → α ≤ ‖x - y‖ := by
  rfl

/-- The `α`-cover $\mathcal{N}(X, \alpha)$ of a finite set $X \subseteq \mathbb{R}^d$, defined
as a maximum-cardinality `α`-separated subset of `X` (Definition in Section 4.1,
`main.tex:1119-1122`). -/
def alphaCover {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  let _ : DecidablePred (fun S : Finset (EuclideanSpace ℝ (Fin d)) => IsAlphaSeparated S α) :=
    Classical.decPred _
  let valid := X.powerset.filter (fun S => IsAlphaSeparated S α)
  have hne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset X, fun _ hx => (Finset.notMem_empty _ hx).elim⟩⟩
  Classical.choose (Finset.exists_max_image valid Finset.card hne)

/-- `alphaCover X α` is a subset of `X`. -/
theorem alphaCover_subset {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    alphaCover X α ⊆ X := by
  classical
  let valid := X.powerset.filter (fun S => IsAlphaSeparated S α)
  have hne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset X, fun _ hx => (Finset.notMem_empty _ hx).elim⟩⟩
  have hspec := Classical.choose_spec (Finset.exists_max_image valid Finset.card hne)
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hspec.1).1

/-- `alphaCover X α` is `α`-separated. -/
theorem alphaCover_separated {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    IsAlphaSeparated (alphaCover X α) α := by
  classical
  let valid := X.powerset.filter (fun S => IsAlphaSeparated S α)
  have hne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset X, fun _ hx => (Finset.notMem_empty _ hx).elim⟩⟩
  have hspec := Classical.choose_spec (Finset.exists_max_image valid Finset.card hne)
  exact (Finset.mem_filter.mp hspec.1).2

/-- Every `α`-separated subset `S ⊆ X` has cardinality at most `(alphaCover X α).card`. -/
theorem card_le_alphaCover {d : ℕ} {X S : Finset (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hSX : S ⊆ X) (hsep : IsAlphaSeparated S α) :
    S.card ≤ (alphaCover X α).card := by
  classical
  let valid := X.powerset.filter (fun T => IsAlphaSeparated T α)
  have hne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset X, fun _ hx => (Finset.notMem_empty _ hx).elim⟩⟩
  have hspec := Classical.choose_spec (Finset.exists_max_image valid Finset.card hne)
  exact hspec.2 S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSX, hsep⟩)

/-- Covering property of `alphaCover`: for `α ≥ 0`, every `x ∈ X` lies within Euclidean distance
`α` of some point in `alphaCover X α`. -/
theorem exists_mem_alphaCover_dist_le {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hα : 0 ≤ α) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ∃ z ∈ alphaCover X α, ‖x - z‖ ≤ α := by
  classical
  by_cases hmem : x ∈ alphaCover X α
  · exact ⟨x, hmem, by simpa using hα⟩
  · by_contra hfar
    push Not at hfar
    let S := insert x (alphaCover X α)
    have hSX : S ⊆ X := Finset.insert_subset_iff.mpr ⟨hx, alphaCover_subset X α⟩
    have hsep : IsAlphaSeparated S α := by
      intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact (hfar b hb).le
      · rw [norm_sub_rev]; exact (hfar a ha).le
      · exact alphaCover_separated X α a ha b hb hab
    have hle := card_le_alphaCover hSX hsep
    have hgt : (alphaCover X α).card < S.card := by
      rw [Finset.card_insert_of_notMem hmem]
      exact Nat.lt_succ_self _
    omega

/-! ### 4. Robustly Linearly Independent Sequences -/

/-- The linear span of the prefix `{y 0, ..., y (j-1)}` of a vector sequence `y : Fin L → ℝ^d`. -/
def prefixSpan {d L : ℕ} (y : Fin L → EuclideanSpace ℝ (Fin d)) (j : Fin L) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (Set.range fun i : {i : Fin L // i.1 < j.1} => y i.1)

/-- Explicit span formula for `prefixSpan`. -/
theorem prefixSpan_eq_span {d L : ℕ} (y : Fin L → EuclideanSpace ℝ (Fin d)) (j : Fin L) :
    prefixSpan y j = Submodule.span ℝ (Set.range fun i : {i : Fin L // i.1 < j.1} => y i.1) := by
  rfl

/-- A sequence of `L` vectors `y : Fin L → ℝ^d` is `γ`-robustly linearly independent
(`γ`-RLI, Definition \ref{def:robust-linear-independent}, `main.tex:1182-1189`) if every `y j`
is a unit vector and its component orthogonal to `span(y 0, ..., y (j-1))` has norm at least `γ`. -/
def IsRLI {d L : ℕ} (γ : ℝ) (y : Fin L → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ j : Fin L, ‖y j‖ = 1) ∧
    ∀ j : Fin L, γ ≤ ‖y j - (prefixSpan y j).starProjection (y j)‖

/-- Characterization of `IsRLI` (non-`@[simp]` by design). -/
theorem isRLI_iff {d L : ℕ} {γ : ℝ} {y : Fin L → EuclideanSpace ℝ (Fin d)} :
    IsRLI γ y ↔
      (∀ j : Fin L, ‖y j‖ = 1) ∧
        ∀ j : Fin L, γ ≤ ‖y j - (prefixSpan y j).starProjection (y j)‖ := by
  rfl

/-! ### 5. Three-Way Row Partitions and Matrix Reassembly -/

/-- A three-way partition of the row index set `Fin m` into disjoint blocks of sizes
`m₁, m₂, m₃` summing to `m`, represented via block labels `Fin m → Fin 3` and order-preserving
index embeddings (matching Definition Partition, `main.tex:1226-1239`). -/
@[ext]
structure RowPartition (m m₁ m₂ m₃ : ℕ) where
  /-- Assignment of each row index `i : Fin m` to block `0`, `1`, or `2`. -/
  label : Fin m → Fin 3
  /-- Block 0 has cardinality `m₁`. -/
  card₀ : (Finset.univ.filter fun i : Fin m => label i = 0).card = m₁
  /-- Block 1 has cardinality `m₂`. -/
  card₁ : (Finset.univ.filter fun i : Fin m => label i = 1).card = m₂
  /-- Block 2 has cardinality `m₃`. -/
  card₂ : (Finset.univ.filter fun i : Fin m => label i = 2).card = m₃

namespace RowPartition

variable {m m₁ m₂ m₃ : ℕ}

/-- The `Finset` of row indices in block `b : Fin 3`. -/
def block (P : RowPartition m m₁ m₂ m₃) (b : Fin 3) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => P.label i = b

/-- Order-preserving index embedding of block 0 (`Fin m₁ ↪o Fin m`). -/
def emb₀ (P : RowPartition m m₁ m₂ m₃) : Fin m₁ ↪o Fin m :=
  (P.block 0).orderEmbOfFin P.card₀

/-- Order-preserving index embedding of block 1 (`Fin m₂ ↪o Fin m`). -/
def emb₁ (P : RowPartition m m₁ m₂ m₃) : Fin m₂ ↪o Fin m :=
  (P.block 1).orderEmbOfFin P.card₁

/-- Order-preserving index embedding of block 2 (`Fin m₃ ↪o Fin m`). -/
def emb₂ (P : RowPartition m m₁ m₂ m₃) : Fin m₃ ↪o Fin m :=
  (P.block 2).orderEmbOfFin P.card₂

/-- Reassemble a full `m × d` sign matrix $[\mathbf{A}_1, \mathbf{A}_2, \mathbf{A}_3]_{P}$
from three block submatrices according to `P` (`main.tex:1236-1239`). -/
def reassemble {d : ℕ} (P : RowPartition m m₁ m₂ m₃)
    (A₁ : SignMatrix m₁ d) (A₂ : SignMatrix m₂ d) (A₃ : SignMatrix m₃ d) :
    SignMatrix m d :=
  fun i =>
    if h0 : P.label i = 0 then
      let hmem : i ∈ P.block 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
      A₁ (((P.block 0).orderIsoOfFin P.card₀).symm ⟨i, hmem⟩)
    else if h1 : P.label i = 1 then
      let hmem : i ∈ P.block 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
      A₂ (((P.block 1).orderIsoOfFin P.card₁).symm ⟨i, hmem⟩)
    else
      have h2 : P.label i = 2 := by
        have hlt := (P.label i).2
        have h0' : (P.label i).1 ≠ 0 := fun hz => h0 (Fin.ext hz)
        have h1' : (P.label i).1 ≠ 1 := fun ho => h1 (Fin.ext ho)
        exact Fin.ext (by omega)
      let hmem : i ∈ P.block 2 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩
      A₃ (((P.block 2).orderIsoOfFin P.card₂).symm ⟨i, hmem⟩)

/-- Extract the three block submatrices of `A : SignMatrix m d` along `P` and verify that
reassembly recovers `A` identically. -/
theorem reassemble_submatrices {d : ℕ} (P : RowPartition m m₁ m₂ m₃) (A : SignMatrix m d) :
    P.reassemble (submatrixRows A P.emb₀) (submatrixRows A P.emb₁) (submatrixRows A P.emb₂) =
      A := by
  funext i
  unfold reassemble submatrixRows emb₀ emb₁ emb₂
  split_ifs with h0 h1
  · have hmem : i ∈ P.block 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
    have h1' := ((P.block 0).orderIsoOfFin P.card₀).apply_symm_apply ⟨i, hmem⟩
    exact congrArg A (congrArg Subtype.val h1')
  · have hmem : i ∈ P.block 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
    have h1' := ((P.block 1).orderIsoOfFin P.card₁).apply_symm_apply ⟨i, hmem⟩
    exact congrArg A (congrArg Subtype.val h1')
  · have h2 : P.label i = 2 := by
      have hlt := (P.label i).2
      have h0' : (P.label i).1 ≠ 0 := fun hz => h0 (Fin.ext hz)
      have h1' : (P.label i).1 ≠ 1 := fun ho => h1 (Fin.ext ho)
      exact Fin.ext (by omega)
    have hmem : i ∈ P.block 2 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩
    have h1' := ((P.block 2).orderIsoOfFin P.card₂).apply_symm_apply ⟨i, hmem⟩
    exact congrArg A (congrArg Subtype.val h1')

/-- `RowPartition` injects into `Fin m → Fin 3`, so there are at most `3 ^ m` partitions. -/
theorem label_injective : Function.Injective (RowPartition.label (m := m) (m₁ := m₁)
    (m₂ := m₂) (m₃ := m₃)) := by
  intro P Q h
  ext i
  exact congrArg Fin.val (congrFun h i)

/-- Finite instance on `RowPartition m m₁ m₂ m₃`. -/
instance instFintype : Fintype (RowPartition m m₁ m₂ m₃) :=
  Fintype.ofInjective RowPartition.label label_injective

/-- Upper bound on the number of three-way partitions: `|RowPartition m m₁ m₂ m₃| ≤ 3 ^ m`. -/
theorem card_le_three_pow : Fintype.card (RowPartition m m₁ m₂ m₃) ≤ 3 ^ m := by
  calc
    Fintype.card (RowPartition m m₁ m₂ m₃)
        ≤ Fintype.card (Fin m → Fin 3) := Fintype.card_le_of_injective _ label_injective
    _ = 3 ^ m := by simp

/-- Construct a `RowPartition` from two disjoint subsets `I₁, I₂ ⊆ Finset.univ` of sizes
`m₁, m₂`, assigning the complement to block 2. -/
def ofDisjoint {I₁ I₂ : Finset (Fin m)} (hdisj : Disjoint I₁ I₂)
    (h₁ : I₁.card = m₁) (h₂ : I₂.card = m₂) (h₃ : (Finset.univ \ (I₁ ∪ I₂)).card = m₃) :
    RowPartition m m₁ m₂ m₃ where
  label := fun i => if i ∈ I₁ then 0 else if i ∈ I₂ then 1 else 2
  card₀ := by
    have heq : (Finset.univ.filter fun i : Fin m =>
        (if i ∈ I₁ then (0 : Fin 3) else if i ∈ I₂ then 1 else 2) = 0) = I₁ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi1 : i ∈ I₁
      · simp [hi1]
      · by_cases hi2 : i ∈ I₂ <;> simp [hi1, hi2]
    rw [heq, h₁]
  card₁ := by
    have heq : (Finset.univ.filter fun i : Fin m =>
        (if i ∈ I₁ then (0 : Fin 3) else if i ∈ I₂ then 1 else 2) = 1) = I₂ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi1 : i ∈ I₁
      · have hi2 : i ∉ I₂ := Finset.disjoint_left.mp hdisj hi1
        simp [hi1, hi2]
      · by_cases hi2 : i ∈ I₂ <;> simp [hi1, hi2]
    rw [heq, h₂]
  card₂ := by
    have heq : (Finset.univ.filter fun i : Fin m =>
        (if i ∈ I₁ then (0 : Fin 3) else if i ∈ I₂ then 1 else 2) = 2) =
        Finset.univ \ (I₁ ∪ I₂) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union,
        not_or]
      by_cases hi1 : i ∈ I₁
      · simp [hi1]
      · by_cases hi2 : i ∈ I₂ <;> simp [hi1, hi2]
    rw [heq, h₃]

/-- Cardinality of block 0. -/
theorem card_block₀ (P : RowPartition m m₁ m₂ m₃) : (P.block 0).card = m₁ := by
  exact P.card₀

/-- Cardinality of block 1. -/
theorem card_block₁ (P : RowPartition m m₁ m₂ m₃) : (P.block 1).card = m₂ := by
  exact P.card₁

/-- Cardinality of block 2. -/
theorem card_block₂ (P : RowPartition m m₁ m₂ m₃) : (P.block 2).card = m₃ := by
  exact P.card₂

/-- Block 0 of `ofDisjoint` is `I₁`. -/
theorem ofDisjoint_block₀ {I₁ I₂ : Finset (Fin m)} (hdisj : Disjoint I₁ I₂)
    (h₁ : I₁.card = m₁) (h₂ : I₂.card = m₂) (h₃ : (Finset.univ \ (I₁ ∪ I₂)).card = m₃) :
    (ofDisjoint hdisj h₁ h₂ h₃).block 0 = I₁ := by
  ext i
  unfold block ofDisjoint
  dsimp only
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi1 : i ∈ I₁
  · simp [hi1]
  · by_cases hi2 : i ∈ I₂ <;> simp [hi1, hi2]

/-- Block 1 of `ofDisjoint` is `I₂`. -/
theorem ofDisjoint_block₁ {I₁ I₂ : Finset (Fin m)} (hdisj : Disjoint I₁ I₂)
    (h₁ : I₁.card = m₁) (h₂ : I₂.card = m₂) (h₃ : (Finset.univ \ (I₁ ∪ I₂)).card = m₃) :
    (ofDisjoint hdisj h₁ h₂ h₃).block 1 = I₂ := by
  ext i
  unfold block ofDisjoint
  dsimp only
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi1 : i ∈ I₁
  · have hi2 : i ∉ I₂ := Finset.disjoint_left.mp hdisj hi1
    simp [hi1, hi2]
  · by_cases hi2 : i ∈ I₂ <;> simp [hi1, hi2]

/-- Block 2 of `ofDisjoint` is `Finset.univ \ (I₁ ∪ I₂)`. -/
theorem ofDisjoint_block₂ {I₁ I₂ : Finset (Fin m)} (hdisj : Disjoint I₁ I₂)
    (h₁ : I₁.card = m₁) (h₂ : I₂.card = m₂) (h₃ : (Finset.univ \ (I₁ ∪ I₂)).card = m₃) :
    (ofDisjoint hdisj h₁ h₂ h₃).block 2 = Finset.univ \ (I₁ ∪ I₂) := by
  ext i
  unfold block ofDisjoint
  dsimp only
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union,
    not_or]
  by_cases hi1 : i ∈ I₁
  · simp [hi1]
  · by_cases hi2 : i ∈ I₂ <;> simp [hi1, hi2]

/-- Explicit `orderEmbOfFin` formula for `emb₀`. -/
theorem emb₀_eq (P : RowPartition m m₁ m₂ m₃) :
    P.emb₀ = (P.block 0).orderEmbOfFin P.card_block₀ := by
  rfl

/-- Explicit `orderEmbOfFin` formula for `emb₁`. -/
theorem emb₁_eq (P : RowPartition m m₁ m₂ m₃) :
    P.emb₁ = (P.block 1).orderEmbOfFin P.card_block₁ := by
  rfl

/-- Explicit `orderEmbOfFin` formula for `emb₂`. -/
theorem emb₂_eq (P : RowPartition m m₁ m₂ m₃) :
    P.emb₂ = (P.block 2).orderEmbOfFin P.card_block₂ := by
  rfl

end RowPartition

end Papers.arxiv_2306_12534
