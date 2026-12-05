module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Cyranka, Piotr B. Mucha, "A
   Polarization Opinion Model Inspired by Bounded Confidence Communications", arXiv:2312.14599
   (v1), https://arxiv.org/abs/2312.14599. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology

/-!
# Definitions for the Polarization Opinion Dynamics Model

Core definitions for the deterministic and stochastic bounded-confidence-inspired polarization
opinion models of Jacek Cyranka and Piotr B. Mucha (*A Polarization Opinion Model Inspired by
Bounded Confidence Communications*, `arXiv:2312.14599v1`).

## Main declarations

* `Papers.arxiv_2312_14599.Config`: `N`-agent opinion configurations in `ℝ^D`.
* `Papers.arxiv_2312_14599.agentPolarization` and `Papers.arxiv_2312_14599.polarization`:
  individual polarization `L^k(\bar{z})` and total group polarization `L(\bar{z})`.
* `Papers.arxiv_2312_14599.thetaVec` and `Papers.arxiv_2312_14599.centerOfMass`:
  the polarization gradient vector `\theta[k]` and ensemble center of mass `\{z\}`.
* `Papers.arxiv_2312_14599.commEdge` and `Papers.arxiv_2312_14599.commMatrix`:
  directed communication graph `G = (V, E)` and communication matrix `C(G)`.
* `Papers.arxiv_2312_14599.configConvexHull` and `Papers.arxiv_2312_14599.vchIndices`:
  convex hull `CH(\bar{z})` and extreme-point vertex indices `VCH(\bar{z})`.
* `Papers.arxiv_2312_14599.argStarMax`, `Papers.arxiv_2312_14599.friendFull`, and
  `Papers.arxiv_2312_14599.friendVCH`: tie-breaking maximizers selecting each agent's leader.
* `Papers.arxiv_2312_14599.detStep`, `Papers.arxiv_2312_14599.detTrajectory`,
  `Papers.arxiv_2312_14599.thetaSubsample`, `Papers.arxiv_2312_14599.friendSubsample`,
  `Papers.arxiv_2312_14599.stochStep`, and `Papers.arxiv_2312_14599.stochSimEpoch`:
  deterministic discrete dynamics, stochastic subsampled dynamics, and stochastic simulator
  epoch.

## Source correspondence

* Section 2 (Eqs. (1)–(7)), Section 3 (Eqs. (15)–(16)), Section 4 (Eq. (20)), and Section 5
  (Algorithm 1) of `arXiv:2312.14599v1`.
-/

public section

namespace Papers.arxiv_2312_14599

noncomputable section

/-- An opinion configuration `\bar{z} = (z_1, \dots, z_N)` of `N` agents in `ℝ^D`. -/
abbrev Config (N D : ℕ) := Fin N → EuclideanSpace ℝ (Fin D)

/-- Individual polarization functional `L^k(\bar{z}) = \frac{1}{N} \sum_{l=1}^N g(z_k - z_l)`
for agent `k`. -/
def agentPolarization {N D : ℕ} (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (k : Fin N) : ℝ :=
  (1 / (N : ℝ)) * ∑ m : Fin N, g (z k - z m)

@[simp]
theorem agentPolarization_apply {N D : ℕ} (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (k : Fin N) :
    agentPolarization g z k = (1 / (N : ℝ)) * ∑ m : Fin N, g (z k - z m) := by
  exact rfl

/-- Total group polarization functional
`L(\bar{z}) = \frac{1}{N^2} \sum_{k,l=1}^N g(z_k - z_l)`. -/
def polarization {N D : ℕ} (g : EuclideanSpace ℝ (Fin D) → ℝ) (z : Config N D) : ℝ :=
  (1 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N, g (z k - z m)

@[simp]
theorem polarization_apply {N D : ℕ} (g : EuclideanSpace ℝ (Fin D) → ℝ) (z : Config N D) :
    polarization g z = (1 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N, g (z k - z m) := by
  exact rfl

/-- Decomposition `L(\bar{z}) = \frac{1}{N} \sum_{k=1}^N L^k(\bar{z})` of total polarization
into individual agent polarizations. -/
theorem polarization_eq_avg_agentPolarization {N D : ℕ} (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) :
    polarization g z = (1 / (N : ℝ)) * ∑ k : Fin N, agentPolarization g z k := by
  simp only [polarization_apply, agentPolarization_apply, ← Finset.mul_sum]
  ring

/-- Polarization gradient vector `\theta[k] = \frac{1}{N} \sum_{m=1}^N \nabla g(z_k - z_m)`. -/
def thetaVec {N D : ℕ} (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (k : Fin N) : EuclideanSpace ℝ (Fin D) :=
  (1 / (N : ℝ)) • ∑ m : Fin N, gradient g (z k - z m)

/-- Unapplied definitional equation for `thetaVec`. -/
theorem thetaVec_def {N D : ℕ} (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (k : Fin N) :
    thetaVec g z k = (1 / (N : ℝ)) • ∑ m : Fin N, gradient g (z k - z m) := by
  exact rfl

/-- Center of mass `\{z\} = \frac{1}{N} \sum_{k=1}^N z_k` of an agent configuration. -/
def centerOfMass {N D : ℕ} (z : Config N D) : EuclideanSpace ℝ (Fin D) :=
  (1 / (N : ℝ)) • ∑ m : Fin N, z m

@[simp]
theorem centerOfMass_apply {N D : ℕ} (z : Config N D) :
    centerOfMass z = (1 / (N : ℝ)) • ∑ m : Fin N, z m := by
  exact rfl

/-- Directed communication graph edge `(i, j) \in E` defined by `j = l(i)`, meaning agent `j`
influences agent `i`. -/
def commEdge {N : ℕ} (l : Fin N → Fin N) (i j : Fin N) : Prop :=
  j = l i

@[simp]
theorem commEdge_iff {N : ℕ} (l : Fin N → Fin N) (i j : Fin N) :
    commEdge l i j ↔ j = l i := by
  exact Iff.rfl

/-- Communication matrix `C(G) \in M_N^N` with entries `1` if `(i, j) \in E` and `0` otherwise. -/
def commMatrix {N : ℕ} (l : Fin N → Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j = l i then 1 else 0

@[simp]
theorem commMatrix_apply {N : ℕ} (l : Fin N → Fin N) (i j : Fin N) :
    commMatrix l i j = if j = l i then 1 else 0 := by
  exact rfl

/-- Convex hull `CH(\bar{z})` of the agent positions in `ℝ^D`. -/
def configConvexHull {N D : ℕ} (z : Config N D) : Set (EuclideanSpace ℝ (Fin D)) :=
  convexHull ℝ (Set.range z)

/-- Unapplied definitional equation for `configConvexHull`. -/
theorem configConvexHull_def {N D : ℕ} (z : Config N D) :
    configConvexHull z = convexHull ℝ (Set.range z) := by
  exact rfl

/-- Indices `VCH(\bar{z})` of agents positioned at extreme points (vertices) of `CH(\bar{z})`. -/
def vchIndices {N D : ℕ} (z : Config N D) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j ↦ z j ∈ (configConvexHull z).extremePoints ℝ

/-- Membership characterization for `vchIndices`. -/
theorem mem_vchIndices_iff {N D : ℕ} (z : Config N D) (j : Fin N) :
    j ∈ vchIndices z ↔ z j ∈ (configConvexHull z).extremePoints ℝ := by
  classical
  simp [vchIndices]

/-- For any non-empty finite configuration (`[NeZero N]`), `vchIndices z` is non-empty. -/
theorem vchIndices_nonempty {N D : ℕ} [NeZero N] (z : Config N D) :
    (vchIndices z).Nonempty := by
  have hcomp : IsCompact (configConvexHull z) := by
    rw [configConvexHull_def]
    exact (Set.finite_range z).isCompact_convexHull ℝ
  have hne : (configConvexHull z).Nonempty := (Set.range_nonempty z).convexHull
  obtain ⟨v, hv⟩ := hcomp.extremePoints_nonempty hne
  have hv_range : v ∈ Set.range z := by
    rw [configConvexHull_def] at hv
    exact extremePoints_convexHull_subset hv
  obtain ⟨j, rfl⟩ := hv_range
  exact ⟨j, (mem_vchIndices_iff z j).mpr hv⟩

/-- Smallest-index tie-breaking maximizer `\mathrm{arg^*max}_{j \in J} f(j)` over a non-empty
finite candidate set `J`. -/
def argStarMax {N : ℕ} (J : Finset (Fin N)) (hJ : J.Nonempty)
    (f : Fin N → ℝ) : Fin N := by
  classical
  exact (J.filter fun j ↦ ∀ i ∈ J, f i ≤ f j).min'
    (by
      obtain ⟨j₀, hj₀⟩ := J.exists_max_image f hJ
      exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀.1, hj₀.2⟩⟩)

/-- `argStarMax J hJ f` belongs to the candidate set `J`. -/
theorem argStarMax_mem {N : ℕ} (J : Finset (Fin N)) (hJ : J.Nonempty) (f : Fin N → ℝ) :
    argStarMax J hJ f ∈ J := by
  classical
  have hmem := Finset.min'_mem (J.filter fun j ↦ ∀ i ∈ J, f i ≤ f j)
    (by
      obtain ⟨j₀, hj₀⟩ := J.exists_max_image f hJ
      exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀.1, hj₀.2⟩⟩)
  exact (Finset.mem_filter.mp hmem).1

/-- `argStarMax J hJ f` attains the maximum of `f` on `J`. -/
theorem le_argStarMax {N : ℕ} (J : Finset (Fin N)) (hJ : J.Nonempty) (f : Fin N → ℝ)
    {i : Fin N} (hi : i ∈ J) :
    f i ≤ f (argStarMax J hJ f) := by
  classical
  have hmem := Finset.min'_mem (J.filter fun j ↦ ∀ i ∈ J, f i ≤ f j)
    (by
      obtain ⟨j₀, hj₀⟩ := J.exists_max_image f hJ
      exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀.1, hj₀.2⟩⟩)
  exact (Finset.mem_filter.mp hmem).2 i hi

/-- `argStarMax J hJ f` is the smallest index among all maximizers of `f` on `J`. -/
theorem argStarMax_le_of_max {N : ℕ} (J : Finset (Fin N)) (hJ : J.Nonempty) (f : Fin N → ℝ)
    {j : Fin N} (hj : j ∈ J) (hmax : ∀ i ∈ J, f i ≤ f j) :
    argStarMax J hJ f ≤ j := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hj, hmax⟩)

/-- If `j ∈ J` is the unique strict maximizer of `f` on `J`, then `argStarMax J hJ f = j`. -/
theorem argStarMax_eq_of_strict {N : ℕ} (J : Finset (Fin N)) (hJ : J.Nonempty) (f : Fin N → ℝ)
    {j : Fin N} (hj : j ∈ J) (hstrict : ∀ i ∈ J, i ≠ j → f i < f j) :
    argStarMax J hJ f = j := by
  have hm := argStarMax_mem J hJ f
  by_contra hne
  have hlt := hstrict _ hm hne
  have hge := le_argStarMax J hJ f hj
  linarith

/-- Full-ensemble leader selector
`l(k) = \mathrm{arg^*max}_{j \in \{1,\dots,N\}} \theta[k] \cdot (z_j - z_k)`. -/
def friendFull {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (k : Fin N) : Fin N :=
  argStarMax Finset.univ Finset.univ_nonempty fun j ↦ inner ℝ (thetaVec g z k) (z j - z k)

/-- Unapplied definitional equation for `friendFull`. -/
theorem friendFull_def {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (k : Fin N) :
    friendFull g z k =
      argStarMax Finset.univ Finset.univ_nonempty fun j ↦ inner ℝ (thetaVec g z k) (z j - z k) := by
  exact rfl

/-- Convex-hull-vertex leader selector
`l(k) = \mathrm{arg^*max}_{j \in VCH(\bar{z})} \theta[k] \cdot (z_j - z_k)`. -/
def friendVCH {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (k : Fin N) : Fin N :=
  argStarMax (vchIndices z) (vchIndices_nonempty z) fun j ↦ inner ℝ (thetaVec g z k) (z j - z k)

/-- Unapplied definitional equation for `friendVCH`. -/
theorem friendVCH_def {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (k : Fin N) :
    friendVCH g z k =
      argStarMax (vchIndices z) (vchIndices_nonempty z)
        fun j ↦ inner ℝ (thetaVec g z k) (z j - z k) := by
  exact rfl

/-- One discrete-time step `z_k(t + \Delta t) = (1 - \Delta t) z_k(t) + \Delta t z_{l(k)}(t)`
using the convex-hull-vertex leader selector `friendVCH`. -/
def detStep {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (z : Config N D) : Config N D :=
  fun k ↦ (1 - Δt) • z k + Δt • z (friendVCH g z k)

@[simp]
theorem detStep_apply {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (z : Config N D) (k : Fin N) :
    detStep g Δt z k = (1 - Δt) • z k + Δt • z (friendVCH g z k) := by
  exact rfl

/-- One discrete-time step using the full-ensemble leader selector `friendFull`. -/
def detStepFull {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (z : Config N D) : Config N D :=
  fun k ↦ (1 - Δt) • z k + Δt • z (friendFull g z k)

@[simp]
theorem detStepFull_apply {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (z : Config N D) (k : Fin N) :
    detStepFull g Δt z k = (1 - Δt) • z k + Δt • z (friendFull g z k) := by
  exact rfl

/-- Discrete trajectory `\bar{z}(n \Delta t)` generated by iterating `detStep g Δt`. -/
def detTrajectory {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (z₀ : Config N D) (n : ℕ) : Config N D :=
  (detStep g Δt)^[n] z₀

@[simp]
theorem detTrajectory_zero {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (z₀ : Config N D) :
    detTrajectory g Δt z₀ 0 = z₀ := by
  exact rfl

@[simp]
theorem detTrajectory_succ {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (z₀ : Config N D) (n : ℕ) :
    detTrajectory g Δt z₀ (n + 1) = detStep g Δt (detTrajectory g Δt z₀ n) := by
  exact Function.iterate_succ_apply' (detStep g Δt) n z₀

/-- Discrete trajectory generated by iterating `detStepFull g Δt`. -/
def detTrajectoryFull {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (z₀ : Config N D) (n : ℕ) : Config N D :=
  (detStepFull g Δt)^[n] z₀

@[simp]
theorem detTrajectoryFull_zero {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (z₀ : Config N D) :
    detTrajectoryFull g Δt z₀ 0 = z₀ := by
  exact rfl

@[simp]
theorem detTrajectoryFull_succ {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (z₀ : Config N D) (n : ℕ) :
    detTrajectoryFull g Δt z₀ (n + 1) = detStepFull g Δt (detTrajectoryFull g Δt z₀ n) := by
  exact Function.iterate_succ_apply' (detStepFull g Δt) n z₀

/-- Subsampled individual polarization functional
`L^k_S(\bar{z}) = \frac{1}{S} \sum_{r=1}^S g(z_k - z_{m_r})` for a sample `A_S`. -/
def agentPolarizationSubsample {N D S : ℕ} (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (sample : Fin S → Fin N) (k : Fin N) : ℝ :=
  (1 / (S : ℝ)) * ∑ r : Fin S, g (z k - z (sample r))

@[simp]
theorem agentPolarizationSubsample_apply {N D S : ℕ} (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (sample : Fin S → Fin N) (k : Fin N) :
    agentPolarizationSubsample g z sample k =
      (1 / (S : ℝ)) * ∑ r : Fin S, g (z k - z (sample r)) := by
  exact rfl

/-- Subsampled gradient estimator
`\theta_S[k] = \frac{1}{S} \sum_{m \in A_S} \nabla g(z_k - z_m)`. -/
def thetaSubsample {N D S : ℕ} (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (sample : Fin S → Fin N) (k : Fin N) : EuclideanSpace ℝ (Fin D) :=
  (1 / (S : ℝ)) • ∑ r : Fin S, gradient g (z k - z (sample r))

/-- Unapplied definitional equation for `thetaSubsample`. -/
theorem thetaSubsample_def {N D S : ℕ} (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (sample : Fin S → Fin N) (k : Fin N) :
    thetaSubsample g z sample k = (1 / (S : ℝ)) • ∑ r : Fin S, gradient g (z k - z (sample r)) := by
  exact rfl

/-- Stochastic leader selector
`l_S(k) = \mathrm{arg^*max}_{j \in VCH(\bar{z})} \theta_S[k] \cdot (z_j - z_k)`. -/
def friendSubsample {N D S : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (sample : Fin S → Fin N) (k : Fin N) : Fin N :=
  argStarMax (vchIndices z) (vchIndices_nonempty z) fun j ↦
    inner ℝ (thetaSubsample g z sample k) (z j - z k)

/-- Unapplied definitional equation for `friendSubsample`. -/
theorem friendSubsample_def {N D S : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (sample : Fin S → Fin N) (k : Fin N) :
    friendSubsample g z sample k =
      argStarMax (vchIndices z) (vchIndices_nonempty z) fun j ↦
        inner ℝ (thetaSubsample g z sample k) (z j - z k) := by
  exact rfl

/-- One stochastic discrete-time update
`z_k(t + \Delta t) = (1 - \Delta t) z_k(t) + \Delta t z_{l_S(k)}(t)`. -/
def stochStep {N D S : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (samples : Fin N → Fin S → Fin N) (z : Config N D) : Config N D :=
  fun k ↦ (1 - Δt) • z k + Δt • z (friendSubsample g z (samples k) k)

@[simp]
theorem stochStep_apply {N D S : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (samples : Fin N → Fin S → Fin N) (z : Config N D) (k : Fin N) :
    stochStep g Δt samples z k = (1 - Δt) • z k + Δt • z (friendSubsample g z (samples k) k) := by
  exact rfl

/-- Leader assignment produced after scanning all mini-batches in one epoch of Algorithm 1. -/
def stochSimLeader {N D S : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (batches : List (Finset (Fin N) × (Fin N → Fin S → Fin N)))
    (z : Config N D) : Fin N → Fin N := by
  classical
  exact batches.foldl
    (fun l batch ↦ fun k ↦ if k ∈ batch.1 then friendSubsample g z (batch.2 k) k else l k)
    (fun k ↦ k)

/-- One epoch of the Stochastic Simulator (Algorithm 1): over mini-batches `B` of agent indices,
compute leader indices `l(k) = friendSubsample g z (samples k) k` for `k ∈ B`, then update
`z_k \mapsto (1 - \Delta t) z_k + \Delta t z_{l(k)}` for all `k`. -/
def stochSimEpoch {N D S : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (batches : List (Finset (Fin N) × (Fin N → Fin S → Fin N)))
    (z : Config N D) : Config N D :=
  fun k ↦ (1 - Δt) • z k + Δt • z (stochSimLeader g batches z k)

@[simp]
theorem stochSimEpoch_apply {N D S : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (Δt : ℝ) (batches : List (Finset (Fin N) × (Fin N → Fin S → Fin N)))
    (z : Config N D) (k : Fin N) :
    stochSimEpoch g Δt batches z k =
      (1 - Δt) • z k + Δt • z (stochSimLeader g batches z k) := by
  exact rfl

end

end Papers.arxiv_2312_14599
