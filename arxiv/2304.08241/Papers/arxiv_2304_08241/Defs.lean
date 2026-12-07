module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangkang Deng, Jiang Hu, "Decentralized
   projected Riemannian gradient method for smooth optimization on compact submanifolds",
   arXiv:2304.08241, https://arxiv.org/abs/2304.08241v4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SubmanifoldReach
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2304_08241.Network

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.Calculus.Gradient

/-!
# Core Definitions for Decentralized Optimization over Compact Submanifolds

Formalizes the compact submanifold context, smoothness assumptions, stationarity criterion,
consensus gradients, and DPRGD/DPRGT algorithmic sequences from Kangkang Deng and Jiang Hu,
"Decentralized projected Riemannian gradient method for smooth optimization on compact
submanifolds" (`arXiv:2304.08241`), using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_08241.replicateVec`, `Papers.arxiv_2304_08241.norm_replicateVec`,
  `Papers.arxiv_2304_08241.norm_sq_piLp`, `Papers.arxiv_2304_08241.sum_norm_le_sqrt_mul_norm`,
  `Papers.arxiv_2304_08241.eucMean`: `PiLp 2` helpers and Euclidean average.
* `Papers.arxiv_2304_08241.CompactSubmanifoldContext`: compact $C^3$ submanifold context.
* `Papers.arxiv_2304_08241.SmoothDecentralizedProblem`: $L_f$-smooth, $L_G$-bounded problem,
  `obj`, `minObj`, `riemGrad`, `avgRiemGrad`, `gradVec`, `Lg`, `L`, `IsEpsStationary`,
  `dprgdAlpha`.
* `Papers.arxiv_2304_08241.consensusEgrad`, `Papers.arxiv_2304_08241.consensusRiemGrad`,
  `Papers.arxiv_2304_08241.generalPGStep`, `Papers.arxiv_2304_08241.consensusPGSeq`,
  `Papers.arxiv_2304_08241.dprgdSeq`, `Papers.arxiv_2304_08241.dprgtSeq`,
  `Papers.arxiv_2304_08241.dprgtX`, `Papers.arxiv_2304_08241.dprgtS`,
  `Papers.arxiv_2304_08241.dprgtV`: consensus gradients and algorithmic sequences.

## Source correspondence

Corresponds to `arXiv-article.tex`:
* Sec. 1.2 & Sec. 2 (`\label{def:station}` L394): `CompactSubmanifoldContext`, `eucMean`,
  `projMean`, `IsEpsStationary`.
* Sec. 3 (`\eqref{eq:consensus-pg-iter}` L420, `\eqref{def:N-neiborhood}` L430): `neighborhood`,
  `diam`, `generalPGStep`, `consensusPGSeq`, `consensusEgrad`, `consensusRiemGrad`.
* Sec. 4 (`\label{assum-f}` L509): `SmoothDecentralizedProblem`, `Lg`, `riemGrad`, `avgRiemGrad`,
  `projLipConst`, `projQuadConst`, `secondDerivBound`.
* Sec. 5 (`\label{alg:drpgd}` L680, `\label{alg:drgta}` L703, L738-740,
  `\label{lem:grad-consensus}` L774): `L`, `tangentLipConst`, `dprgdAlpha`, `dprgdSeq`,
  `dprgtSeq`, `dprgtX`, `dprgtS`, `dprgtV`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2304_08241
open Matrix Metric
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace

section VectorHelpers
variable {V : Type*} {n : ℕ}
/-- Replicate `z : V` across `Fin n` in `PiLp 2`. -/
noncomputable def replicateVec (z : V) : PiLp 2 fun _ : Fin n ↦ V := WithLp.toLp 2 (fun _ ↦ z)
theorem replicateVec_def (z : V) :
    replicateVec (n := n) z = WithLp.toLp 2 (fun _ ↦ z) := by rw [replicateVec]
@[simp, grind =] theorem replicateVec_apply (z : V) (i : Fin n) :
    replicateVec z i = z := by rw [replicateVec_def]
section Normed
variable [NormedAddCommGroup V]
theorem norm_replicateVec (z : V) : ‖replicateVec (n := n) z‖ = Real.sqrt n * ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg z)),
    PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; simp [replicateVec_apply]
theorem norm_sq_piLp (x : PiLp 2 fun _ : Fin n ↦ V) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ x
theorem sum_norm_le_sqrt_mul_norm (x : PiLp 2 fun _ : Fin n ↦ V) :
    ∑ i : Fin n, ‖x i‖ ≤ Real.sqrt n * ‖x‖ := by
  have hsq : (∑ i : Fin n, ‖x i‖) ^ 2 ≤ (Real.sqrt n * ‖x‖) ^ 2 := by
    have h1 : (∑ i : Fin n, ‖x i‖) ^ 2 = (∑ i : Fin n, (1 : ℝ) * ‖x i‖) ^ 2 := by simp
    rw [h1, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), PiLp.norm_sq_eq_of_L2]
    calc (∑ i : Fin n, (1 : ℝ) * ‖x i‖) ^ 2
        ≤ (∑ _ : Fin n, (1 : ℝ) ^ 2) * (∑ i : Fin n, ‖x i‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg x))
variable [NormedSpace ℝ V]
/-- Euclidean average `n⁻¹ • ∑ i, x i` of agent states. -/
noncomputable def eucMean (x : PiLp 2 fun _ : Fin n ↦ V) : V := (n : ℝ)⁻¹ • ∑ i : Fin n, x i
theorem eucMean_def (x : PiLp 2 fun _ : Fin n ↦ V) :
    eucMean x = (n : ℝ)⁻¹ • ∑ i : Fin n, x i := by rw [eucMean]
@[simp] theorem eucMean_replicate [NeZero n] (z : V) :
    eucMean (replicateVec (n := n) z) = z := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [eucMean_def]; simp only [replicateVec_apply, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, inv_mul_cancel₀ hn, one_smul]
end Normed
end VectorHelpers

/-- A compact nonempty $C^3$ embedded submanifold of `V` with `2 * γ ≤ reach`. -/
structure CompactSubmanifoldContext {E V H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M] where
  /-- Smooth injective immersion from the abstract manifold `M` into Euclidean space `V`. -/
  emb : M → V
  /-- `C^3` manifold smoothness of `emb`. -/
  contMDiff_emb : ContMDiff I 𝓘(ℝ, V) 3 emb
  /-- Immersion condition: `mfderiv emb x` is injective at every `x : M`. -/
  injective_mfderiv : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) emb x)
  /-- Global injectivity of `emb`. -/
  injective_emb : Function.Injective emb
  /-- Half-reach tube radius parameter `γ > 0`. -/
  γ : ℝ
  /-- Strict positivity of `γ`. -/
  γ_pos : 0 < γ
  /-- Reach lower bound `2 * γ ≤ federerReachEdist (Set.range emb)`. -/
  le_federerReachEdist : ENNReal.ofReal (2 * γ) ≤ Metric.federerReachEdist (Set.range emb)

namespace CompactSubmanifoldContext
/-- Canonical construction of a `CompactSubmanifoldContext` from a $C^3$ injective immersion. -/
noncomputable def ofImmersion {E V H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
    (emb : M → V) (hcont : ContMDiff I 𝓘(ℝ, V) 3 emb)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) emb x))
    (hinj : Function.Injective emb) : CompactSubmanifoldContext (V := V) (M := M) I := by
  have : IsManifold I 2 M := IsManifold.of_le (n := (3 : ℕ∞ω)) (by norm_num)
  have hex := Metric.exists_pos_le_federerReachEdist_range (hcont.of_le (by norm_num)) himm hinj
  exact {
    emb := emb, contMDiff_emb := hcont, injective_mfderiv := himm, injective_emb := hinj
    γ := Classical.choose hex / 2, γ_pos := half_pos (Classical.choose_spec hex).1
    le_federerReachEdist := by
      rw [mul_div_cancel₀ _ two_ne_zero]; exact (Classical.choose_spec hex).2 }

section SubmanifoldProps
variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
  (ctx : CompactSubmanifoldContext (V := V) (M := M) I)

/-- Embedded submanifold `Set.range ctx.emb` in `V`. -/
def manifoldSet : Set V := Set.range ctx.emb
theorem manifoldSet_def : ctx.manifoldSet = Set.range ctx.emb := by rw [manifoldSet]
theorem isCompact_manifoldSet : IsCompact ctx.manifoldSet := by
  rw [manifoldSet_def]; exact isCompact_range ctx.contMDiff_emb.continuous
theorem isClosed_manifoldSet : IsClosed ctx.manifoldSet := ctx.isCompact_manifoldSet.isClosed
theorem manifoldSet_nonempty :
    ctx.manifoldSet.Nonempty := by rw [manifoldSet_def]; exact Set.range_nonempty ctx.emb
theorem two_mul_γ_pos : 0 < 2 * ctx.γ := mul_pos zero_lt_two ctx.γ_pos
theorem γ_lt_two_mul_γ : ctx.γ < 2 * ctx.γ := by linarith [ctx.γ_pos]

/-- Nearest-point projection onto `ctx.manifoldSet`. -/
noncomputable def proj : V → V := Metric.nearestPointProj ctx.manifoldSet
theorem proj_def : ctx.proj = Metric.nearestPointProj ctx.manifoldSet := by rw [proj]
theorem proj_of_mem {x : V} (hx : x ∈ ctx.manifoldSet) : ctx.proj x = x := by
  rw [proj_def]; exact Metric.nearestPointProj_of_mem hx
theorem proj_mem_metricProjSet (z : V) :
    ctx.proj z ∈ Metric.metricProjSet ctx.manifoldSet z := by
  rw [proj_def]; exact Metric.nearestPointProj_mem_metricProjSet
    (Metric.metricProjSet_nonempty ctx.manifoldSet_nonempty ctx.isClosed_manifoldSet z)
theorem proj_mem_manifoldSet (z : V) : ctx.proj z ∈ ctx.manifoldSet :=
  Metric.metricProjSet_subset _ _ (ctx.proj_mem_metricProjSet z)
theorem dist_proj (z : V) : dist z (ctx.proj z) = Metric.infDist z ctx.manifoldSet := by
  rw [proj_def]; exact Metric.dist_nearestPointProj
    (Metric.metricProjSet_nonempty ctx.manifoldSet_nonempty ctx.isClosed_manifoldSet z)
theorem norm_sub_proj_le (z : V) {y : V} (hy : y ∈ ctx.manifoldSet) :
    ‖z - ctx.proj z‖ ≤ ‖z - y‖ := by
  simpa only [dist_eq_norm, proj_def] using Metric.dist_nearestPointProj_le
    (Metric.metricProjSet_nonempty ctx.manifoldSet_nonempty ctx.isClosed_manifoldSet z) hy

section WithN
variable {n : ℕ}
/-- Componentwise nearest-point projection on `PiLp 2`. -/
noncomputable def projVec (x : PiLp 2 fun _ : Fin n ↦ V) : PiLp 2 fun _ : Fin n ↦ V :=
  WithLp.toLp 2 fun i ↦ ctx.proj (x i)
theorem projVec_def (x : PiLp 2 fun _ : Fin n ↦ V) :
    ctx.projVec x = WithLp.toLp 2 fun i ↦ ctx.proj (x i) := by rw [projVec]
@[simp, grind =] theorem projVec_apply (x : PiLp 2 fun _ : Fin n ↦ V) (i : Fin n) :
    ctx.projVec x i = ctx.proj (x i) := by rw [projVec_def]
theorem projVec_mem_manifoldSet (x : PiLp 2 fun _ : Fin n ↦ V) (i : Fin n) :
    ctx.projVec x i ∈ ctx.manifoldSet := by rw [projVec_apply]; exact ctx.proj_mem_manifoldSet _

/-- Induced arithmetic manifold mean `ctx.proj (eucMean x)`. -/
noncomputable def projMean (x : PiLp 2 fun _ : Fin n ↦ V) : V := ctx.proj (eucMean x)
theorem projMean_def (x : PiLp 2 fun _ : Fin n ↦ V) :
    ctx.projMean x = ctx.proj (eucMean x) := by rw [projMean]
theorem projMean_mem_manifoldSet (x : PiLp 2 fun _ : Fin n ↦ V) :
    ctx.projMean x ∈ ctx.manifoldSet := by rw [projMean_def]; exact ctx.proj_mem_manifoldSet _
theorem projMean_mem_metricProjSet (x : PiLp 2 fun _ : Fin n ↦ V) :
    ctx.projMean x ∈ Metric.metricProjSet ctx.manifoldSet (eucMean x) := by
  rw [projMean_def]; exact ctx.proj_mem_metricProjSet _
@[simp] theorem projMean_replicate [NeZero n] {z : V} (hz : z ∈ ctx.manifoldSet) :
    ctx.projMean (replicateVec (n := n) z) = z := by
  rw [projMean_def, eucMean_replicate, ctx.proj_of_mem hz]
theorem norm_eucMean_sub_projMean_le (x : PiLp 2 fun _ : Fin n ↦ V)
    {y : V} (hy : y ∈ ctx.manifoldSet) : ‖eucMean x - ctx.projMean x‖ ≤ ‖eucMean x - y‖ := by
  rw [projMean_def]; exact ctx.norm_sub_proj_le (eucMean x) hy
end WithN

/-- Orthogonal tangent projection `fderiv ℝ ctx.proj x` at `x : V`. -/
noncomputable def tangentProj (x : V) : V →L[ℝ] V := fderiv ℝ ctx.proj x
theorem tangentProj_def (x : V) : ctx.tangentProj x = fderiv ℝ ctx.proj x := by rw [tangentProj]
theorem tangentProj_eq_starProjection (p : M) :
    ctx.tangentProj (ctx.emb p) =
      (Metric.immersionTangentSubspace I ctx.emb p).starProjection := by
  have : IsManifold I 2 M := IsManifold.of_le (n := (3 : ℕ∞ω)) (by norm_num)
  rw [tangentProj_def, proj_def, manifoldSet_def]
  exact Metric.fderiv_nearestPointProj_of_mem_range (ctx.contMDiff_emb.of_le (by norm_num))
    ctx.injective_mfderiv ctx.injective_emb ctx.two_mul_γ_pos ctx.le_federerReachEdist p
theorem norm_tangentProj_le_one {x : V} (hx : x ∈ ctx.manifoldSet) : ‖ctx.tangentProj x‖ ≤ 1 := by
  rw [manifoldSet_def] at hx; obtain ⟨p, rfl⟩ := hx
  rw [ctx.tangentProj_eq_starProjection p]; exact Submodule.starProjection_norm_le _
theorem norm_tangentProj_apply_le {x : V} (hx : x ∈ ctx.manifoldSet) (v : V) :
    ‖ctx.tangentProj x v‖ ≤ ‖v‖ := by
  rw [manifoldSet_def] at hx; obtain ⟨p, rfl⟩ := hx
  rw [ctx.tangentProj_eq_starProjection p]; exact Submodule.norm_starProjection_apply_le _ v
theorem tangentProj_self {x : V} (hx : x ∈ ctx.manifoldSet) {v : V}
    (hv : v ∈ (ctx.tangentProj x).range) : ctx.tangentProj x v = v := by
  rw [manifoldSet_def] at hx; obtain ⟨p, rfl⟩ := hx
  rw [ctx.tangentProj_eq_starProjection p, Submodule.range_starProjection] at hv
  rw [ctx.tangentProj_eq_starProjection p, Submodule.starProjection_eq_self_iff]; exact hv
theorem inner_tangentProj_normal {x : V} (hx : x ∈ ctx.manifoldSet) (v : V) {w : V}
    (hw : w ∈ (ctx.tangentProj x).range) : ⟪v - ctx.tangentProj x v, w⟫ = 0 := by
  rw [manifoldSet_def] at hx; obtain ⟨p, rfl⟩ := hx
  rw [ctx.tangentProj_eq_starProjection p, Submodule.range_starProjection] at hw
  rw [ctx.tangentProj_eq_starProjection p]
  exact Submodule.starProjection_inner_eq_zero
    (K := Metric.immersionTangentSubspace I ctx.emb p) v w hw
theorem sub_tangentProj_mem_federerNormalCone {x : V} (hx : x ∈ ctx.manifoldSet) (v : V) :
    v - ctx.tangentProj x v ∈ Metric.federerNormalCone ctx.manifoldSet x := by
  have : IsManifold I 2 M := IsManifold.of_le (n := (3 : ℕ∞ω)) (by norm_num)
  have hemb : Topology.IsEmbedding ctx.emb :=
    (ctx.contMDiff_emb.continuous.isClosedEmbedding ctx.injective_emb).isEmbedding
  rw [manifoldSet_def] at hx; obtain ⟨p, rfl⟩ := hx
  rw [ctx.tangentProj_eq_starProjection p, ctx.manifoldSet_def,
    Metric.federerNormalCone_range (ctx.contMDiff_emb.of_le (by norm_num))
      (ctx.injective_mfderiv p) hemb, ← Metric.orthogonal_immersionTangentSubspace]
  exact Submodule.sub_starProjection_mem_orthogonal
    (K := Metric.immersionTangentSubspace I ctx.emb p) v
theorem norm_tangentProj_sq_add_normal_sq {x : V} (hx : x ∈ ctx.manifoldSet) (v : V) :
    ‖ctx.tangentProj x v‖ ^ 2 + ‖v - ctx.tangentProj x v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [manifoldSet_def] at hx; obtain ⟨p, rfl⟩ := hx
  rw [ctx.tangentProj_eq_starProjection p,
    ← Submodule.starProjection_orthogonal_val (K := Metric.immersionTangentSubspace I ctx.emb p)]
  exact (Submodule.norm_sq_eq_add_norm_sq_starProjection v
    (Metric.immersionTangentSubspace I ctx.emb p)).symm

/-- Orthogonal normal projection `id - ctx.tangentProj x`. -/
noncomputable def normalProj (x : V) : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - ctx.tangentProj x
theorem normalProj_def (x : V) :
    ctx.normalProj x = ContinuousLinearMap.id ℝ V - ctx.tangentProj x := by rw [normalProj]
@[simp, grind =] theorem normalProj_apply (x v : V) :
    ctx.normalProj x v = v - ctx.tangentProj x v := by rw [normalProj_def]; rfl
theorem tangentProj_idempotent {x : V} (hx : x ∈ ctx.manifoldSet) (v : V) :
    ctx.tangentProj x (ctx.tangentProj x v) = ctx.tangentProj x v :=
  ctx.tangentProj_self hx ⟨v, rfl⟩
theorem normalProj_tangentProj {x : V} (hx : x ∈ ctx.manifoldSet) (v : V) :
    ctx.normalProj x (ctx.tangentProj x v) = 0 := by
  rw [normalProj_apply, ctx.tangentProj_idempotent hx, sub_self]
theorem normalProj_mem_federerNormalCone {x : V} (hx : x ∈ ctx.manifoldSet) (v : V) :
    ctx.normalProj x v ∈ Metric.federerNormalCone ctx.manifoldSet x := by
  rw [normalProj_apply]; exact ctx.sub_tangentProj_mem_federerNormalCone hx v
theorem norm_normalProj_apply_le {x : V} (hx : x ∈ ctx.manifoldSet) (v : V) :
    ‖ctx.normalProj x v‖ ≤ ‖v‖ := by
  have hsq : ‖ctx.normalProj x v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [normalProj_apply, ← ctx.norm_tangentProj_sq_add_normal_sq hx v]
    linarith [sq_nonneg ‖ctx.tangentProj x v‖]
  exact le_of_sq_le_sq hsq (norm_nonneg v)

/-- Diameter `Metric.diam ctx.manifoldSet`. -/
noncomputable def diam : ℝ := Metric.diam ctx.manifoldSet
theorem diam_def : ctx.diam = Metric.diam ctx.manifoldSet := by rw [diam]
theorem diam_nonneg : 0 ≤ ctx.diam := by rw [diam_def]; exact Metric.diam_nonneg
theorem diam_pos [Nontrivial M] : 0 < ctx.diam := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  have hnt : ctx.manifoldSet.Nontrivial := by
    rw [manifoldSet_def]
    exact ⟨ctx.emb a, ⟨a, rfl⟩, ctx.emb b, ⟨b, rfl⟩, ctx.injective_emb.ne hab⟩
  rw [diam_def]; exact Metric.diam_pos hnt ctx.isCompact_manifoldSet.isBounded
theorem norm_sub_le_diam {x y : V} (hx : x ∈ ctx.manifoldSet) (hy : y ∈ ctx.manifoldSet) :
    ‖x - y‖ ≤ ctx.diam := by
  rw [diam_def, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem ctx.isCompact_manifoldSet.isBounded hx hy
section WithNeZeroN
variable {n : ℕ} [NeZero n]
theorem eucMean_mem_convexHull {x : PiLp 2 fun _ : Fin n ↦ V} (hx : ∀ i, x i ∈ ctx.manifoldSet) :
    eucMean x ∈ convexHull ℝ ctx.manifoldSet := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by simp [mul_inv_cancel₀ hn]
  have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (Finset.univ : Finset (Fin n))
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) (by rw [hsum]; exact zero_lt_one)
    (fun i _ ↦ hx i)
  rwa [Finset.centerMass_eq_of_sum_1 _ _ hsum, ← Finset.smul_sum, ← eucMean_def] at hcm
theorem norm_sub_eucMean_le_diam {x : PiLp 2 fun _ : Fin n ↦ V} (hx : ∀ i, x i ∈ ctx.manifoldSet)
    (j : Fin n) : ‖x j - eucMean x‖ ≤ ctx.diam := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have heq : x j - eucMean x = (n : ℝ)⁻¹ • ∑ i : Fin n, (x j - x i) := by
    rw [eucMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ n, smul_sub, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (x j - x i)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x j - x i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, ctx.diam := by
        gcongr with i _; exact ctx.norm_sub_le_diam (hx j) (hx i)
    _ = ctx.diam := by simp [← mul_assoc, inv_mul_cancel₀ hn]

omit [FiniteDimensional ℝ V] in
theorem norm_sub_replicateVec_sq (x : PiLp 2 fun _ : Fin n ↦ V) (z : V) :
    ‖x - replicateVec z‖ ^ 2 =
      ‖x - replicateVec (eucMean x)‖ ^ 2 + (n : ℝ) * ‖eucMean x - z‖ ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum0 : ∑ i : Fin n, (x i - eucMean x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n,
      eucMean_def, smul_smul, mul_inv_cancel₀ hn, one_smul, sub_self]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hexp : ∀ i : Fin n, ‖x i - z‖ ^ 2 =
      ‖x i - eucMean x‖ ^ 2 + 2 * ⟪x i - eucMean x, eucMean x - z⟫ +
        ‖eucMean x - z‖ ^ 2 := fun i ↦ by
    rw [show x i - z = (x i - eucMean x) + (eucMean x - z) by abel]; exact norm_add_sq_real _ _
  simp only [PiLp.sub_apply, replicateVec_apply, hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← sum_inner, hsum0, inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

omit [FiniteDimensional ℝ V] in
theorem norm_sub_replicateVec_eucMean_le (x : PiLp 2 fun _ : Fin n ↦ V) (z : V) :
    ‖x - replicateVec (eucMean x)‖ ≤ ‖x - replicateVec z‖ := by
  have hsq : ‖x - replicateVec (eucMean x)‖ ^ 2 ≤ ‖x - replicateVec z‖ ^ 2 := by
    rw [norm_sub_replicateVec_sq x z]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖eucMean x - z‖)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

theorem norm_replicate_projMean_sub_le (x : PiLp 2 fun _ : Fin n ↦ V) {z : V}
    (hz : z ∈ ctx.manifoldSet) : ‖x - replicateVec (ctx.projMean x)‖ ≤ ‖x - replicateVec z‖ := by
  have hsq : ‖x - replicateVec (ctx.projMean x)‖ ^ 2 ≤ ‖x - replicateVec z‖ ^ 2 := by
    rw [norm_sub_replicateVec_sq x (ctx.projMean x), norm_sub_replicateVec_sq x z]
    have hle := pow_le_pow_left₀ (norm_nonneg _) (ctx.norm_eucMean_sub_projMean_le x hz) 2; gcongr
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Local consensus neighborhood. -/
def neighborhood {n : ℕ} : Set (PiLp 2 fun _ : Fin n ↦ V) :=
  {x | (∀ i, x i ∈ ctx.manifoldSet) ∧ ∀ i, ‖x i - ctx.projMean x‖ ≤ ctx.γ / 2}
theorem neighborhood_def {n : ℕ} :
    ctx.neighborhood (n := n) =
      {x | (∀ i, x i ∈ ctx.manifoldSet) ∧ ∀ i, ‖x i - ctx.projMean x‖ ≤ ctx.γ / 2} := by
  rw [neighborhood]
@[simp, grind =] theorem mem_neighborhood_iff {n : ℕ} {x : PiLp 2 fun _ : Fin n ↦ V} :
    x ∈ ctx.neighborhood ↔
      (∀ i, x i ∈ ctx.manifoldSet) ∧ ∀ i, ‖x i - ctx.projMean x‖ ≤ ctx.γ / 2 := by
  rw [neighborhood_def]; rfl
theorem mem_neighborhood_replicate {z : V} (hz : z ∈ ctx.manifoldSet) :
    replicateVec (n := n) z ∈ ctx.neighborhood := by
  rw [mem_neighborhood_iff]; refine ⟨fun _ ↦ hz, fun _ ↦ ?_⟩
  simp [ctx.projMean_replicate hz]; linarith [ctx.γ_pos]
theorem norm_eucMean_sub_projMean_le_half_γ {x : PiLp 2 fun _ : Fin n ↦ V}
    (hx : x ∈ ctx.neighborhood) : ‖eucMean x - ctx.projMean x‖ ≤ ctx.γ / 2 := by
  rw [mem_neighborhood_iff] at hx
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have heq : eucMean x - ctx.projMean x = (n : ℝ)⁻¹ • ∑ i : Fin n, (x i - ctx.projMean x) := by
    rw [eucMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ n, smul_sub, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (x i - ctx.projMean x)‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - ctx.projMean x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (ctx.γ / 2) := by gcongr with i _; exact hx.2 i
    _ = ctx.γ / 2 := by simp [← mul_assoc, inv_mul_cancel₀ hn]
theorem infDist_eucMean_le_half_γ {x : PiLp 2 fun _ : Fin n ↦ V} (hx : x ∈ ctx.neighborhood) :
    Metric.infDist (eucMean x) ctx.manifoldSet ≤ ctx.γ / 2 := by
  rw [← ctx.dist_proj (eucMean x), dist_eq_norm]; exact ctx.norm_eucMean_sub_projMean_le_half_γ hx
end WithNeZeroN

private lemma exists_projLipConst : ∃ L_P : ℝ, 0 ≤ L_P ∧ ∀ p ∈ ctx.manifoldSet,
    ∀ q ∈ ctx.manifoldSet, ‖ctx.tangentProj p - ctx.tangentProj q‖ ≤ L_P * ‖p - q‖ := by
  simp_rw [tangentProj_def, proj_def, manifoldSet_def]
  exact Metric.exists_lipschitz_fderiv_nearestPointProj_on_range ctx.contMDiff_emb
    ctx.injective_mfderiv ctx.injective_emb ctx.two_mul_γ_pos ctx.le_federerReachEdist
/-- Lipschitz constant `L_P ≥ 0` of `p ↦ ctx.tangentProj p` on `ctx.manifoldSet`. -/
noncomputable def projLipConst : ℝ := Classical.choose ctx.exists_projLipConst
theorem projLipConst_nonneg : 0 ≤ ctx.projLipConst :=
  (Classical.choose_spec ctx.exists_projLipConst).1
theorem norm_tangentProj_sub_le {p q : V} (hp : p ∈ ctx.manifoldSet) (hq : q ∈ ctx.manifoldSet) :
    ‖ctx.tangentProj p - ctx.tangentProj q‖ ≤ ctx.projLipConst * ‖p - q‖ :=
  (Classical.choose_spec ctx.exists_projLipConst).2 p hp q hq

private lemma exists_projQuadConst : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ p ∈ ctx.manifoldSet, ∀ u : V,
    ‖ctx.proj (p + u) - p - ctx.tangentProj p u‖ ≤ Q * ‖u‖ ^ 2 := by
  simp_rw [tangentProj_def, proj_def, manifoldSet_def]
  exact Metric.exists_quad_nearestPointProj_bound ctx.contMDiff_emb ctx.injective_mfderiv
    ctx.injective_emb ctx.two_mul_γ_pos ctx.le_federerReachEdist
/-- Global quadratic Taylor constant `Q ≥ 0` of `ctx.proj` on `ctx.manifoldSet`. -/
noncomputable def projQuadConst : ℝ := Classical.choose ctx.exists_projQuadConst
theorem projQuadConst_nonneg : 0 ≤ ctx.projQuadConst :=
  (Classical.choose_spec ctx.exists_projQuadConst).1
theorem norm_proj_taylor_global_le {p : V} (hp : p ∈ ctx.manifoldSet) (u : V) :
    ‖ctx.proj (p + u) - p - ctx.tangentProj p u‖ ≤ ctx.projQuadConst * ‖u‖ ^ 2 :=
  (Classical.choose_spec ctx.exists_projQuadConst).2 p hp u

private lemma exists_secondDerivBound :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ z ∈ {z : V | Metric.infDist z ctx.manifoldSet ≤ ctx.γ},
      ‖fderiv ℝ (fderiv ℝ ctx.proj) z‖ ≤ M₂ := by
  simp_rw [proj_def, manifoldSet_def]
  exact Metric.exists_secondDeriv_bound_nearestPointProj ctx.contMDiff_emb ctx.injective_mfderiv
    ctx.injective_emb ctx.two_mul_γ_pos ctx.le_federerReachEdist ctx.γ_lt_two_mul_γ
/-- Uniform bound `M₂ ≥ 0` on `D^2 ctx.proj` over `{z | infDist z M ≤ γ}`. -/
noncomputable def secondDerivBound : ℝ := Classical.choose ctx.exists_secondDerivBound
theorem secondDerivBound_nonneg :
    0 ≤ ctx.secondDerivBound := (Classical.choose_spec ctx.exists_secondDerivBound).1
theorem norm_secondDeriv_proj_le_on_tube {z : V} (hz : Metric.infDist z ctx.manifoldSet ≤ ctx.γ) :
    ‖fderiv ℝ (fderiv ℝ ctx.proj) z‖ ≤ ctx.secondDerivBound :=
  (Classical.choose_spec ctx.exists_secondDerivBound).2 z hz

/-- Constant `2 * ctx.projLipConst`. -/
noncomputable def tangentLipConst : ℝ := 2 * ctx.projLipConst
theorem tangentLipConst_def :
    ctx.tangentLipConst = 2 * ctx.projLipConst := by rw [tangentLipConst]
theorem tangentLipConst_nonneg : 0 ≤ ctx.tangentLipConst := by
  rw [tangentLipConst_def]; exact mul_nonneg zero_le_two ctx.projLipConst_nonneg
end SubmanifoldProps
end CompactSubmanifoldContext

/-- Decentralized smooth optimization problem over `ctx.manifoldSet`. -/
structure SmoothDecentralizedProblem {E V H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
    (ctx : CompactSubmanifoldContext (V := V) (M := M) I) (n : ℕ) [NeZero n] where
  /-- Local objective function `f i : V → ℝ` at each agent `i : Fin n`. -/
  f : Fin n → V → ℝ
  /-- Global differentiability of every local objective `f i`. -/
  differentiable : ∀ i, Differentiable ℝ (f i)
  /-- Lipschitz modulus `Lf ≥ 0` of `gradient (f i)` on `convexHull ℝ ctx.manifoldSet`. -/
  Lf : ℝ
  /-- Nonnegativity of `Lf`. -/
  Lf_nonneg : 0 ≤ Lf
  /-- Euclidean gradient Lipschitz condition on `convexHull ℝ ctx.manifoldSet`. -/
  lipschitzOn_egrad : ∀ i, ∀ x ∈ convexHull ℝ ctx.manifoldSet,
    ∀ y ∈ convexHull ℝ ctx.manifoldSet, ‖gradient (f i) x - gradient (f i) y‖ ≤ Lf * ‖x - y‖
  /-- Uniform Euclidean gradient bound `LG ≥ 0` on `ctx.manifoldSet`. -/
  LG : ℝ
  /-- Nonnegativity of `LG`. -/
  LG_nonneg : 0 ≤ LG
  /-- Uniform bound `‖gradient (f i) x‖ ≤ LG` on `ctx.manifoldSet`. -/
  norm_egrad_le : ∀ i, ∀ x ∈ ctx.manifoldSet, ‖gradient (f i) x‖ ≤ LG

namespace SmoothDecentralizedProblem
section ProblemProps
variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]
  {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
  (prob : SmoothDecentralizedProblem ctx n)

private lemma gradient_sum_aux {ι : Type*} (s : Finset ι) (g : ι → V → ℝ) {x : V}
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    gradient (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, gradient (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gradient]
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, DifferentiableAt ℝ (g i) x :=
      fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    have heq : (fun y ↦ ∑ i ∈ insert a t, g i y) = g a + fun y ↦ ∑ i ∈ t, g i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [heq, TauCeti.gradient_add (hd a (Finset.mem_insert_self a t))
      (DifferentiableAt.fun_sum ht), Finset.sum_insert ha, ih ht]

/-- Average objective `n⁻¹ * ∑ i, prob.f i x`. -/
noncomputable def obj (x : V) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, prob.f i x
theorem obj_def : prob.obj = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, prob.f i x := by funext x; rw [obj]
@[simp, grind =] theorem obj_apply (x : V) :
    prob.obj x = (n : ℝ)⁻¹ * ∑ i : Fin n, prob.f i x := by rw [obj_def]
theorem differentiable_obj : Differentiable ℝ prob.obj := fun x ↦ by
  rw [obj_def]
  exact (DifferentiableAt.fun_sum fun i _ ↦ prob.differentiable i x).const_mul (n : ℝ)⁻¹
theorem gradient_obj (x : V) :
    gradient prob.obj x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (prob.f i) x := by
  have heq : prob.obj = (n : ℝ)⁻¹ • fun y ↦ ∑ i : Fin n, prob.f i y := by
    ext y; simp [obj_apply, smul_eq_mul]
  rw [heq, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
  congr 1; exact gradient_sum_aux Finset.univ prob.f fun i _ ↦ prob.differentiable i x

/-- Minimum value `sInf (prob.obj '' ctx.manifoldSet)`. -/
noncomputable def minObj : ℝ := sInf (prob.obj '' ctx.manifoldSet)
theorem minObj_def : prob.minObj = sInf (prob.obj '' ctx.manifoldSet) := by rw [minObj]
theorem minObj_le {x : V} (hx : x ∈ ctx.manifoldSet) : prob.minObj ≤ prob.obj x := by
  rw [minObj_def]
  have hbdd : BddBelow (prob.obj '' ctx.manifoldSet) :=
    ctx.isCompact_manifoldSet.bddBelow_image prob.differentiable_obj.continuous.continuousOn
  exact csInf_le hbdd (Set.mem_image_of_mem prob.obj hx)

/-- Local Riemannian gradient `ctx.tangentProj x (gradient (prob.f i) x)`. -/
noncomputable def riemGrad (i : Fin n) (x : V) : V := ctx.tangentProj x (gradient (prob.f i) x)
theorem riemGrad_def (i : Fin n) (x : V) :
    prob.riemGrad i x = ctx.tangentProj x (gradient (prob.f i) x) := by rw [riemGrad]
theorem riemGrad_mem_tangentRange (i : Fin n) (x : V) :
    prob.riemGrad i x ∈ (ctx.tangentProj x).range := by
  rw [riemGrad_def]; exact ⟨gradient (prob.f i) x, rfl⟩
theorem norm_riemGrad_le {i : Fin n} {x : V} (hx : x ∈ ctx.manifoldSet) :
    ‖prob.riemGrad i x‖ ≤ prob.LG := by
  rw [riemGrad_def]; exact (ctx.norm_tangentProj_apply_le hx _).trans (prob.norm_egrad_le i x hx)

/-- Global Riemannian gradient `ctx.tangentProj x (gradient prob.obj x)`. -/
noncomputable def avgRiemGrad (x : V) : V := ctx.tangentProj x (gradient prob.obj x)
theorem avgRiemGrad_def (x : V) :
    prob.avgRiemGrad x = ctx.tangentProj x (gradient prob.obj x) := by rw [avgRiemGrad]
theorem avgRiemGrad_eq_avg (x : V) :
    prob.avgRiemGrad x = (n : ℝ)⁻¹ • ∑ i : Fin n, prob.riemGrad i x := by
  rw [avgRiemGrad_def, prob.gradient_obj, map_smul, map_sum]; simp only [riemGrad_def]
theorem norm_avgRiemGrad_le {x : V} (hx : x ∈ ctx.manifoldSet) :
    ‖prob.avgRiemGrad x‖ ≤ prob.LG := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [prob.avgRiemGrad_eq_avg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, prob.riemGrad i x‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖prob.riemGrad i x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, prob.LG := by gcongr with i _; exact prob.norm_riemGrad_le hx
    _ = prob.LG := by simp [← mul_assoc, inv_mul_cancel₀ hn_pos.ne']

/-- Stacked local Riemannian gradient vector. -/
noncomputable def gradVec (x : PiLp 2 fun _ : Fin n ↦ V) : PiLp 2 fun _ : Fin n ↦ V :=
  WithLp.toLp 2 fun i ↦ prob.riemGrad i (x i)
theorem gradVec_def (x : PiLp 2 fun _ : Fin n ↦ V) :
    prob.gradVec x = WithLp.toLp 2 fun i ↦ prob.riemGrad i (x i) := by rw [gradVec]
@[simp, grind =] theorem gradVec_apply (x : PiLp 2 fun _ : Fin n ↦ V) (i : Fin n) :
    prob.gradVec x i = prob.riemGrad i (x i) := by rw [gradVec_def]
theorem norm_gradVec_le {x : PiLp 2 fun _ : Fin n ↦ V} (hx : ∀ i, x i ∈ ctx.manifoldSet) :
    ‖prob.gradVec x‖ ≤ Real.sqrt n * prob.LG := by
  have hsq : ‖prob.gradVec x‖ ^ 2 ≤ (Real.sqrt n * prob.LG) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ i : Fin n, ‖prob.gradVec x i‖ ^ 2 ≤ ∑ _ : Fin n, prob.LG ^ 2 := by
          gcongr with i _; rw [gradVec_apply]; exact prob.norm_riemGrad_le (hx i)
      _ = (n : ℝ) * prob.LG ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg n) prob.LG_nonneg)

/-- Riemannian quadratic upper bound constant `prob.Lf + prob.LG / (2 * ctx.γ)`. -/
noncomputable def Lg : ℝ := prob.Lf + prob.LG / (2 * ctx.γ)
theorem Lg_def : prob.Lg = prob.Lf + prob.LG / (2 * ctx.γ) := by rw [Lg]
theorem Lg_nonneg : 0 ≤ prob.Lg := by
  rw [Lg_def]; exact add_nonneg prob.Lf_nonneg (div_nonneg prob.LG_nonneg ctx.two_mul_γ_pos.le)

/-- Unified smoothness constant `max prob.LG (max prob.Lg (prob.Lf + prob.LG * L_P))`. -/
noncomputable def L : ℝ := max prob.LG (max prob.Lg (prob.Lf + prob.LG * ctx.projLipConst))
theorem L_def :
    prob.L = max prob.LG (max prob.Lg (prob.Lf + prob.LG * ctx.projLipConst)) := by rw [L]
theorem L_nonneg : 0 ≤ prob.L := by rw [L_def]; exact le_max_of_le_left prob.LG_nonneg
theorem LG_le_L : prob.LG ≤ prob.L := by rw [L_def]; exact le_max_left _ _
theorem Lg_le_L : prob.Lg ≤ prob.L := by rw [L_def]; exact le_max_of_le_right (le_max_left _ _)
theorem riemLip_le_L : prob.Lf + prob.LG * ctx.projLipConst ≤ prob.L := by
  rw [L_def]; exact le_max_of_le_right (le_max_right _ _)

/-- `ε`-stationarity predicate on `PiLp 2 fun _ : Fin n ↦ V`. -/
def IsEpsStationary (ε : ℝ) (x : PiLp 2 fun _ : Fin n ↦ V) : Prop :=
  (∀ i, x i ∈ ctx.manifoldSet) ∧ ∃ xBar ∈ Metric.metricProjSet ctx.manifoldSet (eucMean x),
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - xBar‖ ^ 2 ≤ ε ∧ ‖prob.avgRiemGrad xBar‖ ^ 2 ≤ ε
theorem isEpsStationary_def (ε : ℝ) (x : PiLp 2 fun _ : Fin n ↦ V) :
    prob.IsEpsStationary ε x = ((∀ i, x i ∈ ctx.manifoldSet) ∧
      ∃ xBar ∈ Metric.metricProjSet ctx.manifoldSet (eucMean x),
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - xBar‖ ^ 2 ≤ ε ∧ ‖prob.avgRiemGrad xBar‖ ^ 2 ≤ ε) := by
  rw [IsEpsStationary]
@[simp, grind =] theorem isEpsStationary_iff {ε : ℝ} {x : PiLp 2 fun _ : Fin n ↦ V} :
    prob.IsEpsStationary ε x ↔ (∀ i, x i ∈ ctx.manifoldSet) ∧
      ∃ xBar ∈ Metric.metricProjSet ctx.manifoldSet (eucMean x),
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - xBar‖ ^ 2 ≤ ε ∧ ‖prob.avgRiemGrad xBar‖ ^ 2 ≤ ε := by
  rw [isEpsStationary_def]
theorem isEpsStationary_of_projMean {ε : ℝ} {x : PiLp 2 fun _ : Fin n ↦ V}
    (hx : ∀ i, x i ∈ ctx.manifoldSet)
    (hcons : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - ctx.projMean x‖ ^ 2 ≤ ε)
    (hgrad : ‖prob.avgRiemGrad (ctx.projMean x)‖ ^ 2 ≤ ε) : prob.IsEpsStationary ε x := by
  rw [isEpsStationary_iff]
  exact ⟨hx, ctx.projMean x, ctx.projMean_mem_metricProjSet x, hcons, hgrad⟩
theorem isEpsStationary_iff_projMean {ε : ℝ} {x : PiLp 2 fun _ : Fin n ↦ V}
    (hinf : Metric.infDist (eucMean x) ctx.manifoldSet < 2 * ctx.γ) :
    prob.IsEpsStationary ε x ↔ (∀ i, x i ∈ ctx.manifoldSet) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - ctx.projMean x‖ ^ 2 ≤ ε ∧
      ‖prob.avgRiemGrad (ctx.projMean x)‖ ^ 2 ≤ ε := by
  have hunp : eucMean x ∈ Metric.unpSet ctx.manifoldSet :=
    Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist ctx.manifoldSet_nonempty
      ctx.isClosed_manifoldSet ctx.le_federerReachEdist hinf
  have hsing : Metric.metricProjSet ctx.manifoldSet (eucMean x) = {ctx.projMean x} := by
    rw [ctx.projMean_def, ctx.proj_def]
    exact Metric.metricProjSet_eq_singleton_of_mem_unpSet hunp
  simp [isEpsStationary_iff, hsing]

/-- Diminishing DPRGD step size `(Real.sqrt ((k : ℝ) + 1))⁻¹ * min (ctx.γ / (24 * prob.L)) 1`. -/
noncomputable def dprgdAlpha (k : ℕ) : ℝ :=
  (Real.sqrt ((k : ℝ) + 1))⁻¹ * min (ctx.γ / (24 * prob.L)) 1
theorem dprgdAlpha_def (k : ℕ) :
    prob.dprgdAlpha k = (Real.sqrt ((k : ℝ) + 1))⁻¹ * min (ctx.γ / (24 * prob.L)) 1 := by
  rw [dprgdAlpha]
private lemma dprgdAlpha_min_nonneg : 0 ≤ min (ctx.γ / (24 * prob.L)) 1 :=
  le_min (div_nonneg ctx.γ_pos.le (mul_nonneg (by norm_num) prob.L_nonneg)) zero_le_one
theorem dprgdAlpha_nonneg (k : ℕ) : 0 ≤ prob.dprgdAlpha k := by
  rw [dprgdAlpha_def]
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) prob.dprgdAlpha_min_nonneg
theorem dprgdAlpha_pos (hL : 0 < prob.L) (k : ℕ) : 0 < prob.dprgdAlpha k := by
  rw [dprgdAlpha_def]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    (lt_min (div_pos ctx.γ_pos (mul_pos (by norm_num) hL)) zero_lt_one)
theorem dprgdAlpha_antitone : Antitone prob.dprgdAlpha := by
  intro k m hkm; rw [dprgdAlpha_def, dprgdAlpha_def]
  have hle : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((m : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hkm)
  have hpos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hpos.trans_le hle) hpos).mpr hle)
    prob.dprgdAlpha_min_nonneg
theorem dprgdAlpha_le_div24 (_hL : 0 < prob.L) (k : ℕ) :
    prob.dprgdAlpha k ≤ ctx.γ / (24 * prob.L) := by
  rw [dprgdAlpha_def]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hsqrt)
    prob.dprgdAlpha_min_nonneg).trans (by rw [one_mul]; exact min_le_left _ _)
end ProblemProps
end SmoothDecentralizedProblem

section ConsensusEgrad
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) (t : ℕ) (x : PiLp 2 fun _ : Fin n ↦ V)

/-- Euclidean consensus gradient `Matrix.kronIdMap (1 - net.weights ^ t) x`. -/
noncomputable def consensusEgrad : PiLp 2 fun _ : Fin n ↦ V :=
  Matrix.kronIdMap (1 - net.weights ^ t) x
theorem consensusEgrad_def :
    consensusEgrad net t x = Matrix.kronIdMap (1 - net.weights ^ t) x := by rw [consensusEgrad]
@[simp, grind =] theorem consensusEgrad_apply (i : Fin n) :
    consensusEgrad net t x i = x i - ∑ j : Fin n, (net.weights ^ t) i j • x j := by
  simp [consensusEgrad_def, Matrix.kronIdMap_apply, Matrix.sub_apply, Matrix.one_apply, sub_smul,
    ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ]
theorem sum_consensusEgrad_eq_zero : ∑ i : Fin n, consensusEgrad net t x i = 0 := by
  rw [consensusEgrad_def]; exact net.sum_kronIdMap_one_sub_weights_pow_eq_zero t x
theorem norm_consensusEgrad_le : ‖consensusEgrad net t x‖ ≤ 2 * ‖x‖ := by
  rw [consensusEgrad_def]; exact net.norm_kronIdMap_one_sub_weights_pow_le t x
theorem consensusEgrad_sub_replicate (z : V) :
    consensusEgrad net t x = consensusEgrad net t (x - replicateVec z) := by
  rw [consensusEgrad_def, consensusEgrad_def, replicateVec_def]
  exact net.kronIdMap_one_sub_weights_pow_sub_replicate t x z
end ConsensusEgrad

section Algorithms
variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

section ConsensusPG
variable (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
  {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) (t : ℕ)

/-- Riemannian gradient of the consensus objective at `x`. -/
noncomputable def consensusRiemGrad (x : PiLp 2 fun _ : Fin n ↦ V) : PiLp 2 fun _ : Fin n ↦ V :=
  WithLp.toLp 2 fun i ↦ ctx.tangentProj (x i) (consensusEgrad net t x i)
theorem consensusRiemGrad_def (x : PiLp 2 fun _ : Fin n ↦ V) :
    consensusRiemGrad ctx net t x =
      WithLp.toLp 2 fun i ↦ ctx.tangentProj (x i) (consensusEgrad net t x i) := by
  rw [consensusRiemGrad]
@[simp, grind =] theorem consensusRiemGrad_apply (x : PiLp 2 fun _ : Fin n ↦ V) (i : Fin n) :
    consensusRiemGrad ctx net t x i = ctx.tangentProj (x i) (consensusEgrad net t x i) := by
  rw [consensusRiemGrad_def]

/-- General projected consensus-gradient step `ctx.projVec (kronIdMap (W^t) x - α • u)`. -/
noncomputable def generalPGStep (α : ℝ) (x u : PiLp 2 fun _ : Fin n ↦ V) :
    PiLp 2 fun _ : Fin n ↦ V :=
  ctx.projVec (Matrix.kronIdMap (net.weights ^ t) x - α • u)
theorem generalPGStep_def (α : ℝ) (x u : PiLp 2 fun _ : Fin n ↦ V) :
    generalPGStep ctx net t α x u =
      ctx.projVec (Matrix.kronIdMap (net.weights ^ t) x - α • u) := by rw [generalPGStep]
@[simp, grind =] theorem generalPGStep_apply (α : ℝ) (x u : PiLp 2 fun _ : Fin n ↦ V)
    (i : Fin n) : generalPGStep ctx net t α x u i =
      ctx.proj ((∑ j : Fin n, (net.weights ^ t) i j • x j) - α • u i) := by
  simp [generalPGStep_def, Matrix.kronIdMap_apply]
theorem generalPGStep_mem_manifoldSet (α : ℝ) (x u : PiLp 2 fun _ : Fin n ↦ V) (i : Fin n) :
    generalPGStep ctx net t α x u i ∈ ctx.manifoldSet := by
  rw [generalPGStep_def]; exact ctx.projVec_mem_manifoldSet _ i

/-- Iterate sequence for pure projected consensus gradient descent (`u = 0`). -/
noncomputable def consensusPGSeq (x₀ : PiLp 2 fun _ : Fin n ↦ V) : ℕ → PiLp 2 fun _ : Fin n ↦ V
  | 0 => x₀
  | k + 1 => generalPGStep ctx net t 0 (consensusPGSeq x₀ k) 0
@[simp, grind =] theorem consensusPGSeq_zero (x₀ : PiLp 2 fun _ : Fin n ↦ V) :
    consensusPGSeq ctx net t x₀ 0 = x₀ := by rw [consensusPGSeq]
@[simp, grind =] theorem consensusPGSeq_succ (x₀ : PiLp 2 fun _ : Fin n ↦ V) (k : ℕ) :
    consensusPGSeq ctx net t x₀ (k + 1) =
      generalPGStep ctx net t 0 (consensusPGSeq ctx net t x₀ k) 0 := by rw [consensusPGSeq]
theorem consensusPGSeq_mem_manifoldSet {x₀ : PiLp 2 fun _ : Fin n ↦ V}
    (hx₀ : ∀ i, x₀ i ∈ ctx.manifoldSet) (k : ℕ) (i : Fin n) :
    consensusPGSeq ctx net t x₀ k i ∈ ctx.manifoldSet := by
  cases k with
  | zero => exact hx₀ i
  | succ k => rw [consensusPGSeq_succ]; exact generalPGStep_mem_manifoldSet ctx net t _ _ _ i
end ConsensusPG

section DPRGD
variable {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
  (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n) (t : ℕ)
  (α : ℕ → ℝ) (x₀ : PiLp 2 fun _ : Fin n ↦ V)

/-- Iterate sequence generated by DPRGD. -/
noncomputable def dprgdSeq : ℕ → PiLp 2 fun _ : Fin n ↦ V
  | 0 => x₀
  | k + 1 => let x := dprgdSeq k; generalPGStep ctx net t (α k) x (prob.gradVec x)
@[simp, grind =] theorem dprgdSeq_zero : dprgdSeq prob net t α x₀ 0 = x₀ := by rw [dprgdSeq]
@[simp, grind =] theorem dprgdSeq_succ (k : ℕ) :
    dprgdSeq prob net t α x₀ (k + 1) =
      generalPGStep ctx net t (α k) (dprgdSeq prob net t α x₀ k)
        (prob.gradVec (dprgdSeq prob net t α x₀ k)) := by rw [dprgdSeq]
theorem dprgdSeq_mem_manifoldSet {x₀ : PiLp 2 fun _ : Fin n ↦ V}
    (hx₀ : ∀ i, x₀ i ∈ ctx.manifoldSet) (k : ℕ) (i : Fin n) :
    dprgdSeq prob net t α x₀ k i ∈ ctx.manifoldSet := by
  cases k with
  | zero => exact hx₀ i
  | succ k => rw [dprgdSeq_succ]; exact generalPGStep_mem_manifoldSet ctx net t _ _ _ i
end DPRGD

section DPRGT
variable {ctx : CompactSubmanifoldContext (V := V) (M := M) I} {n : ℕ} [NeZero n]
  (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n) (t : ℕ)
  (α : ℝ) (x₀ : PiLp 2 fun _ : Fin n ↦ V)

/-- Joint primal-tracker sequence `(x_k, s_k)` of DPRGT. -/
noncomputable def dprgtSeq : ℕ → (PiLp 2 fun _ : Fin n ↦ V) × (PiLp 2 fun _ : Fin n ↦ V)
  | 0 => (x₀, prob.gradVec x₀)
  | k + 1 =>
    let st := dprgtSeq k
    let v := WithLp.toLp 2 fun i ↦ ctx.tangentProj (st.1 i) (st.2 i)
    let xNext := generalPGStep ctx net t α st.1 v
    let sNext := Matrix.kronIdMap (net.weights ^ t) st.2 + prob.gradVec xNext - prob.gradVec st.1
    (xNext, sNext)
/-- Primal iterate `x_k` of DPRGT. -/
noncomputable def dprgtX (k : ℕ) : PiLp 2 fun _ : Fin n ↦ V := (dprgtSeq prob net t α x₀ k).1
theorem dprgtX_def (k : ℕ) :
    dprgtX prob net t α x₀ k = (dprgtSeq prob net t α x₀ k).1 := by rw [dprgtX]
/-- Gradient-tracking iterate `s_k` of DPRGT. -/
noncomputable def dprgtS (k : ℕ) : PiLp 2 fun _ : Fin n ↦ V := (dprgtSeq prob net t α x₀ k).2
theorem dprgtS_def (k : ℕ) :
    dprgtS prob net t α x₀ k = (dprgtSeq prob net t α x₀ k).2 := by rw [dprgtS]
/-- Projected gradient-tracking direction `v_k` of DPRGT. -/
noncomputable def dprgtV (k : ℕ) : PiLp 2 fun _ : Fin n ↦ V :=
  WithLp.toLp 2 fun i ↦ ctx.tangentProj (dprgtX prob net t α x₀ k i) (dprgtS prob net t α x₀ k i)
theorem dprgtV_def (k : ℕ) : dprgtV prob net t α x₀ k = WithLp.toLp 2 fun i ↦
    ctx.tangentProj (dprgtX prob net t α x₀ k i) (dprgtS prob net t α x₀ k i) := by rw [dprgtV]
@[simp, grind =] theorem dprgtV_apply (k : ℕ) (i : Fin n) :
    dprgtV prob net t α x₀ k i =
      ctx.tangentProj (dprgtX prob net t α x₀ k i) (dprgtS prob net t α x₀ k i) := by
  rw [dprgtV_def]
theorem dprgtV_mem_tangentRange (k : ℕ) (i : Fin n) :
    dprgtV prob net t α x₀ k i ∈ (ctx.tangentProj (dprgtX prob net t α x₀ k i)).range := by
  rw [dprgtV_apply]; exact ⟨dprgtS prob net t α x₀ k i, rfl⟩
@[simp, grind =] theorem dprgtX_zero :
    dprgtX prob net t α x₀ 0 = x₀ := by rw [dprgtX_def, dprgtSeq]
@[simp, grind =] theorem dprgtX_succ (k : ℕ) :
    dprgtX prob net t α x₀ (k + 1) =
      generalPGStep ctx net t α (dprgtX prob net t α x₀ k) (dprgtV prob net t α x₀ k) := by
  rw [dprgtX_def, dprgtSeq, dprgtV_def, dprgtX_def, dprgtS_def]
@[simp, grind =] theorem dprgtS_zero :
    dprgtS prob net t α x₀ 0 = prob.gradVec x₀ := by rw [dprgtS_def, dprgtSeq]
@[simp, grind =] theorem dprgtS_succ (k : ℕ) :
    dprgtS prob net t α x₀ (k + 1) =
      Matrix.kronIdMap (net.weights ^ t) (dprgtS prob net t α x₀ k) +
        prob.gradVec (dprgtX prob net t α x₀ (k + 1)) -
        prob.gradVec (dprgtX prob net t α x₀ k) := by
  rw [dprgtS_def, dprgtSeq, dprgtX_succ, dprgtV_def, dprgtX_def, dprgtS_def]
theorem dprgtX_mem_manifoldSet {x₀ : PiLp 2 fun _ : Fin n ↦ V}
    (hx₀ : ∀ i, x₀ i ∈ ctx.manifoldSet) (k : ℕ) (i : Fin n) :
    dprgtX prob net t α x₀ k i ∈ ctx.manifoldSet := by
  cases k with
  | zero => exact hx₀ i
  | succ k => rw [dprgtX_succ]; exact generalPGStep_mem_manifoldSet ctx net t _ _ _ i
end DPRGT
end Algorithms
end Papers.arxiv_2304_08241
