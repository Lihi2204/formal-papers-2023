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

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.Optimization.Minimax.SaddleOperator
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Networked Optimization Spaces, Graph Laplacian Lift, and Block-Diagonal Calculus

Product state spaces, Kronecker graph Laplacian (`L ⊗ I_m`) spectral and differential calculus,
block-diagonal coupling operators `W` and `Wᵀ`, and separable multi-agent objective functions for
constrained optimal consensus and distributed resource allocation (`arXiv:2307.07318`, Section II.A
and Section IV).

## Main declarations

- **State spaces and separable calculus (`Papers.arxiv_2307_07318`)**: `ConsensusSpace`,
  `ResourceSpace`, `mem_interior_piSetLp_iff`, `convexOn_sum_piSetLp`, `hasFDerivAt_sum_piLp`,
  `convexOn_half_inner_symm_nonneg`.
- **Laplacian Kronecker lift (`Papers.arxiv_2307_07318`)**: `kronIdMap_lapMatrix_apply`,
  `kronIdMap_lapMatrix_selfAdjoint`, `inner_kronIdMap_lapMatrix_nonneg`,
  `kronIdMap_lapMatrix_const`,
  `sum_kronIdMap_lapMatrix_eq_zero`, `hasFDerivAt_bilinear_kronIdMap_lapMatrix_fst`,
  `hasFDerivAt_bilinear_kronIdMap_lapMatrix_snd`, `hasFDerivAt_inner_kronIdMap_lapMatrix`,
  `hasGradientAt_inner_kronIdMap_lapMatrix`, `gradient_inner_kronIdMap_lapMatrix`,
  `inner_kronIdMap_lapMatrix_eq_zero_iff`, `kronIdMap_lapMatrix_eq_zero_iff`,
  `exists_kronIdMap_lapMatrix_eq_iff_sum_eq_zero`.
- **Consensus and resource objectives and block-diagonal operators (`Papers.arxiv_2307_07318`)**:
  `consensusObj`, `consensusObj_def`, `consensusObj_apply`, `convexOn_consensusObj`,
  `hasFDerivAt_consensusObj`, `gradient_consensusObj`, `blockDiagVec`, `blockDiagVec_def`,
  `blockDiagVec_apply`, `blockDiagTransposeVec`, `blockDiagTransposeVec_def`,
  `blockDiagTransposeVec_apply`, `blockDiagCLM`, `blockDiagCLM_apply`, `inner_blockDiagVec_left`,
  `inner_blockDiagVec_right`, `sum_blockDiagVec`, `norm_blockDiagVec_le`,
  `norm_blockDiagTransposeVec_le`, `resourceObj`, `resourceObj_def`, `resourceObj_apply`,
  `convexOn_resourceObj`, `hasFDerivAt_resourceObj`, `gradient_resourceObj`.

## Source correspondence

Anchored to `arXiv:2307.07318`, Section II.A (`Saddle_point_TAC_7r.tex`, lines 295–330) and
Section IV (lines 464–473, 525–535).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Optimization
open scoped InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2307_07318

/-- Homogeneous multi-agent state space `PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m))`. -/
abbrev ConsensusSpace (N m : ℕ) : Type := PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m))
/-- Heterogeneous resource state space `PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (q i)))`. -/
abbrev ResourceSpace {N : ℕ} (q : Fin N → ℕ) : Type :=
  PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (q i)))

/-! ### 1. Interior of `piSetLp`, Separable Sums, and Affine Slater Duality -/

section Helpers
/-- Membership in `interior (Optimization.piSetLp E Ω)` over a finite index type is equivalent to
coordinatewise membership in `interior (Ω i)`. -/
@[simp] theorem mem_interior_piSetLp_iff {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] {Ω : ∀ i, Set (E i)} {x : PiLp 2 E} :
    x ∈ interior (piSetLp E Ω) ↔ ∀ i, x i ∈ interior (Ω i) := by
  have hpre : piSetLp E Ω = PiLp.homeomorph 2 E ⁻¹' (Set.univ.pi Ω) := by
    rw [piSetLp_def]; ext z; simp [PiLp.homeomorph]
  rw [hpre, ← (PiLp.homeomorph 2 E).preimage_interior, interior_pi_set Set.finite_univ]
  simp [PiLp.homeomorph]
/-- Separable sum of convex functions on `piSetLp E Ω` is convex. -/
theorem convexOn_sum_piSetLp {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] {Ω : ∀ i, Set (E i)}
    (hΩ : ∀ i, Convex ℝ (Ω i)) {g : ∀ i, E i → ℝ} (hg : ∀ i, ConvexOn ℝ (Ω i) (g i)) :
    ConvexOn ℝ (piSetLp E Ω) (fun x : PiLp 2 E ↦ ∑ i, g i (x i)) :=
  ⟨convex_piSetLp hΩ, fun _ hx _ hy _ _ ha hb hab ↦
    (Finset.sum_le_sum fun i _ ↦ (hg i).2 (mem_piSetLp_iff.mp hx i) (mem_piSetLp_iff.mp hy i)
      ha hb hab).trans_eq (by rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum])⟩
/-- Fréchet derivative of a separable sum on `PiLp 2 E`. -/
theorem hasFDerivAt_sum_piLp {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {g : ∀ i, E i → ℝ} {x : PiLp 2 E} (hg : ∀ i, DifferentiableAt ℝ (g i) (x i)) :
    HasFDerivAt (fun x' : PiLp 2 E ↦ ∑ i, g i (x' i))
      (innerSL ℝ (WithLp.toLp 2 (fun i ↦ gradient (g i) (x i)))) x := by
  have hi : ∀ i : ι, HasFDerivAt (fun x' : PiLp 2 E ↦ g i (x' i))
      ((innerSL ℝ (gradient (g i) (x i))).comp (PiLp.proj (p := 2) (𝕜 := ℝ) E i)) x := fun i ↦
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg i).hasGradientAt).comp x
      (PiLp.proj (p := 2) (𝕜 := ℝ) E i).hasFDerivAt
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset ι)) fun i _ ↦ hi i
  have hfn : (∑ i ∈ (Finset.univ : Finset ι), fun x' : PiLp 2 E ↦ g i (x' i)) =
      fun x' ↦ ∑ i, g i (x' i) := by ext x'; simp
  rw [hfn] at hsum; exact hsum.congr_fderiv (by ext dx; simp [PiLp.inner_apply])
/-- Quadratic form `(1 / 2) * ⟪x, T x⟫_ℝ` for symmetric positive semidefinite `T` is convex. -/
theorem convexOn_half_inner_symm_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {S : Set H} (hS : Convex ℝ S)
    {T : H →ₗ[ℝ] H} (hsymm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hpos : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) :
    ConvexOn ℝ S (fun x ↦ (1 / 2 : ℝ) * ⟪x, T x⟫_ℝ) := by
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hxy : ⟪y, T x⟫_ℝ = ⟪x, T y⟫_ℝ := by rw [← hsymm, real_inner_comm]
  have hdiff : 0 ≤ ⟪x, T x⟫_ℝ - 2 * ⟪x, T y⟫_ℝ + ⟪y, T y⟫_ℝ := by
    have h0 := hpos (x - y); simp only [map_sub, inner_sub_left, inner_sub_right, hxy] at h0
    linarith
  have hexp : ⟪a • x + b • y, T (a • x + b • y)⟫_ℝ =
      a ^ 2 * ⟪x, T x⟫_ℝ + 2 * a * b * ⟪x, T y⟫_ℝ + b ^ 2 * ⟪y, T y⟫_ℝ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hxy]; ring
  simp only [smul_eq_mul, hexp]
  have hid : a * ⟪x, T x⟫_ℝ + b * ⟪y, T y⟫_ℝ -
      (a ^ 2 * ⟪x, T x⟫_ℝ + 2 * a * b * ⟪x, T y⟫_ℝ + b ^ 2 * ⟪y, T y⟫_ℝ) =
      a * b * (⟪x, T x⟫_ℝ - 2 * ⟪x, T y⟫_ℝ + ⟪y, T y⟫_ℝ) := by
    linear_combination (a * ⟪x, T x⟫_ℝ + b * ⟪y, T y⟫_ℝ) * hab.symm
  linarith [mul_nonneg (mul_nonneg ha hb) hdiff]

end Helpers

/-! ### 2. Graph Laplacian Kronecker Lift (`L ⊗ I_m`) Calculus -/

section LaplacianKronecker
section LapUncond
variable {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
/-- Coordinate evaluation `(L ⊗ I_m) x i = ∑ j ∈ G.neighborFinset i, (x i - x j)`. -/
theorem kronIdMap_lapMatrix_apply (x : ConsensusSpace N m) (i : Fin N) :
    Matrix.kronIdMap (G.lapMatrix ℝ) x i = ∑ j ∈ G.neighborFinset i, (x i - x j) := by
  ext k; have hmul := G.lapMatrix_mulVec_apply' i (fun j ↦ x j k)
  simp only [Matrix.mulVec, dotProduct] at hmul; simpa [Matrix.kronIdMap_apply] using hmul
/-- Self-adjointness of `Matrix.kronIdMap (G.lapMatrix ℝ)` on `ConsensusSpace N m`. -/
theorem kronIdMap_lapMatrix_selfAdjoint (x y : ConsensusSpace N m) :
    ⟪Matrix.kronIdMap (G.lapMatrix ℝ) x, y⟫_ℝ = ⟪x, Matrix.kronIdMap (G.lapMatrix ℝ) y⟫_ℝ := by
  rw [Matrix.inner_kronIdMap_left, (G.isSymm_lapMatrix ℝ).eq]
/-- Nonnegativity of `⟪x, Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ`. -/
theorem inner_kronIdMap_lapMatrix_nonneg (x : ConsensusSpace N m) :
    0 ≤ ⟪x, Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ :=
  (G.posSemidef_lapMatrix ℝ).inner_kronIdMap_nonneg x
/-- Constant multi-agent profiles lie in the kernel of `Matrix.kronIdMap (G.lapMatrix ℝ)`. -/
@[simp] theorem kronIdMap_lapMatrix_const (c : EuclideanSpace ℝ (Fin m)) :
    Matrix.kronIdMap (G.lapMatrix ℝ) (WithLp.toLp 2 (fun _ : Fin N ↦ c)) = 0 := by
  ext i k; rw [kronIdMap_lapMatrix_apply]; simp
/-- Agentwise sum `∑ i, Matrix.kronIdMap (G.lapMatrix ℝ) x i` vanishes for every graph `G`. -/
theorem sum_kronIdMap_lapMatrix_eq_zero (x : ConsensusSpace N m) :
    ∑ i : Fin N, Matrix.kronIdMap (G.lapMatrix ℝ) x i = 0 := by
  ext k; have hcol : ∀ j : Fin N, ∑ i : Fin N, G.lapMatrix ℝ i j = 0 := fun j ↦ by
    have h1 := congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) j
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h1
    simpa [(G.isSymm_lapMatrix ℝ).apply] using h1
  calc (∑ i : Fin N, Matrix.kronIdMap (G.lapMatrix ℝ) x i) k
      = ∑ i : Fin N, ∑ j : Fin N, G.lapMatrix ℝ i j * x j k := by simp [Matrix.kronIdMap_apply]
    _ = ∑ j : Fin N, (∑ i : Fin N, G.lapMatrix ℝ i j) * x j k := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = 0 := by simp [hcol]
private lemma inner_kronIdMap_lapMatrix_eq_sum_coord (x : ConsensusSpace N m) :
    ⟪x, Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ =
      ∑ k : Fin m, Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) (fun i ↦ x i k) (fun i ↦ x i k) := by
  simp only [PiLp.inner_apply, Matrix.kronIdMap_apply, Matrix.toLinearMap₂'_apply', dotProduct,
    Matrix.mulVec, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    RCLike.inner_apply, RCLike.conj_to_real]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Fréchet derivative of `x' ↦ ⟪v, Matrix.kronIdMap (G.lapMatrix ℝ) x'⟫_ℝ` at `x`. -/
theorem hasFDerivAt_bilinear_kronIdMap_lapMatrix_fst (x v : ConsensusSpace N m) :
    HasFDerivAt (fun x' ↦ ⟪v, Matrix.kronIdMap (G.lapMatrix ℝ) x'⟫_ℝ)
      (innerSL ℝ (Matrix.kronIdMap (G.lapMatrix ℝ) v)) x := by
  let L : ConsensusSpace N m →L[ℝ] ℝ := (innerSL ℝ v).comp (Matrix.kronIdCLM (G.lapMatrix ℝ))
  have hfun : (fun x' ↦ ⟪v, Matrix.kronIdMap (G.lapMatrix ℝ) x'⟫_ℝ) = L := by
    ext x'; simp [L, Matrix.kronIdCLM_apply]
  rw [hfun]; exact L.hasFDerivAt.congr_fderiv (by
    ext dx; simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Matrix.kronIdCLM_apply]; exact (kronIdMap_lapMatrix_selfAdjoint G v dx).symm)
/-- Fréchet derivative of `v' ↦ ⟪v', Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ` at `v`. -/
theorem hasFDerivAt_bilinear_kronIdMap_lapMatrix_snd (x v : ConsensusSpace N m) :
    HasFDerivAt (fun v' ↦ ⟪v', Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ)
      (innerSL ℝ (Matrix.kronIdMap (G.lapMatrix ℝ) x)) v := by
  have heq : (fun v' ↦ ⟪v', Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ) =
      innerSL ℝ (Matrix.kronIdMap (G.lapMatrix ℝ) x) := by ext v'; simp [real_inner_comm]
  rw [heq]; exact (innerSL ℝ (Matrix.kronIdMap (G.lapMatrix ℝ) x)).hasFDerivAt
/-- Fréchet derivative of `(1 / 2) * ⟪x', Matrix.kronIdMap (G.lapMatrix ℝ) x'⟫_ℝ` at `x`. -/
theorem hasFDerivAt_inner_kronIdMap_lapMatrix (x : ConsensusSpace N m) :
    HasFDerivAt (fun x' ↦ (1 / 2 : ℝ) * ⟪x', Matrix.kronIdMap (G.lapMatrix ℝ) x'⟫_ℝ)
      (innerSL ℝ (Matrix.kronIdMap (G.lapMatrix ℝ) x)) x := by
  have hT : HasFDerivAt (fun x' ↦ Matrix.kronIdMap (G.lapMatrix ℝ) x')
      (Matrix.kronIdCLM (G.lapMatrix ℝ)) x := by
    have heq : (fun x' ↦ Matrix.kronIdMap (G.lapMatrix ℝ) x') =
        Matrix.kronIdCLM (E := EuclideanSpace ℝ (Fin m)) (G.lapMatrix ℝ) :=
      funext fun x' ↦ (Matrix.kronIdCLM_apply _ x').symm
    rw [heq]; exact (Matrix.kronIdCLM (G.lapMatrix ℝ)).hasFDerivAt
  refine (((hasFDerivAt_id x).inner ℝ hT).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext dx; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, Matrix.kronIdCLM_apply,
    innerSL_apply_apply, smul_eq_mul, id_eq]
  linarith [(kronIdMap_lapMatrix_selfAdjoint G x dx).symm,
    real_inner_comm dx (Matrix.kronIdMap (G.lapMatrix ℝ) x)]
/-- `HasGradientAt` for `(1 / 2) * ⟪x', Matrix.kronIdMap (G.lapMatrix ℝ) x'⟫_ℝ` at `x`. -/
theorem hasGradientAt_inner_kronIdMap_lapMatrix (x : ConsensusSpace N m) :
    HasGradientAt (fun x' ↦ (1 / 2 : ℝ) * ⟪x', Matrix.kronIdMap (G.lapMatrix ℝ) x'⟫_ℝ)
      (Matrix.kronIdMap (G.lapMatrix ℝ) x) x :=
  Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_inner_kronIdMap_lapMatrix G x)
/-- Gradient formula `∇ (fun x' ↦ (1 / 2) * ⟪x', (L ⊗ I_m) x'⟫) x = (L ⊗ I_m) x`. -/
theorem gradient_inner_kronIdMap_lapMatrix (x : ConsensusSpace N m) :
    gradient (fun x' ↦ (1 / 2 : ℝ) * ⟪x', Matrix.kronIdMap (G.lapMatrix ℝ) x'⟫_ℝ) x =
      Matrix.kronIdMap (G.lapMatrix ℝ) x := (hasGradientAt_inner_kronIdMap_lapMatrix G x).gradient
end LapUncond
section LapConn
variable {N m : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
/-- On a connected graph `G`, `⟪x, (L ⊗ I_m) x⟫_ℝ = 0` holds iff `∀ i j, x i = x j`. -/
theorem inner_kronIdMap_lapMatrix_eq_zero_iff (hG : G.Connected) {x : ConsensusSpace N m} :
    ⟪x, Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ = 0 ↔ ∀ i j : Fin N, x i = x j := by
  rw [inner_kronIdMap_lapMatrix_eq_sum_coord]
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) (fun i ↦ x i k) (fun i ↦ x i k) := fun k _ ↦ by
    rw [Matrix.toLinearMap₂'_apply']
    simpa [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg (fun i ↦ x i k)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  simp_rw [Finset.mem_univ, forall_true_left,
    G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ]
  exact ⟨fun h i j ↦ by ext k; exact h k i j (hG i j),
    fun h k i j _ ↦ congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v k) (h i j)⟩
/-- On a connected graph `G`, `(L ⊗ I_m) x = 0` holds iff `∀ i j, x i = x j`. -/
theorem kronIdMap_lapMatrix_eq_zero_iff (hG : G.Connected) {x : ConsensusSpace N m} :
    Matrix.kronIdMap (G.lapMatrix ℝ) x = 0 ↔ ∀ i j : Fin N, x i = x j := by
  refine ⟨fun hx ↦ (inner_kronIdMap_lapMatrix_eq_zero_iff hG).mp (by rw [hx, inner_zero_right]),
    fun h ↦ ?_⟩
  ext i k; rw [kronIdMap_lapMatrix_apply, Finset.sum_eq_zero fun j _ ↦ sub_eq_zero.mpr (h i j)]; rfl
/-- On a connected graph `G`, `u` lies in the range of `L ⊗ I_m` iff `∑ i, u i = 0`. -/
theorem exists_kronIdMap_lapMatrix_eq_iff_sum_eq_zero (hG : G.Connected) (u : ConsensusSpace N m) :
    (∃ z, Matrix.kronIdMap (G.lapMatrix ℝ) z = u) ↔ ∑ i : Fin N, u i = 0 := by
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ sum_kronIdMap_lapMatrix_eq_zero G z, fun hu ↦ ?_⟩
  let T := Matrix.kronIdMap (E := EuclideanSpace ℝ (Fin m)) (G.lapMatrix ℝ)
  let K : Submodule ℝ (ConsensusSpace N m) := LinearMap.range T
  change u ∈ K; rw [← K.orthogonal_orthogonal, Submodule.mem_orthogonal]; intro v hv
  have hvT : ⟪T v, v⟫_ℝ = 0 := (Submodule.mem_orthogonal K v).mp hv (T v) ⟨v, rfl⟩
  rw [kronIdMap_lapMatrix_selfAdjoint] at hvT
  have hcons := (inner_kronIdMap_lapMatrix_eq_zero_iff hG).mp hvT; obtain ⟨i₀⟩ := hG.nonempty
  calc ⟪v, u⟫_ℝ = ∑ i : Fin N, ⟪v i₀, u i⟫_ℝ := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hcons i i₀]
    _ = ⟪v i₀, ∑ i : Fin N, u i⟫_ℝ := (inner_sum Finset.univ (fun i ↦ u i) (v i₀)).symm
    _ = 0 := by rw [hu, inner_zero_right]
end LapConn
end LaplacianKronecker

/-! ### 3. Constrained Optimal Consensus Problem and Augmented Lagrangian $L_1$ -/

section OptimalConsensus
section ConsensusObj
variable {N m : ℕ}
/-- Multi-agent separable consensus objective `consensusObj f x = ∑ i : Fin N, f i (x i)`. -/
def consensusObj (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ) (x : ConsensusSpace N m) : ℝ :=
  ∑ i : Fin N, f i (x i)
theorem consensusObj_def (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ) :
    consensusObj f = fun x ↦ ∑ i : Fin N, f i (x i) := rfl
@[simp, grind =] theorem consensusObj_apply (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ)
    (x : ConsensusSpace N m) : consensusObj f x = ∑ i : Fin N, f i (x i) := rfl
/-- Convexity of `consensusObj f` on `piSetLp _ Ω` when every `Ω i` and `f i` is convex. -/
theorem convexOn_consensusObj {Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m))}
    {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ}
    (hΩ : ∀ i, Convex ℝ (Ω i)) (hf : ∀ i, ConvexOn ℝ (Ω i) (f i)) :
    ConvexOn ℝ (piSetLp _ Ω) (consensusObj f) := convexOn_sum_piSetLp hΩ hf
/-- Fréchet derivative of `consensusObj f` at `x` when every `f i` is differentiable at `x i`. -/
theorem hasFDerivAt_consensusObj {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ}
    {x : ConsensusSpace N m} (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    HasFDerivAt (consensusObj f)
      (innerSL ℝ (WithLp.toLp 2 (fun i ↦ gradient (f i) (x i)))) x := hasFDerivAt_sum_piLp hf
/-- Stacked gradient formula for `consensusObj f` when every `f i` is differentiable at `x i`. -/
theorem gradient_consensusObj {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ}
    {x : ConsensusSpace N m} (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    gradient (consensusObj f) x = WithLp.toLp 2 (fun i ↦ gradient (f i) (x i)) :=
  (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_consensusObj hf)).gradient
end ConsensusObj
end OptimalConsensus

/-! ### 4. Distributed Resource Allocation Problem and Modified Lagrangian $L_2$ -/

section ResourceAllocation
section BlockDiag
variable {N m : ℕ} {q : Fin N → ℕ}
section BlockDiagOps
variable (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ)
/-- Block-diagonal matrix-vector product `W y = (W_i y_i)_{i=1}^N`. -/
def blockDiagVec (y : ResourceSpace q) : ConsensusSpace N m :=
  WithLp.toLp 2 (fun i ↦ Matrix.toEuclideanLin (W i) (y i))
theorem blockDiagVec_def (y : ResourceSpace q) :
    blockDiagVec W y = WithLp.toLp 2 (fun i ↦ Matrix.toEuclideanLin (W i) (y i)) := rfl
@[simp, grind =] theorem blockDiagVec_apply (y : ResourceSpace q) (i : Fin N) :
    blockDiagVec W y i = Matrix.toEuclideanLin (W i) (y i) := rfl
/-- Block-diagonal transposed matrix-vector product `Wᵀ λ = (W_iᵀ λ_i)_{i=1}^N`. -/
def blockDiagTransposeVec (lam : ConsensusSpace N m) : ResourceSpace q :=
  WithLp.toLp 2 (fun i ↦ Matrix.toEuclideanLin (W i)ᵀ (lam i))
theorem blockDiagTransposeVec_def (lam : ConsensusSpace N m) :
    blockDiagTransposeVec W lam = WithLp.toLp 2 (fun i ↦ Matrix.toEuclideanLin (W i)ᵀ (lam i)) :=
  rfl
@[simp, grind =] theorem blockDiagTransposeVec_apply (lam : ConsensusSpace N m) (i : Fin N) :
    blockDiagTransposeVec W lam i = Matrix.toEuclideanLin (W i)ᵀ (lam i) := rfl
@[simp] theorem blockDiagVec_zero : blockDiagVec W 0 = 0 := by ext i k; simp
theorem blockDiagVec_add (y₁ y₂ : ResourceSpace q) :
    blockDiagVec W (y₁ + y₂) = blockDiagVec W y₁ + blockDiagVec W y₂ := by ext i k; simp
theorem blockDiagVec_sub (y₁ y₂ : ResourceSpace q) :
    blockDiagVec W (y₁ - y₂) = blockDiagVec W y₁ - blockDiagVec W y₂ := by ext i k; simp
@[simp] theorem blockDiagVec_neg (y : ResourceSpace q) :
    blockDiagVec W (-y) = -blockDiagVec W y := by ext i k; simp
theorem blockDiagVec_smul (c : ℝ) (y : ResourceSpace q) :
    blockDiagVec W (c • y) = c • blockDiagVec W y := by ext i k; simp
@[simp] theorem blockDiagTransposeVec_zero : blockDiagTransposeVec W 0 = 0 := by ext i k; simp
theorem blockDiagTransposeVec_add (lam₁ lam₂ : ConsensusSpace N m) :
    blockDiagTransposeVec W (lam₁ + lam₂) =
      blockDiagTransposeVec W lam₁ + blockDiagTransposeVec W lam₂ := by ext i k; simp
theorem blockDiagTransposeVec_sub (lam₁ lam₂ : ConsensusSpace N m) :
    blockDiagTransposeVec W (lam₁ - lam₂) =
      blockDiagTransposeVec W lam₁ - blockDiagTransposeVec W lam₂ := by ext i k; simp
@[simp] theorem blockDiagTransposeVec_neg (lam : ConsensusSpace N m) :
    blockDiagTransposeVec W (-lam) = -blockDiagTransposeVec W lam := by ext i k; simp
theorem blockDiagTransposeVec_smul (c : ℝ) (lam : ConsensusSpace N m) :
    blockDiagTransposeVec W (c • lam) = c • blockDiagTransposeVec W lam := by ext i k; simp
private lemma inner_toEuclideanLin_left {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ)
    (u : EuclideanSpace ℝ (Fin s)) (v : EuclideanSpace ℝ (Fin r)) :
    ⟪Matrix.toEuclideanLin A u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin Aᵀ v⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, RCLike.inner_apply, RCLike.conj_to_real, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Adjoint identity `⟪blockDiagVec W y, lam⟫_ℝ = ⟪y, blockDiagTransposeVec W lam⟫_ℝ`. -/
theorem inner_blockDiagVec_left (y : ResourceSpace q) (lam : ConsensusSpace N m) :
    ⟪blockDiagVec W y, lam⟫_ℝ = ⟪y, blockDiagTransposeVec W lam⟫_ℝ := by
  simp only [PiLp.inner_apply, blockDiagVec_apply, blockDiagTransposeVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ inner_toEuclideanLin_left (W i) (y i) (lam i)
/-- Symmetric adjoint identity `⟪lam, blockDiagVec W y⟫_ℝ = ⟪blockDiagTransposeVec W lam, y⟫_ℝ`. -/
theorem inner_blockDiagVec_right (lam : ConsensusSpace N m) (y : ResourceSpace q) :
    ⟪lam, blockDiagVec W y⟫_ℝ = ⟪blockDiagTransposeVec W lam, y⟫_ℝ := by
  rw [real_inner_comm, inner_blockDiagVec_left, real_inner_comm]
/-- Agentwise sum `∑ i, blockDiagVec W y i = ∑ i, Matrix.toEuclideanLin (W i) (y i)`. -/
@[simp, grind =] theorem sum_blockDiagVec (y : ResourceSpace q) :
    ∑ i : Fin N, blockDiagVec W y i = ∑ i : Fin N, Matrix.toEuclideanLin (W i) (y i) := rfl
/-- Continuous linear map packaging `blockDiagVec W`. -/
def blockDiagCLM : ResourceSpace q →L[ℝ] ConsensusSpace N m :=
  LinearMap.toContinuousLinearMap
    { toFun := blockDiagVec W, map_add' := blockDiagVec_add W, map_smul' := blockDiagVec_smul W }
@[simp, grind =] theorem blockDiagCLM_apply (y : ResourceSpace q) :
    blockDiagCLM W y = blockDiagVec W y := rfl
end BlockDiagOps
private lemma norm_toEuclideanLin_transpose_le {r s : ℕ} {A : Matrix (Fin r) (Fin s) ℝ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hA : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ σ)
    (v : EuclideanSpace ℝ (Fin r)) : ‖Matrix.toEuclideanLin Aᵀ v‖ ≤ σ * ‖v‖ := by
  set w := Matrix.toEuclideanLin Aᵀ v
  by_cases hw : w = 0
  · rw [hw, norm_zero]; exact mul_nonneg hσ (norm_nonneg v)
  · have h1 := (real_inner_self_eq_norm_sq w).symm.trans (inner_toEuclideanLin_left A w v).symm
    have h2 := (real_inner_le_norm (Matrix.toEuclideanLin A w) v).trans
      (mul_le_mul_of_nonneg_right (((Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm w
        ).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg w))) (norm_nonneg v))
    nlinarith [h1.le.trans h2, norm_pos_iff.mpr hw]
private lemma norm_piLp_le_of_coord {E₁ E₂ : Fin N → Type*} [∀ i, NormedAddCommGroup (E₁ i)]
    [∀ i, NormedAddCommGroup (E₂ i)] {F : PiLp 2 E₁ → PiLp 2 E₂} {σ : ℝ} (hσ : 0 ≤ σ)
    {u : PiLp 2 E₁} (hu : ∀ i, ‖F u i‖ ≤ σ * ‖u i‖) : ‖F u‖ ≤ σ * ‖u‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hσ (norm_nonneg u))
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
/-- Operator-norm bound `‖blockDiagVec W y‖ ≤ σW * ‖y‖`. -/
theorem norm_blockDiagVec_le {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ} {σW : ℝ}
    (hσ : 0 ≤ σW) (hW : ∀ i, ‖(Matrix.toEuclideanLin (W i)).toContinuousLinearMap‖ ≤ σW)
    (y : ResourceSpace q) : ‖blockDiagVec W y‖ ≤ σW * ‖y‖ :=
  norm_piLp_le_of_coord hσ fun i ↦
    ((Matrix.toEuclideanLin (W i)).toContinuousLinearMap.le_opNorm (y i)).trans
      (mul_le_mul_of_nonneg_right (hW i) (norm_nonneg (y i)))
/-- Operator-norm bound `‖blockDiagTransposeVec W lam‖ ≤ σW * ‖lam‖`. -/
theorem norm_blockDiagTransposeVec_le {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ} {σW : ℝ}
    (hσ : 0 ≤ σW) (hW : ∀ i, ‖(Matrix.toEuclideanLin (W i)).toContinuousLinearMap‖ ≤ σW)
    (lam : ConsensusSpace N m) : ‖blockDiagTransposeVec W lam‖ ≤ σW * ‖lam‖ :=
  norm_piLp_le_of_coord hσ fun i ↦ norm_toEuclideanLin_transpose_le hσ (hW i) (lam i)
end BlockDiag
section ResourceObj
variable {N : ℕ} {q : Fin N → ℕ}
/-- Multi-agent separable resource objective `resourceObj h y = ∑ i : Fin N, h i (y i)`. -/
def resourceObj (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ) (y : ResourceSpace q) : ℝ :=
  ∑ i : Fin N, h i (y i)
theorem resourceObj_def (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ) :
    resourceObj h = fun y ↦ ∑ i : Fin N, h i (y i) := rfl
@[simp, grind =] theorem resourceObj_apply (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ)
    (y : ResourceSpace q) : resourceObj h y = ∑ i : Fin N, h i (y i) := rfl
/-- Convexity of `resourceObj h` on `piSetLp _ Ω` when every `Ω i` and `h i` is convex. -/
theorem convexOn_resourceObj {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))}
    {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    (hΩ : ∀ i, Convex ℝ (Ω i)) (hh : ∀ i, ConvexOn ℝ (Ω i) (h i)) :
    ConvexOn ℝ (piSetLp _ Ω) (resourceObj h) := convexOn_sum_piSetLp hΩ hh
/-- Fréchet derivative of `resourceObj h` at `y` when every `h i` is differentiable at `y i`. -/
theorem hasFDerivAt_resourceObj {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    {y : ResourceSpace q} (hh : ∀ i, DifferentiableAt ℝ (h i) (y i)) :
    HasFDerivAt (resourceObj h)
      (innerSL ℝ (WithLp.toLp 2 (fun i ↦ gradient (h i) (y i)))) y := hasFDerivAt_sum_piLp hh
/-- Stacked gradient formula for `resourceObj h` when every `h i` is differentiable at `y i`. -/
theorem gradient_resourceObj {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    {y : ResourceSpace q} (hh : ∀ i, DifferentiableAt ℝ (h i) (y i)) :
    gradient (resourceObj h) y = WithLp.toLp 2 (fun i ↦ gradient (h i) (y i)) :=
  (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_resourceObj hh)).gradient
end ResourceObj
end ResourceAllocation

end Papers.arxiv_2307_07318
