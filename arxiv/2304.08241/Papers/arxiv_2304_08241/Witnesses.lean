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

public import Papers.arxiv_2304_08241.SubmanifoldInequalities
public import Mathlib.Geometry.Manifold.Instances.Sphere

import PaperLib.Geometry.Euclidean.FedererReach
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Intended-Domain Witnesses and Source Counterexamples

This module constructs concrete, non-degenerate intended-domain witnesses and compiling
standard-axiom counterexamples to unguarded source claims in Kangkang Deng and Jiang Hu,
"Decentralized projected Riemannian gradient method for smooth optimization on compact
submanifolds" (`arXiv:2304.08241`), using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_08241.WitnessPlane`, `Papers.arxiv_2304_08241.WitnessCircle`,
  `Papers.arxiv_2304_08241.sphereCtx`: concrete `CompactSubmanifoldContext` on the unit circle
  $S^1 \subseteq \mathbb{R}^2$ with reach half-bound $\gamma = 1/2$ and diameter `2`.
* `Papers.arxiv_2304_08241.witnessTwoNodeNet`: concrete 2-agent lazy complete-graph network
  with explicit `secondLargestSV = 1 / 3`.
* `Papers.arxiv_2304_08241.sphereProblem`, `Papers.arxiv_2304_08241.sphereConsInit`,
  `Papers.arxiv_2304_08241.sphereInit`: heterogeneous quadratic decentralized problem with
  strictly positive `Lf`, `LG`, `L`, non-stationary point `!₂[1, 0]`, and both consensual and
  non-consensual initializations in `sphereCtx.neighborhood`.
* `Papers.arxiv_2304_08241.sphere_nearestPointProj_zero_mem_convexHull`: domain counterexample
  showing $0 \in \mathrm{conv}(S^1)$ while `sphereCtx.proj` is discontinuous and nondifferentiable
  at $0$ (refuting `\label{lemma:quadratic}`'s `conv(M)` formulation).
* `Papers.arxiv_2304_08241.lem_consensus_uniform_C_counterexample`: step-size counterexample
  refuting an $L$-independent constant $C$ at $k = 0$ in `\label{lem:consensus}` when
  `L < γ / 24`.
* `Papers.arxiv_2304_08241.lemma_dpgta_consensus_uniform_D_counterexample`: consensus
  counterexample refuting an `(L, n, α)`-independent constant $D$ at $k = 0$ in
  `\label{lemma:dpgta:consensus}` when `x₀ ≠ replicateVec (projMean x₀)`.
* `Papers.arxiv_2304_08241.sphere_consensusPGSeq_nonvacuity`,
  `Papers.arxiv_2304_08241.sphere_decentralized_joint_witness`: joint non-vacuity witnesses for
  `consensusPGSeq_linear_convergence` and the DPRGD/DPRGT round and problem hypotheses.
-/

public section

namespace Papers.arxiv_2304_08241

open Filter Matrix Metric Set
open scoped ContDiff ENNReal EuclideanGeometry InnerProductSpace Manifold RealInnerProductSpace
  Topology

/-! ### 1. Concrete Unit-Circle Submanifold Context -/

/-- Ambient Euclidean plane `ℝ²` used for concrete witness constructions. -/
abbrev WitnessPlane := EuclideanSpace ℝ (Fin 2)

/-- Ambient unit circle `S¹ ⊆ ℝ²`. -/
noncomputable abbrev WitnessCircle : Set WitnessPlane := Metric.sphere (0 : WitnessPlane) 1

private lemma plane_norm_sq (x : WitnessPlane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma plane_inner (x y : WitnessPlane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma plane_norm_eq_one_iff (x : WitnessPlane) : ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [← plane_norm_sq]
  constructor
  · intro h; rw [h, one_pow]
  · intro h; nlinarith [norm_nonneg x]

private lemma plane_mem_sphere_iff (x : WitnessPlane) :
    x ∈ Metric.sphere (0 : WitnessPlane) 1 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, plane_norm_eq_one_iff]

noncomputable scoped instance : Nonempty WitnessCircle :=
  ⟨⟨!₂[1, 0], by rw [plane_mem_sphere_iff]; norm_num⟩⟩

noncomputable scoped instance : Nontrivial WitnessCircle :=
  ⟨⟨!₂[1, 0], by rw [plane_mem_sphere_iff]; norm_num⟩,
    ⟨!₂[-1, 0], by rw [plane_mem_sphere_iff]; norm_num⟩,
    by
      intro h
      have h0 : (!₂[1, 0] : WitnessPlane) 0 = (!₂[-1, 0] : WitnessPlane) 0 :=
        congrArg (fun x : WitnessCircle ↦ (x : WitnessPlane) 0) h
      norm_num at h0⟩

noncomputable scoped instance : CompactSpace WitnessCircle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : WitnessPlane) 1)

private noncomputable def circleEmb : WitnessCircle → WitnessPlane := Subtype.val

private lemma contMDiff_circleEmb : ContMDiff (𝓡 1) 𝓘(ℝ, WitnessPlane) 3 circleEmb := by
  have : Fact (Module.finrank ℝ WitnessPlane = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contMDiff_coe_sphere

private lemma injective_mfderiv_circleEmb (p : WitnessCircle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, WitnessPlane) circleEmb p) := by
  have : Fact (Module.finrank ℝ WitnessPlane = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hinj := injective_mvfderiv_subtypeVal_sphere (E := WitnessPlane) (n := 1) p
  intro u v huv
  apply hinj
  change NormedSpace.fromTangentSpace (circleEmb p)
      (mfderiv (𝓡 1) 𝓘(ℝ, WitnessPlane) circleEmb p u) =
    NormedSpace.fromTangentSpace (circleEmb p)
      (mfderiv (𝓡 1) 𝓘(ℝ, WitnessPlane) circleEmb p v)
  rw [huv]

/-- Concrete compact $C^3$ submanifold context on the unit circle `S¹ ⊆ ℝ²` with `γ = 1 / 2`. -/
noncomputable def sphereCtx :
    CompactSubmanifoldContext (V := WitnessPlane) (M := WitnessCircle) (𝓡 1) where
  emb := circleEmb
  contMDiff_emb := contMDiff_circleEmb
  injective_mfderiv := injective_mfderiv_circleEmb
  injective_emb := Subtype.val_injective
  γ := 1 / 2
  γ_pos := by norm_num
  le_federerReachEdist := by
    rw [show Set.range circleEmb = Metric.sphere (0 : WitnessPlane) 1 from Subtype.range_coe]
    rw [Metric.federerReachEdist_sphere (0 : WitnessPlane) zero_lt_one]
    norm_num

@[simp]
theorem sphereCtx_manifoldSet : sphereCtx.manifoldSet = Metric.sphere (0 : WitnessPlane) 1 := by
  rw [sphereCtx.manifoldSet_def, sphereCtx]
  exact Subtype.range_coe

@[simp]
theorem sphereCtx_γ : sphereCtx.γ = 1 / 2 := by
  rw [sphereCtx]

theorem sphereCtx_diam_pos : 0 < sphereCtx.diam :=
  sphereCtx.diam_pos

theorem sphereCtx_diam_eq_two : sphereCtx.diam = 2 := by
  have hle : sphereCtx.diam ≤ 2 := by
    rw [sphereCtx.diam_def, sphereCtx_manifoldSet]
    refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hx hy
    rw [dist_eq_norm]
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ = 2 := by rw [hx, hy]; norm_num
  have hge : 2 ≤ sphereCtx.diam := by
    have hx : (!₂[1, 0] : WitnessPlane) ∈ sphereCtx.manifoldSet := by
      rw [sphereCtx_manifoldSet, plane_mem_sphere_iff]; norm_num
    have hy : (!₂[-1, 0] : WitnessPlane) ∈ sphereCtx.manifoldSet := by
      rw [sphereCtx_manifoldSet, plane_mem_sphere_iff]; norm_num
    have hnorm : ‖(!₂[1, 0] : WitnessPlane) - !₂[-1, 0]‖ = 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), plane_norm_sq]
      norm_num
    simpa [hnorm] using sphereCtx.norm_sub_le_diam hx hy
  exact le_antisymm hle hge

/-- For any nonzero vector `z ∈ ℝ²`, the unique nearest point on `S¹` to `z` is `‖z‖⁻¹ • z`. -/
theorem sphere_metricProjSet_of_ne_zero {z : WitnessPlane} (hz : z ≠ 0) :
    Metric.metricProjSet (Metric.sphere (0 : WitnessPlane) 1) z = {‖z‖⁻¹ • z} := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let u : WitnessPlane := ‖z‖⁻¹ • z
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hzn.ne'
  have hu_mem : u ∈ Metric.sphere (0 : WitnessPlane) 1 := mem_sphere_zero_iff_norm.mpr hu_norm
  have hid : ∀ y ∈ Metric.sphere (0 : WitnessPlane) 1,
      ‖z - y‖ ^ 2 = ‖z - u‖ ^ 2 + ‖z‖ * ‖u - y‖ ^ 2 := by
    intro y hy
    have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have hzu : ⟪z, u⟫ = ‖z‖ := by
      simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hzn.ne']
    have huy : ⟪u, y⟫ = ‖z‖⁻¹ * ⟪z, y⟫ := by
      simp only [u, real_inner_smul_left]
    rw [norm_sub_sq_real z y, norm_sub_sq_real z u, norm_sub_sq_real u y,
      hu_norm, hy_norm, hzu, huy]
    field_simp [hzn.ne']
    ring
  ext y
  rw [Metric.mem_metricProjSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hy, hmin⟩
    have hle : ‖z - y‖ ≤ ‖z - u‖ := by simpa only [dist_eq_norm] using hmin u hu_mem
    have hsq : ‖z - y‖ ^ 2 ≤ ‖z - u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hid y hy] at hsq
    have hmul0 : ‖z‖ * ‖u - y‖ ^ 2 ≤ 0 := by linarith
    have huy0 : ‖u - y‖ ^ 2 = 0 := by
      nlinarith [mul_le_mul_of_nonneg_left (sq_nonneg ‖u - y‖) hzn.le]
    have hsub0 : u - y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp huy0)
    exact (sub_eq_zero.mp hsub0).symm
  · rintro rfl
    refine ⟨hu_mem, fun q hq ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖u - z‖ ^ 2 ≤ ‖z - q‖ ^ 2 := by
      rw [hid q hq, norm_sub_rev u z]
      linarith [mul_nonneg hzn.le (sq_nonneg ‖u - q‖)]
    rw [norm_sub_rev] at hsq
    exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- For any nonzero vector `z ∈ ℝ²`, `sphereCtx.proj z = ‖z‖⁻¹ • z`. -/
theorem sphereCtx_proj_of_ne_zero {z : WitnessPlane} (hz : z ≠ 0) :
    sphereCtx.proj z = ‖z‖⁻¹ • z := by
  have hmem := sphereCtx.proj_mem_metricProjSet z
  rw [sphereCtx_manifoldSet, sphere_metricProjSet_of_ne_zero hz, mem_singleton_iff] at hmem
  exact hmem

/-- Whenever `eucMean x ≠ 0`, `sphereCtx.projMean x = ‖eucMean x‖⁻¹ • eucMean x`. -/
theorem sphereCtx_projMean_of_ne_zero {n : ℕ} {x : PiLp 2 fun _ : Fin n ↦ WitnessPlane}
    (hmean : eucMean x ≠ 0) : sphereCtx.projMean x = ‖eucMean x‖⁻¹ • eucMean x := by
  rw [sphereCtx.projMean_def]
  exact sphereCtx_proj_of_ne_zero hmean

/-- At `e₀ = !₂[1, 0]`, the orthogonal tangent projection kills the radial coordinate and keeps
the vertical coordinate. -/
theorem sphereCtx_tangentProj_e0 (v : WitnessPlane) :
    sphereCtx.tangentProj !₂[1, 0] v = !₂[0, v 1] := by
  have he0 : (!₂[1, 0] : WitnessPlane) ∈ Metric.sphere (0 : WitnessPlane) 1 := by
    rw [plane_mem_sphere_iff]; norm_num
  let p₀ : WitnessCircle := ⟨!₂[1, 0], he0⟩
  have he0_mem : (!₂[1, 0] : WitnessPlane) ∈ sphereCtx.manifoldSet := by
    rw [sphereCtx_manifoldSet]; exact he0
  have htan : (sphereCtx.tangentProj !₂[1, 0]).range = (ℝ ∙ (!₂[1, 0] : WitnessPlane))ᗮ := by
    have : Fact (Module.finrank ℝ WitnessPlane = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hemb_p0 : sphereCtx.emb p₀ = !₂[1, 0] := by
      change circleEmb p₀ = !₂[1, 0]
      rfl
    rw [← hemb_p0, sphereCtx.tangentProj_eq_starProjection p₀, Submodule.range_starProjection,
      Metric.immersionTangentSubspace_def]
    have hctx_emb : sphereCtx.emb = circleEmb := by
      rw [sphereCtx]
    rw [hctx_emb]
    have heq : (mfderiv (𝓡 1) 𝓘(ℝ, WitnessPlane) circleEmb p₀ :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] WitnessPlane).range =
        (mvfderiv (𝓡 1) circleEmb p₀).range := by
      rfl
    rw [heq]
    exact range_mvfderiv_subtypeVal p₀
  have hw_tan : (!₂[0, v 1] : WitnessPlane) ∈ (sphereCtx.tangentProj !₂[1, 0]).range := by
    rw [htan, Submodule.mem_orthogonal_singleton_iff_inner_left, plane_inner]
    norm_num
  have hdiff_mem : v - !₂[0, v 1] ∈ (ℝ ∙ (!₂[1, 0] : WitnessPlane)) := by
    rw [Submodule.mem_span_singleton]
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i <;> simp
  have hdiff_tan : sphereCtx.tangentProj !₂[1, 0] (v - !₂[0, v 1]) = 0 := by
    have horth : ∀ w ∈ (sphereCtx.tangentProj !₂[1, 0]).range,
        ⟪v - !₂[0, v 1], w⟫ = 0 := by
      intro w hw
      rw [htan, Submodule.mem_orthogonal_singleton_iff_inner_left] at hw
      rw [Submodule.mem_span_singleton] at hdiff_mem
      obtain ⟨c, hc⟩ := hdiff_mem
      rw [← hc, real_inner_smul_left, real_inner_comm, hw, mul_zero]
    have hself : ⟪v - !₂[0, v 1], sphereCtx.tangentProj !₂[1, 0] (v - !₂[0, v 1])⟫ = 0 :=
      horth (sphereCtx.tangentProj !₂[1, 0] (v - !₂[0, v 1])) ⟨v - !₂[0, v 1], rfl⟩
    have hidem := sphereCtx.inner_tangentProj_normal he0_mem (v - !₂[0, v 1])
      ⟨v - !₂[0, v 1], rfl⟩
    rw [inner_sub_left] at hidem
    change ⟪v - !₂[0, v 1], sphereCtx.tangentProj !₂[1, 0] (v - !₂[0, v 1])⟫ -
        ⟪sphereCtx.tangentProj !₂[1, 0] (v - !₂[0, v 1]),
          sphereCtx.tangentProj !₂[1, 0] (v - !₂[0, v 1])⟫ = 0 at hidem
    have hsq : ‖sphereCtx.tangentProj !₂[1, 0] (v - !₂[0, v 1])‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  calc sphereCtx.tangentProj !₂[1, 0] v
      = sphereCtx.tangentProj !₂[1, 0] ((v - !₂[0, v 1]) + !₂[0, v 1]) := by
        congr 1; abel
    _ = sphereCtx.tangentProj !₂[1, 0] (v - !₂[0, v 1]) +
          sphereCtx.tangentProj !₂[1, 0] !₂[0, v 1] := map_add _ _ _
    _ = !₂[0, v 1] := by
        rw [hdiff_tan, zero_add, sphereCtx.tangentProj_self he0_mem hw_tan]

/-! ### 2. Concrete Network, Heterogeneous Problem, and Initializations -/

/-- Two-agent lazy complete-graph network with diagonal `2 / 3` and off-diagonal `1 / 3` and
explicitly exposed weights for exact spectral computations. -/
noncomputable def witnessTwoNodeNet : DoublyStochasticNetwork 2 where
  graph := ⊤
  connected := { preconnected := SimpleGraph.preconnected_top, nonempty := ⟨0⟩ }
  weights := Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else 1 / 3
  doublyStochastic_weights := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
    · fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
  symm := by
    ext i j
    simp [eq_comm]
  diag_pos _ := by norm_num
  diag_lt_one _ := by norm_num
  pos_iff_adj i j hij := by simp [hij]

theorem witnessTwoNodeNet_weights_apply (i j : Fin 2) :
    witnessTwoNodeNet.weights i j = if i = j then (2 / 3 : ℝ) else 1 / 3 := by
  rw [witnessTwoNodeNet]
  rfl

/-- Exact second largest singular value `1 / 3` of `witnessTwoNodeNet`. -/
theorem witnessTwoNodeNet_secondLargestSV_eq :
    witnessTwoNodeNet.secondLargestSV = 1 / 3 := by
  let hW := witnessTwoNodeNet.isHermitian_weights
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  have htr_mat : witnessTwoNodeNet.weights.trace = 4 / 3 := by
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
      witnessTwoNodeNet_weights_apply, witnessTwoNodeNet_weights_apply]
    norm_num
  have htr_eig : witnessTwoNodeNet.weights.trace =
      hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ +
        hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ := by
    rw [hW.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hsum : ∑ i : Fin 2, hW.eigenvalues i =
        ∑ k : Fin (Fintype.card (Fin 2)), hW.eigenvalues₀ k := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [e, IsHermitian.eigenvalues]
    rw [hsum]
    have hcard := Fintype.card_fin 2
    let e2 : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := Fin.castOrderIso hcard.symm |>.toEquiv
    rw [← e2.sum_comp, Fin.sum_univ_two]
    rfl
  have h1 : hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ = 1 / 3 := by
    have h0 := witnessTwoNodeNet.eigenvalues₀_zero_eq_one
    linarith
  have hpos_nonempty : (Finset.univ.filter
      (fun k : Fin (Fintype.card (Fin 2)) ↦ 0 < k.val)).Nonempty :=
    ⟨⟨1, by rw [Fintype.card_fin]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  rw [witnessTwoNodeNet.secondLargestSV_def hpos_nonempty]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro k hk
    have hkpos : 0 < k.val := (Finset.mem_filter.mp hk).2
    have hlt : k.val < 2 := Nat.lt_of_lt_of_eq k.isLt (Fintype.card_fin 2)
    have hk1 : k = ⟨1, by rw [Fintype.card_fin]; omega⟩ := Fin.ext (by dsimp; omega)
    rw [hk1, h1, abs_of_pos (by norm_num)]
  · have hmem : (⟨1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin 2))) ∈
        Finset.univ.filter (fun k : Fin (Fintype.card (Fin 2)) ↦ 0 < k.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    have hle := Finset.le_sup' (fun k ↦ |hW.eigenvalues₀ k|) hmem
    rwa [h1, abs_of_pos (by norm_num)] at hle

theorem witnessTwoNodeNet_secondLargestSV_pos : 0 < witnessTwoNodeNet.secondLargestSV := by
  rw [witnessTwoNodeNet_secondLargestSV_eq]
  norm_num

private noncomputable def sphereCenters : Fin 2 → WitnessPlane
  | 0 => !₂[1, 0]
  | 1 => !₂[0, 1]

private lemma sphereCenters_norm (i : Fin 2) : ‖sphereCenters i‖ = 1 := by
  rw [plane_norm_eq_one_iff]
  fin_cases i <;> norm_num [sphereCenters]

private lemma sphereProbObj_diff (i : Fin 2) :
    Differentiable ℝ (fun x : WitnessPlane ↦ (1 / 2 : ℝ) * ‖x - sphereCenters i‖ ^ 2) := by
  intro x
  have h1 : DifferentiableAt ℝ (fun y : WitnessPlane ↦ ‖y - sphereCenters i‖ ^ 2) x :=
    (TauCeti.hasGradientAt_norm_sq_sub (sphereCenters i) x).differentiableAt
  exact h1.const_mul (1 / 2 : ℝ)

private lemma sphereProbObj_grad (i : Fin 2) (x : WitnessPlane) :
    gradient (fun y : WitnessPlane ↦ (1 / 2 : ℝ) * ‖y - sphereCenters i‖ ^ 2) x =
      x - sphereCenters i := by
  have heq : (fun y : WitnessPlane ↦ (1 / 2 : ℝ) * ‖y - sphereCenters i‖ ^ 2) =
      (1 / 2 : ℝ) • fun y : WitnessPlane ↦ ‖y - sphereCenters i‖ ^ 2 := by
    ext y; simp [smul_eq_mul]
  rw [heq, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
    TauCeti.gradient_norm_sq_sub]
  module

/-- Non-degenerate heterogeneous smooth decentralized optimization problem on `sphereCtx` with
`n = 2`, `Lf = 1`, and `LG = 2`. -/
noncomputable def sphereProblem : SmoothDecentralizedProblem sphereCtx 2 where
  f i x := (1 / 2 : ℝ) * ‖x - sphereCenters i‖ ^ 2
  differentiable := sphereProbObj_diff
  Lf := 1
  Lf_nonneg := zero_le_one
  lipschitzOn_egrad i x _ y _ := by
    rw [sphereProbObj_grad i x, sphereProbObj_grad i y, one_mul]
    simp [sub_sub_sub_cancel_right]
  LG := 2
  LG_nonneg := by norm_num
  norm_egrad_le i x hx := by
    rw [sphereCtx_manifoldSet, mem_sphere_zero_iff_norm] at hx
    rw [sphereProbObj_grad i x]
    calc ‖x - sphereCenters i‖ ≤ ‖x‖ + ‖sphereCenters i‖ := norm_sub_le _ _
      _ = 2 := by rw [hx, sphereCenters_norm i]; norm_num

theorem sphereProblem_Lf_pos : 0 < sphereProblem.Lf := by
  rw [sphereProblem]; norm_num

theorem sphereProblem_LG_pos : 0 < sphereProblem.LG := by
  rw [sphereProblem]; norm_num

theorem sphereProblem_L_pos : 0 < sphereProblem.L :=
  lt_of_lt_of_le sphereProblem_LG_pos sphereProblem.LG_le_L

theorem sphereProblem_avgRiemGrad_e0_ne_zero :
    sphereProblem.avgRiemGrad !₂[1, 0] ≠ 0 := by
  rw [sphereProblem.avgRiemGrad_def, sphereProblem.gradient_obj]
  have hf0 : sphereProblem.f 0 = fun y : WitnessPlane ↦ (1 / 2 : ℝ) * ‖y - sphereCenters 0‖ ^ 2 :=
    by rw [sphereProblem]
  have hf1 : sphereProblem.f 1 = fun y : WitnessPlane ↦ (1 / 2 : ℝ) * ‖y - sphereCenters 1‖ ^ 2 :=
    by rw [sphereProblem]
  have h0 : gradient (sphereProblem.f 0) !₂[1, 0] = 0 := by
    rw [hf0, sphereProbObj_grad]
    simp [sphereCenters]
  have h1 : gradient (sphereProblem.f 1) !₂[1, 0] = !₂[1, -1] := by
    rw [hf1, sphereProbObj_grad]
    ext i
    fin_cases i <;> simp [sphereCenters]
  have hsum : (∑ i : Fin 2, gradient (sphereProblem.f i) !₂[1, 0]) = !₂[1, -1] := by
    rw [Fin.sum_univ_two, h0, h1, zero_add]
  rw [hsum]
  have hsmul : ((↑(2 : ℕ) : ℝ)⁻¹ • (!₂[1, -1] : WitnessPlane)) = !₂[1 / 2, -1 / 2] := by
    ext i
    fin_cases i <;> norm_num
  rw [hsmul, sphereCtx_tangentProj_e0]
  intro h
  have h1_eq : (!₂[0, (-1 / 2 : ℝ)] : WitnessPlane) 1 = (0 : WitnessPlane) 1 :=
    congrArg (fun x : WitnessPlane ↦ x 1) h
  norm_num at h1_eq

theorem sphereProblem_minObj_lt_obj_e0 :
    sphereProblem.minObj < sphereProblem.obj !₂[1, 0] := by
  let p : WitnessPlane := !₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2]
  have hp_mem : p ∈ sphereCtx.manifoldSet := by
    rw [sphereCtx_manifoldSet, plane_mem_sphere_iff]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hf0 : sphereProblem.f 0 = fun y : WitnessPlane ↦ (1 / 2 : ℝ) * ‖y - sphereCenters 0‖ ^ 2 :=
    by rw [sphereProblem]
  have hf1 : sphereProblem.f 1 = fun y : WitnessPlane ↦ (1 / 2 : ℝ) * ‖y - sphereCenters 1‖ ^ 2 :=
    by rw [sphereProblem]
  have hobj_e0 : sphereProblem.obj !₂[1, 0] = 1 / 2 := by
    rw [sphereProblem.obj_apply, Fin.sum_univ_two, hf0, hf1]
    dsimp only
    have hd0 : ‖(!₂[1, 0] : WitnessPlane) - sphereCenters 0‖ ^ 2 = 0 := by
      rw [plane_norm_sq]; norm_num [sphereCenters]
    have hd1 : ‖(!₂[1, 0] : WitnessPlane) - sphereCenters 1‖ ^ 2 = 2 := by
      rw [plane_norm_sq]; norm_num [sphereCenters]
    rw [hd0, hd1]
    norm_num
  have hobj_p : sphereProblem.obj p = 1 - Real.sqrt 2 / 2 := by
    rw [sphereProblem.obj_apply, Fin.sum_univ_two, hf0, hf1]
    dsimp only
    have hd0 : ‖p - sphereCenters 0‖ ^ 2 = 2 - Real.sqrt 2 := by
      rw [plane_norm_sq]
      simp only [p, sphereCenters, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    have hd1 : ‖p - sphereCenters 1‖ ^ 2 = 2 - Real.sqrt 2 := by
      rw [plane_norm_sq]
      simp only [p, sphereCenters, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    rw [hd0, hd1]
    ring
  have hlt : sphereProblem.obj p < sphereProblem.obj !₂[1, 0] := by
    rw [hobj_p, hobj_e0]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  exact lt_of_le_of_lt (sphereProblem.minObj_le hp_mem) hlt

/-- Consensual initialization `(!₂[1, 0], !₂[1, 0]) ∈ sphereCtx.neighborhood`. -/
noncomputable def sphereConsInit : PiLp 2 fun _ : Fin 2 ↦ WitnessPlane :=
  replicateVec !₂[1, 0]

theorem sphereConsInit_mem_neighborhood : sphereConsInit ∈ sphereCtx.neighborhood :=
  sphereCtx.mem_neighborhood_replicate (by
    rw [sphereCtx_manifoldSet, plane_mem_sphere_iff]; norm_num)

/-- Non-consensual rational initialization `(!₂[40/41, 9/41], !₂[40/41, -9/41])` in
`sphereCtx.neighborhood`. -/
noncomputable def sphereInit : PiLp 2 fun _ : Fin 2 ↦ WitnessPlane :=
  WithLp.toLp 2 ![!₂[40 / 41, 9 / 41], !₂[40 / 41, -9 / 41]]

theorem sphereInit_mem_manifoldSet (i : Fin 2) : sphereInit i ∈ sphereCtx.manifoldSet := by
  rw [sphereCtx_manifoldSet, plane_mem_sphere_iff]
  fin_cases i <;> norm_num [sphereInit]

theorem sphereInit_eucMean : eucMean sphereInit = !₂[40 / 41, 0] := by
  rw [eucMean_def, Fin.sum_univ_two]
  ext i
  fin_cases i <;> norm_num [sphereInit]

theorem sphereInit_projMean : sphereCtx.projMean sphereInit = !₂[1, 0] := by
  have hne : eucMean sphereInit ≠ 0 := by
    rw [sphereInit_eucMean]
    intro h
    have h0 : (!₂[40 / 41, 0] : WitnessPlane) 0 = (0 : WitnessPlane) 0 :=
      congrArg (fun x : WitnessPlane ↦ x 0) h
    norm_num at h0
  rw [sphereCtx_projMean_of_ne_zero hne, sphereInit_eucMean]
  have hnorm : ‖(!₂[40 / 41, 0] : WitnessPlane)‖ = 40 / 41 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), plane_norm_sq]
    norm_num
  rw [hnorm]
  ext i
  fin_cases i <;> norm_num

theorem sphereInit_mem_neighborhood : sphereInit ∈ sphereCtx.neighborhood := by
  rw [sphereCtx.mem_neighborhood_iff]
  refine ⟨sphereInit_mem_manifoldSet, fun i ↦ ?_⟩
  rw [sphereInit_projMean, sphereCtx_γ]
  have hsq : ∀ j : Fin 2, ‖sphereInit j - !₂[1, 0]‖ ^ 2 ≤ ((1 / 2 : ℝ) / 2) ^ 2 := by
    intro j
    rw [plane_norm_sq]
    fin_cases j <;> norm_num [sphereInit]
  exact le_of_sq_le_sq (hsq i) (by norm_num)

theorem sphereInit_consensus_error_sq :
    (2 : ℝ)⁻¹ * ‖sphereInit - replicateVec (sphereCtx.projMean sphereInit)‖ ^ 2 = 82 / 1681 := by
  rw [sphereInit_projMean, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, replicateVec_apply]
  have h0 : ‖sphereInit 0 - !₂[1, 0]‖ ^ 2 = 82 / 1681 := by
    rw [plane_norm_sq]; norm_num [sphereInit]
  have h1 : ‖sphereInit 1 - !₂[1, 0]‖ ^ 2 = 82 / 1681 := by
    rw [plane_norm_sq]; norm_num [sphereInit]
  rw [h0, h1]
  norm_num

theorem sphereInit_consensus_error_pos :
    0 < (2 : ℝ)⁻¹ * ‖sphereInit - replicateVec (sphereCtx.projMean sphereInit)‖ ^ 2 := by
  rw [sphereInit_consensus_error_sq]
  norm_num

theorem sphereInit_nonconsensual :
    sphereInit ≠ replicateVec (sphereCtx.projMean sphereInit) := by
  intro h
  have h0 : (sphereInit 0 : WitnessPlane) 0 =
      (replicateVec (sphereCtx.projMean sphereInit) 0 : WitnessPlane) 0 :=
    congrArg (fun x : PiLp 2 fun _ : Fin 2 ↦ WitnessPlane ↦ (x 0) 0) h
  rw [replicateVec_apply, sphereInit_projMean] at h0
  norm_num [sphereInit] at h0

/-! ### 3. Real-Carrier Source Counterexamples -/

/-- `sphereCtx.proj` is discontinuous at `0 : ℝ²`, because approaching `0` from opposite sides
along the first coordinate axis yields limits `!₂[1, 0]` and `!₂[-1, 0]`. -/
theorem sphere_nearestPointProj_not_continuousAt_zero : ¬ ContinuousAt sphereCtx.proj 0 := by
  intro hcont
  have ht_pos : ∀ k : ℕ, (((k : ℝ) + 1)⁻¹ • (!₂[1, 0] : WitnessPlane)) ≠ 0 := by
    intro k hk
    have h0 : ((((k : ℝ) + 1)⁻¹ • (!₂[1, 0] : WitnessPlane)) 0) = (0 : WitnessPlane) 0 :=
      congrArg (fun x : WitnessPlane ↦ x 0) hk
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one, PiLp.zero_apply] at h0
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    exact hpos.ne' h0
  have ht_neg : ∀ k : ℕ, (-(((k : ℝ) + 1)⁻¹) • (!₂[1, 0] : WitnessPlane)) ≠ 0 := by
    intro k hk
    have h0 : ((-(((k : ℝ) + 1)⁻¹) • (!₂[1, 0] : WitnessPlane)) 0) = (0 : WitnessPlane) 0 :=
      congrArg (fun x : WitnessPlane ↦ x 0) hk
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one, PiLp.zero_apply,
      neg_eq_zero] at h0
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    exact hpos.ne' h0
  have hnorm_e0 : ‖(!₂[1, 0] : WitnessPlane)‖ = 1 := by
    rw [plane_norm_eq_one_iff]; norm_num
  have hproj_pos : ∀ k : ℕ,
      sphereCtx.proj (((k : ℝ) + 1)⁻¹ • (!₂[1, 0] : WitnessPlane)) = !₂[1, 0] := by
    intro k
    have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [sphereCtx_proj_of_ne_zero (ht_pos k), norm_smul, hnorm_e0, mul_one,
      Real.norm_of_nonneg hk.le, smul_smul, inv_inv, mul_inv_cancel₀ hk1, one_smul]
  have hproj_neg : ∀ k : ℕ,
      sphereCtx.proj (-(((k : ℝ) + 1)⁻¹) • (!₂[1, 0] : WitnessPlane)) = !₂[-1, 0] := by
    intro k
    have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [sphereCtx_proj_of_ne_zero (ht_neg k), norm_smul, hnorm_e0, mul_one, norm_neg,
      Real.norm_of_nonneg hk.le, smul_smul, inv_inv, mul_neg, mul_inv_cancel₀ hk1]
    ext i
    fin_cases i <;> norm_num
  have hseq_pos : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • (!₂[1, 0] : WitnessPlane))
      Filter.atTop (𝓝 0) := by
    have h0 : (0 : ℝ) • (!₂[1, 0] : WitnessPlane) = 0 := zero_smul ℝ _
    simpa only [one_div, h0] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 0)).smul_const
        (!₂[1, 0] : WitnessPlane)
  have hseq_neg : Filter.Tendsto (fun k : ℕ ↦ -(((k : ℝ) + 1)⁻¹) • (!₂[1, 0] : WitnessPlane))
      Filter.atTop (𝓝 0) := by
    have h0 : (-(0 : ℝ)) • (!₂[1, 0] : WitnessPlane) = 0 := by rw [neg_zero, zero_smul]
    simpa only [one_div, h0] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 0)).neg.smul_const
        (!₂[1, 0] : WitnessPlane)
  have hlim1 : Filter.Tendsto
      (fun k : ℕ ↦ sphereCtx.proj (((k : ℝ) + 1)⁻¹ • (!₂[1, 0] : WitnessPlane)))
      Filter.atTop (𝓝 (sphereCtx.proj 0)) := hcont.tendsto.comp hseq_pos
  have hlim2 : Filter.Tendsto
      (fun k : ℕ ↦ sphereCtx.proj (-(((k : ℝ) + 1)⁻¹) • (!₂[1, 0] : WitnessPlane)))
      Filter.atTop (𝓝 (sphereCtx.proj 0)) := hcont.tendsto.comp hseq_neg
  have hlim1' : Filter.Tendsto (fun _ : ℕ ↦ (!₂[1, 0] : WitnessPlane))
      Filter.atTop (𝓝 (sphereCtx.proj 0)) := by
    simpa only [hproj_pos] using hlim1
  have hlim2' : Filter.Tendsto (fun _ : ℕ ↦ (!₂[-1, 0] : WitnessPlane))
      Filter.atTop (𝓝 (sphereCtx.proj 0)) := by
    simpa only [hproj_neg] using hlim2
  have heq1 : (!₂[1, 0] : WitnessPlane) = sphereCtx.proj 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim1'
  have heq2 : (!₂[-1, 0] : WitnessPlane) = sphereCtx.proj 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim2'
  have h0 : (!₂[1, 0] : WitnessPlane) 0 = (!₂[-1, 0] : WitnessPlane) 0 :=
    congrArg (fun x : WitnessPlane ↦ x 0) (heq1.trans heq2.symm)
  norm_num at h0

/-- Domain counterexample to `\label{lemma:quadratic}` (L636):
`0 ∈ convexHull ℝ sphereCtx.manifoldSet`, while `sphereCtx.proj` is not differentiable at `0`. -/
theorem sphere_nearestPointProj_zero_mem_convexHull :
    (0 : WitnessPlane) ∈ convexHull ℝ sphereCtx.manifoldSet ∧
      ¬ DifferentiableAt ℝ sphereCtx.proj 0 := by
  refine ⟨?_, fun hdiff ↦ sphere_nearestPointProj_not_continuousAt_zero hdiff.continuousAt⟩
  have hx : (!₂[1, 0] : WitnessPlane) ∈ sphereCtx.manifoldSet := by
    rw [sphereCtx_manifoldSet, plane_mem_sphere_iff]; norm_num
  have hy : (!₂[-1, 0] : WitnessPlane) ∈ sphereCtx.manifoldSet := by
    rw [sphereCtx_manifoldSet, plane_mem_sphere_iff]; norm_num
  have h0_eq : (0 : WitnessPlane) =
      (1 / 2 : ℝ) • (!₂[1, 0] : WitnessPlane) + (1 / 2 : ℝ) • (!₂[-1, 0] : WitnessPlane) := by
    ext i
    fin_cases i <;> norm_num
  rw [h0_eq]
  exact (convex_convexHull ℝ sphereCtx.manifoldSet)
    (subset_convexHull ℝ sphereCtx.manifoldSet hx)
    (subset_convexHull ℝ sphereCtx.manifoldSet hy)
    (by norm_num) (by norm_num) (by norm_num)

private lemma sphereLinear_grad (ε : ℝ) (x : WitnessPlane) :
    gradient (fun y : WitnessPlane ↦ ε * y 0) x = ε • !₂[1, 0] := by
  have heq : (fun y : WitnessPlane ↦ ε * y 0) =
      fun y : WitnessPlane ↦ ⟪ε • (!₂[1, 0] : WitnessPlane), y⟫ := by
    ext y
    rw [plane_inner]
    simp
  have hlin : HasFDerivAt (fun y : WitnessPlane ↦ ⟪ε • (!₂[1, 0] : WitnessPlane), y⟫)
      (innerSL ℝ (ε • (!₂[1, 0] : WitnessPlane))) x :=
    (innerSL ℝ (ε • (!₂[1, 0] : WitnessPlane))).hasFDerivAt
  have hgrad : HasGradientAt (fun y : WitnessPlane ↦ ε * y 0) (ε • (!₂[1,
    0] : WitnessPlane)) x := by
    rw [heq, hasGradientAt_iff_hasFDerivAt]
    exact hlin
  exact hgrad.gradient

/-- Linear family of smooth decentralized problems `f_i(x) = ε x₀` on `sphereCtx` with `Lf = 0`
and `LG = ε > 0`. -/
noncomputable def sphereLinearProblem (ε : ℝ) (hε : 0 < ε) :
    SmoothDecentralizedProblem sphereCtx 2 where
  f _ x := ε * x 0
  differentiable _ x := by
    have hgrad : HasGradientAt (fun y : WitnessPlane ↦ ε * y 0)
        (ε • (!₂[1, 0] : WitnessPlane)) x := by
      have heq : (fun y : WitnessPlane ↦ ε * y 0) =
          fun y : WitnessPlane ↦ ⟪ε • (!₂[1, 0] : WitnessPlane), y⟫ := by
        ext y; rw [plane_inner]; simp
      rw [heq, hasGradientAt_iff_hasFDerivAt]
      exact (innerSL ℝ (ε • (!₂[1, 0] : WitnessPlane))).hasFDerivAt
    exact hgrad.differentiableAt
  Lf := 0
  Lf_nonneg := le_rfl
  lipschitzOn_egrad _ x _ y _ := by
    rw [sphereLinear_grad ε x, sphereLinear_grad ε y, sub_self, norm_zero, zero_mul]
  LG := ε
  LG_nonneg := hε.le
  norm_egrad_le _ x _ := by
    have hnorm_e0 : ‖(!₂[1, 0] : WitnessPlane)‖ = 1 := by
      rw [plane_norm_eq_one_iff]; norm_num
    rw [sphereLinear_grad ε x, norm_smul, hnorm_e0, mul_one, Real.norm_of_nonneg hε.le]

theorem sphereLinearProblem_L_pos (ε : ℝ) (hε : 0 < ε) :
    0 < (sphereLinearProblem ε hε).L := by
  have hLG : (sphereLinearProblem ε hε).LG = ε := by rw [sphereLinearProblem]
  exact hε.trans_eq hLG.symm |>.trans_le (sphereLinearProblem ε hε).LG_le_L

theorem sphereLinearProblem_L_le (ε : ℝ) (hε : 0 < ε) :
    (sphereLinearProblem ε hε).L ≤ ε * (1 + sphereCtx.projLipConst) := by
  have hLf : (sphereLinearProblem ε hε).Lf = 0 := by rw [sphereLinearProblem]
  have hLG : (sphereLinearProblem ε hε).LG = ε := by rw [sphereLinearProblem]
  have hLg : (sphereLinearProblem ε hε).Lg = ε := by
    rw [SmoothDecentralizedProblem.Lg_def, hLf, hLG, sphereCtx_γ]
    norm_num
  rw [SmoothDecentralizedProblem.L_def, hLG, hLg, hLf, zero_add]
  refine max_le ?_ (max_le ?_ ?_)
  · nlinarith [sphereCtx.projLipConst_nonneg]
  · nlinarith [sphereCtx.projLipConst_nonneg]
  · nlinarith

private lemma ceil_logb_le_of_pow_lt {σ c : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {m : ℕ} (hm : σ ^ m < c) : ⌈Real.logb σ c⌉ ≤ (m : ℤ) := by
  refine Int.ceil_le.mpr ?_
  have hlog_neg : Real.log σ < 0 := Real.log_neg hσ0 hσ1
  have hlog_lt : Real.log (σ ^ m) < Real.log c := Real.log_lt_log (pow_pos hσ0 m) hm
  rw [Real.log_pow] at hlog_lt
  rw [Real.logb, div_le_iff_of_neg hlog_neg]
  exact hlog_lt.le

/-- `t = 6` strictly satisfies the DPRGD logarithmic communication-round threshold on
`(sphereCtx, witnessTwoNodeNet)`. -/
theorem sphere_witnessTwoNode_dprgd_round_threshold :
    max ⌈Real.logb witnessTwoNodeNet.secondLargestSV
        (sphereCtx.γ / (24 * Real.sqrt 2 * sphereCtx.diam))⌉
      ⌈Real.logb witnessTwoNodeNet.secondLargestSV (1 / 2)⌉ < (6 : ℤ) := by
  rw [witnessTwoNodeNet_secondLargestSV_eq, sphereCtx_γ, sphereCtx_diam_eq_two]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpow1 : (1 / 3 : ℝ) ^ 5 < (1 / 2 : ℝ) / (24 * Real.sqrt 2 * 2) := by
    have h96 : 96 * Real.sqrt 2 < 243 := by linarith
    have hpos : 0 < 96 * Real.sqrt 2 := by positivity
    calc (1 / 3 : ℝ) ^ 5 = 1 / 243 := by norm_num
      _ < 1 / (96 * Real.sqrt 2) := one_div_lt_one_div_of_lt hpos h96
      _ = (1 / 2 : ℝ) / (24 * Real.sqrt 2 * 2) := by ring
  have hpow2 : (1 / 3 : ℝ) ^ 5 < (1 / 2 : ℝ) := by norm_num
  have h1 : ⌈Real.logb (1 / 3 : ℝ) ((1 / 2 : ℝ) / (24 * Real.sqrt 2 * 2))⌉ ≤ (5 : ℤ) :=
    ceil_logb_le_of_pow_lt (by norm_num) (by norm_num) hpow1
  have h2 : ⌈Real.logb (1 / 3 : ℝ) (1 / 2 : ℝ)⌉ ≤ (5 : ℤ) :=
    ceil_logb_le_of_pow_lt (by norm_num) (by norm_num) hpow2
  exact lt_of_le_of_lt (max_le h1 h2) (by norm_num)

/-- `t = 6` strictly satisfies the DPRGT logarithmic communication-round threshold on
`(sphereCtx, witnessTwoNodeNet)`. -/
theorem sphere_witnessTwoNode_dprgt_round_threshold :
    max ⌈Real.logb witnessTwoNodeNet.secondLargestSV (1 / (4 * Real.sqrt 2))⌉
      ⌈Real.logb witnessTwoNodeNet.secondLargestSV
        (sphereCtx.γ / (24 * Real.sqrt 2 * sphereCtx.diam))⌉ < (6 : ℤ) := by
  have hdprgd := sphere_witnessTwoNode_dprgd_round_threshold
  have h1 : ⌈Real.logb witnessTwoNodeNet.secondLargestSV (1 / (4 * Real.sqrt 2))⌉ ≤ (5 : ℤ) := by
    rw [witnessTwoNodeNet_secondLargestSV_eq]
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hpow : (1 / 3 : ℝ) ^ 5 < 1 / (4 * Real.sqrt 2) := by
      have h4 : 4 * Real.sqrt 2 < 243 := by linarith
      have hpos : 0 < 4 * Real.sqrt 2 := by positivity
      calc (1 / 3 : ℝ) ^ 5 = 1 / 243 := by norm_num
        _ < 1 / (4 * Real.sqrt 2) := one_div_lt_one_div_of_lt hpos h4
    exact ceil_logb_le_of_pow_lt (by norm_num) (by norm_num) hpow
  exact max_lt (lt_of_le_of_lt h1 (by norm_num)) (lt_of_le_of_lt (le_max_left _ _) hdprgd)

/-- Step-size counterexample to `\label{lem:consensus}` (L866): on `(sphereCtx, witnessTwoNodeNet)`
with `t = 6` (and likewise for `twoNodeLazyNetwork` and any `t`), starting from non-consensual
`sphereInit ∈ sphereCtx.neighborhood`, for every `C > 0` there is a valid
`SmoothDecentralizedProblem` with `0 < prob.L < γ / 24` whose `k = 0` DPRGD iterate violates
`2⁻¹ * ‖x₀ - bar x₀‖^2 ≤ C * L^2 * α₀^2`. -/
theorem lem_consensus_uniform_C_counterexample (net : DoublyStochasticNetwork 2) (t : ℕ)
    {C : ℝ} (hC : 0 < C) :
    ∃ prob : SmoothDecentralizedProblem sphereCtx 2,
      0 < prob.L ∧
      prob.L < sphereCtx.γ / 24 ∧
      prob.dprgdAlpha 0 = min (sphereCtx.γ / (24 * prob.L)) (Real.sqrt ((0 : ℝ) + 1))⁻¹ ∧
      C * prob.L ^ 2 * (prob.dprgdAlpha 0) ^ 2 <
        (2 : ℝ)⁻¹ *
          ‖dprgdSeq prob net t prob.dprgdAlpha sphereInit 0 -
            replicateVec (sphereCtx.projMean
              (dprgdSeq prob net t prob.dprgdAlpha sphereInit 0))‖ ^ 2 := by
  let M : ℝ := 1 + sphereCtx.projLipConst
  have hM_ge : 1 ≤ M := by linarith [sphereCtx.projLipConst_nonneg]
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  let r : ℝ := (2 : ℝ)⁻¹ * ‖sphereInit - replicateVec (sphereCtx.projMean sphereInit)‖ ^ 2
  have hr_pos : 0 < r := sphereInit_consensus_error_pos
  have hγ_pos : 0 < sphereCtx.γ := sphereCtx.γ_pos
  let ε : ℝ := min (sphereCtx.γ / (48 * M)) (min (1 / M) (r / (2 * C * M)))
  have hε_pos : 0 < ε := by positivity
  let prob := sphereLinearProblem ε hε_pos
  have hL_pos : 0 < prob.L := sphereLinearProblem_L_pos ε hε_pos
  have hL_le_M : prob.L ≤ ε * M := sphereLinearProblem_L_le ε hε_pos
  have hεM_lt : ε * M < sphereCtx.γ / 24 := by
    have h1 : ε ≤ sphereCtx.γ / (48 * M) := min_le_left _ _
    have h2 : ε * M ≤ sphereCtx.γ / 48 := by
      calc ε * M ≤ (sphereCtx.γ / (48 * M)) * M := mul_le_mul_of_nonneg_right h1 hM_pos.le
        _ = sphereCtx.γ / 48 := by field_simp [hM_pos.ne']
    linarith [sphereCtx.γ_pos]
  have hL_lt : prob.L < sphereCtx.γ / 24 := lt_of_le_of_lt hL_le_M hεM_lt
  have hratio_ge : 1 ≤ sphereCtx.γ / (24 * prob.L) := by
    rw [one_le_div (by positivity)]
    linarith
  have halpha0 : prob.dprgdAlpha 0 = 1 := by
    rw [prob.dprgdAlpha_def]
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, inv_one, one_mul, min_eq_right hratio_ge]
  have halpha0_alt :
      prob.dprgdAlpha 0 = min (sphereCtx.γ / (24 * prob.L)) (Real.sqrt ((0 : ℝ) + 1))⁻¹ := by
    rw [prob.dprgdAlpha_def]
    simp
  have hεM_le_one : ε * M ≤ 1 := by
    have h1 : ε ≤ 1 / M := (min_le_right _ _).trans (min_le_left _ _)
    calc ε * M ≤ (1 / M) * M := mul_le_mul_of_nonneg_right h1 hM_pos.le
      _ = 1 := by field_simp [hM_pos.ne']
  have hL_le_one : prob.L ≤ 1 := hL_le_M.trans hεM_le_one
  have hL_sq_le : prob.L ^ 2 ≤ prob.L := by nlinarith
  have hεM_r : C * (ε * M) ≤ r / 2 := by
    have h1 : ε ≤ r / (2 * C * M) := (min_le_right _ _).trans (min_le_right _ _)
    calc C * (ε * M) ≤ C * ((r / (2 * C * M)) * M) := by
          gcongr
      _ = r / 2 := by field_simp [hC.ne', hM_pos.ne']
  have hbound : C * prob.L ^ 2 * (prob.dprgdAlpha 0) ^ 2 < r := by
    rw [halpha0, one_pow, mul_one]
    have h1 : C * prob.L ^ 2 ≤ C * prob.L := mul_le_mul_of_nonneg_left hL_sq_le hC.le
    have h2 : C * prob.L ≤ C * (ε * M) := mul_le_mul_of_nonneg_left hL_le_M hC.le
    linarith
  refine ⟨prob, hL_pos, hL_lt, halpha0_alt, ?_⟩
  simpa only [dprgdSeq_zero] using hbound

/-- Consensus counterexample to `\label{lemma:dpgta:consensus}` (L1095-1098): on
`(sphereCtx, net, sphereProblem)` with any `t` (in particular `witnessTwoNodeNet, t = 6` or
`twoNodeLazyNetwork, t = 4`) and non-consensual `sphereInit ∈ sphereCtx.neighborhood`, for every
`D > 0` there is `0 < α < γ / (192 * L)` whose `k = 0` DPRGT iterate violates
`2⁻¹ * ‖x₀ - bar x₀‖^2 ≤ D * L^2 * α^2`. -/
theorem lemma_dpgta_consensus_uniform_D_counterexample (net : DoublyStochasticNetwork 2) (t : ℕ)
    {D : ℝ} (hD : 0 < D) :
    ∃ α : ℝ,
      0 < α ∧
      α < sphereCtx.γ / (192 * sphereProblem.L) ∧
      D * sphereProblem.L ^ 2 * α ^ 2 <
        (2 : ℝ)⁻¹ *
          ‖dprgtX sphereProblem net t α sphereInit 0 -
            replicateVec (sphereCtx.projMean
              (dprgtX sphereProblem net t α sphereInit 0))‖ ^ 2 := by
  have hL_pos : 0 < sphereProblem.L := sphereProblem_L_pos
  have hγ_pos : 0 < sphereCtx.γ := sphereCtx.γ_pos
  let r : ℝ := (2 : ℝ)⁻¹ * ‖sphereInit - replicateVec (sphereCtx.projMean sphereInit)‖ ^ 2
  have hr_pos : 0 < r := sphereInit_consensus_error_pos
  let α : ℝ := min (sphereCtx.γ / (384 * sphereProblem.L))
    (min (1 / sphereProblem.L) (r / (2 * D * sphereProblem.L)))
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < sphereCtx.γ / (192 * sphereProblem.L) := by
    have h1 : α ≤ sphereCtx.γ / (384 * sphereProblem.L) := min_le_left _ _
    have h2 : sphereCtx.γ / (384 * sphereProblem.L) < sphereCtx.γ / (192 * sphereProblem.L) := by
      have hpos : 0 < sphereCtx.γ / sphereProblem.L := div_pos hγ_pos hL_pos
      linarith [show sphereCtx.γ / (384 * sphereProblem.L) = (sphereCtx.γ / sphereProblem.L) / 384
        by ring,
        show sphereCtx.γ / (192 * sphereProblem.L) = (sphereCtx.γ / sphereProblem.L) / 192
        by ring]
    exact lt_of_le_of_lt h1 h2
  have hαL_le_one : α * sphereProblem.L ≤ 1 := by
    have h1 : α ≤ 1 / sphereProblem.L := (min_le_right _ _).trans (min_le_left _ _)
    calc α * sphereProblem.L ≤ (1 / sphereProblem.L) * sphereProblem.L :=
          mul_le_mul_of_nonneg_right h1 hL_pos.le
      _ = 1 := by field_simp [hL_pos.ne']
  have hαL_sq_le : (α * sphereProblem.L) ^ 2 ≤ α * sphereProblem.L := by
    have h0 : 0 ≤ α * sphereProblem.L := mul_nonneg hα_pos.le hL_pos.le
    nlinarith
  have hbound : D * sphereProblem.L ^ 2 * α ^ 2 < r := by
    have h1 : α ≤ r / (2 * D * sphereProblem.L) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : D * (α * sphereProblem.L) ≤ r / 2 := by
      calc D * (α * sphereProblem.L)
          ≤ D * ((r / (2 * D * sphereProblem.L)) * sphereProblem.L) := by gcongr
        _ = r / 2 := by field_simp [hD.ne', hL_pos.ne']
    have heq : D * sphereProblem.L ^ 2 * α ^ 2 = D * (α * sphereProblem.L) ^ 2 := by ring
    rw [heq]
    have h3 : D * (α * sphereProblem.L) ^ 2 ≤ D * (α * sphereProblem.L) :=
      mul_le_mul_of_nonneg_left hαL_sq_le hD.le
    linarith
  refine ⟨α, hα_pos, hα_lt, ?_⟩
  simpa only [dprgtX_zero] using hbound

/-! ### 4. Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for `consensusPGSeq_linear_convergence` and
`consensusPGSeq_tendsto_zero` on `(sphereCtx, witnessTwoNodeNet, 6, sphereInit)`. -/
theorem sphere_consensusPGSeq_nonvacuity :
    0 < witnessTwoNodeNet.secondLargestSV ∧
    0 < sphereCtx.diam ∧
    sphereInit ∈ sphereCtx.neighborhood ∧
    sphereInit ≠ replicateVec (sphereCtx.projMean sphereInit) ∧
    2 * witnessTwoNodeNet.secondLargestSV ^ 6 < 1 ∧
    (∀ k : ℕ, consensusPGSeq sphereCtx witnessTwoNodeNet 6 sphereInit k ∈
      sphereCtx.neighborhood) ∧
    (∀ k : ℕ,
      ‖consensusPGSeq sphereCtx witnessTwoNodeNet 6 sphereInit (k + 1) -
          replicateVec (sphereCtx.projMean
            (consensusPGSeq sphereCtx witnessTwoNodeNet 6 sphereInit (k + 1)))‖ ≤
        (2 * witnessTwoNodeNet.secondLargestSV ^ 6) *
          ‖consensusPGSeq sphereCtx witnessTwoNodeNet 6 sphereInit k -
            replicateVec (sphereCtx.projMean
              (consensusPGSeq sphereCtx witnessTwoNodeNet 6 sphereInit k))‖) := by
  have hconv := consensusPGSeq_linear_convergence sphereCtx witnessTwoNodeNet (t := 6)
    (by norm_num) witnessTwoNodeNet_secondLargestSV_pos sphereCtx_diam_pos
    sphereInit_mem_neighborhood sphere_witnessTwoNode_dprgd_round_threshold
  exact ⟨witnessTwoNodeNet_secondLargestSV_pos, sphereCtx_diam_pos, sphereInit_mem_neighborhood,
    sphereInit_nonconsensual, hconv.1, hconv.2.1, hconv.2.2⟩

/-- Joint non-vacuity witness instantiating every structural, spectral, geometric, and threshold
hypothesis shared across DPRGD and DPRGT on `(sphereCtx, witnessTwoNodeNet, 6, sphereProblem)`. -/
theorem sphere_decentralized_joint_witness :
    0 < witnessTwoNodeNet.secondLargestSV ∧
    witnessTwoNodeNet.secondLargestSV < 1 ∧
    0 < sphereCtx.diam ∧
    0 < sphereProblem.Lf ∧
    0 < sphereProblem.LG ∧
    0 < sphereProblem.L ∧
    sphereProblem.avgRiemGrad !₂[1, 0] ≠ 0 ∧
    sphereProblem.minObj < sphereProblem.obj !₂[1, 0] ∧
    sphereInit ∈ sphereCtx.neighborhood ∧
    sphereInit ≠ replicateVec (sphereCtx.projMean sphereInit) ∧
    max ⌈Real.logb witnessTwoNodeNet.secondLargestSV
        (sphereCtx.γ / (24 * Real.sqrt 2 * sphereCtx.diam))⌉
      ⌈Real.logb witnessTwoNodeNet.secondLargestSV (1 / 2)⌉ < (6 : ℤ) ∧
    max ⌈Real.logb witnessTwoNodeNet.secondLargestSV (1 / (4 * Real.sqrt 2))⌉
      ⌈Real.logb witnessTwoNodeNet.secondLargestSV
        (sphereCtx.γ / (24 * Real.sqrt 2 * sphereCtx.diam))⌉ < (6 : ℤ) :=
  ⟨witnessTwoNodeNet_secondLargestSV_pos, witnessTwoNodeNet.secondLargestSV_lt_one,
    sphereCtx_diam_pos, sphereProblem_Lf_pos, sphereProblem_LG_pos, sphereProblem_L_pos,
    sphereProblem_avgRiemGrad_e0_ne_zero, sphereProblem_minObj_lt_obj_e0,
    sphereInit_mem_neighborhood, sphereInit_nonconsensual,
    sphere_witnessTwoNode_dprgd_round_threshold, sphere_witnessTwoNode_dprgt_round_threshold⟩

end Papers.arxiv_2304_08241
