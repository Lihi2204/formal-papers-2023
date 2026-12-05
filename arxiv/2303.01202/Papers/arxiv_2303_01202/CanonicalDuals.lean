module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, Pete
   Casazza, Sigrid Heineken, Clara Hollomey, Patricia Morillas, Mitra Shamsabadi, "A Survey of
   Fusion Frames in Hilbert Spaces", arXiv:2303.01202 (v1), https://arxiv.org/abs/2303.01202,
   DOI: https://doi.org/10.1007/978-3-031-41130-4_11. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01202.DualFamilies
public import Papers.arxiv_2303_01202.Operators
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Canonical Dual Fusion Frame, Duals of Fusion Riesz Bases, and Examples

Formalization of Subsections 6.6–6.8 (`The canonical dual fusion frame`, `Summary of properties of
dual fusion frames`, and `Examples of dual fusion frames`) of *A Survey of Fusion Frames in Hilbert
Spaces* (`arXiv:2303.01202v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on general Hilbert spaces over `RCLike 𝕜`.

## Main declarations

- Canonical dual subspace family `canonicalDualSubspaces`, canonical dual block-diagonal operator
  `canonicalDualOp`, boundedness characterization via `sup_i (v_i / w_i) < ∞`, component-preserving
  duality of `(S_V⁻¹ V_i, w_i)`, canonical dual fusion frame systems, projection absorption
  `π_{V_i} ∘ S_V⁻¹ ∘ π_{S_V⁻¹ V_i} = π_{V_i} ∘ S_V⁻¹`, adjoint-analysis identity
  `Q_{S_V⁻¹ D_V, w}^* C_{S_V⁻¹ V, w} f = C_V (S_V⁻¹ f)`, and minimal-norm synthesis property
  (`norm_sq_eq_canonicalDualCoeffs_add_sub`).
- Structure of duals of a fusion Riesz basis
  (`canonicalDual_eq_of_isFusionRieszBasis_compPreserving`,
  `analysis_comp_synthesis_bijOn_of_isFusionRieszBasis`,
  `canonicalDualSubspaces_le_of_isBlockDiagDual_isFusionRieszBasis`,
  `eq_canonicalDualSubspaces_of_isBlockDiagDual_isFusionRieszBasis`).
- Explicit finite-dimensional examples and counterexamples in Subsections 6.8:
  1. `example_blockDiagDual_not_compPreserving_not_rieszBasis` (`ℂ⁴` fusion Riesz basis with a
     block-diagonal dual fusion frame system that is neither component-preserving nor a fusion Riesz
     basis),
  2. `example_selfDual_not_isParsevalFusionFrame` (`ℝ³` self-dual fusion frame with
     `S_V⁻¹ V_i = V_i` that is not Parseval),
  3. `example_canonicalDual_of_canonicalDual_ne_self` (`ℝ⁴` fusion frame whose double canonical dual
     differs from `V` on two components and whose canonical dual frame operator differs from
     `S_V⁻¹`).

## Source correspondence

Corresponds to `Main.tex:2084-2301` (Subsections 6.6–6.8) of
`Main.tex` (`arXiv:2303.01202v1`).
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2303_01202

private lemma continuous_sum_univ_cd {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦
    Finset.induction_on s continuous_const fun i s hi ih ↦ by
      have hadd : (fun x ↦ ∑ j ∈ insert i s, f j x) = f i + fun x ↦ ∑ j ∈ s, f j x :=
        funext fun x ↦ Finset.sum_insert hi
      rw [hadd]; exact (hf i).add ih
  exact this Finset.univ

private lemma starProjection_congr_eq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {U W : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] (h : U = W) (x : E) :
    U.starProjection x = W.starProjection x :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h ▸ W.starProjection_apply_mem x)
    fun w hw ↦ inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal W _).mp (W.sub_starProjection_mem_orthogonal x) w (h ▸ hw))

/-! ### Subsection 6.6: The Canonical Dual Fusion Frame and Minimal-Norm Coefficients -/

section CanonicalDualTheory

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Canonical dual subspace family `i ↦ S_V⁻¹(V_i)` associated to a fusion frame `(V, v)`. -/
@[expose]
def canonicalDualSubspaces
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (i : I) : Submodule 𝕜 H :=
  Submodule.map ((fusionFrameEquiv hV).symm : H →L[𝕜] H).toLinearMap (V i)

/-- Every canonical dual subspace `S_V⁻¹(V_i)` is closed and hence admits an orthogonal
projection. -/
instance instHasOrthogonalProjectionCanonicalDualSubspaces
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (i : I) :
    (canonicalDualSubspaces hV i).HasOrthogonalProjection :=
  hasOrthogonalProjection_map_of_bijective (V i)
    (U := ((fusionFrameEquiv hV).symm : H →L[𝕜] H)) (fusionFrameEquiv hV).symm.bijective

/-- The canonical dual family `(S_V⁻¹(V_i), v_i)` with original weights `v` is a fusion frame. -/
theorem isFusionFrame_canonicalDualSubspaces
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    IsFusionFrame (canonicalDualSubspaces hV) v := by
  obtain ⟨A, B, hVb⟩ := isFusionFrame_iff.mp hV
  have : ∀ i, (Submodule.map ((fusionFrameEquiv hVb.isFusionFrame).symm : H →L[𝕜] H).toLinearMap
      (V i)).HasOrthogonalProjection := fun i ↦
    instHasOrthogonalProjectionCanonicalDualSubspaces hVb.isFusionFrame i
  exact (isFusionFrameWithBounds_canonicalDualSubspaces hVb).isFusionFrame

/-- Diagonal blocks `i ↦ (v_i / w_i) • (S_V⁻¹ ∘ π_{V_i})` of the canonical dual operator
`Q_{S_V⁻¹ D_V, w}`. -/
@[expose]
def canonicalDualBlocks
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (w : I → ℝ) (i : I) : H →L[𝕜] H :=
  ((v i / w i : ℝ) : 𝕜) •
    (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (V i).starProjection)

/-- Identification of `leftInvDualBlocks (S_V⁻¹ ∘ D_V) w` with `canonicalDualBlocks hV w`. -/
theorem leftInvDualBlocks_canonical_eq
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (w : I → ℝ) (i : I) :
    leftInvDualBlocks
      (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (fusionSynthesisCLM V v)) w i =
      canonicalDualBlocks hV w i := by
  ext x
  have hD := DFunLike.congr_fun
    (fusionSynthesisCLM_comp_coordAdjointCLM hV.isBesselFusionSeq i) x
  rw [comp_apply] at hD
  rw [leftInvDualBlocks_apply, canonicalDualBlocks, smul_apply, comp_apply,
    comp_apply, hD, smul_apply, map_smul, smul_smul, ← RCLike.ofReal_mul, div_eq_inv_mul]

/-- Boundedness of the canonical dual blocks: when `0 < v_i`, `0 < w_i`, and `V_i ≠ ⊥`, the family
`canonicalDualBlocks hV w` is uniformly operator-norm bounded if and only if
`BddAbove (Set.range fun i ↦ v i / w i)` (with `(⇐)` holding unconditionally even if some
`V_i = ⊥`). -/
theorem bddAbove_canonicalDualBlocks_of_bddAbove_ratio
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v w : I → ℝ}
    (hV : IsFusionFrame V v) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (hratio : BddAbove (Set.range fun i ↦ v i / w i)) :
    BddAbove (Set.range fun i ↦ ‖canonicalDualBlocks hV w i‖) := by
  obtain ⟨C, hC⟩ := hratio
  refine ⟨max C 0 * ‖((fusionFrameEquiv hV).symm : H →L[𝕜] H)‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  have hvw : 0 ≤ v i / w i := div_nonneg (hv i) (hw i)
  rw [canonicalDualBlocks, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hvw]
  have hcomp_le : ‖(((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (V i).starProjection)‖ ≤
      ‖((fusionFrameEquiv hV).symm : H →L[𝕜] H)‖ :=
    (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (V i).starProjection).opNorm_le_bound
      (norm_nonneg _) fun x ↦
        (((fusionFrameEquiv hV).symm : H →L[𝕜] H).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_starProjection_le_self (V i) x) (norm_nonneg _))
  exact mul_le_mul ((hC ⟨i, rfl⟩).trans (le_max_left C 0)) hcomp_le
    (norm_nonneg _) (le_max_right C 0)

/-- Full equivalence between operator-norm boundedness of `canonicalDualBlocks hV w` and
`BddAbove (Set.range fun i ↦ v i / w i)` when `V_i ≠ ⊥` and `0 < w_i` for every `i : I`. -/
theorem bddAbove_canonicalDualBlocks_iff_bddAbove_ratio
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v w : I → ℝ}
    (hV : IsFusionFrame V v) (hne : ∀ i, V i ≠ ⊥) (hw : ∀ i, 0 < w i) :
    BddAbove (Set.range fun i ↦ ‖canonicalDualBlocks hV w i‖) ↔
      BddAbove (Set.range fun i ↦ v i / w i) := by
  obtain ⟨_, _, hVb⟩ := isFusionFrame_iff.mp hV
  have hv : ∀ i, 0 < v i := hVb.weight_pos
  refine ⟨fun ⟨C, hC⟩ ↦ ?_,
    bddAbove_canonicalDualBlocks_of_bddAbove_ratio hV (fun i ↦ (hv i).le) (fun i ↦ (hw i).le)⟩
  let S : H →L[𝕜] H := fusionFrameCLM V v
  refine ⟨max C 0 * ‖S‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  obtain ⟨u, huV, hu0⟩ := (Submodule.ne_bot_iff (V i)).mp (hne i)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hSu : S (((fusionFrameEquiv hV).symm : H →L[𝕜] H) u) = u := by
    dsimp only [S]
    rw [← fusionFrameEquiv_apply hV, ContinuousLinearEquiv.coe_coe,
      (fusionFrameEquiv hV).apply_symm_apply]
  have hnorm_u : ‖u‖ ≤ ‖S‖ * ‖((fusionFrameEquiv hV).symm : H →L[𝕜] H) u‖ := by
    conv_lhs => rw [← hSu]
    exact S.le_opNorm _
  have hblk_u : canonicalDualBlocks hV w i u =
      ((v i / w i : ℝ) : 𝕜) • ((fusionFrameEquiv hV).symm : H →L[𝕜] H) u := by
    rw [canonicalDualBlocks, smul_apply, comp_apply, (V i).starProjection_eq_self_iff.mpr huV]
  have hvw_pos : 0 < v i / w i := div_pos (hv i) (hw i)
  have h1 : (v i / w i) * ‖u‖ ≤ ‖S‖ * (max C 0 * ‖u‖) := by
    calc (v i / w i) * ‖u‖
        ≤ (v i / w i) * (‖S‖ * ‖((fusionFrameEquiv hV).symm : H →L[𝕜] H) u‖) :=
          mul_le_mul_of_nonneg_left hnorm_u hvw_pos.le
      _ = ‖S‖ * ((v i / w i) * ‖((fusionFrameEquiv hV).symm : H →L[𝕜] H) u‖) := by ring
      _ = ‖S‖ * ‖canonicalDualBlocks hV w i u‖ := by
          rw [hblk_u, norm_smul, RCLike.norm_ofReal, abs_of_pos hvw_pos]
      _ ≤ ‖S‖ * (‖canonicalDualBlocks hV w i‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((canonicalDualBlocks hV w i).le_opNorm u) (norm_nonneg S)
      _ ≤ ‖S‖ * (max C 0 * ‖u‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ((hC ⟨i, rfl⟩).trans (le_max_left C 0)) hu_pos.le)
            (norm_nonneg S)
  exact le_of_mul_le_mul_right (by linarith : (v i / w i) * ‖u‖ ≤ (max C 0 * ‖S‖) * ‖u‖) hu_pos

/-- Canonical dual block-diagonal operator `Q_{S_V⁻¹ D_V, w} = ⨁_i (v_i / w_i) S_V⁻¹ π_{V_i}`. -/
@[expose]
def canonicalDualOp
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (w : I → ℝ)
    (hQ : BddAbove (Set.range fun i ↦ ‖canonicalDualBlocks hV w i‖)) :
    AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I :=
  blockDiagCLM (canonicalDualBlocks hV w) hQ

/-- Coordinate evaluation of `canonicalDualOp`. -/
@[simp]
theorem canonicalDualOp_apply
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (w : I → ℝ)
    (hQ : BddAbove (Set.range fun i ↦ ‖canonicalDualBlocks hV w i‖))
    (f : AmbientDirectSum H I) (i : I) :
    (canonicalDualOp hV w hQ f : I → H) i =
      ((v i / w i : ℝ) : 𝕜) •
        ((fusionFrameEquiv hV).symm : H →L[𝕜] H) ((V i).starProjection ((f : I → H) i)) :=
  blockDiagCLM_apply (V := fun _ : I ↦ H) (canonicalDualBlocks hV w) hQ f i

/-- Whenever `(S_V⁻¹ V_i, w_i)` is a Bessel fusion sequence and `canonicalDualBlocks hV w` is
bounded, `(S_V⁻¹ V_i, w_i)` is a component-preserving `canonicalDualOp hV w hQ`-dual fusion frame
of `(V, v)`. -/
theorem isCompPreservingDualFusionFrame_canonicalDualOp
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v w : I → ℝ}
    (hV : IsFusionFrame V v)
    (hW : IsBesselFusionSeq (canonicalDualSubspaces hV) w)
    (hQ : BddAbove (Set.range fun i ↦ ‖canonicalDualBlocks hV w i‖)) :
    IsCompPreservingDualFusionFrame V v (canonicalDualSubspaces hV) w
      (canonicalDualOp hV w hQ) := by
  obtain ⟨_, _, hVb⟩ := isFusionFrame_iff.mp hV
  have hv : ∀ i, 0 < v i := hVb.weight_pos
  let L : AmbientDirectSum H I →L[𝕜] H :=
    ((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (fusionSynthesisCLM V v)
  have hL : L.comp (fusionAnalysisCLM V v) = 1 := by
    ext x
    rw [comp_apply, comp_apply, ← comp_apply (fusionSynthesisCLM V v),
      ← fusionFrameCLM_eq_comp V v, ← fusionFrameEquiv_apply hV x,
      ContinuousLinearEquiv.coe_coe, (fusionFrameEquiv hV).symm_apply_apply, one_apply_eq_self]
  have hW_def : ∀ i, canonicalDualSubspaces hV i =
      Submodule.map (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).toLinearMap (V i) := fun i ↦ by
    ext y
    simp only [canonicalDualSubspaces, Submodule.mem_map, coe_coe, comp_apply, L]
    have hD := DFunLike.congr_fun
      (fusionSynthesisCLM_comp_coordAdjointCLM hV.isBesselFusionSeq i)
    refine ⟨fun ⟨u, hu, hy⟩ ↦ ⟨(((v i)⁻¹ : ℝ) : 𝕜) • u, Submodule.smul_mem (V i) _ hu, ?_⟩,
      fun ⟨u, hu, hy⟩ ↦ ⟨(v i : 𝕜) • (V i).starProjection u,
        Submodule.smul_mem (V i) _ ((V i).starProjection_apply_mem u), ?_⟩⟩
    · have h1 := hD ((((v i)⁻¹ : ℝ) : 𝕜) • u)
      rw [comp_apply, smul_apply, map_smul ((V i).starProjection),
        (V i).starProjection_eq_self_iff.mpr hu, smul_smul, RCLike.ofReal_inv,
        mul_inv_cancel₀ (by exact_mod_cast (hv i).ne'), one_smul] at h1
      rw [RCLike.ofReal_inv, h1, hy]
    · have h1 := hD u
      rw [comp_apply, smul_apply] at h1
      rwa [← h1]
  have hQL : BddAbove (Set.range fun i ↦ ‖leftInvDualBlocks L w i‖) := by
    have hfun : (fun i ↦ ‖leftInvDualBlocks L w i‖) = fun i ↦ ‖canonicalDualBlocks hV w i‖ :=
      funext fun i ↦ by rw [leftInvDualBlocks_canonical_eq]
    rwa [hfun]
  have hcp := isCompPreservingDualFusionFrame_leftInvDualOp hV hL hW_def hW hQL
  have hQ_eq : leftInvDualOp L w hQL = canonicalDualOp hV w hQ :=
    blockDiagCLM_congr (funext fun i ↦ leftInvDualBlocks_canonical_eq hV w i) _ _
  rwa [hQ_eq] at hcp

/-- Sufficient condition `v_i ≤ w_i` for boundedness of `canonicalDualBlocks hV w`. -/
theorem bddAbove_canonicalDualBlocks_of_le
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v w : I → ℝ}
    (hV : IsFusionFrame V v) (hvw : ∀ i, v i ≤ w i) :
    BddAbove (Set.range fun i ↦ ‖canonicalDualBlocks hV w i‖) := by
  obtain ⟨_, _, hVb⟩ := isFusionFrame_iff.mp hV
  have hv : ∀ i, 0 < v i := hVb.weight_pos
  refine bddAbove_canonicalDualBlocks_of_bddAbove_ratio hV
    (fun i ↦ (hv i).le) (fun i ↦ (hv i).le.trans (hvw i)) ⟨1, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (div_le_one (lt_of_lt_of_le (hv i) (hvw i))).mpr (hvw i)

/-- Sufficient condition `IsSemiNormalizedWeights w m M` for boundedness of
`canonicalDualBlocks hV w` (since Bessel fusion weights `v` are bounded above). -/
theorem bddAbove_canonicalDualBlocks_of_isSemiNormalizedWeights
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v w : I → ℝ} {m M : ℝ}
    (hV : IsFusionFrame V v) (hne : ∀ i, V i ≠ ⊥) (hw : IsSemiNormalizedWeights w m M) :
    BddAbove (Set.range fun i ↦ ‖canonicalDualBlocks hV w i‖) := by
  obtain ⟨A, B, hVb⟩ := isFusionFrame_iff.mp hV
  obtain ⟨hm, _, hwmM⟩ := isSemiNormalizedWeights_iff.mp hw
  have hv_le : ∀ i, v i ≤ Real.sqrt B := fun i ↦ by
    obtain ⟨u, huV, hu0⟩ := (Submodule.ne_bot_iff (V i)).mp (hne i)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have h1 : ‖FusionFrame.fusionGFamily V v i u‖ ^ 2 ≤ B * ‖u‖ ^ 2 := by
      have hs := hVb.isGFrameWithBounds.summable u
      exact (le_hasSum hs.hasSum i fun _ _ ↦ sq_nonneg _).trans (hVb.isGFrameWithBounds.le_upper u)
    rw [FusionFrame.fusionGFamily_apply, (V i).starProjection_eq_self_iff.mpr huV, norm_smul,
      RCLike.norm_ofReal, abs_of_pos (hVb.weight_pos i), mul_pow] at h1
    have hv2 : v i ^ 2 ≤ B := le_of_mul_le_mul_right h1 (sq_pos_of_pos hu_pos)
    exact (Real.le_sqrt (hVb.weight_pos i).le hVb.upper_pos.le).mpr hv2
  refine bddAbove_canonicalDualBlocks_of_bddAbove_ratio hV
    (fun i ↦ (hVb.weight_pos i).le) (fun i ↦ (hm.trans_le (hwmM i).1).le) ⟨Real.sqrt B / m, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul (hv_le i) (inv_anti₀ hm (hwmM i).1)
    (inv_nonneg.mpr (hm.trans_le (hwmM i).1).le) (Real.sqrt_nonneg B)

/-- With original weights `w = v`, `(S_V⁻¹ V_i, v_i)` is ALWAYS a component-preserving canonical
dual fusion frame of `(V, v)`. -/
theorem isCompPreservingDualFusionFrame_canonical_selfWeights
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    IsCompPreservingDualFusionFrame V v (canonicalDualSubspaces hV) v
      (canonicalDualOp hV v (bddAbove_canonicalDualBlocks_of_le hV fun _ ↦ le_rfl)) :=
  isCompPreservingDualFusionFrame_canonicalDualOp hV
    (isFusionFrame_canonicalDualSubspaces hV).isBesselFusionSeq
    (bddAbove_canonicalDualBlocks_of_le hV fun _ ↦ le_rfl)

/-- `(W, w, ψ)` is a canonical dual fusion frame system of `(V, v, φ)` if it is a dual fusion frame
system with `W = canonicalDualSubspaces hV` and `W` is a canonical dual with weights `w`. -/
@[expose]
def IsCanonicalDualFusionFrameSystem {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (φ : ∀ i, J i → ↥(V i))
    (w : I → ℝ) (ψ : ∀ i, J i → ↥(canonicalDualSubspaces hV i)) : Prop :=
  ∃ hQ : BddAbove (Set.range fun i ↦ ‖canonicalDualBlocks hV w i‖),
    IsCompPreservingDualFusionFrame V v (canonicalDualSubspaces hV) w (canonicalDualOp hV w hQ) ∧
    IsDualFusionFrameSystem V v φ (canonicalDualSubspaces hV) w ψ

private lemma adjoint_symm_fusionFrameEquiv
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    ((fusionFrameEquiv hV).symm : H →L[𝕜] H).adjoint =
      ((fusionFrameEquiv hV).symm : H →L[𝕜] H) := by
  let Sinv : H →L[𝕜] H := ((fusionFrameEquiv hV).symm : H →L[𝕜] H)
  have hS_sa : IsSelfAdjoint (fusionFrameCLM V v) := isSelfAdjoint_fusionFrameCLM V v
  ext f; apply (fusionFrameEquiv hV).injective; refine ext_inner_right 𝕜 fun g ↦ ?_
  have h1 : fusionFrameEquiv hV (Sinv.adjoint f) = fusionFrameCLM V v (Sinv.adjoint f) :=
    fusionFrameEquiv_apply hV _
  have h2 : fusionFrameEquiv hV (Sinv f) = f := (fusionFrameEquiv hV).apply_symm_apply f
  rw [h1, h2, hS_sa.adjoint_eq.symm, ContinuousLinearMap.adjoint_inner_left,
    Sinv.adjoint_inner_left]
  have h3 : fusionFrameCLM V v g = fusionFrameEquiv hV g := (fusionFrameEquiv_apply hV g).symm
  have h4 : Sinv (fusionFrameEquiv hV g) = g := (fusionFrameEquiv hV).symm_apply_apply g
  rw [h3, h4]

/-- Projection absorption identity `π_{V_i} ∘ S_V⁻¹ ∘ π_{S_V⁻¹ V_i} = π_{V_i} ∘ S_V⁻¹` for all
`i : I`. -/
theorem starProjection_comp_symm_comp_canonicalDual_starProjection
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (i : I) :
    ((V i).starProjection.comp ((fusionFrameEquiv hV).symm : H →L[𝕜] H)).comp
      (canonicalDualSubspaces hV i).starProjection =
    (V i).starProjection.comp ((fusionFrameEquiv hV).symm : H →L[𝕜] H) := by
  let Sinv : H →L[𝕜] H := ((fusionFrameEquiv hV).symm : H →L[𝕜] H)
  have hself : Sinv.adjoint = Sinv := adjoint_symm_fusionFrameEquiv hV
  have hVi_cl : IsClosed ((V i : Submodule 𝕜 H) : Set H) := by
    rw [← (V i).range_starProjection]
    exact (V i).isIdempotentElem_starProjection.isClosed_range
  have hcl : (canonicalDualSubspaces hV i).topologicalClosure = canonicalDualSubspaces hV i :=
    (isClosed_map_of_bijective hVi_cl (U := Sinv)
      (fusionFrameEquiv hV).symm.bijective).submodule_topologicalClosure_eq
  have habs := starProjection_comp_adjoint_eq (V i) Sinv
  rw [show Submodule.map Sinv.toLinearMap (V i) = canonicalDualSubspaces hV i from rfl,
    hself] at habs
  calc ((V i).starProjection.comp Sinv).comp (canonicalDualSubspaces hV i).starProjection
      = (V i).starProjection.comp (Sinv.comp (canonicalDualSubspaces hV i).starProjection) :=
        ContinuousLinearMap.comp_assoc _ _ _
    _ = (V i).starProjection.comp
          (Sinv.comp ((canonicalDualSubspaces hV i).topologicalClosure).starProjection) := by
        ext x; simp only [comp_apply]; congr 2; exact starProjection_congr_eq hcl.symm x
    _ = (V i).starProjection.comp Sinv := habs.symm

/-- Canonical dual analysis-adjoint identity:
`Q_{S_V⁻¹ D_V, w}^* (C_{S_V⁻¹ V, w} f) = C_V (S_V⁻¹ f)` for all `f : H`. -/
theorem adjoint_canonicalDualOp_analysis_eq
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v w : I → ℝ}
    (hV : IsFusionFrame V v)
    (hW : IsBesselFusionSeq (canonicalDualSubspaces hV) w)
    (hQ : BddAbove (Set.range fun i ↦ ‖canonicalDualBlocks hV w i‖)) (f : H) :
    (canonicalDualOp hV w hQ).adjoint (fusionAnalysisCLM (canonicalDualSubspaces hV) w f) =
      fusionAnalysisCLM V v (((fusionFrameEquiv hV).symm : H →L[𝕜] H) f) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨_, hBW⟩ := isBesselFusionSeq_iff.mp hW
  have hw : ∀ i, 0 < w i := (isBesselFusionSeqWithBound_iff.mp hBW).2.1
  let Sinv : H →L[𝕜] H := ((fusionFrameEquiv hV).symm : H →L[𝕜] H)
  have hSinv_sa : Sinv.adjoint = Sinv := adjoint_symm_fusionFrameEquiv hV
  have hQ_adj : BddAbove (Set.range fun j ↦ ‖(canonicalDualBlocks hV w j).adjoint‖) := by
    obtain ⟨C, hC⟩ := hQ; refine ⟨C, ?_⟩
    rintro _ ⟨j, rfl⟩; simpa only [LinearIsometryEquiv.norm_map] using hC ⟨j, rfl⟩
  rw [canonicalDualOp, adjoint_blockDiagCLM (V := fun _ : I ↦ H) (W := fun _ : I ↦ H)]
  refine lp.ext (funext fun i ↦ ?_)
  change (blockDiagCLM (fun j ↦ (canonicalDualBlocks hV w j).adjoint) hQ_adj
      (fusionAnalysisCLM (canonicalDualSubspaces hV) w f) : I → H) i =
    (fusionAnalysisCLM V v (Sinv f) : I → H) i
  rw [blockDiagCLM_apply (V := fun _ : I ↦ H)
    (fun j ↦ (canonicalDualBlocks hV w j).adjoint) hQ_adj
    (fusionAnalysisCLM (canonicalDualSubspaces hV) w f) i]
  have hCW := isFusionAnalysisOp_iff.mp hW.isFusionAnalysisOp_fusionAnalysisCLM f i
  have hCV := isFusionAnalysisOp_iff.mp
    hV.isBesselFusionSeq.isFusionAnalysisOp_fusionAnalysisCLM (Sinv f) i
  have hadj_blk : (canonicalDualBlocks hV w i).adjoint =
      ((v i / w i : ℝ) : 𝕜) • ((V i).starProjection.comp Sinv) := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, canonicalDualBlocks, smul_apply, smul_apply,
      comp_apply, comp_apply, inner_smul_right, inner_smul_left, RCLike.conj_ofReal,
      ← Sinv.adjoint_inner_left, hSinv_sa, ← (V i).starProjection.adjoint_inner_left,
      (isSelfAdjoint_starProjection (V i)).adjoint_eq]
  have habs := DFunLike.congr_fun
    (starProjection_comp_symm_comp_canonicalDual_starProjection hV i) f
  simp only [comp_apply] at habs
  have hwi : (w i : 𝕜) ≠ 0 := by exact_mod_cast (hw i).ne'
  rw [hadj_blk, hCW, smul_apply, comp_apply, map_smul, map_smul, habs, hCV, smul_smul,
    RCLike.ofReal_div, div_mul_cancel₀ _ hwi]

/-- Minimal-norm property of canonical dual fusion frame coefficients: for every fusion frame
`(V, v)`, every `f : H`, and every `c : AmbientDirectSum H I` satisfying
`fusionSynthesisCLM V v c = f`, we have
`‖c‖ ^ 2 = ‖C_V (S_V⁻¹ f)‖ ^ 2 + ‖c - C_V (S_V⁻¹ f)‖ ^ 2`. -/
theorem norm_sq_eq_canonicalDualCoeffs_add_sub
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) {f : H} {c : AmbientDirectSum H I}
    (hc : fusionSynthesisCLM V v c = f) :
    let c₀ := fusionAnalysisCLM V v (((fusionFrameEquiv hV).symm : H →L[𝕜] H) f)
    ‖c‖ ^ 2 = ‖c₀‖ ^ 2 + ‖c - c₀‖ ^ 2 := by
  intro c₀
  have hDc₀ : fusionSynthesisCLM V v c₀ = f := by
    dsimp only [c₀]
    rw [← comp_apply (fusionSynthesisCLM V v), ← fusionFrameCLM_eq_comp V v,
      ← fusionFrameEquiv_apply hV, ContinuousLinearEquiv.coe_coe,
      (fusionFrameEquiv hV).apply_symm_apply]
  have hker : fusionSynthesisCLM V v (c - c₀) = 0 := by
    rw [map_sub, hc, hDc₀, sub_self]
  have horth : ⟪c₀, c - c₀⟫_𝕜 = 0 := by
    change ⟪fusionAnalysisCLM V v (((fusionFrameEquiv hV).symm : H →L[𝕜] H) f), c - c₀⟫_𝕜 = 0
    rw [← adjoint_fusionSynthesisCLM V v, ContinuousLinearMap.adjoint_inner_left, hker,
      inner_zero_right]
  have hdecomp : c = c₀ + (c - c₀) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

end CanonicalDualTheory

/-! ### Duals of a Fusion Riesz Basis -/

section DualsOfFusionRieszBasis

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Part (i) of the structure theorem for duals of a fusion Riesz basis: every component-preserving
`Q`-dual fusion frame `(W, w)` of a fusion Riesz basis `(V, v)` has subspaces
`W i = canonicalDualSubspaces hRB.isFusionFrame i` (`= S_V⁻¹(V_i)`), and when `Q_{S_V⁻¹ D_V, w}`
is bounded and `Q` maps `K_H^2` fiberwise as `Q_{L, w}`, `(W, w)` is a canonical dual with weights
`w`. -/
theorem canonicalDual_eq_of_isFusionRieszBasis_compPreserving
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I}
    (hRB : IsFusionRieszBasis V v)
    (hcp : IsCompPreservingDualFusionFrame V v W w Q) :
    ∀ i : I, W i = canonicalDualSubspaces hRB.isFusionFrame i := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hKV_closed : IsClosed ((subspaceDirectSumSubmodule V :
      Submodule 𝕜 (AmbientDirectSum H I)) : Set (AmbientDirectSum H I)) := by
    refine (isClosed_directSumSubmodule_iff V).mpr fun i ↦ ?_
    rw [← (V i).range_starProjection]
    exact (V i).isIdempotentElem_starProjection.isClosed_range
  have : CompleteSpace ↥(subspaceDirectSumSubmodule V) := hKV_closed.completeSpace_coe
  have : CompleteSpace ↥(subspaceDirectSumSubmodule V)ᗮ :=
    (Submodule.isClosed_orthogonal _).completeSpace_coe
  have : (subspaceDirectSumSubmodule V).HasOrthogonalProjection := inferInstance
  have : (subspaceDirectSumSubmodule V)ᗮ.HasOrthogonalProjection := inferInstance
  have hV := hRB.isFusionFrame
  obtain ⟨_, _, hVb⟩ := isFusionFrame_iff.mp hV
  have hv : ∀ i, 0 < v i := hVb.weight_pos
  obtain ⟨hLC, _, hW_map⟩ := subspace_eq_map_leftInverse_of_isCompPreservingDualFusionFrame hcp
  obtain ⟨R, hL_form⟩ := (leftInverse_fusionAnalysisCLM_iff hV
    ((fusionSynthesisCLM W w).comp Q)).mp hLC
  rw [one_sub_analysis_symm_synthesis_of_isFusionRieszBasis hRB] at hL_form
  intro i
  rw [hW_map i]
  have hperp_zero : ∀ u ∈ V i,
      (subspaceDirectSumSubmodule V)ᗮ.starProjection
        (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i u) = 0 := fun u hu ↦ by
    have hmem : coordAdjointCLM 𝕜 (fun _ : I ↦ H) i u ∈ subspaceDirectSumSubmodule V := fun k ↦ by
      by_cases hki : k = i
      · subst hki; rw [coordAdjointCLM_apply_self]; exact hu
      · rw [coordAdjointCLM_apply_ne 𝕜 (fun _ : I ↦ H) i u hki]; exact (V k).zero_mem
    refine (subspaceDirectSumSubmodule V)ᗮ.starProjection_apply_eq_zero_iff.mpr ?_
    rw [Submodule.orthogonal_orthogonal]
    exact hmem
  ext y
  simp only [Submodule.mem_map, coe_coe, comp_apply, canonicalDualSubspaces]
  have hD := DFunLike.congr_fun (fusionSynthesisCLM_comp_coordAdjointCLM hV.isBesselFusionSeq i)
  refine ⟨fun ⟨u, hu, hy⟩ ↦ ?_, fun ⟨u, hu, hy⟩ ↦ ?_⟩
  · have hLy := DFunLike.congr_fun hL_form (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i u)
    simp only [add_apply, comp_apply, hperp_zero u hu, map_zero, add_zero] at hLy
    have hDu := hD u
    rw [comp_apply, smul_apply, (V i).starProjection_eq_self_iff.mpr hu] at hDu
    rw [← hy, hLy, hDu, map_smul]
    exact ⟨(v i : 𝕜) • u, Submodule.smul_mem (V i) _ hu, by simp [map_smul]⟩
  · refine ⟨(((v i)⁻¹ : ℝ) : 𝕜) • u, Submodule.smul_mem (V i) _ hu, ?_⟩
    have hLy := DFunLike.congr_fun hL_form
      (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i ((((v i)⁻¹ : ℝ) : 𝕜) • u))
    simp only [add_apply, comp_apply, hperp_zero _ (Submodule.smul_mem (V i) _ hu),
      map_zero, add_zero] at hLy
    have hDu := hD ((((v i)⁻¹ : ℝ) : 𝕜) • u)
    rw [comp_apply, smul_apply, map_smul ((V i).starProjection),
      (V i).starProjection_eq_self_iff.mpr hu, smul_smul,
      RCLike.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast (hv i).ne'), one_smul] at hDu
    rw [hLy, RCLike.ofReal_inv, hDu, hy]

/-- Part (ii) of the structure theorem for duals of a fusion Riesz basis: if `(V, v)` and `(W, w)`
are fusion Riesz bases for `H`, then `(C_W ∘ D_V)|_{K_V^2}` restricts to a continuous linear
equivalence `↥(subspaceDirectSumSubmodule V) ≃L[𝕜] ↥(subspaceDirectSumSubmodule W)`. -/
theorem analysis_comp_synthesis_bijOn_of_isFusionRieszBasis
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (hRBV : IsFusionRieszBasis V v) (hRBW : IsFusionRieszBasis W w) :
    Set.BijOn ((fusionAnalysisCLM W w).comp (fusionSynthesisCLM V v))
      (subspaceDirectSumSubmodule V : Set (AmbientDirectSum H I))
      (subspaceDirectSumSubmodule W : Set (AmbientDirectSum H I)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨_, _, hVb⟩ := isFusionRieszBasis_iff.mp hRBV
  obtain ⟨_, _, hWb⟩ := isFusionRieszBasis_iff.mp hRBW
  have hneV := (isFusionRieszBasisWithBounds_iff.mp hVb).2.2.1
  have hv := (isFusionRieszBasisWithBounds_iff.mp hVb).2.2.2.1
  have hneW := (isFusionRieszBasisWithBounds_iff.mp hWb).2.2.1
  have hw := (isFusionRieszBasisWithBounds_iff.mp hWb).2.2.2.1
  obtain ⟨D, hD, hDrng, hDker⟩ := ((isFusionRieszBasis_tfae hneV hv).out 1 2).mp hRBV
  obtain ⟨C, hC, hCrng, hCker⟩ := ((isFusionRieszBasis_tfae hneW hw).out 1 3).mp hRBW
  have hDeq : D = fusionSynthesisCLM V v :=
    hRBV.isFusionFrame.isBesselFusionSeq.eq_fusionSynthesisCLM hD
  have hCeq : C = fusionAnalysisCLM W w :=
    hRBW.isFusionFrame.isBesselFusionSeq.eq_fusionAnalysisCLM hC
  subst hDeq hCeq
  refine ⟨fun g hg ↦ ?_, fun g₁ hg₁ g₂ hg₂ heq ↦ ?_, fun h hh ↦ ?_⟩
  · rw [comp_apply, SetLike.mem_coe, ← hCrng]
    exact ⟨fusionSynthesisCLM V v g, rfl⟩
  · have hC_inj : Function.Injective (fusionAnalysisCLM W w) :=
      LinearMap.ker_eq_bot.mp hCker
    have hDg_eq : fusionSynthesisCLM V v g₁ = fusionSynthesisCLM V v g₂ := hC_inj heq
    have hdiff_ker : g₁ - g₂ ∈ (subspaceDirectSumSubmodule V)ᗮ := by
      rw [← hDker, LinearMap.mem_ker, coe_coe, map_sub, hDg_eq, sub_self]
    have hdiff_kv : g₁ - g₂ ∈ subspaceDirectSumSubmodule V :=
      (subspaceDirectSumSubmodule V).sub_mem hg₁ hg₂
    have h0 := (Submodule.mem_orthogonal (subspaceDirectSumSubmodule V) _).mp
      hdiff_ker _ hdiff_kv
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  · have hhW : h ∈ LinearMap.range (fusionAnalysisCLM W w).toLinearMap := by rwa [hCrng]
    obtain ⟨x, hx⟩ := hhW
    have hKV_closed : IsClosed ((subspaceDirectSumSubmodule V :
        Submodule 𝕜 (AmbientDirectSum H I)) : Set (AmbientDirectSum H I)) := by
      refine (isClosed_directSumSubmodule_iff V).mpr fun i ↦ ?_
      rw [← (V i).range_starProjection]
      exact (V i).isIdempotentElem_starProjection.isClosed_range
    have : CompleteSpace ↥(subspaceDirectSumSubmodule V) := hKV_closed.completeSpace_coe
    have : (subspaceDirectSumSubmodule V).HasOrthogonalProjection := inferInstance
    obtain ⟨g₀, hg₀⟩ : x ∈ LinearMap.range (fusionSynthesisCLM V v).toLinearMap := by
      rw [hDrng]; exact Submodule.mem_top
    let g := (subspaceDirectSumSubmodule V).starProjection g₀
    have hg_perp : g₀ - g ∈ LinearMap.ker (fusionSynthesisCLM V v).toLinearMap := by
      rw [hDker]
      exact (subspaceDirectSumSubmodule V).sub_starProjection_mem_orthogonal g₀
    have hDg : fusionSynthesisCLM V v g = x := by
      have h0 : fusionSynthesisCLM V v (g₀ - g) = 0 := hg_perp
      change fusionSynthesisCLM V v g₀ = x at hg₀
      rw [map_sub, hg₀, sub_eq_zero] at h0
      exact h0.symm
    refine ⟨g, (subspaceDirectSumSubmodule V).starProjection_apply_mem g₀, ?_⟩
    rw [comp_apply, hDg]
    exact hx

/-- Part (iii) of the structure theorem for duals of a fusion Riesz basis: if `(W, w)` is a
block-diagonal `Q`-dual fusion frame of a fusion Riesz basis `(V, v)`, then
`canonicalDualSubspaces hRB.isFusionFrame i ≤ W i` (`S_V⁻¹(V_i) ⊆ W_i`) for every `i : I`. -/
theorem canonicalDualSubspaces_le_of_isBlockDiagDual_isFusionRieszBasis
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I}
    (hRB : IsFusionRieszBasis V v)
    (hbd : IsBlockDiagDualFusionFrame V v W w Q) (i : I) :
    canonicalDualSubspaces hRB.isFusionFrame i ≤ W i := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hKV_closed : IsClosed ((subspaceDirectSumSubmodule V :
      Submodule 𝕜 (AmbientDirectSum H I)) : Set (AmbientDirectSum H I)) := by
    refine (isClosed_directSumSubmodule_iff V).mpr fun j ↦ ?_
    rw [← (V j).range_starProjection]
    exact (V j).isIdempotentElem_starProjection.isClosed_range
  have : CompleteSpace ↥(subspaceDirectSumSubmodule V) := hKV_closed.completeSpace_coe
  have : (subspaceDirectSumSubmodule V).HasOrthogonalProjection := inferInstance
  obtain ⟨hQbd, hQdual⟩ := isBlockDiagDualFusionFrame_iff.mp hbd
  obtain ⟨hVf, hWf, hDQC⟩ := isQDualFusionFrame_iff.mp hQdual
  obtain ⟨_, _, hVb⟩ := isFusionFrame_iff.mp hVf
  have hv : ∀ j, 0 < v j := hVb.weight_pos
  obtain ⟨B, hB, hQeq⟩ := (isBlockDiagOp_iff_exists_blockDiagCLM Q).mp hQbd
  subst hQeq
  rintro _ ⟨u, hu, rfl⟩
  let g : AmbientDirectSum H I :=
    coordAdjointCLM 𝕜 (fun _ : I ↦ H) i ((((v i)⁻¹ : ℝ) : 𝕜) • u)
  have hg_mem : g ∈ subspaceDirectSumSubmodule V := fun j ↦ by
    by_cases hji : j = i
    · subst hji; rw [coordAdjointCLM_apply_self]; exact Submodule.smul_mem (V j) _ hu
    · rw [coordAdjointCLM_apply_ne 𝕜 (fun _ : I ↦ H) i _ hji]; exact (V j).zero_mem
  have hDg : fusionSynthesisCLM V v g = u := by
    have h1 := DFunLike.congr_fun
      (fusionSynthesisCLM_comp_coordAdjointCLM hVf.isBesselFusionSeq i)
      ((((v i)⁻¹ : ℝ) : 𝕜) • u)
    rw [comp_apply, smul_apply, map_smul ((V i).starProjection),
      (V i).starProjection_eq_self_iff.mpr hu, smul_smul,
      RCLike.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast (hv i).ne'), one_smul] at h1
    rw [← RCLike.ofReal_inv] at h1
    exact h1
  have hP := DFunLike.congr_fun
    (analysis_symm_synthesis_eq_starProjection_of_isFusionRieszBasis hRB) g
  simp only [comp_apply, hDg,
    (subspaceDirectSumSubmodule V).starProjection_eq_self_iff.mpr hg_mem] at hP
  have hrec := DFunLike.congr_fun hDQC (((fusionFrameEquiv hVf).symm : H →L[𝕜] H) u)
  simp only [comp_apply, one_apply_eq_self, hP] at hrec
  have hBg : blockDiagCLM B hB g =
      coordAdjointCLM 𝕜 (fun _ : I ↦ H) i (B i ((((v i)⁻¹ : ℝ) : 𝕜) • u)) := by
    ext j
    have hbj := blockDiagCLM_apply (V := fun _ : I ↦ H) B hB g j
    by_cases hji : j = i
    · subst hji; rw [hbj, coordAdjointCLM_apply_self, coordAdjointCLM_apply_self]
    · rw [hbj, coordAdjointCLM_apply_ne 𝕜 (fun _ : I ↦ H) i _ hji, map_zero,
        coordAdjointCLM_apply_ne 𝕜 (fun _ : I ↦ H) i _ hji]
  have hDW := DFunLike.congr_fun
    (fusionSynthesisCLM_comp_coordAdjointCLM hWf.isBesselFusionSeq i)
    (B i ((((v i)⁻¹ : ℝ) : 𝕜) • u))
  rw [comp_apply] at hDW
  change ((fusionFrameEquiv hVf).symm : H →L[𝕜] H) u ∈ W i
  rw [← hrec, hBg, hDW, smul_apply]
  exact Submodule.smul_mem (W i) _ ((W i).starProjection_apply_mem _)

/-- Part (iv) of the structure theorem for duals of a fusion Riesz basis: if `(V, v)` and `(W, w)`
are fusion Riesz bases and `(W, w)` is a block-diagonal `Q`-dual fusion frame of `(V, v)`, then
`W i = canonicalDualSubspaces hRBV.isFusionFrame i` (`W_i = S_V⁻¹(V_i)`) for every `i : I`. -/
theorem eq_canonicalDualSubspaces_of_isBlockDiagDual_isFusionRieszBasis
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I}
    (hRBV : IsFusionRieszBasis V v) (hRBW : IsFusionRieszBasis W w)
    (hbd : IsBlockDiagDualFusionFrame V v W w Q) (i : I) :
    W i = canonicalDualSubspaces hRBV.isFusionFrame i := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hle : ∀ j, canonicalDualSubspaces hRBV.isFusionFrame j ≤ W j :=
    canonicalDualSubspaces_le_of_isBlockDiagDual_isFusionRieszBasis hRBV hbd
  refine le_antisymm ?_ (hle i)
  intro y hy
  let V' := canonicalDualSubspaces hRBV.isFusionFrame
  have : ∀ j, (Submodule.map ((fusionFrameEquiv hRBV.isFusionFrame).symm : H →L[𝕜] H).toLinearMap
      (V j)).HasOrthogonalProjection := fun j ↦
    instHasOrthogonalProjectionCanonicalDualSubspaces hRBV.isFusionFrame j
  have hRB_V'v : IsFusionRieszBasis V' v :=
    (isFusionRieszBasis_map_iff_of_bijective
      (U := ((fusionFrameEquiv hRBV.isFusionFrame).symm : H →L[𝕜] H))
      (fusionFrameEquiv hRBV.isFusionFrame).symm.bijective).mp hRBV
  obtain ⟨αv, βv, hVb⟩ := isFusionRieszBasis_iff.mp hRBV
  obtain ⟨αw, βw, hWb⟩ := isFusionRieszBasis_iff.mp hRBW
  let mv := Real.sqrt αv; let Mv := Real.sqrt βv; have hv_sn := hVb.isSemiNormalizedWeights
  let mw := Real.sqrt αw; let Mw := Real.sqrt βw; have hw_sn := hWb.isSemiNormalizedWeights
  obtain ⟨hmv, hmMv, hvb⟩ := isSemiNormalizedWeights_iff.mp hv_sn
  obtain ⟨hmw, hmMw, hwb⟩ := isSemiNormalizedWeights_iff.mp hw_sn
  have hratio_sn : IsSemiNormalizedWeights (fun j ↦ w j / v j) (mw / Mv) (Mw / mv) := by
    refine isSemiNormalizedWeights_iff.mpr ⟨div_pos hmw (hmv.trans_le hmMv), ?_, fun j ↦ ?_⟩
    · rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hmMw (inv_anti₀ hmv hmMv) (inv_nonneg.mpr (hmv.trans_le hmMv).le)
        (hmw.trans_le hmMw).le
    · refine ⟨?_, ?_⟩
      · rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul (hwb j).1 (inv_anti₀ (hmv.trans_le (hvb j).1) (hvb j).2)
          (inv_nonneg.mpr (hmv.trans_le hmMv).le) (hmw.trans_le (hwb j).1).le
      · rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul (hwb j).2 (inv_anti₀ hmv (hvb j).1)
          (inv_nonneg.mpr (hmv.trans_le (hvb j).1).le) (hmw.trans_le hmMw).le
  have hRB_V'w : IsFusionRieszBasis V' w := by
    have hmul := (isFusionRieszBasis_mul_weights_iff (V := V') (v := v) hratio_sn).mp hRB_V'v
    have hfun : (fun j ↦ v j * (w j / v j)) = w := funext fun j ↦
      mul_div_cancel₀ _ (hmv.trans_le (hvb j).1).ne'
    rwa [hfun] at hmul
  obtain ⟨_, _, hV'wb⟩ := isFusionRieszBasis_iff.mp hRB_V'w
  have hneV' := (isFusionRieszBasisWithBounds_iff.mp hV'wb).2.2.1
  have hw_pos : ∀ j, 0 < w j := fun j ↦ hmw.trans_le (hwb j).1
  obtain ⟨D', hD', hD'rng, _⟩ := ((isFusionRieszBasis_tfae hneV' hw_pos).out 1 2).mp hRB_V'w
  have hD'eq : D' = fusionSynthesisCLM V' w :=
    hRB_V'w.isFusionFrame.isBesselFusionSeq.eq_fusionSynthesisCLM hD'
  subst hD'eq
  have hKV'_closed : IsClosed ((subspaceDirectSumSubmodule V' :
      Submodule 𝕜 (AmbientDirectSum H I)) : Set (AmbientDirectSum H I)) := by
    refine (isClosed_directSumSubmodule_iff V').mpr fun j ↦ ?_
    rw [← (V' j).range_starProjection]
    exact (V' j).isIdempotentElem_starProjection.isClosed_range
  have : CompleteSpace ↥(subspaceDirectSumSubmodule V') := hKV'_closed.completeSpace_coe
  have : (subspaceDirectSumSubmodule V').HasOrthogonalProjection := inferInstance
  obtain ⟨g₀, hg₀⟩ : y ∈ LinearMap.range (fusionSynthesisCLM V' w).toLinearMap := by
    rw [hD'rng]; exact Submodule.mem_top
  let g := (subspaceDirectSumSubmodule V').starProjection g₀
  have hg_V' : g ∈ subspaceDirectSumSubmodule V' :=
    (subspaceDirectSumSubmodule V').starProjection_apply_mem g₀
  have hg_W : g ∈ subspaceDirectSumSubmodule W := fun j ↦ hle j (hg_V' j)
  have hD'g : fusionSynthesisCLM V' w g = y := by
    have hkerV' := hV'wb.isFusionFrameWithBounds_and_ker.2
    have hperp : g₀ - g ∈ LinearMap.ker (fusionSynthesisCLM V' w).toLinearMap := by
      rw [hkerV']
      exact (subspaceDirectSumSubmodule V').sub_starProjection_mem_orthogonal g₀
    have h0 : fusionSynthesisCLM V' w (g₀ - g) = 0 := hperp
    change fusionSynthesisCLM V' w g₀ = y at hg₀
    rw [map_sub, hg₀, sub_eq_zero] at h0
    exact h0.symm
  have hDW_g : fusionSynthesisCLM W w g = y := by
    have hsW := isFusionSynthesisOp_iff.mp
      hRBW.isFusionFrame.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM g
    have hsV' := isFusionSynthesisOp_iff.mp
      hRB_V'w.isFusionFrame.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM g
    have hcongr : fusionSynthesisCLM W w g = fusionSynthesisCLM V' w g :=
      hsW.unique (hsV'.congr_fun fun j ↦ by
        rw [(W j).starProjection_eq_self_iff.mpr (hg_W j),
          (V' j).starProjection_eq_self_iff.mpr (hg_V' j)])
    rw [hcongr, hD'g]
  let h : AmbientDirectSum H I :=
    coordAdjointCLM 𝕜 (fun _ : I ↦ H) i ((((w i)⁻¹ : ℝ) : 𝕜) • y)
  have hh_W : h ∈ subspaceDirectSumSubmodule W := fun j ↦ by
    by_cases hji : j = i
    · subst hji; rw [coordAdjointCLM_apply_self]; exact Submodule.smul_mem (W j) _ hy
    · rw [coordAdjointCLM_apply_ne 𝕜 (fun _ : I ↦ H) i _ hji]; exact (W j).zero_mem
  have hDW_h : fusionSynthesisCLM W w h = y := by
    have h1 := DFunLike.congr_fun
      (fusionSynthesisCLM_comp_coordAdjointCLM hRBW.isFusionFrame.isBesselFusionSeq i)
      ((((w i)⁻¹ : ℝ) : 𝕜) • y)
    rw [comp_apply, smul_apply, map_smul ((W i).starProjection),
      (W i).starProjection_eq_self_iff.mpr hy, smul_smul,
      RCLike.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast (hw_pos i).ne'), one_smul] at h1
    rw [← RCLike.ofReal_inv] at h1
    exact h1
  have hkerW := hWb.isFusionFrameWithBounds_and_ker.2
  have hdiff_perp : g - h ∈ (subspaceDirectSumSubmodule W)ᗮ := by
    rw [← hkerW, LinearMap.mem_ker, coe_coe, map_sub, hDW_g, hDW_h, sub_self]
  have hdiff_W : g - h ∈ subspaceDirectSumSubmodule W :=
    (subspaceDirectSumSubmodule W).sub_mem hg_W hh_W
  have h0 := (Submodule.mem_orthogonal (subspaceDirectSumSubmodule W) _).mp hdiff_perp _ hdiff_W
  have hgh : g = h := sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hgi : (g : I → H) i = (((w i)⁻¹ : ℝ) : 𝕜) • y := by
    rw [hgh]; exact coordAdjointCLM_apply_self 𝕜 (fun _ : I ↦ H) i _
  have hy_eq : y = (w i : 𝕜) • (g : I → H) i := by
    rw [hgi, smul_smul, RCLike.ofReal_inv,
      mul_inv_cancel₀ (by exact_mod_cast (hw_pos i).ne'), one_smul]
  rw [hy_eq]
  exact Submodule.smul_mem (V' i) _ (hg_V' i)

end DualsOfFusionRieszBasis

/-! ### Subsection 6.8: Examples of Dual Fusion Frames -/

section DualExamples

private lemma isHilbertFrame_finite_of_span_top {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Finite ι]
    (φ : ι → E) (hspan : Submodule.span 𝕜 (Set.range φ) = ⊤) :
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 φ A B := by
  cases nonempty_fintype ι
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  let B : ℝ := (∑ j : ι, ‖φ j‖ ^ 2) + 1
  have hB1 : 1 ≤ B := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hbess : InnerProductSpace.IsBesselFamily 𝕜 φ B := by
    rw [InnerProductSpace.isBesselFamily_iff]
    refine ⟨hB.le, fun x ↦ ⟨hasSum_fintype _ |>.summable, ?_⟩⟩
    rw [tsum_fintype]
    calc (∑ j : ι, ‖⟪φ j, x⟫_𝕜‖ ^ 2)
        ≤ ∑ j : ι, (‖φ j‖ * ‖x‖) ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (φ j) x) 2
      _ = (∑ j : ι, ‖φ j‖ ^ 2) * ‖x‖ ^ 2 := by
          simp_rw [mul_pow]; exact (Finset.sum_mul _ _ _).symm
      _ ≤ B * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg ‖x‖)
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨1, B, InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, hB1, fun x ↦ ?_⟩⟩
    rw [Subsingleton.elim x 0]; simp
  · have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
    have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
    have hne : (Metric.sphere (0 : E) 1).Nonempty :=
      ⟨(‖y₀‖⁻¹ : 𝕜) • y₀, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos hy₀_pos, inv_mul_cancel₀ hy₀_pos.ne']⟩
    let F : E → ℝ := fun x ↦ ∑ j : ι, ‖⟪φ j, x⟫_𝕜‖ ^ 2
    have hcont : Continuous F := continuous_sum_univ_cd fun j ↦
      ((continuous_const.inner continuous_id).norm).pow 2
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hne hcont.continuousOn
    have hx₀_pos : 0 < F x₀ := by
      by_contra hle
      rw [not_lt] at hle
      have h0 : F x₀ = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hall : ∀ j : ι, ⟪φ j, x₀⟫_𝕜 = 0 := fun j ↦ by
        have hj : ‖⟪φ j, x₀⟫_𝕜‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 j (Finset.mem_univ j)
        exact inner_eq_zero_symm.mp
          (inner_eq_zero_symm.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp hj)))
      have hx₀_orth : x₀ ∈ (Submodule.span 𝕜 (Set.range φ))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro v hv
        refine Submodule.span_induction ?_ (inner_zero_left x₀)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hv
        rintro _ ⟨j, rfl⟩
        exact hall j
      rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hx₀_orth
      simp [hx₀_orth] at hx₀_mem
    let A : ℝ := min (F x₀) B
    have hA_pos : 0 < A := lt_min hx₀_pos hB
    refine ⟨A, B, InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA_pos, min_le_right _ _, fun x ↦ ?_⟩⟩
    refine ⟨hasSum_fintype _ |>.summable, ?_, hbess.tsum_le x⟩
    rw [tsum_fintype]
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hy_mem : y ∈ Metric.sphere (0 : E) 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ hnx.ne']
      have hFy : F x₀ ≤ F y := hx₀_min hy_mem
      have hFy_eq : F y = (‖x‖ ^ 2)⁻¹ * F x := by
        dsimp only [F, y]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_right, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hnx),
          mul_pow, inv_pow]
      have hFx : F x₀ * ‖x‖ ^ 2 ≤ F x := by
        have h1 := mul_le_mul_of_nonneg_right (hFy.trans_eq hFy_eq) (sq_nonneg ‖x‖)
        rw [mul_comm (‖x‖ ^ 2)⁻¹ (F x), inv_mul_cancel_right₀ (pow_ne_zero 2 hnx.ne')] at h1
        exact h1
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ‖x‖)).trans hFx

private abbrev Euc4C := EuclideanSpace ℂ (Fin 4)
private abbrev Euc3R := EuclideanSpace ℝ (Fin 3)
private abbrev Euc4R := EuclideanSpace ℝ (Fin 4)

/-- Finite-dimensional `ℂ⁴` example of a `2`-equi-dimensional fusion Riesz basis `(V, 1)` admitting
a `3`-equi-dimensional dual fusion frame system `(W, 1, ψ)` such that `(W, 1)` is a block-diagonal
dual fusion frame of `(V, 1)`, NOT component-preserving, NOT a fusion Riesz basis, and distinct from
the canonical dual of `(V, 1)`. -/
theorem example_blockDiagDual_not_compPreserving_not_rieszBasis :
    let H := EuclideanSpace ℂ (Fin 4)
    ∃ (V W : Fin 2 → Submodule ℂ H)
      (_ : ∀ i, (V i).HasOrthogonalProjection)
      (_ : ∀ i, (W i).HasOrthogonalProjection)
      (φ : ∀ i : Fin 2, Fin 3 → ↥(V i))
      (ψ : ∀ i : Fin 2, Fin 3 → ↥(W i))
      (hφB : ∀ i, InnerProductSpace.IsBesselFamily ℂ (φ i) 10)
      (hψB : ∀ i, InnerProductSpace.IsBesselFamily ℂ (ψ i) 10)
      (hRB : IsFusionRieszBasis V (fun _ ↦ 1)),
      (∀ i, Module.finrank ℂ ↥(V i) = 2) ∧
      (∀ i, Module.finrank ℂ ↥(W i) = 3) ∧
      IsDualFusionFrameSystem V (fun _ ↦ 1) φ W (fun _ ↦ 1) ψ ∧
      IsBlockDiagDualFusionFrame V (fun _ ↦ 1) W (fun _ ↦ 1) (localMixedBlockCLM hφB hψB) ∧
      ¬ IsCompPreservingDualFusionFrame V (fun _ ↦ 1) W (fun _ ↦ 1)
          (localMixedBlockCLM hφB hψB) ∧
      ¬ IsFusionRieszBasis W (fun _ ↦ 1) ∧
      W ≠ canonicalDualSubspaces hRB.isFusionFrame := by
  dsimp only
  let e : Fin 4 → Euc4C := fun k ↦ EuclideanSpace.single k 1
  let φ_amb : Fin 2 → Fin 3 → Euc4C
    | 0, 0 => e 0
    | 0, 1 => e 1
    | 0, 2 => e 0
    | 1, 0 => e 1 - e 3
    | 1, 1 => e 2
    | 1, 2 => e 2
  let ψ_amb : Fin 2 → Fin 3 → Euc4C
    | 0, 0 => (1 / 2 : ℂ) • (e 0 + e 1 - e 2)
    | 0, 1 => e 1 + e 3
    | 0, 2 => (1 / 2 : ℂ) • (e 0 - e 1 + e 2)
    | 1, 0 => -e 3
    | 1, 1 => (1 / 2 : ℂ) • (e 0 - e 1 + e 2)
    | 1, 2 => (1 / 2 : ℂ) • (-e 0 + e 1 + e 2)
  let V : Fin 2 → Submodule ℂ Euc4C := fun i ↦ Submodule.span ℂ (Set.range (φ_amb i))
  let W : Fin 2 → Submodule ℂ Euc4C := fun i ↦ Submodule.span ℂ (Set.range (ψ_amb i))
  have hV_comp : ∀ i, CompleteSpace ↥(V i) := fun i ↦ FiniteDimensional.completeSpace ℂ ↥(V i)
  have hW_comp : ∀ i, CompleteSpace ↥(W i) := fun i ↦ FiniteDimensional.completeSpace ℂ ↥(W i)
  have hV_proj : ∀ i, (V i).HasOrthogonalProjection := fun _ ↦ inferInstance
  have hW_proj : ∀ i, (W i).HasOrthogonalProjection := fun _ ↦ inferInstance
  let φ : ∀ i : Fin 2, Fin 3 → ↥(V i) := fun i j ↦ ⟨φ_amb i j, Submodule.subset_span ⟨j, rfl⟩⟩
  let ψ : ∀ i : Fin 2, Fin 3 → ↥(W i) := fun i j ↦ ⟨ψ_amb i j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hφ_span : ∀ i, Submodule.span ℂ (Set.range (φ i)) = ⊤ := fun i ↦
    Submodule.eq_top_iff'.mpr fun ⟨u, hu⟩ ↦ Submodule.span_induction
      (fun _ ⟨j, h⟩ ↦ by subst h; exact Submodule.subset_span ⟨j, rfl⟩) (Submodule.zero_mem _)
      (fun _ _ _ _ iha ihb ↦ Submodule.add_mem _ iha ihb)
      (fun c _ _ iha ↦ Submodule.smul_mem _ c iha) hu
  have hψ_span : ∀ i, Submodule.span ℂ (Set.range (ψ i)) = ⊤ := fun i ↦
    Submodule.eq_top_iff'.mpr fun ⟨u, hu⟩ ↦ Submodule.span_induction
      (fun _ ⟨j, h⟩ ↦ by subst h; exact Submodule.subset_span ⟨j, rfl⟩) (Submodule.zero_mem _)
      (fun _ _ _ _ iha ihb ↦ Submodule.add_mem _ iha ihb)
      (fun c _ _ iha ↦ Submodule.smul_mem _ c iha) hu
  have hbess_of_norm : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (f : Fin 3 → E) (_ : ∀ j, ‖f j‖ ^ 2 ≤ 2), InnerProductSpace.IsBesselFamily ℂ f 10 :=
    fun f hnf ↦ InnerProductSpace.isBesselFamily_iff.mpr ⟨by norm_num, fun x ↦
      ⟨hasSum_fintype _ |>.summable, by
        rw [tsum_fintype]
        calc (∑ j : Fin 3, ‖⟪f j, x⟫_ℂ‖ ^ 2)
            ≤ ∑ j : Fin 3, (‖f j‖ * ‖x‖) ^ 2 := Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (f j) x) 2
          _ = (∑ j : Fin 3, ‖f j‖ ^ 2) * ‖x‖ ^ 2 := by
              simp_rw [mul_pow]; exact (Finset.sum_mul _ _ _).symm
          _ ≤ (3 * 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right
              (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hnf j) (sq_nonneg _)
          _ ≤ 10 * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]⟩⟩
  have hφB : ∀ i, InnerProductSpace.IsBesselFamily ℂ (φ i) 10 := fun i ↦
    hbess_of_norm (E := ↥(V i)) (φ i) fun j ↦ by
      rw [← Submodule.norm_coe, EuclideanSpace.norm_sq_eq]
      fin_cases i <;> fin_cases j <;> simp [φ, φ_amb, e, Fin.sum_univ_four]; norm_num
  have hψB : ∀ i, InnerProductSpace.IsBesselFamily ℂ (ψ i) 10 := fun i ↦
    hbess_of_norm (E := ↥(W i)) (ψ i) fun j ↦ by
      rw [← Submodule.norm_coe, EuclideanSpace.norm_sq_eq]
      fin_cases i <;> fin_cases j <;> simp [ψ, ψ_amb, e, Fin.sum_univ_four] <;> norm_num
  have hV_dim : ∀ i, Module.finrank ℂ ↥(V i) = 2 := fun i ↦ by
    fin_cases i
    · have heq : V 0 = Submodule.span ℂ (Set.range ![e 0, e 1]) :=
        le_antisymm (Submodule.span_le.mpr (by
            rintro _ ⟨j, rfl⟩; fin_cases j
            · exact Submodule.subset_span ⟨0, rfl⟩
            · exact Submodule.subset_span ⟨1, rfl⟩
            · exact Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.span_le.mpr (by
            rintro _ ⟨k, rfl⟩; fin_cases k
            · exact Submodule.subset_span ⟨0, rfl⟩
            · exact Submodule.subset_span ⟨1, rfl⟩))
      change Module.finrank ℂ ↥(V 0) = 2; rw [heq, finrank_span_eq_card]; · simp
      rw [Fintype.linearIndependent_iff]; intro c hc k
      have h0 := congr_arg (fun v : Euc4C ↦ v 0) hc; have h1 := congr_arg (fun v : Euc4C ↦ v 1) hc
      simp [Fin.sum_univ_two, e] at h0 h1
      fin_cases k <;> assumption
    · have heq : V 1 = Submodule.span ℂ (Set.range ![e 1 - e 3, e 2]) :=
        le_antisymm (Submodule.span_le.mpr (by
            rintro _ ⟨j, rfl⟩; fin_cases j
            · exact Submodule.subset_span ⟨0, rfl⟩
            · exact Submodule.subset_span ⟨1, rfl⟩
            · exact Submodule.subset_span ⟨1, rfl⟩))
          (Submodule.span_le.mpr (by
            rintro _ ⟨k, rfl⟩; fin_cases k
            · exact Submodule.subset_span ⟨0, rfl⟩
            · exact Submodule.subset_span ⟨1, rfl⟩))
      change Module.finrank ℂ ↥(V 1) = 2; rw [heq, finrank_span_eq_card]; · simp
      rw [Fintype.linearIndependent_iff]; intro c hc k
      have h1 := congr_arg (fun v : Euc4C ↦ v 1) hc; have h2 := congr_arg (fun v : Euc4C ↦ v 2) hc
      simp [Fin.sum_univ_two, e] at h1 h2
      fin_cases k <;> assumption
  have hW_dim : ∀ i, Module.finrank ℂ ↥(W i) = 3 := fun i ↦ by
    have hli : LinearIndependent ℂ (ψ_amb i) := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      let s := ∑ k : Fin 3, c k • ψ_amb i k
      have h0 : ∀ m : Fin 4, s m = 0 := fun m ↦ by dsimp only [s]; rw [hc]; rfl
      fin_cases i <;> fin_cases j
      · change c 0 = 0
        rw [show c 0 = s 0 - s 2 by simp [s, Fin.sum_univ_three, ψ_amb, e]; ring, h0, h0, sub_zero]
      · change c 1 = 0; rw [show c 1 = s 3 by simp [s, Fin.sum_univ_three, ψ_amb, e], h0]
      · change c 2 = 0
        rw [show c 2 = s 0 + s 2 by simp [s, Fin.sum_univ_three, ψ_amb, e]; ring, h0, h0, add_zero]
      · change c 0 = 0; rw [show c 0 = -s 3 by simp [s, Fin.sum_univ_three, ψ_amb, e], h0, neg_zero]
      · change c 1 = 0
        rw [show c 1 = s 2 + s 0 by simp [s, Fin.sum_univ_three, ψ_amb, e]; ring, h0, h0, add_zero]
      · change c 2 = 0
        rw [show c 2 = s 2 - s 0 by simp [s, Fin.sum_univ_three, ψ_amb, e]; ring, h0, h0, sub_zero]
    simpa [W] using finrank_span_eq_card hli
  have hrec_global : ∀ x : Euc4C,
      HasSum (fun p : Σ i : Fin 2, Fin 3 ↦
        ⟪(1 : ℂ) • (φ p.1 p.2 : Euc4C), x⟫_ℂ • ((1 : ℂ) • (ψ p.1 p.2 : Euc4C))) x := fun x ↦ by
    have hs := hasSum_fintype (fun p : Σ i : Fin 2, Fin 3 ↦
      ⟪(1 : ℂ) • (φ p.1 p.2 : Euc4C), x⟫_ℂ • ((1 : ℂ) • (ψ p.1 p.2 : Euc4C)))
    have hsum_eq : (∑ p : Σ i : Fin 2, Fin 3,
        ⟪(1 : ℂ) • (φ p.1 p.2 : Euc4C), x⟫_ℂ • ((1 : ℂ) • (ψ p.1 p.2 : Euc4C))) = x := by
      ext k
      rw [Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases k <;> simp [PiLp.inner_apply, Fin.sum_univ_four, φ, ψ, φ_amb, ψ_amb, e] <;> ring
    rwa [hsum_eq] at hs
  have hvφ_span : Submodule.span ℂ
      (Set.range fun p : Σ i : Fin 2, Fin 3 ↦ ((1 : ℝ) : ℂ) • (φ p.1 p.2 : Euc4C)) = ⊤ := by
    set svφ := Set.range fun p : Σ i : Fin 2, Fin 3 ↦ ((1 : ℝ) : ℂ) • (φ p.1 p.2 : Euc4C)
    rw [Submodule.eq_top_iff']; intro x
    have h0 : e 0 ∈ Submodule.span ℂ svφ := by
      simpa [φ, φ_amb] using Submodule.subset_span (R := ℂ) (s := svφ) ⟨⟨0, 0⟩, rfl⟩
    have h1 : e 1 ∈ Submodule.span ℂ svφ := by
      simpa [φ, φ_amb] using Submodule.subset_span (R := ℂ) (s := svφ) ⟨⟨0, 1⟩, rfl⟩
    have h13 : e 1 - e 3 ∈ Submodule.span ℂ svφ := by
      simpa [φ, φ_amb] using Submodule.subset_span (R := ℂ) (s := svφ) ⟨⟨1, 0⟩, rfl⟩
    have h2 : e 2 ∈ Submodule.span ℂ svφ := by
      simpa [φ, φ_amb] using Submodule.subset_span (R := ℂ) (s := svφ) ⟨⟨1, 1⟩, rfl⟩
    have h3 : e 3 ∈ Submodule.span ℂ svφ := by
      simpa only [sub_sub_cancel] using Submodule.sub_mem _ h1 h13
    have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 + x 3 • e 3 := by
      ext k; fin_cases k <;> simp [e]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)) (Submodule.smul_mem _ _ h2))
      (Submodule.smul_mem _ _ h3)
  have hwψ_span : Submodule.span ℂ
      (Set.range fun p : Σ i : Fin 2, Fin 3 ↦ ((1 : ℝ) : ℂ) • (ψ p.1 p.2 : Euc4C)) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro x
    have hx := (hrec_global x).tsum_eq.symm
    rw [tsum_fintype] at hx; rw [hx]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    have hp : (ψ p.1 p.2 : Euc4C) ∈ Submodule.span ℂ
        (Set.range fun q : Σ i : Fin 2, Fin 3 ↦ ((1 : ℝ) : ℂ) • (ψ q.1 q.2 : Euc4C)) := by
      simpa using Submodule.subset_span (R := ℂ)
        (s := Set.range fun q : Σ i : Fin 2, Fin 3 ↦ ((1 : ℝ) : ℂ) • (ψ q.1 q.2 : Euc4C))
        ⟨p, rfl⟩
    simpa only [one_smul] using Submodule.smul_mem _ ⟪(φ p.1 p.2 : Euc4C), x⟫_ℂ hp
  obtain ⟨Ag1, Bg1, hfr_vφ⟩ := isHilbertFrame_finite_of_span_top _ hvφ_span
  obtain ⟨Ag2, Bg2, hfr_wψ⟩ := isHilbertFrame_finite_of_span_top _ hwψ_span
  have hpair : InnerProductSpace.IsDualFramePair ℂ
      (fun p : Σ i : Fin 2, Fin 3 ↦ ((1 : ℝ) : ℂ) • (φ p.1 p.2 : Euc4C))
      (fun p : Σ i : Fin 2, Fin 3 ↦ ((1 : ℝ) : ℂ) • (ψ p.1 p.2 : Euc4C)) := by
    refine InnerProductSpace.isDualFramePair_iff.mpr ⟨⟨Ag1, Bg1, hfr_vφ⟩, ⟨Ag2, Bg2, hfr_wψ⟩, ?_⟩
    intro x
    simpa only [Complex.ofReal_one] using hrec_global x
  have hbess2 : ∀ (U : Fin 2 → Submodule ℂ Euc4C) [∀ i, (U i).HasOrthogonalProjection],
      IsBesselFusionSeq U (fun _ ↦ 1) := fun U _ ↦
    isBesselFusionSeq_iff.mpr ⟨3, isBesselFusionSeqWithBound_iff.mpr
      ⟨by norm_num, fun _ ↦ zero_lt_one, InnerProductSpace.isGBesselWithBound_iff.mpr
        ⟨by norm_num, fun f ↦ ⟨hasSum_fintype _ |>.summable, by
          rw [tsum_fintype, Fin.sum_univ_two]
          have hle : ∀ i, ‖FusionFrame.fusionGFamily U (fun _ ↦ 1) i f‖ ^ 2 ≤ ‖f‖ ^ 2 := fun i ↦ by
            rw [FusionFrame.fusionGFamily_apply, RCLike.ofReal_one, one_smul]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_starProjection_le_self (U i) f) 2
          linarith [hle 0, hle 1, sq_nonneg ‖f‖]⟩⟩⟩⟩
  have hVbess : IsBesselFusionSeq V (fun _ ↦ 1) := hbess2 V
  have hWbess : IsBesselFusionSeq W (fun _ ↦ 1) := hbess2 W
  have hsys2 : ∀ (U : Fin 2 → Submodule ℂ Euc4C) [∀ i, (U i).HasOrthogonalProjection]
      (χ : ∀ i, Fin 3 → ↥(U i)) (_ : IsBesselFusionSeq U (fun _ ↦ 1))
      (_ : ∀ i, Submodule.span ℂ (Set.range (χ i)) = ⊤),
      IsBesselFusionSystem U (fun _ ↦ 1) χ := fun U _ χ hUb hsp ↦ by
    obtain ⟨A0, B0, h0⟩ := isHilbertFrame_finite_of_span_top (χ 0) (hsp 0)
    obtain ⟨A1, B1, h1⟩ := isHilbertFrame_finite_of_span_top (χ 1) (hsp 1)
    refine isBesselFusionSystem_iff.mpr ⟨hUb, min A0 A1, max B0 B1,
      lt_min (InnerProductSpace.isHilbertFrame_iff.mp h0).1
        (InnerProductSpace.isHilbertFrame_iff.mp h1).1,
      (min_le_left _ _).trans ((InnerProductSpace.isHilbertFrame_iff.mp h0).2.1.trans
        (le_max_left _ _)), fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨A0, B0, min_le_left _ _, le_max_left _ _, h0⟩
    · exact ⟨A1, B1, min_le_right _ _, le_max_right _ _, h1⟩
  have hSysV_bess : IsBesselFusionSystem V (fun _ ↦ 1) φ := hsys2 V φ hVbess hφ_span
  have hSysW_bess : IsBesselFusionSystem W (fun _ ↦ 1) ψ := hsys2 W ψ hWbess hψ_span
  have hdsys : IsDualFusionFrameSystem V (fun _ ↦ 1) φ W (fun _ ↦ 1) ψ :=
    (isDualFusionFrameSystem_iff_isDualFramePair hSysV_bess hSysW_bess).mp hpair
  have hVf : IsFusionFrame V (fun _ ↦ 1) := (isDualFusionFrameSystem_iff.mp hdsys).1.isFusionFrame
  have hWf : IsFusionFrame W (fun _ ↦ 1) :=
    (isDualFusionFrameSystem_iff.mp hdsys).2.1.isFusionFrame
  have hDC_mix : (fusionSynthesisCLM W (fun _ ↦ 1)).comp
      ((localMixedBlockCLM hφB hψB).comp (fusionAnalysisCLM V (fun _ ↦ 1))) = 1 := by
    have hvφB : InnerProductSpace.IsBesselFamily ℂ
        (fun p : Σ i : Fin 2, Fin 3 ↦ ((1 : ℝ) : ℂ) • (φ p.1 p.2 : Euc4C)) Bg1 :=
      hfr_vφ.isBesselFamily
    have hwψB : InnerProductSpace.IsBesselFamily ℂ
        (fun p : Σ i : Fin 2, Fin 3 ↦ ((1 : ℝ) : ℂ) • (ψ p.1 p.2 : Euc4C)) Bg2 :=
      hfr_wψ.isBesselFamily
    have hmix := global_synthesis_comp_analysis_eq_fusion_mixed hVbess hWbess hφB hψB hvφB hwψB
    rw [← hmix]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [comp_apply, one_apply_eq_self]
    have hs1 := hwψB.hasSum_synthesisCLM (hvφB.analysisCLM x)
    simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs1
    exact hs1.unique (hpair.hasSum x)
  have hbd : IsBlockDiagDualFusionFrame V (fun _ ↦ 1) W (fun _ ↦ 1) (localMixedBlockCLM hφB hψB) :=
    isBlockDiagDualFusionFrame_iff.mpr
      ⟨isBlockDiagOp_blockDiagCLM _ _, isQDualFusionFrame_iff.mpr ⟨hVf, hWf, hDC_mix⟩⟩
  have hRB : IsFusionRieszBasis V (fun _ ↦ 1) := by
    have hne : ∀ i, V i ≠ ⊥ := fun i hbot ↦ by
      have hd := hV_dim i; rw [hbot, finrank_bot] at hd; omega
    obtain ⟨A, B, hVb⟩ := isFusionFrame_iff.mp hVf
    refine isFusionRieszBasis_iff.mpr ⟨A, B,
      (isFusionRieszBasisWithBounds_iff_isFusionFrameWithBounds_and_ker hne).mpr ⟨hVb, ?_⟩⟩
    refine le_antisymm ?_ ?_
    · intro g hg
      rw [LinearMap.mem_ker, coe_coe] at hg
      have hs := isFusionSynthesisOp_iff.mp hVbess.isFusionSynthesisOp_fusionSynthesisCLM g
      rw [hg] at hs
      have hsum0 : (V 0).starProjection ((g : Fin 2 → Euc4C) 0) +
          (V 1).starProjection ((g : Fin 2 → Euc4C) 1) = 0 := by
        have hts := hs.tsum_eq
        rw [tsum_fintype, Fin.sum_univ_two] at hts
        simpa only [RCLike.ofReal_one, one_smul] using hts
      set u0 := (V 0).starProjection ((g : Fin 2 → Euc4C) 0)
      set u1 := (V 1).starProjection ((g : Fin 2 → Euc4C) 1)
      have hu0_mem : u0 ∈ V 0 := (V 0).starProjection_apply_mem _
      have hu1_mem : u1 ∈ V 1 := (V 1).starProjection_apply_mem _
      have hu0_coords : u0 2 = 0 ∧ u0 3 = 0 := by
        refine Submodule.span_induction ?_ ⟨rfl, rfl⟩
          (fun a b _ _ ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩)
          (fun c a _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hu0_mem
        rintro _ ⟨j, rfl⟩
        fin_cases j <;> simp [φ_amb, e]
      have hu1_coords : u1 0 = 0 ∧ u1 1 + u1 3 = 0 := by
        refine Submodule.span_induction ?_ ⟨rfl, by simp⟩
          (fun a b _ _ ha hb ↦ ⟨by simp [ha.1, hb.1], by simp; linear_combination ha.2 + hb.2⟩)
          (fun c a _ ha ↦ ⟨by simp [ha.1], by simp; linear_combination c * ha.2⟩) hu1_mem
        rintro _ ⟨j, rfl⟩
        fin_cases j <;> simp [φ_amb, e]
      have hu1_eq : u1 = -u0 := eq_neg_of_add_eq_zero_right hsum0
      have hu0_zero : u0 = 0 := by
        ext k
        have hk0 : u0 0 = 0 := by
          have h0 : u1 0 = -u0 0 := by rw [hu1_eq]; rfl
          exact neg_eq_zero.mp (h0.symm.trans hu1_coords.1)
        have hk1 : u0 1 = 0 := by
          have h1 : u1 1 = -u0 1 := by rw [hu1_eq]; rfl
          have h3 : u1 3 = -u0 3 := by rw [hu1_eq]; rfl
          have h := hu1_coords.2
          rw [h1, h3, hu0_coords.2, neg_zero, add_zero, neg_eq_zero] at h
          exact h
        fin_cases k
        · exact hk0
        · exact hk1
        · exact hu0_coords.1
        · exact hu0_coords.2
      have hu1_zero : u1 = 0 := by rw [hu1_eq, hu0_zero, neg_zero]
      change g ∈ (directSumSubmodule V)ᗮ
      rw [orthogonal_directSumSubmodule V, mem_directSumSubmodule_iff]
      intro i
      fin_cases i
      · exact (V 0).starProjection_apply_eq_zero_iff.mp hu0_zero
      · exact (V 1).starProjection_apply_eq_zero_iff.mp hu1_zero
    · intro g hg
      change g ∈ (directSumSubmodule V)ᗮ at hg
      rw [orthogonal_directSumSubmodule V, mem_directSumSubmodule_iff] at hg
      rw [LinearMap.mem_ker, coe_coe]
      have hs := isFusionSynthesisOp_iff.mp hVbess.isFusionSynthesisOp_fusionSynthesisCLM g
      exact (hs.congr_fun fun i ↦ by
        simp [(V i).starProjection_apply_eq_zero_iff.mpr (hg i)]).unique hasSum_zero
  have hW_ne_canon : W ≠ canonicalDualSubspaces hRB.isFusionFrame := fun heq ↦ by
    have hdW : Module.finrank ℂ ↥(W 0) = 3 := hW_dim 0
    rw [heq] at hdW
    let Sinv := (fusionFrameEquiv hRB.isFusionFrame).symm
    have hmap : canonicalDualSubspaces hRB.isFusionFrame 0 =
        Submodule.map Sinv.toLinearEquiv.toLinearMap (V 0) := by
      ext z; simp [canonicalDualSubspaces, Sinv]
    have hlin_eq : Module.finrank ℂ ↥(canonicalDualSubspaces hRB.isFusionFrame 0) =
        Module.finrank ℂ ↥(V 0) := by
      rw [hmap]; exact LinearEquiv.finrank_map_eq Sinv.toLinearEquiv (V 0)
    rw [hlin_eq, hV_dim 0] at hdW
    omega
  have hnot_cp : ¬ IsCompPreservingDualFusionFrame V (fun _ ↦ 1) W (fun _ ↦ 1)
      (localMixedBlockCLM hφB hψB) := fun hcp ↦
    hW_ne_canon (funext (canonicalDual_eq_of_isFusionRieszBasis_compPreserving hRB hcp))
  have hnot_RBW : ¬ IsFusionRieszBasis W (fun _ ↦ 1) := fun hRBW ↦
    hW_ne_canon (funext (eq_canonicalDualSubspaces_of_isBlockDiagDual_isFusionRieszBasis
      hRB hRBW hbd))
  exact ⟨V, W, hV_proj, hW_proj, φ, ψ, hφB, hψB, hRB, hV_dim, hW_dim, hdsys, hbd, hnot_cp,
    hnot_RBW, hW_ne_canon⟩

/-- Finite-dimensional `ℝ³` example of a self-dual `2`-equi-dimensional fusion frame `(V, 1)`
(`canonicalDualSubspaces hV = V`) that is NOT a Parseval fusion frame (`S_V = diag(1, 1, 2)`). -/
theorem example_selfDual_not_isParsevalFusionFrame :
    let H := EuclideanSpace ℝ (Fin 3)
    ∃ (V : Fin 2 → Submodule ℝ H) (_ : ∀ i, (V i).HasOrthogonalProjection)
      (hV : IsFusionFrame V (fun _ ↦ 1)),
      (∀ i, Module.finrank ℝ ↥(V i) = 2) ∧
      canonicalDualSubspaces hV = V ∧
      ¬ IsParsevalFusionFrame V (fun _ ↦ 1) := by
  dsimp only
  let e : Fin 3 → Euc3R := fun k ↦ EuclideanSpace.single k 1
  let V : Fin 2 → Submodule ℝ Euc3R
    | 0 => Submodule.span ℝ {e 1, e 2}
    | 1 => Submodule.span ℝ {e 0, e 2}
  have hV_comp : ∀ i, CompleteSpace ↥(V i) := fun i ↦ FiniteDimensional.completeSpace ℝ ↥(V i)
  have hV_proj : ∀ i, (V i).HasOrthogonalProjection := fun _ ↦ inferInstance
  have hproj0 : ∀ x : Euc3R, (V 0).starProjection x = x 1 • e 1 + x 2 • e 2 := fun x ↦ by
    have hmem : x 1 • e 1 + x 2 • e 2 ∈ V 0 :=
      Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
    intro u hu
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hu
    rintro _ (rfl | rfl) <;> simp [PiLp.inner_apply, e]
  have hproj1 : ∀ x : Euc3R, (V 1).starProjection x = x 0 • e 0 + x 2 • e 2 := fun x ↦ by
    have hmem : x 0 • e 0 + x 2 • e 2 ∈ V 1 :=
      Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
    intro u hu
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hu
    rintro _ (rfl | rfl) <;> simp [PiLp.inner_apply, e]
  have hVb : IsFusionFrameWithBounds V (fun _ ↦ 1) 1 2 := by
    rw [isFusionFrameWithBounds_iff, InnerProductSpace.isGFrameWithBounds_iff]
    refine ⟨fun _ ↦ zero_lt_one, zero_lt_one, by norm_num, fun x ↦ ?_⟩
    have hsum_eq : (∑' i : Fin 2, ‖FusionFrame.fusionGFamily V (fun _ ↦ 1) i x‖ ^ 2) =
        x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_two, FusionFrame.fusionGFamily_apply,
        FusionFrame.fusionGFamily_apply, RCLike.ofReal_one, one_smul, one_smul,
        hproj0 x, hproj1 x, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_three, e]
      ring
    have hnx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    exact ⟨hasSum_fintype _ |>.summable, by rw [hsum_eq, hnx]; nlinarith [sq_nonneg (x 2)],
      by rw [hsum_eq, hnx]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  let hV : IsFusionFrame V (fun _ ↦ 1) := hVb.isFusionFrame
  have hS : ∀ x : Euc3R, fusionFrameCLM V (fun _ ↦ 1) x =
      x 0 • e 0 + x 1 • e 1 + (2 * x 2) • e 2 := fun x ↦ by
    have hs := (isFusionFrameOp_iff.mp
      hV.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM x).tsum_eq.symm
    rw [tsum_fintype, Fin.sum_univ_two, hproj0 x, hproj1 x] at hs; rw [hs]
    ext k; fin_cases k <;> simp [e]; ring
  have hSinv : ∀ x : Euc3R, ((fusionFrameEquiv hV).symm : Euc3R →L[ℝ] Euc3R) x =
      x 0 • e 0 + x 1 • e 1 + (x 2 / 2) • e 2 := fun x ↦ by
    apply (fusionFrameEquiv hV).injective
    change fusionFrameEquiv hV ((fusionFrameEquiv hV).symm x) = fusionFrameEquiv hV _
    rw [(fusionFrameEquiv hV).apply_symm_apply, fusionFrameEquiv_apply, hS]
    ext k; fin_cases k <;> simp [e]; ring
  have hself : canonicalDualSubspaces hV = V := by
    funext i; ext y; simp only [canonicalDualSubspaces, Submodule.mem_map, coe_coe]
    have hmem2 : ∀ (k : Fin 3) (a b : ℝ) (U : Submodule ℝ Euc3R)
        (_ : e k ∈ U) (_ : e 2 ∈ U), a • e k + b • e 2 ∈ U := fun _ _ _ _ h1 h2 ↦
      Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
    fin_cases i
    · have he1 : e 1 ∈ V 0 := Submodule.subset_span (Set.mem_insert _ _)
      have he2 : e 2 ∈ V 0 := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hc0 : ∀ z ∈ V 0, z 0 = 0 := fun z hz ↦ Submodule.span_induction
        (by rintro _ (rfl | rfl) <;> simp [e]) rfl
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hz
      refine ⟨fun ⟨u, hu, hy⟩ ↦ ?_, fun hy ↦ ⟨y 1 • e 1 + (2 * y 2) • e 2,
        hmem2 1 _ _ (V 0) he1 he2, by
          rw [hSinv]; ext k; fin_cases k <;> simp [hc0 y hy, e]⟩⟩
      rw [← hy, hSinv u, hc0 u hu, zero_smul, zero_add]; exact hmem2 1 _ _ (V 0) he1 he2
    · have he0 : e 0 ∈ V 1 := Submodule.subset_span (Set.mem_insert _ _)
      have he2 : e 2 ∈ V 1 := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hc1 : ∀ z ∈ V 1, z 1 = 0 := fun z hz ↦ Submodule.span_induction
        (by rintro _ (rfl | rfl) <;> simp [e]) rfl
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hz
      refine ⟨fun ⟨u, hu, hy⟩ ↦ ?_, fun hy ↦ ⟨y 0 • e 0 + (2 * y 2) • e 2,
        hmem2 0 _ _ (V 1) he0 he2, by
          rw [hSinv]; ext k; fin_cases k <;> simp [hc1 y hy, e]⟩⟩
      rw [← hy, hSinv u, hc1 u hu, zero_smul, add_zero]; exact hmem2 0 _ _ (V 1) he0 he2
  have hdim : ∀ i, Module.finrank ℝ ↥(V i) = 2 := fun i ↦ by
    fin_cases i
    · have heq : V 0 = Submodule.span ℝ (Set.range ![e 1, e 2]) := by
        change Submodule.span ℝ {e 1, e 2} = _; congr 1; ext v; simp [or_comm]
      rw [heq, finrank_span_eq_card]; · simp
      rw [Fintype.linearIndependent_iff]; intro c hc k
      have h1 := congr_arg (fun v : Euc3R ↦ v 1) hc
      have h2 := congr_arg (fun v : Euc3R ↦ v 2) hc
      simp [Fin.sum_univ_two, e] at h1 h2; fin_cases k <;> assumption
    · have heq : V 1 = Submodule.span ℝ (Set.range ![e 0, e 2]) := by
        change Submodule.span ℝ {e 0, e 2} = _; congr 1; ext v; simp [or_comm]
      rw [heq, finrank_span_eq_card]; · simp
      rw [Fintype.linearIndependent_iff]; intro c hc k
      have h0 := congr_arg (fun v : Euc3R ↦ v 0) hc
      have h2 := congr_arg (fun v : Euc3R ↦ v 2) hc
      simp [Fin.sum_univ_two, e] at h0 h2; fin_cases k <;> assumption
  have hnot_pars : ¬ IsParsevalFusionFrame V (fun _ ↦ 1) := fun hp ↦ by
    have hS1 := ((isParsevalFusionFrame_iff_fusionFrameCLM_eq_one
      (fun _ ↦ zero_lt_one)).mp hp).2
    have he2 := congr_arg (fun v : Euc3R ↦ v 2) (DFunLike.congr_fun hS1 (e 2))
    rw [hS (e 2), one_apply_eq_self] at he2
    simp [e] at he2
  exact ⟨V, hV_proj, hV, hdim, hself, hnot_pars⟩

/-- Finite-dimensional `ℝ⁴` example of a `3`-subspace fusion frame `(V, 1)` for which:
(1) the canonical dual of the canonical dual `(S_{S_V⁻¹ V})⁻¹ (S_V⁻¹ V)` differs from `V` on
components `0` and `1` while agreeing on component `2`, and
(2) the fusion frame operator `S_{S_V⁻¹ V}` of the canonical dual differs from `S_V⁻¹`. -/
theorem example_canonicalDual_of_canonicalDual_ne_self :
    let H := EuclideanSpace ℝ (Fin 4)
    ∃ (V : Fin 3 → Submodule ℝ H) (_ : ∀ i, (V i).HasOrthogonalProjection)
      (hV : IsFusionFrame V (fun _ ↦ 1)),
      let hVd := isFusionFrame_canonicalDualSubspaces hV
      canonicalDualSubspaces hVd 0 ≠ V 0 ∧
      canonicalDualSubspaces hVd 1 ≠ V 1 ∧
      canonicalDualSubspaces hVd 2 = V 2 ∧
      canonicalDualSubspaces hVd ≠ V ∧
      fusionFrameCLM (canonicalDualSubspaces hV) (fun _ ↦ 1) ≠
        ((fusionFrameEquiv hV).symm : H →L[ℝ] H) := by
  dsimp only
  let e : Fin 4 → Euc4R := fun k ↦ EuclideanSpace.single k 1
  let V : Fin 3 → Submodule ℝ Euc4R
    | 0 => Submodule.span ℝ (Set.range ![e 0, e 1, -e 2 + e 3])
    | 1 => Submodule.span ℝ (Set.range ![e 1, e 2])
    | 2 => Submodule.span ℝ (Set.range ![e 2, e 3])
  have hV_comp : ∀ i, CompleteSpace ↥(V i) := fun i ↦ FiniteDimensional.completeSpace ℝ ↥(V i)
  have hV_proj : ∀ i, (V i).HasOrthogonalProjection := fun _ ↦ inferInstance
  have hproj0 : ∀ x : Euc4R, (V 0).starProjection x =
      x 0 • e 0 + x 1 • e 1 + ((x 3 - x 2) / 2) • (-e 2 + e 3) := fun x ↦ by
    have hmem : x 0 • e 0 + x 1 • e 1 + ((x 3 - x 2) / 2) • (-e 2 + e 3) ∈ V 0 :=
      Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun u hu ↦ ?_
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hu
    rintro _ ⟨j, rfl⟩; rw [PiLp.inner_apply, Fin.sum_univ_four]; fin_cases j <;> simp [e]; ring
  have hproj1 : ∀ x : Euc4R, (V 1).starProjection x = x 1 • e 1 + x 2 • e 2 := fun x ↦ by
    have hmem : x 1 • e 1 + x 2 • e 2 ∈ V 1 := Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun u hu ↦ ?_
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hu
    rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [PiLp.inner_apply, e]
  have hproj2 : ∀ x : Euc4R, (V 2).starProjection x = x 2 • e 2 + x 3 • e 3 := fun x ↦ by
    have hmem : x 2 • e 2 + x 3 • e 3 ∈ V 2 := Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun u hu ↦ ?_
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hu
    rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [PiLp.inner_apply, e]
  have hVb : IsFusionFrameWithBounds V (fun _ ↦ 1) 1 3 := by
    rw [isFusionFrameWithBounds_iff, InnerProductSpace.isGFrameWithBounds_iff]
    refine ⟨fun _ ↦ zero_lt_one, zero_lt_one, by norm_num, fun x ↦ ?_⟩
    have hsum_eq : (∑' i : Fin 3, ‖FusionFrame.fusionGFamily V (fun _ ↦ 1) i x‖ ^ 2) =
        x 0 ^ 2 + 2 * x 1 ^ 2 + (5 / 2) * x 2 ^ 2 - x 2 * x 3 + (3 / 2) * x 3 ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_three, FusionFrame.fusionGFamily_apply,
        FusionFrame.fusionGFamily_apply, FusionFrame.fusionGFamily_apply,
        RCLike.ofReal_one, one_smul, one_smul, one_smul, hproj0 x, hproj1 x, hproj2 x,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_four, e]; ring
    have hnorm_x : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    refine ⟨hasSum_fintype _ |>.summable, ?_, ?_⟩
    · rw [hsum_eq, hnorm_x]; nlinarith [sq_nonneg (x 2 - x 3), sq_nonneg (x 1), sq_nonneg (x 2)]
    · rw [hsum_eq, hnorm_x]
      nlinarith [sq_nonneg (x 2 + x 3), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)]
  let hV : IsFusionFrame V (fun _ ↦ 1) := hVb.isFusionFrame
  have hS : ∀ x : Euc4R, fusionFrameCLM V (fun _ ↦ 1) x =
      x 0 • e 0 + (2 * x 1) • e 1 +
        ((5 * x 2 - x 3) / 2) • e 2 + ((-x 2 + 3 * x 3) / 2) • e 3 := fun x ↦ by
    have hs := isFusionFrameOp_iff.mp hV.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM x
    have hts := hs.tsum_eq.symm
    rw [tsum_fintype, Fin.sum_univ_three, hproj0 x, hproj1 x, hproj2 x] at hts; rw [hts]
    ext k; fin_cases k <;> simp [e] <;> ring
  have hSinv : ∀ x : Euc4R, ((fusionFrameEquiv hV).symm : Euc4R →L[ℝ] Euc4R) x =
      x 0 • e 0 + (x 1 / 2) • e 1 +
        ((6 * x 2 + 2 * x 3) / 14) • e 2 + ((2 * x 2 + 10 * x 3) / 14) • e 3 := fun x ↦ by
    apply (fusionFrameEquiv hV).injective
    change fusionFrameEquiv hV ((fusionFrameEquiv hV).symm x) = fusionFrameEquiv hV _
    rw [(fusionFrameEquiv hV).apply_symm_apply, fusionFrameEquiv_apply, hS]
    ext k; fin_cases k <;> simp [e] <;> ring
  let Vd := canonicalDualSubspaces hV
  let hVd := isFusionFrame_canonicalDualSubspaces hV
  have hVd0_proj : ∀ x : Euc4R, (Vd 0).starProjection x =
      x 0 • e 0 + x 1 • e 1 + ((x 2 - 2 * x 3) / 5) • (e 2 - (2 : ℝ) • e 3) := fun x ↦ by
    have he0 : e 0 ∈ Vd 0 := ⟨e 0, Submodule.subset_span ⟨0, rfl⟩, by
      rw [coe_coe, hSinv]; ext k; fin_cases k <;> simp [e]⟩
    have he1 : e 1 ∈ Vd 0 := ⟨(2 : ℝ) • e 1,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩), by
      rw [coe_coe, hSinv]; ext k; fin_cases k <;> simp [e]⟩
    have he23 : e 2 - (2 : ℝ) • e 3 ∈ Vd 0 := ⟨(-7 / 2 : ℝ) • (-e 2 + e 3),
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩), by
      rw [coe_coe, hSinv]; ext k; fin_cases k <;> simp [e] <;> norm_num⟩
    have hmem : x 0 • e 0 + x 1 • e 1 + ((x 2 - 2 * x 3) / 5) • (e 2 - (2 : ℝ) • e 3) ∈ Vd 0 :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he0)
        (Submodule.smul_mem _ _ he1)) (Submodule.smul_mem _ _ he23)
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun u hu ↦ ?_
    rcases hu with ⟨u, hu, rfl⟩
    refine Submodule.span_induction ?_ (by rw [map_zero, inner_zero_right])
      (fun a b _ _ ha hb ↦ by rw [map_add, inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [map_smul, inner_smul_right, ha, mul_zero]) hu
    rintro _ ⟨j, rfl⟩; rw [coe_coe, hSinv, PiLp.inner_apply, Fin.sum_univ_four]
    fin_cases j <;> simp [e]; ring
  have hVd1_proj : ∀ x : Euc4R, (Vd 1).starProjection x =
      x 1 • e 1 + ((3 * x 2 + x 3) / 10) • ((3 : ℝ) • e 2 + e 3) := fun x ↦ by
    have he1 : e 1 ∈ Vd 1 := ⟨(2 : ℝ) • e 1,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩), by
      rw [coe_coe, hSinv]; ext k; fin_cases k <;> simp [e]⟩
    have he23 : (3 : ℝ) • e 2 + e 3 ∈ Vd 1 := ⟨(7 : ℝ) • e 2,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩), by
      rw [coe_coe, hSinv]; ext k; fin_cases k <;> simp [e] <;> norm_num⟩
    have hmem : x 1 • e 1 + ((3 * x 2 + x 3) / 10) • ((3 : ℝ) • e 2 + e 3) ∈ Vd 1 :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ he1) (Submodule.smul_mem _ _ he23)
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun u hu ↦ ?_
    rcases hu with ⟨u, hu, rfl⟩
    refine Submodule.span_induction ?_ (by rw [map_zero, inner_zero_right])
      (fun a b _ _ ha hb ↦ by rw [map_add, inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [map_smul, inner_smul_right, ha, mul_zero]) hu
    rintro _ ⟨j, rfl⟩; rw [coe_coe, hSinv, PiLp.inner_apply, Fin.sum_univ_four]
    fin_cases j <;> simp [e]; ring
  have hVd2_eq : Vd 2 = V 2 := by
    ext y
    simp only [Vd, canonicalDualSubspaces, Submodule.mem_map, coe_coe]
    refine ⟨fun ⟨u, hu, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
    · have hu01 : u 0 = 0 ∧ u 1 = 0 := by
        refine Submodule.span_induction ?_ ⟨rfl, rfl⟩
          (fun a b _ _ ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩)
          (fun c a _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hu
        rintro _ ⟨j, rfl⟩
        fin_cases j <;> simp [e]
      rw [← hy, hSinv u, hu01.1, hu01.2, zero_div, zero_smul, zero_smul, zero_add, zero_add]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · have hy01 : y 0 = 0 ∧ y 1 = 0 := by
        refine Submodule.span_induction ?_ ⟨rfl, rfl⟩
          (fun a b _ _ ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩)
          (fun c a _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hy
        rintro _ ⟨j, rfl⟩
        fin_cases j <;> simp [e]
      refine ⟨((5 * y 2 - y 3) / 2) • e 2 + ((-y 2 + 3 * y 3) / 2) • e 3,
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)), ?_⟩
      rw [hSinv]
      ext k; fin_cases k <;> simp [hy01.1, hy01.2, e] <;> ring
  have hSVd : ∀ x : Euc4R, fusionFrameCLM Vd (fun _ ↦ 1) x =
      x 0 • e 0 + (2 * x 1) • e 1 +
        ((21 * x 2 - x 3) / 10) • e 2 + ((-x 2 + 19 * x 3) / 10) • e 3 := fun x ↦ by
    have hs := isFusionFrameOp_iff.mp hVd.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM x
    have hts := hs.tsum_eq.symm
    have hVd2_proj : (Vd 2).starProjection x = x 2 • e 2 + x 3 • e 3 :=
      (starProjection_congr_eq hVd2_eq x).trans (hproj2 x)
    rw [tsum_fintype, Fin.sum_univ_three, hVd0_proj x, hVd1_proj x, hVd2_proj] at hts
    rw [hts]
    ext k; fin_cases k <;> simp [e] <;> ring
  have hSVd_inv : ∀ x : Euc4R, ((fusionFrameEquiv hVd).symm : Euc4R →L[ℝ] Euc4R) x =
      x 0 • e 0 + (x 1 / 2) • e 1 +
        ((190 * x 2 + 10 * x 3) / 398) • e 2 + ((10 * x 2 + 210 * x 3) / 398) • e 3 := fun x ↦ by
    apply (fusionFrameEquiv hVd).injective
    change fusionFrameEquiv hVd ((fusionFrameEquiv hVd).symm x) = fusionFrameEquiv hVd _
    rw [(fusionFrameEquiv hVd).apply_symm_apply, fusionFrameEquiv_apply, hSVd]
    ext k; fin_cases k <;> simp [e] <;> ring
  have hne0 : canonicalDualSubspaces hVd 0 ≠ V 0 := fun heq ↦ by
    have hmem_Vd0 : e 2 - (2 : ℝ) • e 3 ∈ Vd 0 := ⟨(-7 / 2 : ℝ) • (-e 2 + e 3),
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩), by
      rw [coe_coe, hSinv]; ext k; fin_cases k <;> simp [e] <;> norm_num⟩
    have hmem_Vdd0 : ((fusionFrameEquiv hVd).symm : Euc4R →L[ℝ] Euc4R) (e 2 - (2 : ℝ) • e 3) ∈
        canonicalDualSubspaces hVd 0 := ⟨e 2 - (2 : ℝ) • e 3, hmem_Vd0, rfl⟩
    rw [heq] at hmem_Vdd0
    have hsum23 : ∀ u ∈ V 0, u 2 + u 3 = 0 := fun u hu ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by simp; linear_combination ha + hb)
        (fun c a _ ha ↦ by simp; linear_combination c * ha) hu
      rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [e]
    have hc := hsum23 _ hmem_Vdd0
    rw [hSVd_inv] at hc; simp [e] at hc; norm_num at hc
  have hne1 : canonicalDualSubspaces hVd 1 ≠ V 1 := fun heq ↦ by
    have hmem_Vd1 : (3 : ℝ) • e 2 + e 3 ∈ Vd 1 := ⟨(7 : ℝ) • e 2,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩), by
      rw [coe_coe, hSinv]; ext k; fin_cases k <;> simp [e] <;> norm_num⟩
    have hmem_Vdd1 : ((fusionFrameEquiv hVd).symm : Euc4R →L[ℝ] Euc4R) ((3 : ℝ) • e 2 + e 3) ∈
        canonicalDualSubspaces hVd 1 := ⟨(3 : ℝ) • e 2 + e 3, hmem_Vd1, rfl⟩
    rw [heq] at hmem_Vdd1
    have h3 : ∀ u ∈ V 1, u 3 = 0 := fun u hu ↦ Submodule.span_induction
      (by rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [e]) rfl
      (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun c a _ ha ↦ by simp [ha]) hu
    have hc := h3 _ hmem_Vdd1
    rw [hSVd_inv] at hc; simp [e] at hc; norm_num at hc
  have hc01_V2 : ∀ z ∈ V 2, z 0 = 0 ∧ z 1 = 0 := fun z hz ↦ Submodule.span_induction
    (by rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [e]) ⟨rfl, rfl⟩
    (fun _ _ _ _ ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩)
    (fun _ _ _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hz
  have heq2 : canonicalDualSubspaces hVd 2 = V 2 := by
    rw [canonicalDualSubspaces, show canonicalDualSubspaces hV 2 = V 2 from hVd2_eq]
    ext y; simp only [Submodule.mem_map, coe_coe]
    refine ⟨fun ⟨u, hu, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [← hy, hSVd_inv u, (hc01_V2 u hu).1, (hc01_V2 u hu).2, zero_div, zero_smul, zero_smul,
        zero_add, zero_add]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · refine ⟨((21 * y 2 - y 3) / 10) • e 2 + ((-y 2 + 19 * y 3) / 10) • e 3,
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)), ?_⟩
      rw [hSVd_inv]; ext k
      fin_cases k <;> simp [(hc01_V2 y hy).1, (hc01_V2 y hy).2, e] <;> ring
  have hSVd_ne : fusionFrameCLM Vd (fun _ ↦ 1) ≠ ((fusionFrameEquiv hV).symm : Euc4R →L[ℝ] Euc4R) :=
    fun hop ↦ by
      have hc := congr_arg (fun v : Euc4R ↦ v 1) (DFunLike.congr_fun hop (e 1))
      rw [hSVd (e 1), hSinv (e 1)] at hc; simp [e] at hc; norm_num at hc
  exact ⟨V, hV_proj, hV, hne0, hne1, heq2, fun h ↦ hne0 (congr_fun h 0), hSVd_ne⟩

end DualExamples

end Papers.arxiv_2303_01202
