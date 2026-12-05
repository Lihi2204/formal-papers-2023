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

public import Papers.arxiv_2303_01202.FusionOperators
public import Papers.arxiv_2303_01202.HilbertDirectSums
public import Papers.arxiv_2303_01202.ClassicalFrames
import PaperLib.Analysis.InnerProductSpace.MoorePenrose
import Mathlib.Data.List.TFAE

/-!
# General Q-Duality, Block-Diagonal Duals, and Dual Fusion Frame Systems

Formalization of Subsections 6.1–6.4 (`Q-dual fusion frames`, `Block-diagonal and component
preserving Q-dual fusion frames`, `Dual fusion frame systems`, and `Relation between
block-diagonal dual frames, dual fusion frame systems and dual frames`) of *A Survey of Fusion
Frames in Hilbert Spaces* (`arXiv:2303.01202v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on general Hilbert spaces over `RCLike 𝕜`.

## Main declarations

- General `Q`-duality and six-way operator equivalence (`IsQDualFusionFrame.symm`,
  `qDual_operator_tfae`, `isQDualFusionFrame_of_bessel_comp_eq_one`,
  `isQDualFusionFrame_comp_left_right_inv`).
- Block-diagonal `Q`-dual series characterization and semi-normalized weight rescaling
  (`isBlockDiagDualFusionFrame_blockDiagCLM_iff`, `IsFusionFrame.mul_semiNormalizedWeights`,
  `isBlockDiagDualFusionFrame_mul_weights_iff`).
- Local-to-global synthesis/analysis operator identities for Bessel fusion systems
  (`sigmaLpEquiv`, `blockLocalSynthesisCLM`, `blockLocalAnalysisCLM`, `localMixedOp`,
  `localMixedBlockCLM`, `localMixedOp_eq_starProjection_of_dual`,
  `localMixedBlockCLM_eq_starProjection_of_dual`, `global_synthesisCLM_eq_fusion_comp_blockLocal`,
  `global_analysisCLM_eq_blockLocal_comp_fusion`, `fusionSynthesisCLM_eq_global_comp_blockLocal`,
  `fusionAnalysisCLM_eq_blockLocal_comp_global`,
  `global_synthesis_comp_analysis_eq_fusion_mixed`).
- Closed-range factorization `A = D_ψ ∘ C_φ` with quantitative Moore–Penrose bounds, uniform
  block-diagonal local-frame factorization, and equivalence between dual fusion frame systems and
  global dual frame pairs (`exists_frames_factor_clm_of_moorePenrose_le`,
  `exists_frames_factor_clm_of_isClosed_range`, `exists_frames_factor_clm_bounds_of_ne_zero`,
  `exists_uniform_local_frames_of_blockDiagCLM`,
  `exists_uniform_local_frames_of_blockDiagCLM_inv_moorePenrose`,
  `exists_isDualFusionFrameSystem_of_blockDiagDual`,
  `isDualFusionFrameSystem_iff_isDualFramePair`,
  `isDualFusionFrameSystem_reindex_iff_isDualFramePair`).

## Source correspondence

Corresponds to `Main.tex:1407-1839` of `Main.tex`
(`arXiv:2303.01202v1`), covering Subsections 6.1–6.4 (`Q`-duals, block-diagonal/component-preserving
duals, local-to-global identities, closed-range factorizations, and dual fusion frame systems).
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2303_01202

/-! ### Subsection 6.1: `Q`-Dual Fusion Frames and Six-Way Equivalence -/

section QDualEquivalences

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma adjoint_synthesis_comp_op_comp_analysis
    (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ)
    (W : I → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection] (w : I → ℝ)
    (Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I) :
    ((fusionSynthesisCLM W w).comp (Q.comp (fusionAnalysisCLM V v))).adjoint =
      (fusionSynthesisCLM V v).comp (Q.adjoint.comp (fusionAnalysisCLM W w)) := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_fusionSynthesisCLM, adjoint_fusionAnalysisCLM, ContinuousLinearMap.comp_assoc]

omit [CompleteSpace H] in
private lemma one_eq_comp_iff_injective_surjective_idempotent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (C : H →L[𝕜] E) (L : E →L[𝕜] H) :
    (1 : H →L[𝕜] H) = L.comp C ↔
      Function.Injective C ∧ Function.Surjective L ∧ (C.comp L) ^ 2 = C.comp L := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hinj, hsurj, hidem⟩ ↦ ?_⟩
  · intro x y hxy
    have hL := congr_arg L hxy
    rwa [← comp_apply, ← comp_apply, ← h, one_apply_eq_self, one_apply_eq_self] at hL
  · intro y
    refine ⟨C y, ?_⟩
    simp only [← comp_apply, ← h, one_apply_eq_self]
  · ext x
    have hLC : ∀ z : H, L (C z) = z := fun z ↦ by
      simpa only [comp_apply, one_apply_eq_self] using (DFunLike.congr_fun h z).symm
    simp only [sq, ContinuousLinearMap.mul_def, comp_apply, hLC]
  · ext f
    rw [one_apply_eq_self, comp_apply]
    obtain ⟨x, rfl⟩ := hsurj f
    apply hinj
    have hx := DFunLike.congr_fun hidem x
    simpa only [sq, ContinuousLinearMap.mul_def, comp_apply] using hx.symm

/-- Symmetry of `Q`-dual fusion frames: if `(W, w)` is a `Q`-dual fusion frame of `(V, v)`, then
`(V, v)` is a `Q.adjoint`-dual fusion frame of `(W, w)`. -/
theorem IsQDualFusionFrame.symm
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I}
    (h : IsQDualFusionFrame V v W w Q) :
    IsQDualFusionFrame W w V v Q.adjoint := by
  obtain ⟨hV, hW, hcomp⟩ := isQDualFusionFrame_iff.mp h
  refine isQDualFusionFrame_iff.mpr ⟨hW, hV, ?_⟩
  have hadj := congr_arg ContinuousLinearMap.adjoint hcomp
  rwa [adjoint_synthesis_comp_op_comp_analysis, ContinuousLinearMap.one_def,
    ContinuousLinearMap.adjoint_id, ← ContinuousLinearMap.one_def] at hadj

/-- Six-way operator equivalence for `Q`-duality between `(V, v)` and `(W, w)`:
(1) `1 = D_W ∘ Q ∘ C_V`, (2) `1 = D_V ∘ Q* ∘ C_W`, (3) `⟪f, g⟫ = ⟪Q* (C_W f), C_V g⟫`,
(4) `⟪f, g⟫ = ⟪Q (C_V f), C_W g⟫`, (5) `C_V` injective, `D_W ∘ Q` surjective, and
`(C_V ∘ D_W ∘ Q)^2 = C_V ∘ D_W ∘ Q`, (6) `C_W` injective, `D_V ∘ Q*` surjective, and
`(C_W ∘ D_V ∘ Q*)^2 = C_W ∘ D_V ∘ Q*`. -/
theorem qDual_operator_tfae
    (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ)
    (W : I → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection] (w : I → ℝ)
    (Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I) :
    List.TFAE
      [ (1 : H →L[𝕜] H) = (fusionSynthesisCLM W w).comp (Q.comp (fusionAnalysisCLM V v)),
        (1 : H →L[𝕜] H) =
          (fusionSynthesisCLM V v).comp (Q.adjoint.comp (fusionAnalysisCLM W w)),
        ∀ f g : H,
          ⟪f, g⟫_𝕜 = ⟪Q.adjoint (fusionAnalysisCLM W w f), fusionAnalysisCLM V v g⟫_𝕜,
        ∀ f g : H,
          ⟪f, g⟫_𝕜 = ⟪Q (fusionAnalysisCLM V v f), fusionAnalysisCLM W w g⟫_𝕜,
        Function.Injective (fusionAnalysisCLM V v) ∧
          Function.Surjective ((fusionSynthesisCLM W w).comp Q) ∧
          ((fusionAnalysisCLM V v).comp ((fusionSynthesisCLM W w).comp Q)) ^ 2 =
            (fusionAnalysisCLM V v).comp ((fusionSynthesisCLM W w).comp Q),
        Function.Injective (fusionAnalysisCLM W w) ∧
          Function.Surjective ((fusionSynthesisCLM V v).comp Q.adjoint) ∧
          ((fusionAnalysisCLM W w).comp ((fusionSynthesisCLM V v).comp Q.adjoint)) ^ 2 =
            (fusionAnalysisCLM W w).comp ((fusionSynthesisCLM V v).comp Q.adjoint) ] := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hadj := congr_arg ContinuousLinearMap.adjoint h
      rwa [adjoint_synthesis_comp_op_comp_analysis, ContinuousLinearMap.one_def,
        ContinuousLinearMap.adjoint_id, ← ContinuousLinearMap.one_def] at hadj
    · have hadj := congr_arg ContinuousLinearMap.adjoint h
      rwa [adjoint_synthesis_comp_op_comp_analysis, ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id,
        ← ContinuousLinearMap.one_def] at hadj
  tfae_have 2 ↔ 3 := by
    have hinner (f g : H) :
        ⟪Q.adjoint (fusionAnalysisCLM W w f), fusionAnalysisCLM V v g⟫_𝕜 =
          ⟪((fusionSynthesisCLM V v).comp (Q.adjoint.comp (fusionAnalysisCLM W w))) f, g⟫_𝕜 := by
      rw [comp_apply, comp_apply, ← adjoint_fusionSynthesisCLM V v,
        ContinuousLinearMap.adjoint_inner_right]
    simp_rw [hinner]
    refine ⟨fun h f g ↦ by rw [← h, one_apply_eq_self], fun h ↦ ?_⟩
    ext f
    exact ext_inner_right 𝕜 fun g ↦ by rw [one_apply_eq_self, h f g]
  tfae_have 1 ↔ 4 := by
    have hinner (f g : H) :
        ⟪Q (fusionAnalysisCLM V v f), fusionAnalysisCLM W w g⟫_𝕜 =
          ⟪((fusionSynthesisCLM W w).comp (Q.comp (fusionAnalysisCLM V v))) f, g⟫_𝕜 := by
      rw [comp_apply, comp_apply, ← adjoint_fusionSynthesisCLM W w,
        ContinuousLinearMap.adjoint_inner_right]
    simp_rw [hinner]
    refine ⟨fun h f g ↦ by rw [← h, one_apply_eq_self], fun h ↦ ?_⟩
    ext f
    exact ext_inner_right 𝕜 fun g ↦ by rw [one_apply_eq_self, h f g]
  tfae_have 1 ↔ 5 := by
    rw [← ContinuousLinearMap.comp_assoc (fusionSynthesisCLM W w) Q (fusionAnalysisCLM V v)]
    exact one_eq_comp_iff_injective_surjective_idempotent
      (fusionAnalysisCLM V v) ((fusionSynthesisCLM W w).comp Q)
  tfae_have 2 ↔ 6 := by
    rw [← ContinuousLinearMap.comp_assoc (fusionSynthesisCLM V v) Q.adjoint
      (fusionAnalysisCLM W w)]
    exact one_eq_comp_iff_injective_surjective_idempotent
      (fusionAnalysisCLM W w) ((fusionSynthesisCLM V v).comp Q.adjoint)
  tfae_finish

/-- If `(V, v)` and `(W, w)` are Bessel fusion sequences satisfying `D_W ∘ Q ∘ C_V = 1`, then both
are fusion frames for `H`, `(W, w)` is a `Q`-dual fusion frame of `(V, v)`, and `(V, v)` is a
`Q.adjoint`-dual fusion frame of `(W, w)`. -/
theorem isQDualFusionFrame_of_bessel_comp_eq_one
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I}
    (hV : IsBesselFusionSeq V v) (hW : IsBesselFusionSeq W w)
    (hcomp : (fusionSynthesisCLM W w).comp (Q.comp (fusionAnalysisCLM V v)) = 1) :
    IsFusionFrame V v ∧ IsFusionFrame W w ∧
      IsQDualFusionFrame V v W w Q ∧ IsQDualFusionFrame W w V v Q.adjoint := by
  obtain ⟨_, hBV⟩ := isBesselFusionSeq_iff.mp hV
  obtain ⟨_, hBW⟩ := isBesselFusionSeq_iff.mp hW
  have hv : ∀ i, 0 < v i := (isBesselFusionSeqWithBound_iff.mp hBV).2.1
  have hw : ∀ i, 0 < w i := (isBesselFusionSeqWithBound_iff.mp hBW).2.1
  have h12 :
      ((1 : H →L[𝕜] H) = (fusionSynthesisCLM W w).comp (Q.comp (fusionAnalysisCLM V v))) ↔
        ((1 : H →L[𝕜] H) =
          (fusionSynthesisCLM V v).comp (Q.adjoint.comp (fusionAnalysisCLM W w))) :=
    (qDual_operator_tfae V v W w Q).out 1 2
  have hcomp' : (fusionSynthesisCLM V v).comp (Q.adjoint.comp (fusionAnalysisCLM W w)) = 1 :=
    (h12.mp hcomp.symm).symm
  have hW_surj : Function.Surjective (fusionSynthesisCLM W w) := fun f ↦
    ⟨Q (fusionAnalysisCLM V v f),
      by simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hcomp f⟩
  have hV_surj : Function.Surjective (fusionSynthesisCLM V v) := fun f ↦
    ⟨Q.adjoint (fusionAnalysisCLM W w f),
      by simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hcomp' f⟩
  have hW_tfae :
      (∃ D : AmbientDirectSum H I →L[𝕜] H, IsFusionSynthesisOp W w D ∧ Function.Surjective D) ↔
        IsFusionFrame W w :=
    (isFusionFrame_tfae hw).out 2 1
  have hV_tfae :
      (∃ D : AmbientDirectSum H I →L[𝕜] H, IsFusionSynthesisOp V v D ∧ Function.Surjective D) ↔
        IsFusionFrame V v :=
    (isFusionFrame_tfae hv).out 2 1
  have hVf : IsFusionFrame V v :=
    hV_tfae.mp ⟨fusionSynthesisCLM V v, hV.isFusionSynthesisOp_fusionSynthesisCLM, hV_surj⟩
  have hWf : IsFusionFrame W w :=
    hW_tfae.mp ⟨fusionSynthesisCLM W w, hW.isFusionSynthesisOp_fusionSynthesisCLM, hW_surj⟩
  have hQ : IsQDualFusionFrame V v W w Q := isQDualFusionFrame_iff.mpr ⟨hVf, hWf, hcomp⟩
  exact ⟨hVf, hWf, hQ, hQ.symm⟩

/-- Any two fusion frames `(V, v)` and `(W, w)` are `(R ∘ L)`-dual fusion frames for every bounded
left-inverse `L` of `C_V` and every bounded right-inverse `R` of `D_W`. -/
theorem isQDualFusionFrame_comp_left_right_inv
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (hV : IsFusionFrame V v) (hW : IsFusionFrame W w)
    {L : AmbientDirectSum H I →L[𝕜] H} (hL : L.comp (fusionAnalysisCLM V v) = 1)
    {R : H →L[𝕜] AmbientDirectSum H I} (hR : (fusionSynthesisCLM W w).comp R = 1) :
    IsQDualFusionFrame V v W w (R.comp L) := by
  refine isQDualFusionFrame_iff.mpr ⟨hV, hW, ?_⟩
  ext f
  have hLf : L (fusionAnalysisCLM V v f) = f := by
    simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hL f
  have hRf : fusionSynthesisCLM W w (R f) = f := by
    simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hR f
  simp only [comp_apply, hLf, hRf, one_apply_eq_self]

end QDualEquivalences

/-! ### Subsection 6.2: Block-Diagonal `Q`-Duals and Semi-Normalized Weight Rescaling -/

section BlockDiagonalDuals

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Series characterization of block-diagonal `Q`-duality: for fusion frames `(V, v)` and `(W, w)`
and a uniformly bounded operator family `Q : I → (H →L[𝕜] H)`, `(W, w)` is a block-diagonal dual
fusion frame of `(V, v)` with respect to `blockDiagCLM Q hQ` if and only if
`∑' i, (v_i w_i) • π_{W_i} (Q_i (π_{V_i} f)) = f` unconditionally for every `f : H`. -/
theorem isBlockDiagDualFusionFrame_blockDiagCLM_iff
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (hV : IsFusionFrame V v) (hW : IsFusionFrame W w)
    (Q : I → (H →L[𝕜] H)) (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) :
    IsBlockDiagDualFusionFrame V v W w (blockDiagCLM Q hQ) ↔
      ∀ f : H, HasSum
        (fun i ↦ ((v i * w i : ℝ) : 𝕜) • (W i).starProjection (Q i ((V i).starProjection f)))
        f := by
  rw [isBlockDiagDualFusionFrame_iff, and_iff_right (isBlockDiagOp_blockDiagCLM Q hQ),
    isQDualFusionFrame_iff, and_iff_right hV, and_iff_right hW]
  have hseries : ∀ f : H, HasSum
      (fun i ↦ ((v i * w i : ℝ) : 𝕜) • (W i).starProjection (Q i ((V i).starProjection f)))
      (((fusionSynthesisCLM W w).comp ((blockDiagCLM Q hQ).comp (fusionAnalysisCLM V v))) f) := by
    intro f
    have hs := (isFusionSynthesisOp_iff.mp
      hW.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM)
      (blockDiagCLM Q hQ (fusionAnalysisCLM V v f))
    refine hs.congr_fun fun i ↦ ?_
    have hCV : (fusionAnalysisCLM V v f : I → H) i = (v i : 𝕜) • (V i).starProjection f :=
      isFusionAnalysisOp_iff.mp hV.isBesselFusionSeq.isFusionAnalysisOp_fusionAnalysisCLM f i
    rw [blockDiagCLM_apply, hCV, map_smul, map_smul, smul_smul, RCLike.ofReal_mul]
    congr 1
    ring
  refine ⟨fun h f ↦ ?_, fun h ↦ ?_⟩
  · have hf : ((fusionSynthesisCLM W w).comp
        ((blockDiagCLM Q hQ).comp (fusionAnalysisCLM V v))) f = f := by
      simpa only [one_apply_eq_self] using DFunLike.congr_fun h f
    simpa only [hf] using hseries f
  · ext f
    rw [one_apply_eq_self]
    exact (hseries f).unique (h f)

omit [CompleteSpace H] in
/-- Multiplying the weights of a fusion frame `(W, w)` by semi-normalized weights `(c_i)` preserves
the fusion frame property. -/
theorem IsFusionFrame.mul_semiNormalizedWeights
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w c : I → ℝ} {m M : ℝ}
    (hW : IsFusionFrame W w) (hc : IsSemiNormalizedWeights c m M) :
    IsFusionFrame W (fun i ↦ c i * w i) := by
  obtain ⟨A, B, hWb⟩ := isFusionFrame_iff.mp hW
  obtain ⟨hw, hG⟩ := isFusionFrameWithBounds_iff.mp hWb
  obtain ⟨hA, hAB, hfb⟩ := InnerProductSpace.isGFrameWithBounds_iff.mp hG
  obtain ⟨hm, hmM, hcmM⟩ := isSemiNormalizedWeights_iff.mp hc
  refine isFusionFrame_iff.mpr ⟨m ^ 2 * A, M ^ 2 * B, isFusionFrameWithBounds_iff.mpr
    ⟨fun i ↦ mul_pos (hm.trans_le (hcmM i).1) (hw i),
      InnerProductSpace.isGFrameWithBounds_iff.mpr ⟨by positivity, ?_, fun f ↦ ?_⟩⟩⟩
  · exact mul_le_mul (pow_le_pow_left₀ hm.le hmM 2) hAB hA.le (sq_nonneg M)
  · obtain ⟨hsum, hlow, hupp⟩ := hfb f
    have hnorm_eq (i : I) :
        ‖FusionFrame.fusionGFamily W (fun j ↦ c j * w j) i f‖ ^ 2 =
          c i ^ 2 * ‖FusionFrame.fusionGFamily W w i f‖ ^ 2 := by
      simp only [FusionFrame.fusionGFamily_apply, norm_smul, norm_mul, RCLike.norm_ofReal,
        RCLike.ofReal_mul, mul_pow, sq_abs]
      ring
    simp_rw [hnorm_eq]
    have hsum' : Summable (fun i ↦ c i ^ 2 * ‖FusionFrame.fusionGFamily W w i f‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun i ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hm.le.trans (hcmM i).1) (hcmM i).2 2) (sq_nonneg _))
        (hsum.mul_left (M ^ 2))
    refine ⟨hsum', ?_, ?_⟩
    · calc m ^ 2 * A * ‖f‖ ^ 2 = m ^ 2 * (A * ‖f‖ ^ 2) := by ring
        _ ≤ m ^ 2 * (∑' i, ‖FusionFrame.fusionGFamily W w i f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hlow (sq_nonneg m)
        _ = ∑' i, m ^ 2 * ‖FusionFrame.fusionGFamily W w i f‖ ^ 2 := tsum_mul_left.symm
        _ ≤ ∑' i, c i ^ 2 * ‖FusionFrame.fusionGFamily W w i f‖ ^ 2 :=
            (hsum.mul_left (m ^ 2)).tsum_le_tsum
              (fun i ↦ mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ hm.le (hcmM i).1 2) (sq_nonneg _)) hsum'
    · calc (∑' i, c i ^ 2 * ‖FusionFrame.fusionGFamily W w i f‖ ^ 2)
          ≤ ∑' i, M ^ 2 * ‖FusionFrame.fusionGFamily W w i f‖ ^ 2 :=
            hsum'.tsum_le_tsum
              (fun i ↦ mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (hm.le.trans (hcmM i).1) (hcmM i).2 2) (sq_nonneg _))
              (hsum.mul_left (M ^ 2))
        _ = M ^ 2 * (∑' i, ‖FusionFrame.fusionGFamily W w i f‖ ^ 2) := tsum_mul_left
        _ ≤ M ^ 2 * (B * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hupp (sq_nonneg M)
        _ = M ^ 2 * B * ‖f‖ ^ 2 := by ring

omit [CompleteSpace H] in
/-- Uniform operator-norm boundedness of `i ↦ (c_i⁻¹ : 𝕜) • Q_i` for semi-normalized `c`. -/
theorem bddAbove_norm_inv_smul_of_semiNormalizedWeights {c : I → ℝ} {m M : ℝ}
    (hc : IsSemiNormalizedWeights c m M) {Q : I → (H →L[𝕜] H)}
    (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) :
    BddAbove (Set.range fun i ↦ ‖(((c i)⁻¹ : ℝ) : 𝕜) • Q i‖) := by
  obtain ⟨hm, _, hcmM⟩ := isSemiNormalizedWeights_iff.mp hc
  obtain ⟨C, hC⟩ := hQ
  refine ⟨m⁻¹ * max C 0, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  have hci : 0 < c i := hm.trans_le (hcmM i).1
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hci)]
  exact mul_le_mul (inv_anti₀ hm (hcmM i).1)
    ((hC ⟨i, rfl⟩).trans (le_max_left C 0)) (norm_nonneg _) (inv_nonneg.mpr hm.le)

/-- Semi-normalized weight rescaling invariance for block-diagonal dual fusion frames: `(W, w)` is
a `blockDiagCLM Q hQ`-dual of `(V, v)` iff `(W, c * w)` is a `blockDiagCLM (c⁻¹ • Q) ...`-dual of
`(V, v)`, and both yield the identical termwise reconstruction series. -/
theorem isBlockDiagDualFusionFrame_mul_weights_iff
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w c : I → ℝ} {m M : ℝ}
    (hV : IsFusionFrame V v) (hW : IsFusionFrame W w) (hc : IsSemiNormalizedWeights c m M)
    (Q : I → (H →L[𝕜] H)) (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) :
    IsBlockDiagDualFusionFrame V v W w (blockDiagCLM Q hQ) ↔
      IsBlockDiagDualFusionFrame V v W (fun i ↦ c i * w i)
        (blockDiagCLM (fun i ↦ (((c i)⁻¹ : ℝ) : 𝕜) • Q i)
          (bddAbove_norm_inv_smul_of_semiNormalizedWeights hc hQ)) := by
  have hWc : IsFusionFrame W (fun i ↦ c i * w i) := hW.mul_semiNormalizedWeights hc
  rw [isBlockDiagDualFusionFrame_blockDiagCLM_iff hV hW Q hQ,
    isBlockDiagDualFusionFrame_blockDiagCLM_iff hV hWc _
      (bddAbove_norm_inv_smul_of_semiNormalizedWeights hc hQ)]
  obtain ⟨hm, _, hcmM⟩ := isSemiNormalizedWeights_iff.mp hc
  refine forall_congr' fun f ↦ ?_
  have hterm :
      (fun i ↦ ((v i * (c i * w i) : ℝ) : 𝕜) •
        (W i).starProjection (((((c i)⁻¹ : ℝ) : 𝕜) • Q i) ((V i).starProjection f))) =
      (fun i ↦ ((v i * w i : ℝ) : 𝕜) •
        (W i).starProjection (Q i ((V i).starProjection f))) := by
    funext i
    have hci : c i ≠ 0 := (hm.trans_le (hcmM i).1).ne'
    rw [smul_apply, map_smul, smul_smul, ← RCLike.ofReal_mul]
    congr 1
    exact congrArg (algebraMap ℝ 𝕜) (by field_simp [hci])
  exact Iff.of_eq (congrArg (fun g ↦ HasSum g f) hterm.symm)

end BlockDiagonalDuals

/-! ### Subsection 6.3: Local-to-Global Operator Identities for Bessel Fusion Systems -/

section SigmaLpEquiv

variable (𝕜 : Type*) [RCLike 𝕜] {I : Type*} {J : I → Type*}

private lemma memℓp_two_iff_summable_sq {α : Type*} (E : α → Type*)
    [∀ a, NormedAddCommGroup (E a)] {f : ∀ a, E a} :
    Memℓp f 2 ↔ Summable (fun a ↦ ‖f a‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  rw [memℓp_gen_iff (by rw [h2]; positivity)]
  simp only [h2, Real.rpow_two]

/-- Fiberwise `ℓ²`-membership for a sequence in `ℓ²(Σ i, J i; 𝕜)`. -/
theorem memℓp_fiber_of_sigma (c : lp (fun _ : Σ i, J i ↦ 𝕜) 2) (i : I) :
    Memℓp (fun j : J i ↦ (c : (Σ k, J k) → 𝕜) ⟨i, j⟩) 2 :=
  (memℓp_two_iff_summable_sq (fun _ : J i ↦ 𝕜)).mpr <|
    ((memℓp_two_iff_summable_sq (fun _ : Σ k, J k ↦ 𝕜)).mp c.2).comp_injective
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2

/-- Outer `ℓ²`-membership of the fiber family associated to `c : ℓ²(Σ i, J i; 𝕜)`. -/
theorem memℓp_outer_of_sigma (c : lp (fun _ : Σ i, J i ↦ 𝕜) 2) :
    Memℓp (fun i : I ↦ (⟨fun j ↦ c ⟨i, j⟩, memℓp_fiber_of_sigma 𝕜 c i⟩ :
      lp (fun _ : J i ↦ 𝕜) 2)) 2 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hs := (memℓp_two_iff_summable_sq (fun _ : Σ k, J k ↦ 𝕜)).mp c.2
  rw [summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)] at hs
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine (memℓp_two_iff_summable_sq (fun i : I ↦ lp (fun _ : J i ↦ 𝕜) 2)).mpr
    (hs.2.congr fun i ↦ ?_)
  let di : lp (fun _ : J i ↦ 𝕜) 2 := ⟨fun j ↦ c ⟨i, j⟩, memℓp_fiber_of_sigma 𝕜 c i⟩
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) di
  rw [h2, Real.rpow_two] at hn
  have hdi : (fun j : J i ↦ ‖(di : J i → 𝕜) j‖ ^ (2 : ℝ)) = fun j ↦ ‖c ⟨i, j⟩‖ ^ 2 :=
    funext fun j ↦ by change ‖c ⟨i, j⟩‖ ^ (2 : ℝ) = ‖c ⟨i, j⟩‖ ^ 2; rw [Real.rpow_two]
  rw [hdi] at hn
  exact hn.symm

/-- Flattened `ℓ²(Σ i, J i; 𝕜)`-membership from a nested element of `⨁_i ℓ²(J i; 𝕜)`. -/
theorem memℓp_sigma_of_nested (d : lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2) :
    Memℓp (fun p : Σ i, J i ↦ (d p.1 : J p.1 → 𝕜) p.2) 2 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hs_out := (memℓp_two_iff_summable_sq (fun i : I ↦ lp (fun _ : J i ↦ 𝕜) 2)).mp d.2
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine (memℓp_two_iff_summable_sq (fun _ : Σ i, J i ↦ 𝕜)).mpr ?_
  rw [summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)]
  refine ⟨fun i ↦ (memℓp_two_iff_summable_sq (fun _ : J i ↦ 𝕜)).mp (d i).2,
    hs_out.congr fun i ↦ ?_⟩
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (d i)
  rw [h2, Real.rpow_two] at hn
  have hdi : (fun j : J i ↦ ‖((d i : lp (fun _ : J i ↦ 𝕜) 2) : J i → 𝕜) j‖ ^ (2 : ℝ)) =
      fun j ↦ ‖(d i : J i → 𝕜) j‖ ^ 2 := funext fun _ ↦ Real.rpow_two _
  rwa [hdi] at hn

/-- Canonical linear isometric equivalence between `ℓ²(Σ i, J i; 𝕜)` and the Hilbert direct sum
`⨁_{i ∈ I} ℓ²(J i; 𝕜)`. -/
@[expose]
def sigmaLpEquiv :
    lp (fun _ : Σ i, J i ↦ 𝕜) 2 ≃ₗᵢ[𝕜] lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2 where
  toFun c := ⟨fun i ↦ ⟨fun j ↦ c ⟨i, j⟩, memℓp_fiber_of_sigma 𝕜 c i⟩, memℓp_outer_of_sigma 𝕜 c⟩
  invFun d := ⟨fun p ↦ d p.1 p.2, memℓp_sigma_of_nested 𝕜 d⟩
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  left_inv c := by ext ⟨i, j⟩; rfl
  right_inv d := by ext i j; rfl
  norm_map' c := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    let d : lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2 :=
      ⟨fun i ↦ ⟨fun j ↦ c ⟨i, j⟩, memℓp_fiber_of_sigma 𝕜 c i⟩, memℓp_outer_of_sigma 𝕜 c⟩
    change ‖d‖ = ‖c‖
    have hc := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
    have hd := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) d
    rw [h2] at hc hd
    simp only [Real.rpow_two] at hc hd
    have hs := (memℓp_two_iff_summable_sq (fun _ : Σ i, J i ↦ 𝕜)).mp c.2
    have hfib : ∀ i : I, HasSum (fun j : J i ↦ ‖c ⟨i, j⟩‖ ^ 2) (‖d i‖ ^ 2) := fun i ↦ by
      have hdi := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (d i)
      rw [h2] at hdi
      simp only [Real.rpow_two] at hdi
      exact hdi ▸ ((memℓp_two_iff_summable_sq (fun _ : J i ↦ 𝕜)).mp (d i).2).hasSum
    have htot : HasSum (fun i : I ↦ ‖d i‖ ^ 2) (‖c‖ ^ 2) := (hc ▸ hs.hasSum).sigma hfib
    have hsq : ‖d‖ ^ 2 = ‖c‖ ^ 2 := by rw [hd, htot.tsum_eq]
    nlinarith [norm_nonneg d, norm_nonneg c]

/-- Coordinate evaluation of `sigmaLpEquiv`. -/
@[simp]
theorem sigmaLpEquiv_apply (c : lp (fun _ : Σ i, J i ↦ 𝕜) 2) (i : I) (j : J i) :
    sigmaLpEquiv 𝕜 c i j = c ⟨i, j⟩ := by rfl

/-- Coordinate evaluation of `(sigmaLpEquiv 𝕜).symm`. -/
@[simp]
theorem sigmaLpEquiv_symm_apply (d : lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2) (p : Σ i, J i) :
    (sigmaLpEquiv 𝕜).symm d p = d p.1 p.2 := by rfl

end SigmaLpEquiv

section DualFusionFrameSystemsOpsMore

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma completeSpace_of_hasOrthogonalProjection_dual' (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] : CompleteSpace ↥U := by
  have hcl : IsClosed (U : Set H) := by
    rw [← U.range_starProjection]
    exact U.isIdempotentElem_starProjection.isClosed_range
  exact hcl.completeSpace_coe

omit [CompleteSpace H] in
private lemma opNorm_starProjection_le_one' (U : Submodule 𝕜 H) [U.HasOrthogonalProjection] :
    ‖U.starProjection‖ ≤ 1 :=
  U.starProjection.opNorm_le_bound zero_le_one fun x ↦ by
    simpa only [one_mul] using U.norm_starProjection_apply_le x

/-- Ambient mixed local frame operator `D_{ψ^{(i)}} ∘ C_{φ^{(i)}} : H →L[𝕜] H` sending `x : H` to
`∑' j, ⟪(φ i j : H), x⟫_𝕜 • (ψ i j : H)`. -/
@[expose]
def localMixedOp {J : I → Type*}
    {V : I → Submodule 𝕜 H} {W : I → Submodule 𝕜 H}
    (φ : ∀ i, J i → ↥(V i)) (ψ : ∀ i, J i → ↥(W i)) (i : I) : H →L[𝕜] H :=
  InnerProductSpace.gMixedFrameCLM
    (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (ψ i j : H)))
    (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (φ i j : H)))

/-- Definitional equation for `localMixedOp`. -/
theorem localMixedOp_def {J : I → Type*}
    {V : I → Submodule 𝕜 H} {W : I → Submodule 𝕜 H}
    (φ : ∀ i, J i → ↥(V i)) (ψ : ∀ i, J i → ↥(W i)) (i : I) :
    localMixedOp φ ψ i =
      InnerProductSpace.gMixedFrameCLM
        (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (ψ i j : H)))
        (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (φ i j : H))) := by rfl

omit [CompleteSpace H] in
/-- Embedding a `B`-Bessel family in an orthogonally complementable subspace `U` into `H` yields a
`B`-Bessel family in `H`. -/
theorem isBesselFamily_coe_of_subspace {ι : Type*} {U : Submodule 𝕜 H}
    [U.HasOrthogonalProjection] {φ : ι → ↥U} {B : ℝ}
    (hφ : InnerProductSpace.IsBesselFamily 𝕜 φ B) :
    InnerProductSpace.IsBesselFamily 𝕜 (fun j ↦ (φ j : H)) B := by
  rw [InnerProductSpace.isBesselFamily_iff] at hφ ⊢
  refine ⟨hφ.1, fun x ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hφ.2 (U.orthogonalProjectionOnto x)
  have heq : (fun j ↦ ‖⟪(φ j : H), x⟫_𝕜‖ ^ 2) =
      fun j ↦ ‖⟪φ j, U.orthogonalProjectionOnto x⟫_𝕜‖ ^ 2 := by
    funext j
    rw [U.inner_orthogonalProjectionOnto_eq_of_mem_left (φ j) x]
  rw [heq]
  refine ⟨hsum, hle.trans ?_⟩
  have hnorm : ‖U.orthogonalProjectionOnto x‖ ≤ ‖x‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
    exact U.norm_starProjection_apply_le x
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hφ.1

/-- Unconditional series expansion of `localMixedOp φ ψ i x` for Bessel families `φ i` and `ψ i`. -/
theorem hasSum_localMixedOp {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {φ : ∀ i, J i → ↥(V i)} {ψ : ∀ i, J i → ↥(W i)} {B₁ B₂ : ℝ} (i : I)
    (hφ : InnerProductSpace.IsBesselFamily 𝕜 (φ i) B₁)
    (hψ : InnerProductSpace.IsBesselFamily 𝕜 (ψ i) B₂) (x : H) :
    HasSum (fun j : J i ↦ ⟪(φ i j : H), x⟫_𝕜 • (ψ i j : H)) (localMixedOp φ ψ i x) := by
  have hgφ : InnerProductSpace.IsGBessel
      (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (φ i j : H))) :=
    (InnerProductSpace.isGBesselWithBound_scalarGFamily_iff.mpr
      (isBesselFamily_coe_of_subspace hφ)).isGBessel
  have hgψ : InnerProductSpace.IsGBessel
      (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (ψ i j : H))) :=
    (InnerProductSpace.isGBesselWithBound_scalarGFamily_iff.mpr
      (isBesselFamily_coe_of_subspace hψ)).isGBessel
  have hs := InnerProductSpace.hasSum_gMixedFrameCLM hgψ hgφ x
  simpa only [localMixedOp_def, InnerProductSpace.scalarGFamily_apply,
    InnerProductSpace.adjoint_scalarGFamily_apply] using hs

/-- Every output of `localMixedOp φ ψ i` lies in `W i`. -/
theorem localMixedOp_apply_mem {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {φ : ∀ i, J i → ↥(V i)} {ψ : ∀ i, J i → ↥(W i)} {B₁ B₂ : ℝ} (i : I)
    (hφ : InnerProductSpace.IsBesselFamily 𝕜 (φ i) B₁)
    (hψ : InnerProductSpace.IsBesselFamily 𝕜 (ψ i) B₂) (x : H) :
    localMixedOp φ ψ i x ∈ W i := by
  have hcl : IsClosed (W i : Set H) := by
    rw [← (W i).range_starProjection]
    exact (W i).isIdempotentElem_starProjection.isClosed_range
  exact hcl.mem_of_tendsto (hasSum_localMixedOp i hφ hψ x)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem (W i) fun j _ ↦
      Submodule.smul_mem (W i) _ (ψ i j).2)

/-- Uniform operator-norm bound on `localMixedOp φ ψ` from uniform local Bessel bounds. -/
theorem bddAbove_norm_localMixedOp {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {φ : ∀ i, J i → ↥(V i)} {ψ : ∀ i, J i → ↥(W i)} {B₁ B₂ : ℝ}
    (hφ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) B₁)
    (hψ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (ψ i) B₂) :
    BddAbove (Set.range fun i ↦ ‖localMixedOp φ ψ i‖) := by
  refine ⟨Real.sqrt (B₂ * B₁), ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [localMixedOp_def]
  exact InnerProductSpace.opNorm_gMixedFrameCLM_le
    (InnerProductSpace.isGBesselWithBound_scalarGFamily_iff.mpr
      (isBesselFamily_coe_of_subspace (hψ i)))
    (InnerProductSpace.isGBesselWithBound_scalarGFamily_iff.mpr
      (isBesselFamily_coe_of_subspace (hφ i)))

/-- Block-diagonal operator `⨁_{i ∈ I} D_{ψ^{(i)}} C_{φ^{(i)}}` on `AmbientDirectSum H I`. -/
@[expose]
def localMixedBlockCLM {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {φ : ∀ i, J i → ↥(V i)} {ψ : ∀ i, J i → ↥(W i)} {B₁ B₂ : ℝ}
    (hφ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) B₁)
    (hψ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (ψ i) B₂) :
    AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I :=
  blockDiagCLM (localMixedOp φ ψ) (bddAbove_norm_localMixedOp hφ hψ)

/-- Coordinate evaluation of `localMixedBlockCLM`. -/
@[simp]
theorem localMixedBlockCLM_apply {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {φ : ∀ i, J i → ↥(V i)} {ψ : ∀ i, J i → ↥(W i)} {B₁ B₂ : ℝ}
    (hφ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) B₁)
    (hψ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (ψ i) B₂)
    (f : AmbientDirectSum H I) (i : I) :
    (localMixedBlockCLM hφ hψ f : I → H) i = localMixedOp φ ψ i ((f : I → H) i) :=
  blockDiagCLM_apply (V := fun _ : I ↦ H) (localMixedOp φ ψ)
    (bddAbove_norm_localMixedOp hφ hψ) f i

/-- Block-diagonal local synthesis operator `⨁_{i ∈ I} D_{φ^{(i)}}` mapping
`⨁_{i ∈ I} ℓ²(J i; 𝕜)` into `AmbientDirectSum H I` with operator norm at most `√B`. -/
@[expose]
def blockLocalSynthesisCLM {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {φ : ∀ i, J i → ↥(V i)} {B : ℝ}
    (hφ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) B) :
    lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2 →L[𝕜] AmbientDirectSum H I :=
  blockDiagCLM (fun i ↦ (isBesselFamily_coe_of_subspace (hφ i)).synthesisCLM)
    ⟨max (Real.sqrt B) 0, by
      rintro _ ⟨i, rfl⟩
      exact (isBesselFamily_coe_of_subspace (hφ i)).norm_synthesisCLM_le.trans (le_max_left _ _)⟩

omit [CompleteSpace H] in
/-- Block-diagonal local analysis operator `⨁_{i ∈ I} C_{φ^{(i)}}` mapping `AmbientDirectSum H I`
into `⨁_{i ∈ I} ℓ²(J i; 𝕜)`. -/
@[expose]
def blockLocalAnalysisCLM {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {φ : ∀ i, J i → ↥(V i)} {B : ℝ}
    (hφ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) B) :
    AmbientDirectSum H I →L[𝕜] lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2 :=
  blockDiagCLM (fun i ↦ (isBesselFamily_coe_of_subspace (hφ i)).analysisCLM)
    ⟨max (Real.sqrt B) 0, by
      rintro _ ⟨i, rfl⟩
      exact (isBesselFamily_coe_of_subspace (hφ i)).norm_analysisCLM_le.trans (le_max_left _ _)⟩

/-- Local reconstruction operator identity: if `(φ i, φd i)` is a dual frame pair for `V i`, then
`localMixedOp φd φ i = (V i).starProjection`. -/
theorem localMixedOp_eq_starProjection_of_dual {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {φ φd : ∀ i, J i → ↥(V i)} (i : I)
    (hdual : InnerProductSpace.IsDualFramePair 𝕜 (φ i) (φd i)) :
    localMixedOp φd φ i = (V i).starProjection := by
  have : CompleteSpace ↥(V i) := completeSpace_of_hasOrthogonalProjection_dual' (V i)
  obtain ⟨_, B₁, hφ_fr⟩ := hdual.exists_isHilbertFrame_left
  obtain ⟨_, B₂, hφd_fr⟩ := hdual.exists_isHilbertFrame_right
  ext x
  have hs_amb := hasSum_localMixedOp i hφd_fr.isBesselFamily hφ_fr.isBesselFamily x
  have hs_sub := ((V i).subtypeL).hasSum (hdual.symm.hasSum ((V i).orthogonalProjectionOnto x))
  rw [Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply] at hs_sub
  have hs_sub' : HasSum (fun j : J i ↦ ⟪(φd i j : H), x⟫_𝕜 • (φ i j : H))
      ((V i).starProjection x) := by
    refine hs_sub.congr_fun fun j ↦ ?_
    rw [Submodule.subtypeL_apply, Submodule.coe_smul,
      (V i).inner_orthogonalProjectionOnto_eq_of_mem_left (φd i j) x]
  exact hs_amb.unique hs_sub'

/-- Block-diagonal local reconstruction identity `⨁_i D_{φ^{(i)}} C_{φd^{(i)}} = ⨁_i π_{V_i}`
under uniform Bessel bounds on `φ` and `φd`. -/
theorem localMixedBlockCLM_eq_starProjection_of_dual {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {φ φd : ∀ i, J i → ↥(V i)} {B₁ B₂ : ℝ}
    (hφ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) B₁)
    (hφd : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φd i) B₂)
    (hdual : ∀ i, InnerProductSpace.IsDualFramePair 𝕜 (φ i) (φd i)) :
    localMixedBlockCLM hφd hφ =
      blockDiagCLM (fun i ↦ (V i).starProjection)
        ⟨1, by rintro _ ⟨i, rfl⟩; exact opNorm_starProjection_le_one' (V i)⟩ :=
  blockDiagCLM_congr (funext fun i ↦ localMixedOp_eq_starProjection_of_dual i (hdual i)) _ _

omit [CompleteSpace H] in
/-- Analysis operator factorization `C_{vφ} = sigmaLpEquiv⁻¹ ∘ (⨁_i C_{φ^{(i)}}) ∘ C_V` for a
Bessel fusion system. -/
theorem global_analysisCLM_eq_blockLocal_comp_fusion {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {φ : ∀ i, J i → ↥(V i)} {B Bg : ℝ}
    (hV : IsBesselFusionSeq V v)
    (hφ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) B)
    (hvφ : InnerProductSpace.IsBesselFamily 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) Bg) :
    hvφ.analysisCLM =
      (sigmaLpEquiv 𝕜).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((blockLocalAnalysisCLM hφ).comp (fusionAnalysisCLM V v)) := by
  ext f ⟨i, j⟩
  have hCV : (fusionAnalysisCLM V v f : I → H) i = (v i : 𝕜) • (V i).starProjection f :=
    isFusionAnalysisOp_iff.mp hV.isFusionAnalysisOp_fusionAnalysisCLM f i
  have hproj : ⟪(φ i j : H), (V i).starProjection f⟫_𝕜 = ⟪(φ i j : H), f⟫_𝕜 := by
    calc ⟪(φ i j : H), (V i).starProjection f⟫_𝕜
        = ⟪(V i).starProjection (φ i j : H), f⟫_𝕜 :=
          ((V i).starProjection_isSymmetric (φ i j : H) f).symm
      _ = ⟪(φ i j : H), f⟫_𝕜 := by rw [(V i).starProjection_eq_self_iff.mpr (φ i j).2]
  rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply, comp_apply, comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    sigmaLpEquiv_symm_apply, blockLocalAnalysisCLM]
  have hblk :
      (blockDiagCLM (fun i ↦ (isBesselFamily_coe_of_subspace (hφ i)).analysisCLM)
        ⟨max (Real.sqrt B) 0, by
          rintro _ ⟨i, rfl⟩
          exact (isBesselFamily_coe_of_subspace (hφ i)).norm_analysisCLM_le.trans
            (le_max_left _ _)⟩
        (fusionAnalysisCLM V v f)) i =
      (isBesselFamily_coe_of_subspace (hφ i)).analysisCLM
        ((fusionAnalysisCLM V v f : I → H) i) :=
    blockDiagCLM_apply (V := fun _ : I ↦ H) _ _ (fusionAnalysisCLM V v f) i
  rw [hblk, InnerProductSpace.IsBesselFamily.analysisCLM_apply, hCV, inner_smul_left,
    inner_smul_right, RCLike.conj_ofReal, hproj]

/-- Adjoint of `blockLocalSynthesisCLM` is `blockLocalAnalysisCLM`. -/
theorem adjoint_blockLocalSynthesisCLM {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {φ : ∀ i, J i → ↥(V i)} {B : ℝ}
    (hφ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) B) :
    (blockLocalSynthesisCLM hφ).adjoint = blockLocalAnalysisCLM hφ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h1 := adjoint_blockDiagCLM
    (V := fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) (W := fun _ : I ↦ H)
    (fun i ↦ (isBesselFamily_coe_of_subspace (hφ i)).synthesisCLM)
    ⟨max (Real.sqrt B) 0, by
      rintro _ ⟨i, rfl⟩
      exact (isBesselFamily_coe_of_subspace (hφ i)).norm_synthesisCLM_le.trans (le_max_left _ _)⟩
  rw [blockLocalSynthesisCLM, h1, blockLocalAnalysisCLM]
  exact blockDiagCLM_congr
    (funext fun i ↦ (isBesselFamily_coe_of_subspace (hφ i)).adjoint_synthesisCLM) _ _

/-- Synthesis operator factorization `D_{vφ} = D_V ∘ (⨁_i D_{φ^{(i)}}) ∘ sigmaLpEquiv` for a
Bessel fusion system. -/
theorem global_synthesisCLM_eq_fusion_comp_blockLocal {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {φ : ∀ i, J i → ↥(V i)} {B Bg : ℝ}
    (hV : IsBesselFusionSeq V v)
    (hφ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) B)
    (hvφ : InnerProductSpace.IsBesselFamily 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) Bg) :
    hvφ.synthesisCLM =
      (fusionSynthesisCLM V v).comp
        ((blockLocalSynthesisCLM hφ).comp
          (sigmaLpEquiv 𝕜).toLinearIsometry.toContinuousLinearMap) := by
  have hana := global_analysisCLM_eq_blockLocal_comp_fusion hV hφ hvφ
  ext c
  refine ext_inner_right 𝕜 fun g ↦ ?_
  calc ⟪hvφ.synthesisCLM c, g⟫_𝕜
      = ⟪c, hvφ.synthesisCLM.adjoint g⟫_𝕜 :=
        (ContinuousLinearMap.adjoint_inner_right hvφ.synthesisCLM c g).symm
    _ = ⟪c, hvφ.analysisCLM g⟫_𝕜 := by rw [hvφ.adjoint_synthesisCLM]
    _ = ⟪c, (sigmaLpEquiv 𝕜).symm
          (blockLocalAnalysisCLM hφ (fusionAnalysisCLM V v g))⟫_𝕜 := by
        rw [hana]; rfl
    _ = ⟪sigmaLpEquiv 𝕜 c,
          blockLocalAnalysisCLM hφ (fusionAnalysisCLM V v g)⟫_𝕜 := by
        rw [← (sigmaLpEquiv 𝕜).inner_map_map c, (sigmaLpEquiv 𝕜).apply_symm_apply]
    _ = ⟪blockLocalSynthesisCLM hφ (sigmaLpEquiv 𝕜 c), fusionAnalysisCLM V v g⟫_𝕜 := by
        rw [← adjoint_blockLocalSynthesisCLM hφ, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪((fusionSynthesisCLM V v).comp
          ((blockLocalSynthesisCLM hφ).comp
            (sigmaLpEquiv 𝕜).toLinearIsometry.toContinuousLinearMap)) c, g⟫_𝕜 := by
        rw [← adjoint_fusionSynthesisCLM V v, ContinuousLinearMap.adjoint_inner_right]
        rfl

/-- Composition of `blockLocalSynthesisCLM hψ` with `blockLocalAnalysisCLM hφ` equals
`localMixedBlockCLM hφ hψ`. -/
theorem blockLocalSynthesis_comp_blockLocalAnalysis {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {φ : ∀ i, J i → ↥(V i)} {ψ : ∀ i, J i → ↥(W i)} {B₁ B₂ : ℝ}
    (hφ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) B₁)
    (hψ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (ψ i) B₂) :
    (blockLocalSynthesisCLM hψ).comp (blockLocalAnalysisCLM hφ) = localMixedBlockCLM hφ hψ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  ext f i
  rw [comp_apply, localMixedBlockCLM_apply]
  have hbdd_ψ : BddAbove (Set.range fun j ↦
      ‖(isBesselFamily_coe_of_subspace (hψ j)).synthesisCLM‖) :=
    ⟨max (Real.sqrt B₂) 0, by
      rintro _ ⟨j, rfl⟩
      exact (isBesselFamily_coe_of_subspace (hψ j)).norm_synthesisCLM_le.trans (le_max_left _ _)⟩
  have hbdd_φ : BddAbove (Set.range fun j ↦
      ‖(isBesselFamily_coe_of_subspace (hφ j)).analysisCLM‖) :=
    ⟨max (Real.sqrt B₁) 0, by
      rintro _ ⟨j, rfl⟩
      exact (isBesselFamily_coe_of_subspace (hφ j)).norm_analysisCLM_le.trans (le_max_left _ _)⟩
  have h1 := blockDiagCLM_apply (V := fun j ↦ lp (fun _ : J j ↦ 𝕜) 2) (W := fun _ : I ↦ H)
    (fun j ↦ (isBesselFamily_coe_of_subspace (hψ j)).synthesisCLM) hbdd_ψ
    (blockLocalAnalysisCLM hφ f) i
  have h2 := blockDiagCLM_apply (V := fun _ : I ↦ H)
    (W := fun j ↦ lp (fun _ : J j ↦ 𝕜) 2)
    (fun j ↦ (isBesselFamily_coe_of_subspace (hφ j)).analysisCLM) hbdd_φ f i
  rw [blockLocalSynthesisCLM, h1, blockLocalAnalysisCLM, h2]
  have hs1 := (isBesselFamily_coe_of_subspace (hψ i)).hasSum_synthesisCLM
    ((isBesselFamily_coe_of_subspace (hφ i)).analysisCLM ((f : I → H) i))
  simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs1
  exact hs1.unique (hasSum_localMixedOp i (hφ i) (hψ i) ((f : I → H) i))

/-- Fusion synthesis reconstruction from the global synthesis operator and local dual analysis
operators: `D_V = D_{vφ} ∘ sigmaLpEquiv⁻¹ ∘ (⨁_i C_{φd^{(i)}})`. -/
theorem fusionSynthesisCLM_eq_global_comp_blockLocal {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {φ φd : ∀ i, J i → ↥(V i)} {B₁ B₂ Bg : ℝ}
    (hV : IsBesselFusionSeq V v)
    (hφ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) B₁)
    (hφd : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φd i) B₂)
    (hdual : ∀ i, InnerProductSpace.IsDualFramePair 𝕜 (φ i) (φd i))
    (hvφ : InnerProductSpace.IsBesselFamily 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) Bg) :
    fusionSynthesisCLM V v =
      hvφ.synthesisCLM.comp
        ((sigmaLpEquiv 𝕜).symm.toLinearIsometry.toContinuousLinearMap.comp
          (blockLocalAnalysisCLM hφd)) := by
  rw [global_synthesisCLM_eq_fusion_comp_blockLocal hV hφ hvφ]
  ext f
  have hid : sigmaLpEquiv 𝕜 ((sigmaLpEquiv 𝕜).symm (blockLocalAnalysisCLM hφd f)) =
      blockLocalAnalysisCLM hφd f := (sigmaLpEquiv 𝕜).apply_symm_apply _
  have hcomp : blockLocalSynthesisCLM hφ (blockLocalAnalysisCLM hφd f) =
      localMixedBlockCLM hφd hφ f :=
    DFunLike.congr_fun (blockLocalSynthesis_comp_blockLocalAnalysis hφd hφ) f
  simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, hid, hcomp,
    localMixedBlockCLM_eq_starProjection_of_dual hφ hφd hdual]
  have hs1 := (isFusionSynthesisOp_iff.mp hV.isFusionSynthesisOp_fusionSynthesisCLM) f
  have hs2 := (isFusionSynthesisOp_iff.mp hV.isFusionSynthesisOp_fusionSynthesisCLM)
    (blockDiagCLM (fun i ↦ (V i).starProjection)
      ⟨1, by rintro _ ⟨i, rfl⟩; exact opNorm_starProjection_le_one' (V i)⟩ f)
  refine hs1.unique (hs2.congr_fun fun i ↦ ?_)
  have hbi :
      (blockDiagCLM (fun j ↦ (V j).starProjection)
        ⟨1, by rintro _ ⟨j, rfl⟩; exact opNorm_starProjection_le_one' (V j)⟩ f : I → H) i =
      (V i).starProjection ((f : I → H) i) :=
    blockDiagCLM_apply (V := fun _ : I ↦ H) _ _ f i
  rw [hbi, (V i).starProjection_eq_self_iff.mpr ((V i).starProjection_apply_mem _)]

/-- Fusion analysis reconstruction from local dual synthesis operators and the global analysis
operator: `C_V = (⨁_i D_{φd^{(i)}}) ∘ sigmaLpEquiv ∘ C_{vφ}`. -/
theorem fusionAnalysisCLM_eq_blockLocal_comp_global {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {φ φd : ∀ i, J i → ↥(V i)} {B₁ B₂ Bg : ℝ}
    (hV : IsBesselFusionSeq V v)
    (hφ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) B₁)
    (hφd : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φd i) B₂)
    (hdual : ∀ i, InnerProductSpace.IsDualFramePair 𝕜 (φ i) (φd i))
    (hvφ : InnerProductSpace.IsBesselFamily 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) Bg) :
    fusionAnalysisCLM V v =
      (blockLocalSynthesisCLM hφd).comp
        ((sigmaLpEquiv 𝕜).toLinearIsometry.toContinuousLinearMap.comp hvφ.analysisCLM) := by
  classical
  have hsyn := fusionSynthesisCLM_eq_global_comp_blockLocal hV hφ hφd hdual hvφ
  ext g i
  refine ext_inner_left 𝕜 fun y ↦ ?_
  calc ⟪y, (fusionAnalysisCLM V v g : I → H) i⟫_𝕜
      = ⟪coordAdjointCLM 𝕜 (fun _ : I ↦ H) i y, fusionAnalysisCLM V v g⟫_𝕜 := by
        rw [coordAdjointCLM_eq_single, lp.inner_single_left]
    _ = ⟪fusionSynthesisCLM V v (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i y), g⟫_𝕜 := by
        rw [← adjoint_fusionSynthesisCLM V v, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪(sigmaLpEquiv 𝕜).symm
          (blockLocalAnalysisCLM hφd (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i y)),
          hvφ.analysisCLM g⟫_𝕜 := by
        rw [hsyn, comp_apply, comp_apply, ← hvφ.adjoint_synthesisCLM,
          ContinuousLinearMap.adjoint_inner_right]
        rfl
    _ = ⟪blockLocalAnalysisCLM hφd (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i y),
          sigmaLpEquiv 𝕜 (hvφ.analysisCLM g)⟫_𝕜 := by
        rw [← (sigmaLpEquiv 𝕜).inner_map_map, (sigmaLpEquiv 𝕜).apply_symm_apply]
    _ = ⟪coordAdjointCLM 𝕜 (fun _ : I ↦ H) i y,
          blockLocalSynthesisCLM hφd (sigmaLpEquiv 𝕜 (hvφ.analysisCLM g))⟫_𝕜 := by
        rw [← adjoint_blockLocalSynthesisCLM hφd, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪y, (((blockLocalSynthesisCLM hφd).comp
          ((sigmaLpEquiv 𝕜).toLinearIsometry.toContinuousLinearMap.comp hvφ.analysisCLM)) g :
            I → H) i⟫_𝕜 := by
        rw [coordAdjointCLM_eq_single, lp.inner_single_left]
        rfl

/-- Global-to-fusion mixed synthesis-analysis identity
`D_{wψ} ∘ C_{vφ} = D_W ∘ (⨁_i D_{ψ^{(i)}} C_{φ^{(i)}}) ∘ C_V` for Bessel fusion systems. -/
theorem global_synthesis_comp_analysis_eq_fusion_mixed {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {φ : ∀ i, J i → ↥(V i)}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {ψ : ∀ i, J i → ↥(W i)} {B₁ B₂ Bg₁ Bg₂ : ℝ}
    (hV : IsBesselFusionSeq V v) (hW : IsBesselFusionSeq W w)
    (hφ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) B₁)
    (hψ : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (ψ i) B₂)
    (hvφ : InnerProductSpace.IsBesselFamily 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) Bg₁)
    (hwψ : InnerProductSpace.IsBesselFamily 𝕜
      (fun p : Σ i, J i ↦ (w p.1 : 𝕜) • (ψ p.1 p.2 : H)) Bg₂) :
    hwψ.synthesisCLM.comp hvφ.analysisCLM =
      (fusionSynthesisCLM W w).comp ((localMixedBlockCLM hφ hψ).comp (fusionAnalysisCLM V v)) := by
  rw [global_synthesisCLM_eq_fusion_comp_blockLocal hW hψ hwψ,
    global_analysisCLM_eq_blockLocal_comp_fusion hV hφ hvφ]
  ext f
  have hid : sigmaLpEquiv 𝕜 ((sigmaLpEquiv 𝕜).symm
      (blockLocalAnalysisCLM hφ (fusionAnalysisCLM V v f))) =
      blockLocalAnalysisCLM hφ (fusionAnalysisCLM V v f) :=
    (sigmaLpEquiv 𝕜).apply_symm_apply _
  have hcomp : blockLocalSynthesisCLM hψ (blockLocalAnalysisCLM hφ (fusionAnalysisCLM V v f)) =
      localMixedBlockCLM hφ hψ (fusionAnalysisCLM V v f) :=
    DFunLike.congr_fun (blockLocalSynthesis_comp_blockLocalAnalysis hφ hψ) _
  simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, hid, hcomp]

end DualFusionFrameSystemsOpsMore

/-! ### Subsection 6.4: Closed-Range Operator Factorization and Dual Fusion Frame Systems -/

section ClosedRangeFactorization

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma starProjection_orthogonal_eq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    [Uᗮ.HasOrthogonalProjection] (y : E) :
    Uᗮ.starProjection y = y - U.starProjection y := by
  have hy : y = U.starProjection y + (y - U.starProjection y) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hy]
  rw [map_add, Uᗮ.starProjection_eq_self_iff.mpr (U.sub_starProjection_mem_orthogonal y)]
  have h0 : Uᗮ.starProjection (U.starProjection y) = 0 := by
    refine ext_inner_right 𝕜 fun z ↦ ?_
    rw [inner_zero_left]
    calc ⟪Uᗮ.starProjection (U.starProjection y), z⟫_𝕜
        = ⟪U.starProjection y, Uᗮ.starProjection z⟫_𝕜 :=
          Uᗮ.starProjection_isSymmetric (U.starProjection y) z
      _ = 0 :=
          (Submodule.mem_orthogonal U (Uᗮ.starProjection z)).mp
            (Uᗮ.starProjection_apply_mem z) _ (U.starProjection_apply_mem y)
  rw [h0, zero_add]

private lemma norm_sq_eq_starProjection_add_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    [Uᗮ.HasOrthogonalProjection] (y : E) :
    ‖y‖ ^ 2 = ‖U.starProjection y‖ ^ 2 + ‖Uᗮ.starProjection y‖ ^ 2 := by
  rw [starProjection_orthogonal_eq_sub U y]
  have horth : ⟪U.starProjection y, y - U.starProjection y⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal U (y - U.starProjection y)).mp
      (U.sub_starProjection_mem_orthogonal y) _ (U.starProjection_apply_mem y)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (U.starProjection y) (y - U.starProjection y) horth
  simpa only [add_sub_cancel, sq] using hpyth

/-- Given any bounded operator `A : H₁ →L[𝕜] H₂` with closed range between complete Hilbert spaces
and any positive upper bound `‖A.moorePenrose hA‖ ≤ M` (`0 < M`), there exist frames `φ` for `H₁`
(with bounds `(1, 1)` and `(1, 2)`) and `ψ` for `H₂` (with bounds `min 1 (M⁻¹ ^ 2)` and
`max 1 (‖A‖ ^ 2)`) on a common index type `↥S₁ ⊕ ↥S₂` satisfying `A = D_ψ ∘ C_φ`. -/
theorem exists_frames_factor_clm_of_moorePenrose_le
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) {M : ℝ} (hM : 0 < M)
    (hMP : ‖A.moorePenrose hA‖ ≤ M) :
    ∃ (S₁ : Set H₁) (S₂ : Set ↥A.rangeᗮ)
      (φ : (↥S₁ ⊕ ↥S₂) → H₁) (ψ : (↥S₁ ⊕ ↥S₂) → H₂)
      (hφ₁ : InnerProductSpace.IsHilbertFrame 𝕜 φ 1 1)
      (hφ₂ : InnerProductSpace.IsHilbertFrame 𝕜 φ 1 2)
      (hψ : InnerProductSpace.IsHilbertFrame 𝕜 ψ (min 1 (M⁻¹ ^ 2)) (max 1 (‖A‖ ^ 2))),
      A = hψ.isBesselFamily.synthesisCLM.comp hφ₂.isBesselFamily.analysisCLM ∧
      A = hψ.isBesselFamily.synthesisCLM.comp hφ₁.isBesselFamily.analysisCLM := by
  have : CompleteSpace ↥A.range := hA.completeSpace_coe
  have : CompleteSpace ↥A.rangeᗮ := (Submodule.isClosed_orthogonal A.range).completeSpace_coe
  obtain ⟨S₁, b₁, _⟩ := exists_hilbertBasis 𝕜 H₁
  obtain ⟨S₂, b₂, _⟩ := exists_hilbertBasis 𝕜 ↥A.rangeᗮ
  let ι := ↥S₁ ⊕ ↥S₂
  let φ : ι → H₁ := Sum.elim (fun j₁ ↦ b₁ j₁) (fun _ ↦ 0)
  let ψ : ι → H₂ := Sum.elim (fun j₁ ↦ A (b₁ j₁)) (fun j₂ ↦ (b₂ j₂ : H₂))
  have hb₁ : InnerProductSpace.IsHilbertFrame 𝕜 b₁ 1 1 :=
    InnerProductSpace.isParsevalFrame_iff.mp b₁.isParsevalFrame
  have hb₂ : InnerProductSpace.IsHilbertFrame 𝕜 b₂ 1 1 :=
    InnerProductSpace.isParsevalFrame_iff.mp b₂.isParsevalFrame
  have hφ₁ : InnerProductSpace.IsHilbertFrame 𝕜 φ 1 1 := by
    rw [InnerProductSpace.isHilbertFrame_iff]
    refine ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
    obtain ⟨hsum1, hlo1, hhi1⟩ := (InnerProductSpace.isHilbertFrame_iff.mp hb₁).2.2 x
    have hs1 : HasSum (fun j₁ : ↥S₁ ↦ ‖⟪φ (Sum.inl j₁), x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
      simpa only [φ, Sum.elim_inl, (by linarith : (∑' j₁ : ↥S₁, ‖⟪b₁ j₁, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2)]
        using hsum1.hasSum
    have hs2 : HasSum (fun j₂ : ↥S₂ ↦ ‖⟪φ (Sum.inr j₂), x⟫_𝕜‖ ^ 2) 0 := by simp [φ]
    have hs : HasSum (fun j : ι ↦ ‖⟪φ j, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2 + 0) :=
      HasSum.sum (f := fun j : ι ↦ ‖⟪φ j, x⟫_𝕜‖ ^ 2) hs1 hs2
    rw [add_zero] at hs
    exact ⟨hs.summable, by rw [hs.tsum_eq, one_mul], by rw [hs.tsum_eq, one_mul]⟩
  have hφ₂ : InnerProductSpace.IsHilbertFrame 𝕜 φ 1 2 := by
    obtain ⟨_, _, hf⟩ := InnerProductSpace.isHilbertFrame_iff.mp hφ₁
    exact InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, by norm_num, fun x ↦
      let ⟨hs, hlo, hhi⟩ := hf x; ⟨hs, hlo, hhi.trans (by nlinarith [sq_nonneg ‖x‖])⟩⟩
  have hadj_mp : (A.moorePenrose hA).adjoint.comp A.adjoint = A.range.starProjection := by
    have h := congr_arg ContinuousLinearMap.adjoint (A.comp_moorePenrose_eq_starProjection_range hA)
    rwa [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_starProjection A.range).adjoint_eq] at h
  have hψ : InnerProductSpace.IsHilbertFrame 𝕜 ψ (min 1 (M⁻¹ ^ 2)) (max 1 (‖A‖ ^ 2)) := by
    have hlo_pos : 0 < min 1 (M⁻¹ ^ 2) := lt_min zero_lt_one (by positivity)
    have hlo_le_hi : min 1 (M⁻¹ ^ 2) ≤ max 1 (‖A‖ ^ 2) :=
      (min_le_left _ _).trans (le_max_left _ _)
    rw [InnerProductSpace.isHilbertFrame_iff]
    refine ⟨hlo_pos, hlo_le_hi, fun y ↦ ?_⟩
    set y₁ : H₂ := A.range.starProjection y
    set y₂ : H₂ := A.rangeᗮ.starProjection y
    have hy₂_eq : y₂ = y - y₁ := starProjection_orthogonal_eq_sub A.range y
    have hy_decomp : y = y₁ + y₂ := by rw [hy₂_eq]; abel
    have hAadj_y₂ : A.adjoint y₂ = 0 := by
      refine ext_inner_right 𝕜 fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal A.range y₂).mp (A.rangeᗮ.starProjection_apply_mem y)
          (A x) ⟨x, rfl⟩)
    have hAadj_eq : A.adjoint y = A.adjoint y₁ := by
      conv_lhs => rw [hy_decomp]
      rw [map_add, hAadj_y₂, add_zero]
    obtain ⟨hsum_b1, hlo_b1, hhi_b1⟩ :=
      (InnerProductSpace.isHilbertFrame_iff.mp hb₁).2.2 (A.adjoint y₁)
    have hts_b1 : (∑' j₁ : ↥S₁, ‖⟪b₁ j₁, A.adjoint y₁⟫_𝕜‖ ^ 2) = ‖A.adjoint y₁‖ ^ 2 := by
      linarith
    have hs1 : HasSum (fun j₁ : ↥S₁ ↦ ‖⟪ψ (Sum.inl j₁), y⟫_𝕜‖ ^ 2) (‖A.adjoint y₁‖ ^ 2) := by
      have hs := hsum_b1.hasSum
      rw [hts_b1] at hs
      refine hs.congr_fun fun j₁ ↦ ?_
      dsimp only [ψ, Sum.elim_inl]
      rw [← ContinuousLinearMap.adjoint_inner_right, hAadj_eq]
    obtain ⟨hsum_b2, hlo_b2, hhi_b2⟩ :=
      (InnerProductSpace.isHilbertFrame_iff.mp hb₂).2.2 (A.rangeᗮ.orthogonalProjectionOnto y)
    have hts_b2 :
        (∑' j₂ : ↥S₂, ‖⟪b₂ j₂, A.rangeᗮ.orthogonalProjectionOnto y⟫_𝕜‖ ^ 2) = ‖y₂‖ ^ 2 := by
      have hn : ‖A.rangeᗮ.orthogonalProjectionOnto y‖ = ‖y₂‖ := by
        rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
      rw [hn] at hlo_b2 hhi_b2
      linarith
    have hs2 : HasSum (fun j₂ : ↥S₂ ↦ ‖⟪ψ (Sum.inr j₂), y⟫_𝕜‖ ^ 2) (‖y₂‖ ^ 2) := by
      have hs := hsum_b2.hasSum
      rw [hts_b2] at hs
      refine hs.congr_fun fun j₂ ↦ ?_
      dsimp only [ψ, Sum.elim_inr]
      rw [A.rangeᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left (b₂ j₂) y]
    have hs : HasSum (fun j : ι ↦ ‖⟪ψ j, y⟫_𝕜‖ ^ 2) (‖A.adjoint y₁‖ ^ 2 + ‖y₂‖ ^ 2) :=
      HasSum.sum (f := fun j : ι ↦ ‖⟪ψ j, y⟫_𝕜‖ ^ 2) hs1 hs2
    have hpyth : ‖y‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 :=
      norm_sq_eq_starProjection_add_orthogonal A.range y
    have hy₁_fix : (A.moorePenrose hA).adjoint (A.adjoint y₁) = y₁ := by
      have h1 := DFunLike.congr_fun hadj_mp y₁
      rw [comp_apply, A.range.starProjection_eq_self_iff.mpr
        (A.range.starProjection_apply_mem y)] at h1
      exact h1
    have hy₁_le : M⁻¹ ^ 2 * ‖y₁‖ ^ 2 ≤ ‖A.adjoint y₁‖ ^ 2 := by
      have hn : ‖y₁‖ ≤ M * ‖A.adjoint y₁‖ := by
        calc ‖y₁‖ = ‖(A.moorePenrose hA).adjoint (A.adjoint y₁)‖ := by rw [hy₁_fix]
          _ ≤ ‖(A.moorePenrose hA).adjoint‖ * ‖A.adjoint y₁‖ :=
              (A.moorePenrose hA).adjoint.le_opNorm _
          _ = ‖A.moorePenrose hA‖ * ‖A.adjoint y₁‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ M * ‖A.adjoint y₁‖ := mul_le_mul_of_nonneg_right hMP (norm_nonneg _)
      have hn' : M⁻¹ * ‖y₁‖ ≤ ‖A.adjoint y₁‖ := by
        calc M⁻¹ * ‖y₁‖ ≤ M⁻¹ * (M * ‖A.adjoint y₁‖) :=
              mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hM.le)
          _ = ‖A.adjoint y₁‖ := inv_mul_cancel_left₀ hM.ne' _
      calc M⁻¹ ^ 2 * ‖y₁‖ ^ 2 = (M⁻¹ * ‖y₁‖) ^ 2 := by ring
        _ ≤ ‖A.adjoint y₁‖ ^ 2 := pow_le_pow_left₀ (by positivity) hn' 2
    have hy₁_hi : ‖A.adjoint y₁‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖y₁‖ ^ 2 := by
      calc ‖A.adjoint y₁‖ ^ 2 ≤ (‖A.adjoint‖ * ‖y₁‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (A.adjoint.le_opNorm y₁) 2
        _ = ‖A‖ ^ 2 * ‖y₁‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, mul_pow]
    refine ⟨hs.summable, ?_, ?_⟩
    · rw [hs.tsum_eq, hpyth, mul_add]
      exact add_le_add
        ((mul_le_mul_of_nonneg_right (min_le_right 1 (M⁻¹ ^ 2)) (sq_nonneg _)).trans hy₁_le)
        (by nlinarith [min_le_left 1 (M⁻¹ ^ 2), sq_nonneg ‖y₂‖])
    · rw [hs.tsum_eq, hpyth, mul_add]
      exact add_le_add
        (hy₁_hi.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (‖A‖ ^ 2)) (sq_nonneg _)))
        (by nlinarith [le_max_left 1 (‖A‖ ^ 2), sq_nonneg ‖y₂‖])
  have hfac : ∀ (Bφ : ℝ) (hφB : InnerProductSpace.IsBesselFamily 𝕜 φ Bφ),
      A = hψ.isBesselFamily.synthesisCLM.comp hφB.analysisCLM := fun Bφ hφB ↦ by
    ext x
    have hs_syn := hψ.isBesselFamily.hasSum_synthesisCLM (hφB.analysisCLM x)
    simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs_syn
    have hs1 : HasSum (fun j₁ : ↥S₁ ↦ ⟪φ (Sum.inl j₁), x⟫_𝕜 • ψ (Sum.inl j₁)) (A x) := by
      have hA_sum := A.hasSum (b₁.hasSum_repr x)
      refine hA_sum.congr_fun fun j₁ ↦ ?_
      simp [φ, ψ, b₁.repr_apply_apply]
    have hs2 : HasSum (fun j₂ : ↥S₂ ↦ ⟪φ (Sum.inr j₂), x⟫_𝕜 • ψ (Sum.inr j₂)) 0 := by
      simp [φ]
    have hs_tot : HasSum (fun j : ι ↦ ⟪φ j, x⟫_𝕜 • ψ j) (A x + 0) :=
      HasSum.sum (f := fun j : ι ↦ ⟪φ j, x⟫_𝕜 • ψ j) hs1 hs2
    rw [add_zero] at hs_tot
    exact (hs_syn.unique hs_tot).symm
  exact ⟨S₁, S₂, φ, ψ, hφ₁, hφ₂, hψ, hfac 2 hφ₂.isBesselFamily, hfac 1 hφ₁.isBesselFamily⟩

/-- Every bounded operator `A : H₁ →L[𝕜] H₂` with closed range between complete Hilbert spaces
factors as `A = D_ψ ∘ C_φ` for frames `φ` of `H₁` (with frame bounds `1` and `2`) and `ψ` of `H₂`
indexed by the same set. -/
theorem exists_frames_factor_clm_of_isClosed_range
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    ∃ (S₁ : Set H₁) (S₂ : Set ↥A.rangeᗮ) (Aψ Bψ : ℝ)
      (φ : (↥S₁ ⊕ ↥S₂) → H₁) (ψ : (↥S₁ ⊕ ↥S₂) → H₂)
      (hφ : InnerProductSpace.IsHilbertFrame 𝕜 φ 1 2)
      (hψ : InnerProductSpace.IsHilbertFrame 𝕜 ψ Aψ Bψ),
      A = hψ.isBesselFamily.synthesisCLM.comp hφ.isBesselFamily.analysisCLM := by
  let M : ℝ := max ‖A.moorePenrose hA‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨S₁, S₂, φ, ψ, _, hφ₂, hψ, hfac, _⟩ :=
    exists_frames_factor_clm_of_moorePenrose_le A hA hM (le_max_left _ _)
  exact ⟨S₁, S₂, _, _, φ, ψ, hφ₂, hψ, hfac⟩

/-- Quantitative closed-range operator factorization: for any nonzero bounded operator
`A : H₁ →L[𝕜] H₂` with closed range, there exist frames `φ` for `H₁` with frame bounds `1` and `2`
and `ψ` for `H₂` with frame bounds `min 1 (‖A.moorePenrose hA‖⁻¹ ^ 2)` and `max 1 (‖A‖ ^ 2)` on
a common index set such that `A = D_ψ ∘ C_φ`. -/
theorem exists_frames_factor_clm_bounds_of_ne_zero
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) (hne : A ≠ 0) :
    ∃ (S₁ : Set H₁) (S₂ : Set ↥A.rangeᗮ)
      (φ : (↥S₁ ⊕ ↥S₂) → H₁) (ψ : (↥S₁ ⊕ ↥S₂) → H₂)
      (hφ : InnerProductSpace.IsHilbertFrame 𝕜 φ 1 2)
      (hψ : InnerProductSpace.IsHilbertFrame 𝕜 ψ
        (min 1 (‖A.moorePenrose hA‖⁻¹ ^ 2)) (max 1 (‖A‖ ^ 2))),
      A = hψ.isBesselFamily.synthesisCLM.comp hφ.isBesselFamily.analysisCLM := by
  have hMP_ne : A.moorePenrose hA ≠ 0 := fun h0 ↦ hne <| ContinuousLinearMap.ext fun x ↦ by
    have hx := (A.apply_moorePenrose_of_mem_range hA ⟨x, rfl⟩).symm
    rwa [h0, zero_apply, map_zero] at hx
  obtain ⟨S₁, S₂, φ, ψ, _, hφ₂, hψ, hfac, _⟩ :=
    exists_frames_factor_clm_of_moorePenrose_le A hA (norm_pos_iff.mpr hMP_ne) le_rfl
  exact ⟨S₁, S₂, φ, ψ, hφ₂, hψ, hfac⟩

end ClosedRangeFactorization

section BlockDiagSystemBridge

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Uniform local-frame factorization of a block-diagonal operator `blockDiagCLM Q hQ` whose blocks
satisfy `ker(Q_i) = V_iᗮ`, `range(Q_i) = W_i`, and uniform Moore–Penrose norm boundedness. -/
theorem exists_uniform_local_frames_of_blockDiagCLM
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    (Q : I → (H →L[𝕜] H)) (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖))
    (hker : ∀ i, (Q i).ker = (V i)ᗮ) (hrange : ∀ i, (Q i).range = W i)
    (hQclosed : ∀ i, IsClosed ((Q i).range : Set H))
    (hMP : BddAbove (Set.range fun i ↦ ‖(Q i).moorePenrose (hQclosed i)‖)) :
    ∃ (S : ∀ i, Set ↥(V i)) (φ : ∀ i, ↥(S i) → ↥(V i)) (ψ : ∀ i, ↥(S i) → ↥(W i)) (Aψ Bψ : ℝ),
      0 < Aψ ∧ Aψ ≤ Bψ ∧
      (∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (φ i) 1 2) ∧
      (∀ i, ∃ Aᵢ Bᵢ, Aψ ≤ Aᵢ ∧ Bᵢ ≤ Bψ ∧
        InnerProductSpace.IsHilbertFrame 𝕜 (ψ i) Aᵢ Bᵢ) ∧
      ∀ i, localMixedOp φ ψ i = Q i := by
  have hVcomp : ∀ i, CompleteSpace ↥(V i) :=
    fun i ↦ completeSpace_of_hasOrthogonalProjection_dual' (V i)
  have hWcomp : ∀ i, CompleteSpace ↥(W i) :=
    fun i ↦ completeSpace_of_hasOrthogonalProjection_dual' (W i)
  obtain ⟨Cq, hCq⟩ := hQ
  obtain ⟨Cmp, hCmp⟩ := hMP
  let M : ℝ := max Cmp 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Qres (i : I) : ↥(V i) →L[𝕜] ↥(W i) :=
    (W i).orthogonalProjectionOnto.comp ((Q i).comp (V i).subtypeL)
  have hQres_coe (i : I) (v : ↥(V i)) : (Qres i v : H) = Q i (v : H) := by
    have hmem : Q i (v : H) ∈ W i := by rw [← hrange i]; exact ⟨v.1, rfl⟩
    simp only [Qres, comp_apply, Submodule.subtypeL_apply,
      Submodule.coe_orthogonalProjectionOnto_apply]
    exact (W i).starProjection_eq_self_iff.mpr hmem
  have hQres_norm (i : I) : ‖Qres i‖ ≤ ‖Q i‖ :=
    (Qres i).opNorm_le_bound (norm_nonneg (Q i)) fun v ↦ by
      rw [← Submodule.norm_coe, hQres_coe i v, ← Submodule.norm_coe]
      exact (Q i).le_opNorm (v : H)
  have hQres_lower (i : I) (w : ↥(W i)) : M⁻¹ ^ 2 * ‖w‖ ^ 2 ≤ ‖(Qres i).adjoint w‖ ^ 2 := by
    set z : H := (Q i).moorePenrose (hQclosed i) (w : H)
    have hz_ker_orth : z ∈ (Q i).kerᗮ :=
      (Q i).moorePenrose_apply_mem_ker_orthogonal (hQclosed i) (w : H)
    have hz_Q : Q i z = (w : H) :=
      (Q i).apply_moorePenrose_of_mem_range (hQclosed i) (by rw [hrange i]; exact w.2)
    have hz_mem : z ∈ V i := by
      have hdiff_orth : z - (V i).starProjection z ∈ (V i)ᗮ :=
        (V i).sub_starProjection_mem_orthogonal z
      have hdiff_ker : z - (V i).starProjection z ∈ (Q i).ker := by rwa [hker i]
      have h1 : ⟪z - (V i).starProjection z, z⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal (Q i).ker z).mp hz_ker_orth _ hdiff_ker
      have h2 : ⟪(V i).starProjection z, z - (V i).starProjection z⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal (V i) _).mp hdiff_orth _ ((V i).starProjection_apply_mem z)
      have hnorm0 : ⟪z - (V i).starProjection z, z - (V i).starProjection z⟫_𝕜 = 0 := by
        rw [inner_sub_right, h1, inner_eq_zero_symm.mp h2, sub_zero]
      have heq : z = (V i).starProjection z := sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)
      rw [heq]
      exact (V i).starProjection_apply_mem z
    let vz : ↥(V i) := ⟨z, hz_mem⟩
    have hQvz : Qres i vz = w := Subtype.ext ((hQres_coe i vz).trans hz_Q)
    have hinner : ⟪vz, (Qres i).adjoint w⟫_𝕜 = (‖w‖ : 𝕜) ^ 2 := by
      rw [ContinuousLinearMap.adjoint_inner_right, hQvz, inner_self_eq_norm_sq_to_K]
    have hcs : ‖w‖ ^ 2 ≤ ‖vz‖ * ‖(Qres i).adjoint w‖ := by
      have h1 := norm_inner_le_norm (𝕜 := 𝕜) vz ((Qres i).adjoint w)
      rwa [hinner, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
    have hvz_le : ‖vz‖ ≤ M * ‖w‖ := by
      calc ‖vz‖ = ‖z‖ := Submodule.norm_coe vz
        _ ≤ ‖(Q i).moorePenrose (hQclosed i)‖ * ‖(w : H)‖ :=
            ((Q i).moorePenrose (hQclosed i)).le_opNorm (w : H)
        _ ≤ M * ‖w‖ := by
            rw [Submodule.norm_coe]
            exact mul_le_mul_of_nonneg_right
              ((hCmp ⟨i, rfl⟩).trans (le_max_left Cmp 1)) (norm_nonneg w)
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hstep : ‖w‖ * ‖w‖ ≤ M * ‖(Qres i).adjoint w‖ * ‖w‖ := by
        calc ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := (sq ‖w‖).symm
          _ ≤ ‖vz‖ * ‖(Qres i).adjoint w‖ := hcs
          _ ≤ (M * ‖w‖) * ‖(Qres i).adjoint w‖ :=
              mul_le_mul_of_nonneg_right hvz_le (norm_nonneg _)
          _ = M * ‖(Qres i).adjoint w‖ * ‖w‖ := by ring
      have hw_le : M⁻¹ * ‖w‖ ≤ ‖(Qres i).adjoint w‖ := by
        have h2 : ‖w‖ ≤ M * ‖(Qres i).adjoint w‖ := le_of_mul_le_mul_right hstep hw_pos
        calc M⁻¹ * ‖w‖ ≤ M⁻¹ * (M * ‖(Qres i).adjoint w‖) :=
              mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hM.le)
          _ = ‖(Qres i).adjoint w‖ := inv_mul_cancel_left₀ hM.ne' _
      calc M⁻¹ ^ 2 * ‖w‖ ^ 2 = (M⁻¹ * ‖w‖) ^ 2 := by ring
        _ ≤ ‖(Qres i).adjoint w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hw_le 2
  have hfib : ∀ i : I,
      ∃ (S : Set ↥(V i)) (φ : ↥S → ↥(V i)) (ψ : ↥S → ↥(W i))
        (hφ : InnerProductSpace.IsHilbertFrame 𝕜 φ 1 2)
        (hψ : InnerProductSpace.IsHilbertFrame 𝕜 ψ
          (min 1 (M⁻¹ ^ 2)) (max 1 (‖Qres i‖ ^ 2))),
        Qres i = hψ.isBesselFamily.synthesisCLM.comp hφ.isBesselFamily.analysisCLM := fun i ↦ by
    obtain ⟨S, b, _⟩ := exists_hilbertBasis 𝕜 ↥(V i)
    have hb : InnerProductSpace.IsHilbertFrame 𝕜 b 1 1 :=
      InnerProductSpace.isParsevalFrame_iff.mp b.isParsevalFrame
    have hφ : InnerProductSpace.IsHilbertFrame 𝕜 b 1 2 := by
      rw [InnerProductSpace.isHilbertFrame_iff]
      refine ⟨zero_lt_one, by norm_num, fun v ↦ ?_⟩
      obtain ⟨hs, hlo, hhi⟩ := (InnerProductSpace.isHilbertFrame_iff.mp hb).2.2 v
      exact ⟨hs, hlo, hhi.trans (by nlinarith [sq_nonneg ‖v‖])⟩
    let ψ : ↥S → ↥(W i) := fun j ↦ Qres i (b j)
    have hψ : InnerProductSpace.IsHilbertFrame 𝕜 ψ
        (min 1 (M⁻¹ ^ 2)) (max 1 (‖Qres i‖ ^ 2)) := by
      rw [InnerProductSpace.isHilbertFrame_iff]
      refine ⟨lt_min zero_lt_one (by positivity),
        (min_le_left _ _).trans (le_max_left _ _), fun w ↦ ?_⟩
      obtain ⟨hs, hlo, hhi⟩ := (InnerProductSpace.isHilbertFrame_iff.mp hb).2.2
        ((Qres i).adjoint w)
      have hts : (∑' j : ↥S, ‖⟪b j, (Qres i).adjoint w⟫_𝕜‖ ^ 2) = ‖(Qres i).adjoint w‖ ^ 2 := by
        linarith
      have hfun : (fun j : ↥S ↦ ‖⟪ψ j, w⟫_𝕜‖ ^ 2) =
          fun j : ↥S ↦ ‖⟪b j, (Qres i).adjoint w⟫_𝕜‖ ^ 2 := funext fun j ↦ by
        dsimp only [ψ]
        rw [ContinuousLinearMap.adjoint_inner_right]
      rw [hfun]
      refine ⟨hs, ?_, ?_⟩
      · rw [hts]
        exact (mul_le_mul_of_nonneg_right (min_le_right 1 (M⁻¹ ^ 2)) (sq_nonneg _)).trans
          (hQres_lower i w)
      · rw [hts]
        have hhi_adj : ‖(Qres i).adjoint w‖ ^ 2 ≤ ‖Qres i‖ ^ 2 * ‖w‖ ^ 2 := by
          calc ‖(Qres i).adjoint w‖ ^ 2 ≤ (‖(Qres i).adjoint‖ * ‖w‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ((Qres i).adjoint.le_opNorm w) 2
            _ = ‖Qres i‖ ^ 2 * ‖w‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, mul_pow]
        exact hhi_adj.trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 (‖Qres i‖ ^ 2)) (sq_nonneg _))
    refine ⟨S, b, ψ, hφ, hψ, ?_⟩
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [comp_apply]
    have hs_syn := hψ.isBesselFamily.hasSum_synthesisCLM (hφ.isBesselFamily.analysisCLM v)
    simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs_syn
    have hs_Q := (Qres i).hasSum (b.hasSum_repr v)
    have hs_Q' : HasSum (fun j : ↥S ↦ ⟪b j, v⟫_𝕜 • ψ j) (Qres i v) := by
      refine hs_Q.congr_fun fun j ↦ ?_
      simp [ψ, b.repr_apply_apply]
    exact (hs_syn.unique hs_Q').symm
  choose S φ ψ hφ hψ hfac using hfib
  let Bψ : ℝ := max 1 (max Cq 0 ^ 2)
  have hAψ_pos : 0 < min 1 (M⁻¹ ^ 2) := lt_min zero_lt_one (by positivity)
  have hABψ : min 1 (M⁻¹ ^ 2) ≤ Bψ := (min_le_left _ _).trans (le_max_left _ _)
  refine ⟨S, φ, ψ, min 1 (M⁻¹ ^ 2), Bψ, hAψ_pos, hABψ, hφ, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine ⟨min 1 (M⁻¹ ^ 2), max 1 (‖Qres i‖ ^ 2), le_rfl, ?_, hψ i⟩
    refine max_le_max le_rfl ?_
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((hQres_norm i).trans ((hCq ⟨i, rfl⟩).trans (le_max_left Cq 0))) 2
  · ext x
    have hs_amb := hasSum_localMixedOp i (hφ i).isBesselFamily (hψ i).isBesselFamily x
    set vx : ↥(V i) := (V i).orthogonalProjectionOnto x
    have hs_sub := ((W i).subtypeL).hasSum
      ((hψ i).isBesselFamily.hasSum_synthesisCLM ((hφ i).isBesselFamily.analysisCLM vx))
    simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs_sub
    have hs_sub' : HasSum (fun j ↦ ⟪(φ i j : H), x⟫_𝕜 • (ψ i j : H))
        ((W i).subtypeL ((hψ i).isBesselFamily.synthesisCLM
          ((hφ i).isBesselFamily.analysisCLM vx))) := by
      refine hs_sub.congr_fun fun j ↦ ?_
      rw [Submodule.subtypeL_apply, Submodule.coe_smul,
        (V i).inner_orthogonalProjectionOnto_eq_of_mem_left (φ i j) x]
    have hlim : (W i).subtypeL ((hψ i).isBesselFamily.synthesisCLM
        ((hφ i).isBesselFamily.analysisCLM vx)) = Q i x := by
      rw [← comp_apply ((hψ i).isBesselFamily.synthesisCLM), ← hfac i, Submodule.subtypeL_apply,
        hQres_coe i vx, Submodule.coe_orthogonalProjectionOnto_apply]
      have hdiff_ker : x - (V i).starProjection x ∈ (Q i).ker := by
        rw [hker i]; exact (V i).sub_starProjection_mem_orthogonal x
      have h0 : Q i (x - (V i).starProjection x) = 0 := hdiff_ker
      exact (sub_eq_zero.mp (by rwa [map_sub] at h0)).symm
    rw [hlim] at hs_sub'
    exact hs_amb.unique hs_sub'

/-- Uniform Moore–Penrose lower-bound specialization of
`exists_uniform_local_frames_of_blockDiagCLM` under
`∃ δ > 0, ∀ i, δ ≤ ‖(Q i).moorePenrose (hQclosed i)‖⁻¹`. -/
theorem exists_uniform_local_frames_of_blockDiagCLM_inv_moorePenrose
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    (Q : I → (H →L[𝕜] H)) (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖))
    (hker : ∀ i, (Q i).ker = (V i)ᗮ) (hrange : ∀ i, (Q i).range = W i)
    (hQclosed : ∀ i, IsClosed ((Q i).range : Set H))
    {δ : ℝ} (hδ : 0 < δ) (hinv : ∀ i, δ ≤ ‖(Q i).moorePenrose (hQclosed i)‖⁻¹) :
    ∃ (S : ∀ i, Set ↥(V i)) (φ : ∀ i, ↥(S i) → ↥(V i)) (ψ : ∀ i, ↥(S i) → ↥(W i)) (Aψ Bψ : ℝ),
      0 < Aψ ∧ Aψ ≤ Bψ ∧ (∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (φ i) 1 2) ∧
      (∀ i, ∃ Aᵢ Bᵢ, Aψ ≤ Aᵢ ∧ Bᵢ ≤ Bψ ∧ InnerProductSpace.IsHilbertFrame 𝕜 (ψ i) Aᵢ Bᵢ) ∧
      ∀ i, localMixedOp φ ψ i = Q i := by
  refine exists_uniform_local_frames_of_blockDiagCLM Q hQ hker hrange hQclosed ⟨δ⁻¹, ?_⟩
  rintro _ ⟨i, rfl⟩; dsimp only
  have hi := hinv i
  have hpos : 0 < ‖(Q i).moorePenrose (hQclosed i)‖ := by
    by_contra hle; rw [not_lt] at hle
    rw [le_antisymm hle (norm_nonneg _), inv_zero] at hi; linarith
  exact (le_inv_comm₀ hδ hpos).mp hi

/-- Associating a dual fusion frame system pair `(V, v, φ)` and `(W, w, ψ)` to a block-diagonal
`Q`-dual fusion frame pair `(V, v)` and `(W, w)` when `ker(Q_i) = V_iᗮ`, `range(Q_i) = W_i`, and
the Moore–Penrose pseudoinverses `Q_i†` are uniformly bounded. -/
theorem exists_isDualFusionFrameSystem_of_blockDiagDual
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (Q : I → (H →L[𝕜] H)) (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖))
    (hdual : IsQDualFusionFrame V v W w (blockDiagCLM Q hQ))
    (hker : ∀ i, (Q i).ker = (V i)ᗮ) (hrange : ∀ i, (Q i).range = W i)
    (hQclosed : ∀ i, IsClosed ((Q i).range : Set H))
    (hMP : BddAbove (Set.range fun i ↦ ‖(Q i).moorePenrose (hQclosed i)‖)) :
    ∃ (S : ∀ i, Set ↥(V i)) (φ : ∀ i, ↥(S i) → ↥(V i)) (ψ : ∀ i, ↥(S i) → ↥(W i))
      (Bψ : ℝ) (hφB : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) 2)
      (hψB : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (ψ i) Bψ),
      IsDualFusionFrameSystem V v φ W w ψ ∧ blockDiagCLM Q hQ = localMixedBlockCLM hφB hψB := by
  obtain ⟨hVf, hWf, _⟩ := isQDualFusionFrame_iff.mp hdual
  obtain ⟨S, φ, ψ, Aψ, Bψ, hAψ, hABψ, hφ, hψ, hQeq⟩ :=
    exists_uniform_local_frames_of_blockDiagCLM Q hQ hker hrange hQclosed hMP
  have hφB : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) 2 :=
    fun i ↦ (hφ i).isBesselFamily
  have hψB : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (ψ i) Bψ := fun i ↦ by
    obtain ⟨_, Bᵢ, _, hBᵢ, hψ_fr⟩ := hψ i
    exact hψ_fr.isBesselFamily.mono hBᵢ
  have hSysV : IsFusionFrameSystem V v φ :=
    isFusionFrameSystem_iff.mpr
      ⟨hVf, 1, 2, zero_lt_one, by norm_num, fun i ↦ ⟨1, 2, le_rfl, le_rfl, hφ i⟩⟩
  have hSysW : IsFusionFrameSystem W w ψ :=
    isFusionFrameSystem_iff.mpr ⟨hWf, Aψ, Bψ, hAψ, hABψ, hψ⟩
  have hblk_eq : blockDiagCLM Q hQ = localMixedBlockCLM hφB hψB :=
    blockDiagCLM_congr (funext fun i ↦ (hQeq i).symm) _ _
  refine ⟨S, φ, ψ, Bψ, hφB, hψB,
    isDualFusionFrameSystem_iff.mpr ⟨hSysV, hSysW, blockDiagCLM Q hQ, hdual,
      isBlockDiagOp_blockDiagCLM Q hQ, fun i ↦ ?_⟩,
    hblk_eq⟩
  rw [opMatrixEntry_blockDiagCLM_self, ← hQeq i, localMixedOp_def]

omit [CompleteSpace H] in
private lemma isGBesselWithBound_subspaceGFamily_of_isBesselFusionSeqWithBound
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {B_V : ℝ}
    (hBV : IsBesselFusionSeqWithBound V v B_V) :
    InnerProductSpace.IsGBesselWithBound (subspaceGFamily V v) B_V := by
  obtain ⟨hB, _, hg⟩ := isBesselFusionSeqWithBound_iff.mp hBV
  obtain ⟨_, hsum⟩ := InnerProductSpace.isGBesselWithBound_iff.mp hg
  refine InnerProductSpace.isGBesselWithBound_iff.mpr ⟨hB.le, fun f ↦ ?_⟩
  have hnorm : (fun i ↦ ‖subspaceGFamily V v i f‖ ^ 2) =
      fun i ↦ ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 := funext fun i ↦ by
    rw [subspaceGFamily_apply, FusionFrame.fusionGFamily_apply, norm_smul, norm_smul,
      ← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
  simpa only [hnorm] using hsum f

/-- Equivalence between dual fusion frame systems and global dual frame pairs on a common fiberwise
index family `J : I → Type*`: for Bessel fusion systems `(V, v, φ)` and `(W, w, ψ)`, their
associated global families `vφ` and `wψ` form a dual frame pair for `H` if and only if
`(W, w, ψ)` is a dual fusion frame system of `(V, v, φ)`. -/
theorem isDualFusionFrameSystem_iff_isDualFramePair {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {φ : ∀ i, J i → ↥(V i)}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {ψ : ∀ i, J i → ↥(W i)}
    (hSysV : IsBesselFusionSystem V v φ) (hSysW : IsBesselFusionSystem W w ψ) :
    InnerProductSpace.IsDualFramePair 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H))
      (fun p : Σ i, J i ↦ (w p.1 : 𝕜) • (ψ p.1 p.2 : H)) ↔
    IsDualFusionFrameSystem V v φ W w ψ := by
  have : ∀ i, CompleteSpace ↥(V i) :=
    fun i ↦ completeSpace_of_hasOrthogonalProjection_dual' (V i)
  have : ∀ i, CompleteSpace ↥(W i) :=
    fun i ↦ completeSpace_of_hasOrthogonalProjection_dual' (W i)
  obtain ⟨hVbess, Av, Bv, hAv, hABv, hφ_ex⟩ := isBesselFusionSystem_iff.mp hSysV
  obtain ⟨hWbess, Aw, Bw, hAw, hABw, hψ_ex⟩ := isBesselFusionSystem_iff.mp hSysW
  obtain ⟨B_V, hBV⟩ := isBesselFusionSeq_iff.mp hVbess
  obtain ⟨B_W, hBW⟩ := isBesselFusionSeq_iff.mp hWbess
  choose Aφ Bφ hAφ hBφ hφ_fr using hφ_ex
  choose Aψ Bψ hAψ hBψ hψ_fr using hψ_ex
  have hφB : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) Bv :=
    fun i ↦ (hφ_fr i).isBesselFamily.mono (hBφ i)
  have hψB : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (ψ i) Bw :=
    fun i ↦ (hψ_fr i).isBesselFamily.mono (hBψ i)
  have hvφ_bess : InnerProductSpace.IsBesselFamily 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) (Bv * B_V) := by
    have hc := (isGBesselWithBound_subspaceGFamily_of_isBesselFusionSeqWithBound hBV)
      |>.cascade_isBesselFamily (hAv.le.trans hABv) (fun i ↦ (hφ_fr i).isBesselFamily) hBφ
    have hfun : (fun p : Σ i, J i ↦ (subspaceGFamily V v p.1).adjoint (φ p.1 p.2)) =
        fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H) :=
      funext fun p ↦ adjoint_subspaceGFamily_apply V v p.1 (φ p.1 p.2)
    rwa [hfun] at hc
  have hwψ_bess : InnerProductSpace.IsBesselFamily 𝕜
      (fun p : Σ i, J i ↦ (w p.1 : 𝕜) • (ψ p.1 p.2 : H)) (Bw * B_W) := by
    have hc := (isGBesselWithBound_subspaceGFamily_of_isBesselFusionSeqWithBound hBW)
      |>.cascade_isBesselFamily (hAw.le.trans hABw) (fun i ↦ (hψ_fr i).isBesselFamily) hBψ
    have hfun : (fun p : Σ i, J i ↦ (subspaceGFamily W w p.1).adjoint (ψ p.1 p.2)) =
        fun p : Σ i, J i ↦ (w p.1 : 𝕜) • (ψ p.1 p.2 : H) :=
      funext fun p ↦ adjoint_subspaceGFamily_apply W w p.1 (ψ p.1 p.2)
    rwa [hfun] at hc
  have hmix := global_synthesis_comp_analysis_eq_fusion_mixed
    hVbess hWbess hφB hψB hvφ_bess hwψ_bess
  refine ⟨fun hpair ↦ ?_, fun hdsys ↦ ?_⟩
  · have hDC_one : hwψ_bess.synthesisCLM.comp hvφ_bess.analysisCLM = 1 := by
      ext f
      rw [comp_apply, one_apply_eq_self]
      have hs1 := hwψ_bess.hasSum_synthesisCLM (hvφ_bess.analysisCLM f)
      simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs1
      exact hs1.unique (hpair.hasSum f)
    rw [hmix] at hDC_one
    obtain ⟨hVf, hWf, hQdual, _⟩ :=
      isQDualFusionFrame_of_bessel_comp_eq_one hVbess hWbess hDC_one
    refine isDualFusionFrameSystem_iff.mpr
      ⟨isFusionFrameSystem_iff.mpr
          ⟨hVf, Av, Bv, hAv, hABv, fun i ↦ ⟨Aφ i, Bφ i, hAφ i, hBφ i, hφ_fr i⟩⟩,
        isFusionFrameSystem_iff.mpr
          ⟨hWf, Aw, Bw, hAw, hABw, fun i ↦ ⟨Aψ i, Bψ i, hAψ i, hBψ i, hψ_fr i⟩⟩,
        localMixedBlockCLM hφB hψB, hQdual,
        isBlockDiagOp_blockDiagCLM _ _, fun i ↦ ?_⟩
    rw [localMixedBlockCLM, opMatrixEntry_blockDiagCLM_self, localMixedOp_def]
  · obtain ⟨hSysVf, hSysWf, Q, hQdual, hQbd, hQdiag⟩ := isDualFusionFrameSystem_iff.mp hdsys
    obtain ⟨A_V, B_V', hVfb⟩ := isFusionFrame_iff.mp hSysVf.isFusionFrame
    obtain ⟨A_W, B_W', hWfb⟩ := isFusionFrame_iff.mp hSysWf.isFusionFrame
    have hvφ_fr := isHilbertFrame_weightedSigma_of_isFusionFrameWithBounds
      hVfb hAv hABv hφ_fr hAφ hBφ
    have hwψ_fr := isHilbertFrame_weightedSigma_of_isFusionFrameWithBounds
      hWfb hAw hABw hψ_fr hAψ hBψ
    have hQ_eq : Q = localMixedBlockCLM hφB hψB := by
      obtain ⟨Q', hQ'b, rfl⟩ := (isBlockDiagOp_iff_exists_blockDiagCLM Q).mp hQbd
      refine blockDiagCLM_congr (funext fun i ↦ ?_) _ _
      have hdi := hQdiag i
      rw [opMatrixEntry_blockDiagCLM_self] at hdi
      rw [localMixedOp_def, hdi]
    have hDC_one : hwψ_bess.synthesisCLM.comp hvφ_bess.analysisCLM = 1 := by
      rw [hmix, ← hQ_eq]
      exact (isQDualFusionFrame_iff.mp hQdual).2.2
    refine InnerProductSpace.isDualFramePair_iff.mpr
      ⟨⟨_, _, hvφ_fr⟩, ⟨_, _, hwψ_fr⟩, fun f ↦ ?_⟩
    have hs1 := hwψ_bess.hasSum_synthesisCLM (hvφ_bess.analysisCLM f)
    simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs1
    have hf : hwψ_bess.synthesisCLM (hvφ_bess.analysisCLM f) = f := by
      simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hDC_one f
    rwa [hf] at hs1

/-- General equinumerous-fiber version of `isDualFusionFrameSystem_iff_isDualFramePair` when
`φ : ∀ i, J i → ↥(V i)` and `ψ : ∀ i, K i → ↥(W i)` are related by fiberwise bijections
`e : ∀ i, J i ≃ K i` (`|K_i| = |J_i|`). -/
theorem isDualFusionFrameSystem_reindex_iff_isDualFramePair {J K : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {φ : ∀ i, J i → ↥(V i)}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {ψ : ∀ i, K i → ↥(W i)}
    (e : ∀ i, J i ≃ K i)
    (hSysV : IsBesselFusionSystem V v φ) (hSysW : IsBesselFusionSystem W w ψ) :
    InnerProductSpace.IsDualFramePair 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H))
      (fun p : Σ i, J i ↦ (w p.1 : 𝕜) • (ψ p.1 (e p.1 p.2) : H)) ↔
    IsDualFusionFrameSystem V v φ W w (fun i ↦ ψ i ∘ e i) := by
  have hSysW' : IsBesselFusionSystem W w (fun i ↦ ψ i ∘ e i) := by
    obtain ⟨hWbess, A, B, hA, hAB, hψ_ex⟩ := isBesselFusionSystem_iff.mp hSysW
    refine isBesselFusionSystem_iff.mpr ⟨hWbess, A, B, hA, hAB, fun i ↦ ?_⟩
    obtain ⟨Aᵢ, Bᵢ, hAᵢ, hBᵢ, hfr⟩ := hψ_ex i
    exact ⟨Aᵢ, Bᵢ, hAᵢ, hBᵢ, (InnerProductSpace.isHilbertFrame_comp_equiv_iff (e i)).mpr hfr⟩
  exact isDualFusionFrameSystem_iff_isDualFramePair hSysV hSysW'

end BlockDiagSystemBridge

end Papers.arxiv_2303_01202
