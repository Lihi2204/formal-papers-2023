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

public import Papers.arxiv_2303_01202.Duality
public import Papers.arxiv_2303_01202.Operators

/-!
# Dual Fusion Frame Families, Left Inverses, and Dual System Constructions

Formalization of Subsection 6.5 (`Dual families`) of *A Survey of Fusion Frames in Hilbert Spaces*
(`arXiv:2303.01202v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on general Hilbert spaces over `RCLike 𝕜`.

## Main declarations

- Parametrization of all bounded left-inverses of `C_V` and bounded right-inverses of `D_V`, plus
  the fusion Riesz basis orthogonal-remainder formula (`leftInverse_fusionAnalysisCLM_iff`,
  `setOf_leftInverse_fusionAnalysisCLM`, `rightInverse_fusionSynthesisCLM_iff`,
  `setOf_rightInverse_fusionSynthesisCLM`,
  `analysis_symm_synthesis_eq_starProjection_of_isFusionRieszBasis`,
  `one_sub_analysis_symm_synthesis_of_isFusionRieszBasis`).
- Characterization of component-preserving `Q`-dual fusion frames via bounded left-inverses of
  `C_V` and `Q_{L, w}` (`leftInvDualBlocks`, `leftInvDualOp`,
  `bddAbove_leftInvDualBlocks_of_lowerBound`, `opNorm_leftInvDualOp_le`,
  `isBesselFusionSeqWithBound_of_leftInverse_moorePenrose`,
  `isBesselFusionSeq_of_leftInverse_moorePenrose`,
  `subspace_eq_map_leftInverse_of_isCompPreservingDualFusionFrame`,
  `isCompPreservingDualFusionFrame_leftInvDualOp`,
  `exists_isCompPreservingDualFusionFrame_iff_leftInverse`,
  `exists_isCompPreservingDualFusionFrame_of_leftInverse_finiteDimensional`,
  `leftInvDualOp_synthesis_comp_eq`).
- Construction of component-preserving and general dual fusion frame systems from local dual frames
  and left-inverses (`compPreservingDualSystem_of_leftInverse`,
  `dualFusionFrameSystem_of_global_leftInverse`, and the `ℝ` witness
  `exists_leftInverse_ambient_moorePenrose_bound_strict_gt` showing why the block restriction
  `L_i` replaces the ambient operator `L` in the local lower frame bound).

## Source correspondence

Corresponds to `Main.tex:1840-2082` (Subsection 6.5) of `Main.tex`
(`arXiv:2303.01202v1`).

## Formalization Notes

- In Propositions 10 (`Main.tex:2000-2053`) and 11 (`Main.tex:2058-2081`), Christensen's
  closed-range frame image bound (`[ole1n, Proposition 5.3.1]`) applies to the `i`-th fiberwise
  block restriction `L_i` (requiring closed range and `sup_i ‖L_i†‖ < ∞`, cf. Remark 9(b)(1)) with
  local lower frame bound `‖L_i†‖⁻² Ã_i / w_i²` (`L_i ≠ 0`) rather than `‖L†‖⁻² Ã_i / w_i²`
  (`exists_leftInverse_ambient_moorePenrose_bound_strict_gt`). Proposition 10 also assumes
  `inf_i A_i > 0` for `φ^{(i)}` so that `(V, v, φ)` is a fusion frame system as required by
  part (ii).
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2303_01202

/-! ### Subsection 6.5: Left and Right Inverses and Component-Preserving Dual Families -/

section LeftRightInverses

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma completeSpace_of_hasOrthogonalProjection_df (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] : CompleteSpace ↥U := by
  have hcl : IsClosed (U : Set H) := by
    rw [← U.range_starProjection]
    exact U.isIdempotentElem_starProjection.isClosed_range
  exact hcl.completeSpace_coe

private lemma symm_comp_synthesis_comp_analysis
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (fusionSynthesisCLM V v)).comp
      (fusionAnalysisCLM V v) = 1 := by
  ext f
  rw [comp_apply, comp_apply, ← comp_apply (fusionSynthesisCLM V v),
    ← fusionFrameCLM_eq_comp V v, ← fusionFrameEquiv_apply hV f,
    ContinuousLinearEquiv.coe_coe, (fusionFrameEquiv hV).symm_apply_apply, one_apply_eq_self]

private lemma synthesis_comp_analysis_comp_symm
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    (fusionSynthesisCLM V v).comp
      ((fusionAnalysisCLM V v).comp ((fusionFrameEquiv hV).symm : H →L[𝕜] H)) = 1 := by
  ext f
  rw [← ContinuousLinearMap.comp_assoc, ← fusionFrameCLM_eq_comp V v, comp_apply,
    ← coe_fusionFrameEquiv hV, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    (fusionFrameEquiv hV).apply_symm_apply, one_apply_eq_self]

/-- Characterization of all bounded left-inverses of `fusionAnalysisCLM V v` for a fusion frame
`(V, v)`: `A ∘ C_V = 1` iff `A = S_V⁻¹ ∘ D_V + L ∘ (1 - C_V ∘ S_V⁻¹ ∘ D_V)` for some bounded
operator `L : AmbientDirectSum H I →L[𝕜] H`. -/
theorem leftInverse_fusionAnalysisCLM_iff
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (A : AmbientDirectSum H I →L[𝕜] H) :
    A.comp (fusionAnalysisCLM V v) = 1 ↔
      ∃ L : AmbientDirectSum H I →L[𝕜] H,
        A = ((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (fusionSynthesisCLM V v) +
          L.comp (1 - (fusionAnalysisCLM V v).comp
            (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (fusionSynthesisCLM V v))) := by
  set Sinv : H →L[𝕜] H := ((fusionFrameEquiv hV).symm : H →L[𝕜] H)
  set C := fusionAnalysisCLM V v
  set D := fusionSynthesisCLM V v
  have hSC : (Sinv.comp D).comp C = 1 := symm_comp_synthesis_comp_analysis hV
  refine ⟨fun hA ↦ ⟨A, ?_⟩, fun ⟨L, hL⟩ ↦ ?_⟩
  · ext g
    have hAC : ∀ x : H, A (C x) = x := fun x ↦ by
      simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hA x
    simp only [add_apply, comp_apply, sub_apply, one_apply_eq_self, map_sub, hAC]
    exact (add_sub_cancel _ _).symm
  · ext x
    have hSCx : Sinv (D (C x)) = x := by
      simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hSC x
    simp only [hL, add_apply, one_apply_eq_self, comp_apply, sub_apply, hSCx, sub_self, map_zero,
      add_zero]

/-- Set equality form for the set of all bounded left-inverses of `fusionAnalysisCLM V v`. -/
theorem setOf_leftInverse_fusionAnalysisCLM
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    {A : AmbientDirectSum H I →L[𝕜] H | A.comp (fusionAnalysisCLM V v) = 1} =
      Set.range fun L : AmbientDirectSum H I →L[𝕜] H ↦
        ((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (fusionSynthesisCLM V v) +
          L.comp (1 - (fusionAnalysisCLM V v).comp
            (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (fusionSynthesisCLM V v))) := by
  ext A
  rw [Set.mem_ofPred_eq, Set.mem_range]
  simp only [eq_comm (b := A)]
  exact leftInverse_fusionAnalysisCLM_iff hV A

/-- Characterization of all bounded right-inverses of `fusionSynthesisCLM V v` for a fusion frame
`(V, v)`: `D_V ∘ A = 1` iff `A = C_V ∘ S_V⁻¹ + (1 - C_V ∘ S_V⁻¹ ∘ D_V) ∘ R` for some bounded
operator `R : H →L[𝕜] AmbientDirectSum H I`. -/
theorem rightInverse_fusionSynthesisCLM_iff
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (A : H →L[𝕜] AmbientDirectSum H I) :
    (fusionSynthesisCLM V v).comp A = 1 ↔
      ∃ R : H →L[𝕜] AmbientDirectSum H I,
        A = (fusionAnalysisCLM V v).comp ((fusionFrameEquiv hV).symm : H →L[𝕜] H) +
          (1 - (fusionAnalysisCLM V v).comp
            (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (fusionSynthesisCLM V v))).comp R := by
  set Sinv : H →L[𝕜] H := ((fusionFrameEquiv hV).symm : H →L[𝕜] H)
  set C := fusionAnalysisCLM V v
  set D := fusionSynthesisCLM V v
  have hDC : D.comp (C.comp Sinv) = 1 := synthesis_comp_analysis_comp_symm hV
  refine ⟨fun hA ↦ ⟨A, ?_⟩, fun ⟨R, hR⟩ ↦ ?_⟩
  · ext x
    have hDA : ∀ y : H, D (A y) = y := fun y ↦ by
      simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hA y
    simp only [add_apply, comp_apply, sub_apply, one_apply_eq_self, hDA]
    exact (add_sub_cancel _ _).symm
  · ext x
    have hDCy : ∀ y : H, D (C (Sinv y)) = y := fun y ↦ by
      simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hDC y
    simp only [hR, comp_apply, add_apply, sub_apply, one_apply_eq_self, map_add, map_sub, hDCy,
      sub_self, add_zero]

/-- Set equality form for the set of all bounded right-inverses of `fusionSynthesisCLM V v`. -/
theorem setOf_rightInverse_fusionSynthesisCLM
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    {A : H →L[𝕜] AmbientDirectSum H I | (fusionSynthesisCLM V v).comp A = 1} =
      Set.range fun R : H →L[𝕜] AmbientDirectSum H I ↦
        (fusionAnalysisCLM V v).comp ((fusionFrameEquiv hV).symm : H →L[𝕜] H) +
          (1 - (fusionAnalysisCLM V v).comp
            (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (fusionSynthesisCLM V v))).comp R := by
  ext A
  rw [Set.mem_ofPred_eq, Set.mem_range]
  simp only [eq_comm (b := A)]
  exact rightInverse_fusionSynthesisCLM_iff hV A

/-- For a fusion Riesz basis `(V, v)`, `C_V ∘ S_V⁻¹ ∘ D_V` coincides with the orthogonal projection
onto `subspaceDirectSumSubmodule V`. -/
theorem analysis_symm_synthesis_eq_starProjection_of_isFusionRieszBasis
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hRB : IsFusionRieszBasis V v)
    [(subspaceDirectSumSubmodule V).HasOrthogonalProjection] :
    (fusionAnalysisCLM V v).comp
        (((fusionFrameEquiv hRB.isFusionFrame).symm : H →L[𝕜] H).comp
          (fusionSynthesisCLM V v)) =
      (subspaceDirectSumSubmodule V).starProjection := by
  obtain ⟨α, β, hRBb⟩ := isFusionRieszBasis_iff.mp hRB
  obtain ⟨_, hker⟩ := hRBb.isFusionFrameWithBounds_and_ker
  set KV := subspaceDirectSumSubmodule V
  set P := (fusionAnalysisCLM V v).comp
    (((fusionFrameEquiv hRB.isFusionFrame).symm : H →L[𝕜] H).comp (fusionSynthesisCLM V v))
  have hC_mem : ∀ x : H, fusionAnalysisCLM V v x ∈ KV := fun x i ↦ by
    rw [isFusionAnalysisOp_iff.mp
      hRB.isFusionFrame.isBesselFusionSeq.isFusionAnalysisOp_fusionAnalysisCLM x i]
    exact Submodule.smul_mem (V i) _ ((V i).starProjection_apply_mem x)
  have hDP : ∀ g : AmbientDirectSum H I,
      fusionSynthesisCLM V v (P g) = fusionSynthesisCLM V v g := fun g ↦ by
    have hDC := synthesis_comp_analysis_comp_symm hRB.isFusionFrame
    have h1 := DFunLike.congr_fun hDC (fusionSynthesisCLM V v g)
    simpa only [P, comp_apply, one_apply_eq_self] using h1
  ext f
  have hf : f = KV.starProjection f + (f - KV.starProjection f) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hf]
  rw [map_add]
  have hperp : f - KV.starProjection f ∈ KVᗮ := KV.sub_starProjection_mem_orthogonal f
  have hD0 : fusionSynthesisCLM V v (f - KV.starProjection f) = 0 := by
    have hmem : f - KV.starProjection f ∈ LinearMap.ker (fusionSynthesisCLM V v).toLinearMap := by
      rwa [hker]
    exact hmem
  have hP_perp : P (f - KV.starProjection f) = 0 := by
    simp [P, hD0]
  have hP_kv : P (KV.starProjection f) = KV.starProjection f := by
    set g := KV.starProjection f
    have hdiff_ker : P g - g ∈ KVᗮ := by
      rw [← hker, LinearMap.mem_ker, coe_coe, map_sub, hDP g, sub_self]
    have hdiff_kv : P g - g ∈ KV :=
      KV.sub_mem (hC_mem _) (KV.starProjection_apply_mem f)
    have h0 : ⟪P g - g, P g - g⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal KV _).mp hdiff_ker _ hdiff_kv
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  rw [hP_kv, hP_perp, add_zero]

/-- For a fusion Riesz basis `(V, v)`, `1 - C_V ∘ S_V⁻¹ ∘ D_V` equals the orthogonal projection
onto `(subspaceDirectSumSubmodule V)ᗮ`. -/
theorem one_sub_analysis_symm_synthesis_of_isFusionRieszBasis
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hRB : IsFusionRieszBasis V v)
    [(subspaceDirectSumSubmodule V).HasOrthogonalProjection]
    [(subspaceDirectSumSubmodule V)ᗮ.HasOrthogonalProjection] :
    1 - (fusionAnalysisCLM V v).comp
        (((fusionFrameEquiv hRB.isFusionFrame).symm : H →L[𝕜] H).comp
          (fusionSynthesisCLM V v)) =
      (subspaceDirectSumSubmodule V)ᗮ.starProjection := by
  rw [analysis_symm_synthesis_eq_starProjection_of_isFusionRieszBasis hRB]
  ext f
  rw [sub_apply, one_apply_eq_self]
  have hy : f = (subspaceDirectSumSubmodule V).starProjection f +
      (f - (subspaceDirectSumSubmodule V).starProjection f) := (add_sub_cancel _ _).symm
  symm
  conv_lhs => rw [hy]
  rw [map_add, (subspaceDirectSumSubmodule V)ᗮ.starProjection_eq_self_iff.mpr
    ((subspaceDirectSumSubmodule V).sub_starProjection_mem_orthogonal f)]
  have h0 : (subspaceDirectSumSubmodule V)ᗮ.starProjection
      ((subspaceDirectSumSubmodule V).starProjection f) = 0 :=
    (subspaceDirectSumSubmodule V)ᗮ.starProjection_apply_eq_zero_iff.mpr
      (Submodule.le_orthogonal_orthogonal _
        ((subspaceDirectSumSubmodule V).starProjection_apply_mem f))
  rw [h0, zero_add]

end LeftRightInverses

/-! ### Component-Preserving Duals via Left-Inverses and `Q_{L, w}` -/

section ComponentPreservingLeftInverses

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

local instance instCompleteSpaceSubmoduleCP (U : Submodule 𝕜 H) [U.HasOrthogonalProjection] :
    CompleteSpace ↥U := by
  have hcl : IsClosed (U : Set H) := by
    rw [← U.range_starProjection]
    exact U.isIdempotentElem_starProjection.isClosed_range
  exact hcl.completeSpace_coe

omit [CompleteSpace H] in
/-- Range identity `(L ∘ M_i)(K_V^2) = (L ∘ C_{H, i}^*)(V_i)` for any bounded operator
`L : AmbientDirectSum H I →L[𝕜] H`. -/
theorem range_comp_coordProj_subspaceDirectSum_eq_map
    (V : I → Submodule 𝕜 H) (L : AmbientDirectSum H I →L[𝕜] H) (i : I) :
    LinearMap.range ((L.comp (coordProjCLM 𝕜 (fun _ : I ↦ H) i)).comp
        (subspaceDirectSumSubmodule V).subtypeL).toLinearMap =
      Submodule.map (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).toLinearMap (V i) := by
  ext y
  simp only [LinearMap.mem_range, coe_coe, comp_apply, Submodule.subtypeL_apply,
    Submodule.mem_map]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨(g : AmbientDirectSum H I) i, g.2 i, ?_⟩, fun ⟨x, hx, hy⟩ ↦ ?_⟩
  · rwa [coordProjCLM_apply_eq_coordAdjointCLM] at hg
  · refine ⟨⟨coordAdjointCLM 𝕜 (fun _ : I ↦ H) i x, fun j ↦ ?_⟩, ?_⟩
    · by_cases hji : j = i
      · subst hji; rw [coordAdjointCLM_apply_self]; exact hx
      · rw [coordAdjointCLM_apply_ne 𝕜 (fun _ : I ↦ H) i x hji]; exact (V j).zero_mem
    · rwa [coordProjCLM_apply_eq_coordAdjointCLM, coordAdjointCLM_apply_self]

/-- For a Bessel fusion sequence `(W, w)`, `D_W (M_i (K_W^2)) = W_i` for every `i : I`. -/
theorem range_synthesis_comp_coordProj_subspaceDirectSum
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (hW : IsBesselFusionSeq W w) (i : I) :
    LinearMap.range (((fusionSynthesisCLM W w).comp (coordProjCLM 𝕜 (fun _ : I ↦ H) i)).comp
        (subspaceDirectSumSubmodule W).subtypeL).toLinearMap = W i := by
  rw [range_comp_coordProj_subspaceDirectSum_eq_map,
    fusionSynthesisCLM_comp_coordAdjointCLM hW i]
  obtain ⟨_, hBW⟩ := isBesselFusionSeq_iff.mp hW
  have hwi : 0 < w i := (isBesselFusionSeqWithBound_iff.mp hBW).2.1 i
  ext y
  simp only [Submodule.mem_map, coe_coe, smul_apply]
  refine ⟨fun ⟨x, _, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hy]
    exact Submodule.smul_mem (W i) _ ((W i).starProjection_apply_mem x)
  · refine ⟨(((w i)⁻¹ : ℝ) : 𝕜) • y, Submodule.smul_mem (W i) _ hy, ?_⟩
    have hw_ne : (w i : 𝕜) ≠ 0 := by exact_mod_cast hwi.ne'
    rw [map_smul, (W i).starProjection_eq_self_iff.mpr hy, smul_smul, RCLike.ofReal_inv,
      mul_inv_cancel₀ hw_ne, one_smul]

/-- If `(W, w)` is a component-preserving `Q`-dual fusion frame of `(V, v)`, then `L = D_W ∘ Q` is
a bounded left-inverse of `C_V` satisfying `W_i = L(M_i(K_V^2)) = (L ∘ C_{H, i}^*)(V_i)` for every
`i : I`. -/
theorem subspace_eq_map_leftInverse_of_isCompPreservingDualFusionFrame
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I}
    (h : IsCompPreservingDualFusionFrame V v W w Q) :
    let L : AmbientDirectSum H I →L[𝕜] H := (fusionSynthesisCLM W w).comp Q
    L.comp (fusionAnalysisCLM V v) = 1 ∧
      (∀ i : I,
        W i = LinearMap.range ((L.comp (coordProjCLM 𝕜 (fun _ : I ↦ H) i)).comp
          (subspaceDirectSumSubmodule V).subtypeL).toLinearMap) ∧
      (∀ i : I,
        W i = Submodule.map (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).toLinearMap (V i)) := by
  obtain ⟨hQdual, hcp⟩ := isCompPreservingDualFusionFrame_iff.mp h
  obtain ⟨_, hWf, hcomp⟩ := isQDualFusionFrame_iff.mp hQdual
  let L : AmbientDirectSum H I →L[𝕜] H := (fusionSynthesisCLM W w).comp Q
  have hLC : L.comp (fusionAnalysisCLM V v) = 1 := by
    rwa [ContinuousLinearMap.comp_assoc]
  have hrange : ∀ i : I,
      W i = LinearMap.range ((L.comp (coordProjCLM 𝕜 (fun _ : I ↦ H) i)).comp
        (subspaceDirectSumSubmodule V).subtypeL).toLinearMap := fun i ↦ by
    have hDW_W := range_synthesis_comp_coordProj_subspaceDirectSum hWf.isBesselFusionSeq i
    rw [← hDW_W]
    have hmap :
        LinearMap.range (((fusionSynthesisCLM W w).comp (coordProjCLM 𝕜 (fun _ : I ↦ H) i)).comp
            (subspaceDirectSumSubmodule W).subtypeL).toLinearMap =
          Submodule.map (fusionSynthesisCLM W w).toLinearMap
            (LinearMap.range ((coordProjCLM 𝕜 (fun _ : I ↦ H) i).comp
              (subspaceDirectSumSubmodule W).subtypeL).toLinearMap) := by
      ext y; simp only [LinearMap.mem_range, Submodule.mem_map, coe_coe, comp_apply]
      exact ⟨by rintro ⟨g, rfl⟩; exact ⟨_, ⟨g, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩⟩
    have hmapV :
        LinearMap.range ((L.comp (coordProjCLM 𝕜 (fun _ : I ↦ H) i)).comp
            (subspaceDirectSumSubmodule V).subtypeL).toLinearMap =
          Submodule.map (fusionSynthesisCLM W w).toLinearMap
            (LinearMap.range ((Q.comp (coordProjCLM 𝕜 (fun _ : I ↦ H) i)).comp
              (subspaceDirectSumSubmodule V).subtypeL).toLinearMap) := by
      ext y; simp only [L, LinearMap.mem_range, Submodule.mem_map, coe_coe, comp_apply]
      exact ⟨by rintro ⟨g, rfl⟩; exact ⟨_, ⟨g, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩⟩
    rw [hmap, ← hcp i, ← hmapV]
  exact ⟨hLC, hrange, fun i ↦ (hrange i).trans
    (range_comp_coordProj_subspaceDirectSum_eq_map V L i)⟩

/-- Diagonal blocks `i ↦ w_i⁻¹ • (L ∘ C_{H, i}^*)` of the operator `Q_{L, w}`. -/
@[expose]
def leftInvDualBlocks (L : AmbientDirectSum H I →L[𝕜] H) (w : I → ℝ) (i : I) : H →L[𝕜] H :=
  (((w i)⁻¹ : ℝ) : 𝕜) • (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i))

omit [CompleteSpace H] in
/-- Evaluation of `leftInvDualBlocks` at a vector `x : H`. -/
@[simp]
theorem leftInvDualBlocks_apply (L : AmbientDirectSum H I →L[𝕜] H) (w : I → ℝ) (i : I) (x : H) :
    leftInvDualBlocks L w i x = (((w i)⁻¹ : ℝ) : 𝕜) • L (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i x) :=
  rfl

omit [CompleteSpace H] in
/-- Evaluation of `leftInvDualBlocks` via `coordProjCLM`: `leftInvDualBlocks L w i (f i)` equals
`w_i⁻¹ • L (M_i f)`. -/
theorem leftInvDualBlocks_apply_eq_coordProj (L : AmbientDirectSum H I →L[𝕜] H) (w : I → ℝ)
    (f : AmbientDirectSum H I) (i : I) :
    leftInvDualBlocks L w i (f i) =
      (((w i)⁻¹ : ℝ) : 𝕜) • L (coordProjCLM 𝕜 (fun _ : I ↦ H) i f) := by
  rw [leftInvDualBlocks, smul_apply, comp_apply, ← coordProjCLM_apply_eq_coordAdjointCLM]

/-- Bounded block-diagonal operator `Q_{L, w}` associated to `L : AmbientDirectSum H I →L[𝕜] H` and
weights `w : I → ℝ`. -/
@[expose]
def leftInvDualOp (L : AmbientDirectSum H I →L[𝕜] H) (w : I → ℝ)
    (hQ : BddAbove (Set.range fun i ↦ ‖leftInvDualBlocks L w i‖)) :
    AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I :=
  blockDiagCLM (leftInvDualBlocks L w) hQ

omit [CompleteSpace H] in
/-- Coordinate evaluation of `leftInvDualOp`. -/
@[simp]
theorem leftInvDualOp_apply (L : AmbientDirectSum H I →L[𝕜] H) (w : I → ℝ)
    (hQ : BddAbove (Set.range fun i ↦ ‖leftInvDualBlocks L w i‖))
    (g : AmbientDirectSum H I) (i : I) :
    (leftInvDualOp L w hQ g : I → H) i = leftInvDualBlocks L w i ((g : I → H) i) :=
  blockDiagCLM_apply (V := fun _ : I ↦ H) (leftInvDualBlocks L w) hQ g i

omit [CompleteSpace H] in
/-- Uniform lower bound `δ ≤ w_i` (`δ > 0`) implies uniform norm boundedness of `leftInvDualBlocks`
by `δ⁻¹ * ‖L‖`. -/
theorem bddAbove_leftInvDualBlocks_of_lowerBound (L : AmbientDirectSum H I →L[𝕜] H) {w : I → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ i, δ ≤ w i) :
    BddAbove (Set.range fun i ↦ ‖leftInvDualBlocks L w i‖) := by
  refine ⟨δ⁻¹ * ‖L‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  have hwi : 0 < w i := hδ.trans_le (hw i)
  rw [leftInvDualBlocks, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hwi)]
  have hnorm_comp : ‖L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)‖ ≤ ‖L‖ :=
    (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).opNorm_le_bound (norm_nonneg L) fun x ↦ by
      simpa only [comp_apply, norm_coordAdjointCLM_apply] using
        L.le_opNorm (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i x)
  exact mul_le_mul (inv_anti₀ hδ (hw i)) hnorm_comp (norm_nonneg _) (inv_nonneg.mpr hδ.le)

omit [CompleteSpace H] in
/-- Norm bound `‖leftInvDualOp L w hQ‖ ≤ δ⁻¹ * ‖L‖` when `0 < δ ≤ w_i` for all `i : I`. -/
theorem opNorm_leftInvDualOp_le (L : AmbientDirectSum H I →L[𝕜] H) {w : I → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ i, δ ≤ w i) :
    ‖leftInvDualOp L w (bddAbove_leftInvDualBlocks_of_lowerBound L hδ hw)‖ ≤ δ⁻¹ * ‖L‖ := by
  rw [leftInvDualOp, norm_blockDiagCLM]
  refine Real.iSup_le (fun i ↦ ?_) (by positivity)
  rw [leftInvDualBlocks, norm_smul, RCLike.norm_ofReal,
    abs_of_pos (inv_pos.mpr (hδ.trans_le (hw i)))]
  exact mul_le_mul (inv_anti₀ hδ (hw i))
    ((L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).opNorm_le_bound (norm_nonneg L) fun x ↦ by
      simpa only [comp_apply, norm_coordAdjointCLM_apply] using
        L.le_opNorm (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i x))
    (norm_nonneg _) (inv_nonneg.mpr hδ.le)

/-- Quantitative Moore–Penrose / reduced-minimum-modulus bound (Remark `9(b)(1)`): for `L ≠ 0`,
`(W, w)` with `W_i = (L ∘ C_{H, i}^*)(V_i)` is a Bessel fusion sequence
with explicit Bessel fusion bound `δ⁻¹ * ‖L‖ ^ 2`. -/
theorem isBesselFusionSeqWithBound_of_leftInverse_moorePenrose
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (hw : ∀ i, 0 < w i) (L : AmbientDirectSum H I →L[𝕜] H) (hL_ne : L ≠ 0)
    (hW_def : ∀ i, W i = Submodule.map (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).toLinearMap
      (V i))
    (hLi_closed : ∀ i,
      IsClosed (((L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).comp (V i).subtypeL).range :
        Set H))
    {δ : ℝ} (hδ : 0 < δ)
    (hmod : ∀ i,
      w i ^ 2 *
        ‖(((L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).comp (V i).subtypeL).moorePenrose
          (hLi_closed i))‖ ^ 2 ≤ δ⁻¹) :
    IsBesselFusionSeqWithBound W w (δ⁻¹ * ‖L‖ ^ 2) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hVcomp : ∀ i, CompleteSpace ↥(V i) :=
    fun i ↦ completeSpace_of_hasOrthogonalProjection_df (V i)
  let Li (i : I) : ↥(V i) →L[𝕜] H :=
    (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).comp (V i).subtypeL
  have hLi_range (i : I) : (Li i).range = W i := by
    rw [hW_def i]; ext y; simp [Li, LinearMap.mem_range, Submodule.mem_map]
  have hB_pos : 0 < δ⁻¹ * ‖L‖ ^ 2 :=
    mul_pos (inv_pos.mpr hδ) (sq_pos_of_pos (norm_pos_iff.mpr hL_ne))
  refine isBesselFusionSeqWithBound_iff.mpr
    ⟨hB_pos, hw, InnerProductSpace.isGBesselWithBound_iff.mpr ⟨hB_pos.le, fun g ↦ ?_⟩⟩
  have hterm_le : ∀ i : I,
      ‖FusionFrame.fusionGFamily W w i g‖ ^ 2 ≤ δ⁻¹ * ‖(L.adjoint g : I → H) i‖ ^ 2 := fun i ↦ by
    classical
    set yi : H := (W i).starProjection g
    have hyi_mem : yi ∈ (Li i).range := by rw [hLi_range i]; exact (W i).starProjection_apply_mem g
    set xi : ↥(V i) := (Li i).moorePenrose (hLi_closed i) yi
    have hLi_xi : Li i xi = yi := (Li i).apply_moorePenrose_of_mem_range (hLi_closed i) hyi_mem
    have hxi_norm : ‖xi‖ ≤ ‖(Li i).moorePenrose (hLi_closed i)‖ * ‖yi‖ :=
      ((Li i).moorePenrose (hLi_closed i)).le_opNorm yi
    have hinner : ⟪(xi : H), (L.adjoint g : I → H) i⟫_𝕜 = (‖yi‖ : 𝕜) ^ 2 := by
      calc ⟪(xi : H), (L.adjoint g : I → H) i⟫_𝕜
          = ⟪coordAdjointCLM 𝕜 (fun _ : I ↦ H) i (xi : H), L.adjoint g⟫_𝕜 := by
            rw [coordAdjointCLM_eq_single, lp.inner_single_left]
        _ = ⟪Li i xi, g⟫_𝕜 := by rw [L.adjoint_inner_right]; rfl
        _ = ⟪yi, g⟫_𝕜 := by rw [hLi_xi]
        _ = (‖yi‖ : 𝕜) ^ 2 := by
            conv_lhs => rw [show g = yi + (g - yi) from (add_sub_cancel _ _).symm]
            have h0 : ⟪yi, g - yi⟫_𝕜 = 0 :=
              (Submodule.mem_orthogonal (W i) (g - yi)).mp
                ((W i).sub_starProjection_mem_orthogonal g) yi ((W i).starProjection_apply_mem g)
            rw [inner_add_right, h0, add_zero, inner_self_eq_norm_sq_to_K]
    have hcs : ‖yi‖ ^ 2 ≤ ‖xi‖ * ‖(L.adjoint g : I → H) i‖ := by
      have h1 := norm_inner_le_norm (𝕜 := 𝕜) (xi : H) ((L.adjoint g : I → H) i)
      rwa [hinner, norm_pow, RCLike.norm_ofReal, abs_norm, Submodule.norm_coe] at h1
    have hyi_sq : ‖yi‖ ^ 2 ≤
        (‖(Li i).moorePenrose (hLi_closed i)‖ * ‖(L.adjoint g : I → H) i‖) ^ 2 := by
      have hprod := hcs.trans (mul_le_mul_of_nonneg_right hxi_norm (norm_nonneg _))
      nlinarith [sq_nonneg (‖yi‖ -
        ‖(Li i).moorePenrose (hLi_closed i)‖ * ‖(L.adjoint g : I → H) i‖)]
    rw [FusionFrame.fusionGFamily_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos (hw i), mul_pow]
    calc w i ^ 2 * ‖yi‖ ^ 2
        ≤ w i ^ 2 * (‖(Li i).moorePenrose (hLi_closed i)‖ * ‖(L.adjoint g : I → H) i‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hyi_sq (sq_nonneg _)
      _ = (w i ^ 2 * ‖(Li i).moorePenrose (hLi_closed i)‖ ^ 2) * ‖(L.adjoint g : I → H) i‖ ^ 2 :=
          by ring
      _ ≤ δ⁻¹ * ‖(L.adjoint g : I → H) i‖ ^ 2 := mul_le_mul_of_nonneg_right (hmod i) (sq_nonneg _)
  have hl2 := InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp (L.adjoint g).2
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hnorm_adj : ‖L.adjoint g‖ ^ 2 = ∑' i : I, ‖(L.adjoint g : I → H) i‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (L.adjoint g)
    rw [h2] at hn; simpa only [Real.rpow_two] using hn
  have hsum_fg : Summable (fun i ↦ ‖FusionFrame.fusionGFamily W w i g‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le (hl2.mul_left δ⁻¹)
  refine ⟨hsum_fg, ?_⟩
  calc (∑' i, ‖FusionFrame.fusionGFamily W w i g‖ ^ 2)
      ≤ ∑' i, δ⁻¹ * ‖(L.adjoint g : I → H) i‖ ^ 2 :=
        hsum_fg.tsum_le_tsum hterm_le (hl2.mul_left δ⁻¹)
    _ = δ⁻¹ * ‖L.adjoint g‖ ^ 2 := by rw [tsum_mul_left, hnorm_adj]
    _ ≤ δ⁻¹ * (‖L.adjoint‖ * ‖g‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (L.adjoint.le_opNorm g) 2) (inv_nonneg.mpr hδ.le)
    _ = (δ⁻¹ * ‖L‖ ^ 2) * ‖g‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]; ring

/-- Sufficient Moore–Penrose / reduced-minimum-modulus condition for `(W, w)` with
`W_i = (L ∘ C_{H, i}^*)(V_i)` to be a Bessel fusion sequence. -/
theorem isBesselFusionSeq_of_leftInverse_moorePenrose
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (hw : ∀ i, 0 < w i) (L : AmbientDirectSum H I →L[𝕜] H)
    (hW_def : ∀ i, W i = Submodule.map (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).toLinearMap
      (V i))
    (hLi_closed : ∀ i,
      IsClosed (((L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).comp (V i).subtypeL).range :
        Set H))
    {δ : ℝ} (hδ : 0 < δ)
    (hmod : ∀ i,
      w i ^ 2 *
        ‖(((L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).comp (V i).subtypeL).moorePenrose
          (hLi_closed i))‖ ^ 2 ≤ δ⁻¹) :
    IsBesselFusionSeq W w := by
  by_cases hL0 : L = 0
  · refine isBesselFusionSeq_iff.mpr ⟨1, isBesselFusionSeqWithBound_iff.mpr
      ⟨zero_lt_one, hw, InnerProductSpace.isGBesselWithBound_iff.mpr ⟨zero_le_one, fun g ↦ ?_⟩⟩⟩
    have hW0 : ∀ i, W i = ⊥ := fun i ↦ by rw [hW_def i, hL0]; simp
    have hzero : (fun i ↦ ‖FusionFrame.fusionGFamily W w i g‖ ^ 2) = fun _ ↦ 0 :=
      funext fun i ↦ by simp [FusionFrame.fusionGFamily_apply, hW0 i]
    rw [hzero]
    exact ⟨summable_zero, by simp [one_mul]⟩
  · exact isBesselFusionSeq_iff.mpr
      ⟨_, isBesselFusionSeqWithBound_of_leftInverse_moorePenrose hw L hL0 hW_def hLi_closed hδ hmod⟩

/-- Action of `D_W ∘ Q_{L, w}` on `subspaceDirectSumSubmodule V` agrees with `L` when
`W_i = (L ∘ C_{H, i}^*)(V_i)`. -/
theorem synthesis_comp_leftInvDualOp_eq_on_subspaceDirectSum
    {V : I → Submodule 𝕜 H} {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection]
    {w : I → ℝ} (L : AmbientDirectSum H I →L[𝕜] H)
    (hW_def : ∀ i, W i = Submodule.map (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).toLinearMap
      (V i))
    (hW : IsBesselFusionSeq W w)
    (hQ : BddAbove (Set.range fun i ↦ ‖leftInvDualBlocks L w i‖))
    {g : AmbientDirectSum H I} (hg : g ∈ subspaceDirectSumSubmodule V) :
    fusionSynthesisCLM W w (leftInvDualOp L w hQ g) = L g := by
  obtain ⟨_, hBW⟩ := isBesselFusionSeq_iff.mp hW
  have hw : ∀ i, 0 < w i := (isBesselFusionSeqWithBound_iff.mp hBW).2.1
  have hs1 := (isFusionSynthesisOp_iff.mp hW.isFusionSynthesisOp_fusionSynthesisCLM)
    (leftInvDualOp L w hQ g)
  have hs2 := L.hasSum (hasSum_coordAdjointCLM (𝕜 := 𝕜) (V := fun _ : I ↦ H) g)
  refine hs1.unique (hs2.congr_fun fun i ↦ ?_)
  have hmem : L (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i ((g : I → H) i)) ∈ W i := by
    rw [hW_def i]; exact ⟨(g : I → H) i, hg i, rfl⟩
  have hwi : (w i : 𝕜) ≠ 0 := by exact_mod_cast (hw i).ne'
  dsimp only
  rw [leftInvDualOp_apply, leftInvDualBlocks, smul_apply, comp_apply, map_smul,
    (W i).starProjection_eq_self_iff.mpr hmem, smul_smul, RCLike.ofReal_inv, mul_inv_cancel₀ hwi,
    one_smul]

/-- Reciprocal component-preserving duality construction: if `(V, v)` is a fusion frame,
`L ∘ C_V = 1`, `W_i = (L ∘ C_{H, i}^*)(V_i)`, `(W, w)` is a Bessel fusion sequence, and `Q_{L, w}`
is bounded, then `(W, w)` is a component-preserving `leftInvDualOp L w hQ`-dual fusion frame of
`(V, v)`. -/
theorem isCompPreservingDualFusionFrame_leftInvDualOp
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (hV : IsFusionFrame V v)
    {L : AmbientDirectSum H I →L[𝕜] H} (hL : L.comp (fusionAnalysisCLM V v) = 1)
    (hW_def : ∀ i, W i = Submodule.map (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).toLinearMap
      (V i))
    (hW : IsBesselFusionSeq W w)
    (hQ : BddAbove (Set.range fun i ↦ ‖leftInvDualBlocks L w i‖)) :
    IsCompPreservingDualFusionFrame V v W w (leftInvDualOp L w hQ) := by
  obtain ⟨_, hBW⟩ := isBesselFusionSeq_iff.mp hW
  have hw : ∀ i, 0 < w i := (isBesselFusionSeqWithBound_iff.mp hBW).2.1
  have hDC : (fusionSynthesisCLM W w).comp
      ((leftInvDualOp L w hQ).comp (fusionAnalysisCLM V v)) = 1 := by
    ext f
    rw [comp_apply, comp_apply, one_apply_eq_self]
    have hCV_mem : fusionAnalysisCLM V v f ∈ subspaceDirectSumSubmodule V := fun i ↦ by
      rw [isFusionAnalysisOp_iff.mp hV.isBesselFusionSeq.isFusionAnalysisOp_fusionAnalysisCLM f i]
      exact Submodule.smul_mem (V i) _ ((V i).starProjection_apply_mem f)
    rw [synthesis_comp_leftInvDualOp_eq_on_subspaceDirectSum L hW_def hW hQ hCV_mem]
    simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hL f
  obtain ⟨_, _, hQdual, _⟩ :=
    isQDualFusionFrame_of_bessel_comp_eq_one hV.isBesselFusionSeq hW hDC
  refine isCompPreservingDualFusionFrame_iff.mpr ⟨hQdual, fun j ↦ ?_⟩
  ext g
  simp only [LinearMap.mem_range, coe_coe, comp_apply, Submodule.subtypeL_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hxj : L (coordAdjointCLM 𝕜 (fun _ : I ↦ H) j ((x : AmbientDirectSum H I) j)) ∈ W j := by
      rw [hW_def j]; exact ⟨(x : AmbientDirectSum H I) j, x.2 j, rfl⟩
    let wvec : AmbientDirectSum H I :=
      coordAdjointCLM 𝕜 (fun _ : I ↦ H) j
        ((((w j)⁻¹ : ℝ) : 𝕜) •
          L (coordAdjointCLM 𝕜 (fun _ : I ↦ H) j ((x : AmbientDirectSum H I) j)))
    have hwvec_mem : wvec ∈ subspaceDirectSumSubmodule W := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; rw [coordAdjointCLM_apply_self]; exact Submodule.smul_mem (W k) _ hxj
      · rw [coordAdjointCLM_apply_ne 𝕜 (fun _ : I ↦ H) j _ hkj]; exact (W k).zero_mem
    refine ⟨⟨wvec, hwvec_mem⟩, ?_⟩
    rw [← hx]
    ext k
    rw [leftInvDualOp_apply]
    by_cases hkj : k = j
    · subst hkj
      rw [coordProjCLM_apply_self, coordProjCLM_apply_self, coordAdjointCLM_apply_self,
        leftInvDualBlocks, smul_apply, comp_apply]
    · rw [coordProjCLM_apply_ne 𝕜 (fun _ : I ↦ H) j wvec hkj,
        coordProjCLM_apply_ne 𝕜 (fun _ : I ↦ H) j (x : AmbientDirectSum H I) hkj, map_zero]
  · have hyj : (y : AmbientDirectSum H I) j ∈ W j := y.2 j
    rw [hW_def j] at hyj
    obtain ⟨v0, hv0, hLv0⟩ := hyj
    let vvec : AmbientDirectSum H I := coordAdjointCLM 𝕜 (fun _ : I ↦ H) j ((w j : 𝕜) • v0)
    have hvvec_mem : vvec ∈ subspaceDirectSumSubmodule V := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; rw [coordAdjointCLM_apply_self]; exact Submodule.smul_mem (V k) _ hv0
      · rw [coordAdjointCLM_apply_ne 𝕜 (fun _ : I ↦ H) j _ hkj]; exact (V k).zero_mem
    refine ⟨⟨vvec, hvvec_mem⟩, ?_⟩
    rw [← hy]
    ext k
    rw [leftInvDualOp_apply]
    by_cases hkj : k = j
    · subst hkj
      have hwj : (w k : 𝕜) ≠ 0 := by exact_mod_cast (hw k).ne'
      rw [coordProjCLM_apply_self, coordProjCLM_apply_self, coordAdjointCLM_apply_self,
        leftInvDualBlocks, smul_apply, comp_apply, map_smul, map_smul]
      change (((w k)⁻¹ : ℝ) : 𝕜) • ((w k : 𝕜) •
          (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) k)) v0) = (y : AmbientDirectSum H I) k
      rw [smul_smul, RCLike.ofReal_inv, inv_mul_cancel₀ hwj, one_smul]
      exact hLv0
    · rw [coordProjCLM_apply_ne 𝕜 (fun _ : I ↦ H) j vvec hkj, map_zero,
        coordProjCLM_apply_ne 𝕜 (fun _ : I ↦ H) j (y : AmbientDirectSum H I) hkj]

/-- Characterization of component-preserving dual fusion frames for semi-normalized weights `w`:
`(W, w)` is a component-preserving `Q`-dual fusion frame of `(V, v)` for some `Q` if and only if
`(W, w)` is a Bessel fusion sequence with `W_i = (L ∘ C_{H, i}^*)(V_i)` for some bounded
left-inverse `L` of `C_V`. -/
theorem exists_isCompPreservingDualFusionFrame_iff_leftInverse
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ} {m M : ℝ}
    (hV : IsFusionFrame V v) (hw : IsSemiNormalizedWeights w m M) :
    (∃ Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I,
        IsCompPreservingDualFusionFrame V v W w Q) ↔
      IsBesselFusionSeq W w ∧
        ∃ L : AmbientDirectSum H I →L[𝕜] H,
          L.comp (fusionAnalysisCLM V v) = 1 ∧
          ∀ i, W i = Submodule.map (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).toLinearMap
            (V i) := by
  obtain ⟨hm, _, hwmM⟩ := isSemiNormalizedWeights_iff.mp hw
  refine ⟨fun ⟨Q, hcp⟩ ↦ ?_, fun ⟨hWbess, L, hL, hW_def⟩ ↦ ?_⟩
  · have hWf := (isQDualFusionFrame_iff.mp (isCompPreservingDualFusionFrame_iff.mp hcp).1).2.1
    obtain ⟨hLC, _, hmap⟩ := subspace_eq_map_leftInverse_of_isCompPreservingDualFusionFrame hcp
    exact ⟨hWf.isBesselFusionSeq, (fusionSynthesisCLM W w).comp Q, hLC, hmap⟩
  · have hQ := bddAbove_leftInvDualBlocks_of_lowerBound L hm fun i ↦ (hwmM i).1
    exact ⟨leftInvDualOp L w hQ,
      isCompPreservingDualFusionFrame_leftInvDualOp hV hL hW_def hWbess hQ⟩

/-- In finite dimensions over a finite index set, every bounded left-inverse `L` of `C_V` and any
positive weights `w` yield a component-preserving dual fusion frame `W_i = (L ∘ C_{H, i}^*)(V_i)`
satisfying `(D_W ∘ Q_{L, w})|_{K_V^2} = L|_{K_V^2}`. -/
theorem exists_isCompPreservingDualFusionFrame_of_leftInverse_finiteDimensional
    [FiniteDimensional 𝕜 H] [Finite I]
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v)
    {L : AmbientDirectSum H I →L[𝕜] H} (hL : L.comp (fusionAnalysisCLM V v) = 1)
    {w : I → ℝ} (hw : ∀ i, 0 < w i) :
    let W : I → Submodule 𝕜 H := fun i ↦
      Submodule.map (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).toLinearMap (V i)
    have : ∀ i, (W i).HasOrthogonalProjection := fun i ↦ by
      have : CompleteSpace ↥(W i) := FiniteDimensional.completeSpace 𝕜 ↥(W i)
      infer_instance
    ∃ hQ : BddAbove (Set.range fun i ↦ ‖leftInvDualBlocks L w i‖),
      IsCompPreservingDualFusionFrame V v W w (leftInvDualOp L w hQ) ∧
      ∀ g ∈ subspaceDirectSumSubmodule V,
        fusionSynthesisCLM W w (leftInvDualOp L w hQ g) = L g := by
  have : Fintype I := Fintype.ofFinite I
  let W : I → Submodule 𝕜 H := fun i ↦
    Submodule.map (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).toLinearMap (V i)
  have hWproj : ∀ i, (W i).HasOrthogonalProjection := fun i ↦ by
    have : CompleteSpace ↥(W i) := FiniteDimensional.completeSpace 𝕜 ↥(W i)
    infer_instance
  have hQ : BddAbove (Set.range fun i ↦ ‖leftInvDualBlocks L w i‖) :=
    (Set.finite_range _).bddAbove
  have hWbess : IsBesselFusionSeq W w := by
    let B : ℝ := (∑ i : I, w i ^ 2) + 1
    have hB_pos : 0 < B :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)) zero_lt_one
    refine isBesselFusionSeq_iff.mpr ⟨B, isBesselFusionSeqWithBound_iff.mpr
      ⟨hB_pos, hw, InnerProductSpace.isGBesselWithBound_iff.mpr ⟨hB_pos.le, fun f ↦ ?_⟩⟩⟩
    refine ⟨hasSum_fintype _ |>.summable, ?_⟩
    rw [tsum_fintype]
    calc (∑ i : I, ‖FusionFrame.fusionGFamily W w i f‖ ^ 2)
        ≤ ∑ i : I, w i ^ 2 * ‖f‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [FusionFrame.fusionGFamily_apply, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) ((W i).norm_starProjection_apply_le f) 2)
            (sq_nonneg _)
      _ = (∑ i : I, w i ^ 2) * ‖f‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ B * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  exact ⟨hQ,
    isCompPreservingDualFusionFrame_leftInvDualOp hV hL (fun _ ↦ rfl) hWbess hQ,
    fun g hg ↦ synthesis_comp_leftInvDualOp_eq_on_subspaceDirectSum L (fun _ ↦ rfl) hWbess hQ hg⟩

/-- If `(W, w)` is a block-diagonal `Q`-dual with `L = D_W ∘ Q`, then
`Q_{L, w} = (⨁_i π_{W_i}) ∘ Q`. -/
theorem leftInvDualOp_synthesis_comp_eq
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (Q : I → (H →L[𝕜] H)) (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖))
    (hW : IsBesselFusionSeq W w)
    (hQL : BddAbove (Set.range fun i ↦
      ‖leftInvDualBlocks ((fusionSynthesisCLM W w).comp (blockDiagCLM Q hQ)) w i‖)) :
    leftInvDualOp ((fusionSynthesisCLM W w).comp (blockDiagCLM Q hQ)) w hQL =
      blockDiagCLM (fun i ↦ (W i).starProjection.comp (Q i))
        (by
          obtain ⟨C, hC⟩ := hQ
          refine ⟨max C 0, ?_⟩
          rintro _ ⟨i, rfl⟩
          dsimp only
          refine ((W i).starProjection.comp (Q i)).opNorm_le_bound (le_max_right C 0) fun x ↦ ?_
          calc ‖(W i).starProjection (Q i x)‖ ≤ ‖Q i x‖ := (W i).norm_starProjection_apply_le _
            _ ≤ ‖Q i‖ * ‖x‖ := (Q i).le_opNorm x
            _ ≤ max C 0 * ‖x‖ :=
                mul_le_mul_of_nonneg_right ((hC ⟨i, rfl⟩).trans (le_max_left C 0))
                  (norm_nonneg x)) := by
  obtain ⟨_, hBW⟩ := isBesselFusionSeq_iff.mp hW
  have hw : ∀ i, 0 < w i := (isBesselFusionSeqWithBound_iff.mp hBW).2.1
  rw [leftInvDualOp]
  refine blockDiagCLM_congr (funext fun i ↦ ?_) _ _
  ext x
  have hwi : (w i : 𝕜) ≠ 0 := by exact_mod_cast (hw i).ne'
  have hblk : blockDiagCLM Q hQ (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i x) =
      coordAdjointCLM 𝕜 (fun _ : I ↦ H) i (Q i x) := by
    ext j
    have hbj := blockDiagCLM_apply (V := fun _ : I ↦ H) Q hQ
      (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i x) j
    by_cases hji : j = i
    · subst hji; rw [hbj, coordAdjointCLM_apply_self, coordAdjointCLM_apply_self]
    · rw [hbj, coordAdjointCLM_apply_ne 𝕜 (fun _ : I ↦ H) i x hji, map_zero,
        coordAdjointCLM_apply_ne 𝕜 (fun _ : I ↦ H) i (Q i x) hji]
  have hDW := DFunLike.congr_fun (fusionSynthesisCLM_comp_coordAdjointCLM hW i) (Q i x)
  rw [comp_apply] at hDW
  rw [leftInvDualBlocks, smul_apply, comp_apply, comp_apply, hblk, hDW, smul_apply, smul_smul,
    RCLike.ofReal_inv, inv_mul_cancel₀ hwi, one_smul, comp_apply]

end ComponentPreservingLeftInverses

/-! ### Dual Fusion Frame Systems from Left-Inverses -/

section DualSystemsFromLeftInverses

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

local instance instCompleteSpaceSubmoduleDS (U : Submodule 𝕜 H) [U.HasOrthogonalProjection] :
    CompleteSpace ↥U := by
  have hcl : IsClosed (U : Set H) := by
    rw [← U.range_starProjection]
    exact U.isIdempotentElem_starProjection.isClosed_range
  exact hcl.completeSpace_coe

local instance instFactOneLeTwoDS : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] in
private lemma isHilbertFrame_inv_smul {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {φ : ι → E} {A B c : ℝ} (hφ : InnerProductSpace.IsHilbertFrame 𝕜 φ A B) (hc : 0 < c) :
    InnerProductSpace.IsHilbertFrame 𝕜 (fun j ↦ ((c⁻¹ : ℝ) : 𝕜) • φ j) (A / c ^ 2) (B / c ^ 2) := by
  obtain ⟨hA, hAB, hfb⟩ := InnerProductSpace.isHilbertFrame_iff.mp hφ
  rw [InnerProductSpace.isHilbertFrame_iff]
  refine ⟨div_pos hA (sq_pos_of_pos hc), div_le_div_of_nonneg_right hAB (sq_nonneg c), fun v0 ↦ ?_⟩
  obtain ⟨hs, hlo, hhi⟩ := hfb v0
  have hfun : (fun j : ι ↦ ‖⟪((c⁻¹ : ℝ) : 𝕜) • φ j, v0⟫_𝕜‖ ^ 2) =
      fun j : ι ↦ (c ^ 2)⁻¹ * ‖⟪φ j, v0⟫_𝕜‖ ^ 2 := funext fun j ↦ by
    rw [inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, inv_pow]
  rw [hfun]
  refine ⟨hs.mul_left _, ?_, ?_⟩
  · rw [tsum_mul_left, div_eq_inv_mul A, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr (sq_nonneg c))
  · rw [tsum_mul_left, div_eq_inv_mul B, mul_assoc]
    exact mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr (sq_nonneg c))

omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] in
private lemma moorePenrose_ne_zero_of_ne_zero {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT_cl : IsClosed (T.range : Set F)) (hne : T ≠ 0) :
    T.moorePenrose hT_cl ≠ 0 :=
  fun h0 ↦ hne <| ContinuousLinearMap.ext fun x ↦ by
    have hx := (T.apply_moorePenrose_of_mem_range hT_cl ⟨x, rfl⟩).symm
    rwa [h0, zero_apply, map_zero] at hx

omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] in
private lemma isHilbertFrame_image_closed_range
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {φ : ι → E} {A B : ℝ} (hφ : InnerProductSpace.IsHilbertFrame 𝕜 φ A B)
    (T : E →L[𝕜] F) (hT_closed : IsClosed (T.range : Set F))
    [T.range.HasOrthogonalProjection]
    {M : ℝ} (hM : 0 < M) (hMP : ‖T.moorePenrose hT_closed‖ ≤ M) (hT_ne : T ≠ 0) :
    let ψ : ι → ↥T.range := fun j ↦ ⟨T (φ j), ⟨φ j, rfl⟩⟩
    InnerProductSpace.IsHilbertFrame 𝕜 ψ (M⁻¹ ^ 2 * A) (‖T‖ ^ 2 * B) := by
  intro ψ
  obtain ⟨hA, hAB, hfb⟩ := InnerProductSpace.isHilbertFrame_iff.mp hφ
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT_ne
  have hMP_adj : (T.moorePenrose hT_closed).adjoint.comp T.adjoint = T.range.starProjection := by
    have h := congr_arg ContinuousLinearMap.adjoint
      (T.comp_moorePenrose_eq_starProjection_range hT_closed)
    rwa [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_starProjection T.range).adjoint_eq] at h
  have h1_le_MT : 1 ≤ M * ‖T‖ := by
    have ⟨x, hx⟩ : ∃ x : E, T x ≠ 0 := by
      by_contra! h0; exact hT_ne (ContinuousLinearMap.ext h0)
    have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hx
    have hfix : (T.moorePenrose hT_closed).adjoint (T.adjoint (T x)) = T x := by
      have h1 := DFunLike.congr_fun hMP_adj (T x)
      have hp : T.range.starProjection (T x) = T x :=
        T.range.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
      rw [comp_apply, hp] at h1
      exact h1
    have hn : ‖T x‖ ≤ M * (‖T‖ * ‖T x‖) := by
      calc ‖T x‖ = ‖(T.moorePenrose hT_closed).adjoint (T.adjoint (T x))‖ := by rw [hfix]
        _ ≤ ‖(T.moorePenrose hT_closed).adjoint‖ * ‖T.adjoint (T x)‖ :=
            (T.moorePenrose hT_closed).adjoint.le_opNorm _
        _ = ‖T.moorePenrose hT_closed‖ * ‖T.adjoint (T x)‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ M * (‖T.adjoint‖ * ‖T x‖) :=
            mul_le_mul hMP (T.adjoint.le_opNorm (T x)) (norm_nonneg _) hM.le
        _ = M * (‖T‖ * ‖T x‖) := by rw [LinearIsometryEquiv.norm_map]
    have hm : 1 * ‖T x‖ ≤ (M * ‖T‖) * ‖T x‖ := by linarith
    exact le_of_mul_le_mul_right hm hTx_pos
  have hbounds_le : M⁻¹ ^ 2 * A ≤ ‖T‖ ^ 2 * B := by
    have hMT2 : 1 ≤ M ^ 2 * ‖T‖ ^ 2 := by
      calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
        _ ≤ (M * ‖T‖) ^ 2 := pow_le_pow_left₀ zero_le_one h1_le_MT 2
        _ = M ^ 2 * ‖T‖ ^ 2 := mul_pow M ‖T‖ 2
    have hinv_le : M⁻¹ ^ 2 ≤ ‖T‖ ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hMT2 (inv_nonneg.mpr (sq_nonneg M))
      rw [mul_one, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hM.ne'), one_mul, ← inv_pow] at h2
      exact h2
    exact mul_le_mul hinv_le hAB hA.le (sq_nonneg ‖T‖)
  rw [InnerProductSpace.isHilbertFrame_iff]
  refine ⟨by positivity, hbounds_le, fun w ↦ ?_⟩
  obtain ⟨hs, hlo, hhi⟩ := hfb (T.adjoint (w : F))
  have hfun : (fun j : ι ↦ ‖⟪ψ j, w⟫_𝕜‖ ^ 2) =
      fun j : ι ↦ ‖⟪φ j, T.adjoint (w : F)⟫_𝕜‖ ^ 2 := funext fun j ↦ by
    change ‖⟪T (φ j), (w : F)⟫_𝕜‖ ^ 2 = ‖⟪φ j, T.adjoint (w : F)⟫_𝕜‖ ^ 2
    rw [ContinuousLinearMap.adjoint_inner_right]
  rw [hfun]
  have hw_fix : (T.moorePenrose hT_closed).adjoint (T.adjoint (w : F)) = (w : F) := by
    have h1 := DFunLike.congr_fun hMP_adj (w : F)
    rw [comp_apply, T.range.starProjection_eq_self_iff.mpr w.2] at h1
    exact h1
  have hw_le : M⁻¹ ^ 2 * ‖w‖ ^ 2 ≤ ‖T.adjoint (w : F)‖ ^ 2 := by
    have hn : ‖(w : F)‖ ≤ M * ‖T.adjoint (w : F)‖ := by
      calc ‖(w : F)‖ = ‖(T.moorePenrose hT_closed).adjoint (T.adjoint (w : F))‖ := by rw [hw_fix]
        _ ≤ ‖(T.moorePenrose hT_closed).adjoint‖ * ‖T.adjoint (w : F)‖ :=
            (T.moorePenrose hT_closed).adjoint.le_opNorm _
        _ = ‖T.moorePenrose hT_closed‖ * ‖T.adjoint (w : F)‖ := by
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ M * ‖T.adjoint (w : F)‖ := mul_le_mul_of_nonneg_right hMP (norm_nonneg _)
    have hn' : M⁻¹ * ‖w‖ ≤ ‖T.adjoint (w : F)‖ := by
      rw [← Submodule.norm_coe]
      calc M⁻¹ * ‖(w : F)‖ ≤ M⁻¹ * (M * ‖T.adjoint (w : F)‖) :=
            mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hM.le)
        _ = ‖T.adjoint (w : F)‖ := inv_mul_cancel_left₀ hM.ne' _
    calc M⁻¹ ^ 2 * ‖w‖ ^ 2 = (M⁻¹ * ‖w‖) ^ 2 := by ring
      _ ≤ ‖T.adjoint (w : F)‖ ^ 2 := pow_le_pow_left₀ (by positivity) hn' 2
  have hw_hi : ‖T.adjoint (w : F)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖w‖ ^ 2 := by
    calc ‖T.adjoint (w : F)‖ ^ 2 ≤ (‖T.adjoint‖ * ‖(w : F)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (T.adjoint.le_opNorm (w : F)) 2
      _ = ‖T‖ ^ 2 * ‖w‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, Submodule.norm_coe, mul_pow]
  refine ⟨hs, ?_, ?_⟩
  · calc M⁻¹ ^ 2 * A * ‖w‖ ^ 2 = A * (M⁻¹ ^ 2 * ‖w‖ ^ 2) := by ring
      _ ≤ A * ‖T.adjoint (w : F)‖ ^ 2 := mul_le_mul_of_nonneg_left hw_le hA.le
      _ ≤ ∑' j, ‖⟪φ j, T.adjoint (w : F)⟫_𝕜‖ ^ 2 := hlo
  · calc (∑' j, ‖⟪φ j, T.adjoint (w : F)⟫_𝕜‖ ^ 2)
        ≤ B * ‖T.adjoint (w : F)‖ ^ 2 := hhi
      _ ≤ B * (‖T‖ ^ 2 * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hw_hi (hA.trans_le hAB).le
      _ = ‖T‖ ^ 2 * B * ‖w‖ ^ 2 := by ring

/-- Constructing a component-preserving `Q_{L, w}`-dual fusion frame system from a fusion frame
system `(V, v, φ)`, local dual frames `φd`, semi-normalized weights `w`, and a bounded left-inverse
`L` of `C_V` whose fiberwise restrictions `L_i : ↥(V i) →L[𝕜] H` have closed range and uniformly
bounded Moore–Penrose pseudoinverses. -/
theorem compPreservingDualSystem_of_leftInverse {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v w : I → ℝ} {m M_w : ℝ}
    {φ φd : ∀ i, J i → ↥(V i)}
    (hSysV : IsFusionFrameSystem V v φ)
    (hdual : ∀ i, InnerProductSpace.IsDualFramePair 𝕜 (φ i) (φd i))
    {A_d B_d : ℝ} (hA_d : 0 < A_d) (hAB_d : A_d ≤ B_d) {Aᵢd Bᵢd : I → ℝ}
    (hφd_fr : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (φd i) (Aᵢd i) (Bᵢd i))
    (hCA_d : ∀ i, A_d ≤ Aᵢd i) (hBD_d : ∀ i, Bᵢd i ≤ B_d)
    (hw : IsSemiNormalizedWeights w m M_w)
    {L : AmbientDirectSum H I →L[𝕜] H} (hL : L.comp (fusionAnalysisCLM V v) = 1)
    (hLi_closed : ∀ i,
      IsClosed (((L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).comp (V i).subtypeL).range :
        Set H))
    (hMP : BddAbove (Set.range fun i ↦
      ‖(((L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).comp (V i).subtypeL).moorePenrose
        (hLi_closed i))‖)) :
    let Li (i : I) : ↥(V i) →L[𝕜] H :=
      (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).comp (V i).subtypeL
    let W (i : I) : Submodule 𝕜 H := (Li i).range
    have hW_proj : ∀ i, (W i).HasOrthogonalProjection := fun i ↦ by
      have : CompleteSpace ↥(W i) := (hLi_closed i).completeSpace_coe
      infer_instance
    let ψ (i : I) (j : J i) : ↥(W i) :=
      ⟨(((w i)⁻¹ : ℝ) : 𝕜) • L (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i (φd i j : H)),
        ⟨(((w i)⁻¹ : ℝ) : 𝕜) • φd i j, by simp [Li]⟩⟩
    (∀ i, Li i ≠ 0 →
      InnerProductSpace.IsHilbertFrame 𝕜 (ψ i)
        (‖(Li i).moorePenrose (hLi_closed i)‖⁻¹ ^ 2 * (Aᵢd i / w i ^ 2))
        (‖Li i‖ ^ 2 * (Bᵢd i / w i ^ 2))) ∧
    IsCompPreservingDualFusionFrameSystem V v φ W w ψ := by
  have hVcomp : ∀ i, CompleteSpace ↥(V i) :=
    fun i ↦ completeSpace_of_hasOrthogonalProjection_df (V i)
  obtain ⟨hm, hmM_w, hwmM⟩ := isSemiNormalizedWeights_iff.mp hw
  let Li (i : I) : ↥(V i) →L[𝕜] H :=
    (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).comp (V i).subtypeL
  let W (i : I) : Submodule 𝕜 H := (Li i).range
  have hW_comp : ∀ i, CompleteSpace ↥(W i) := fun i ↦ (hLi_closed i).completeSpace_coe
  have hW_proj : ∀ i, (W i).HasOrthogonalProjection := fun _ ↦ inferInstance
  let ψ (i : I) (j : J i) : ↥(W i) :=
    ⟨(((w i)⁻¹ : ℝ) : 𝕜) • L (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i (φd i j : H)),
      ⟨(((w i)⁻¹ : ℝ) : 𝕜) • φd i j, by simp [Li]⟩⟩
  have hW_def (i : I) :
      W i = Submodule.map (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).toLinearMap (V i) := by
    ext y; simp [W, Li, LinearMap.mem_range, Submodule.mem_map]
  have hφd_scale (i : I) :
      InnerProductSpace.IsHilbertFrame 𝕜 (fun j ↦ (((w i)⁻¹ : ℝ) : 𝕜) • φd i j)
        (Aᵢd i / w i ^ 2) (Bᵢd i / w i ^ 2) :=
    isHilbertFrame_inv_smul (hφd_fr i) (hm.trans_le (hwmM i).1)
  have hpart1 : ∀ i, Li i ≠ 0 →
      InnerProductSpace.IsHilbertFrame 𝕜 (ψ i)
        (‖(Li i).moorePenrose (hLi_closed i)‖⁻¹ ^ 2 * (Aᵢd i / w i ^ 2))
        (‖Li i‖ ^ 2 * (Bᵢd i / w i ^ 2)) := fun i hne ↦ by
    have hfr := isHilbertFrame_image_closed_range (hφd_scale i) (Li i) (hLi_closed i)
      (norm_pos_iff.mpr (moorePenrose_ne_zero_of_ne_zero (hLi_closed i) hne)) le_rfl hne
    obtain ⟨hp, hle, hfb⟩ := InnerProductSpace.isHilbertFrame_iff.mp hfr
    refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨hp, hle, fun y ↦ ?_⟩
    have hfun : (fun j : J i ↦ ‖⟪ψ i j, y⟫_𝕜‖ ^ 2) =
        fun j : J i ↦ ‖⟪(⟨Li i ((((w i)⁻¹ : ℝ) : 𝕜) • φd i j),
          ⟨(((w i)⁻¹ : ℝ) : 𝕜) • φd i j, rfl⟩⟩ : ↥(W i)), y⟫_𝕜‖ ^ 2 :=
      funext fun j ↦ by congr 3; exact Subtype.ext (by simp [ψ, Li])
    simpa only [hfun] using hfb y
  obtain ⟨Cmp, hCmp⟩ := hMP
  let M_mp : ℝ := max Cmp 1
  have hM_mp_pos : 0 < M_mp := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMw_pos : 0 < M_w := hm.trans_le hmM_w
  let A_unif : ℝ := M_mp⁻¹ ^ 2 * (A_d / M_w ^ 2)
  let B_unif : ℝ := max (‖L‖ ^ 2 * (B_d / m ^ 2)) A_unif
  have hA_unif_pos : 0 < A_unif := by positivity
  have hAB_unif : A_unif ≤ B_unif := le_max_right _ _
  have hψ_unif : ∀ i, ∃ Aᵢ Bᵢ, A_unif ≤ Aᵢ ∧ Bᵢ ≤ B_unif ∧
      InnerProductSpace.IsHilbertFrame 𝕜 (ψ i) Aᵢ Bᵢ := fun i ↦ by
    by_cases hne : Li i = 0
    · refine ⟨A_unif, B_unif, le_rfl, le_rfl,
        InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA_unif_pos, hAB_unif, fun y ↦ ?_⟩⟩
      have hy0 : y = 0 := Subtype.ext <| by
        obtain ⟨v0, hv0⟩ := y.2; change Li i v0 = (y : H) at hv0; rw [hne, zero_apply] at hv0
        exact hv0.symm
      subst hy0; simp
    · have hMP_pos : 0 < ‖(Li i).moorePenrose (hLi_closed i)‖ :=
        norm_pos_iff.mpr (moorePenrose_ne_zero_of_ne_zero (hLi_closed i) hne)
      have hwi : 0 < w i := hm.trans_le (hwmM i).1
      have hLi_norm : ‖Li i‖ ≤ ‖L‖ :=
        (Li i).opNorm_le_bound (norm_nonneg L) fun v0 ↦ by
          change ‖L (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i (v0 : H))‖ ≤ ‖L‖ * ‖v0‖
          simpa only [norm_coordAdjointCLM_apply, Submodule.norm_coe] using
            L.le_opNorm (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i (v0 : H))
      refine ⟨_, _, ?_, ?_, hpart1 i hne⟩
      · have h1 : M_mp⁻¹ ^ 2 ≤ ‖(Li i).moorePenrose (hLi_closed i)‖⁻¹ ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (inv_anti₀ hMP_pos ((hCmp ⟨i, rfl⟩).trans (le_max_left Cmp 1))) 2
        have h2 : A_d / M_w ^ 2 ≤ Aᵢd i / w i ^ 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul (hCA_d i)
            (inv_anti₀ (sq_pos_of_pos hwi) (pow_le_pow_left₀ hwi.le (hwmM i).2 2))
            (by positivity) ((hA_d.le).trans (hCA_d i))
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      · refine ( ?_ : ‖Li i‖ ^ 2 * (Bᵢd i / w i ^ 2) ≤ ‖L‖ ^ 2 * (B_d / m ^ 2)).trans
          (le_max_left _ _)
        have h1 : ‖Li i‖ ^ 2 ≤ ‖L‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hLi_norm 2
        have h2 : Bᵢd i / w i ^ 2 ≤ B_d / m ^ 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul (hBD_d i)
            (inv_anti₀ (sq_pos_of_pos hm) (pow_le_pow_left₀ hm.le (hwmM i).1 2))
            (by positivity) (hA_d.le.trans hAB_d)
        have hBi_nonneg : 0 ≤ Bᵢd i / w i ^ 2 :=
          div_nonneg ((hA_d.le.trans (hCA_d i)).trans
            (InnerProductSpace.isHilbertFrame_iff.mp (hφd_fr i)).2.1) (sq_nonneg (w i))
        exact mul_le_mul h1 h2 hBi_nonneg (sq_nonneg ‖L‖)
  have hδ_pos : 0 < (max (M_w ^ 2 * M_mp ^ 2) 1)⁻¹ := by positivity
  have hWbess : IsBesselFusionSeq W w := by
    refine isBesselFusionSeq_of_leftInverse_moorePenrose
      (fun i ↦ hm.trans_le (hwmM i).1) L hW_def hLi_closed hδ_pos fun i ↦ ?_
    rw [inv_inv]
    refine ( ?_ : w i ^ 2 * ‖(Li i).moorePenrose (hLi_closed i)‖ ^ 2 ≤ M_w ^ 2 * M_mp ^ 2).trans
      (le_max_left _ _)
    exact mul_le_mul
      (pow_le_pow_left₀ (hm.le.trans (hwmM i).1) (hwmM i).2 2)
      (pow_le_pow_left₀ (norm_nonneg _) ((hCmp ⟨i, rfl⟩).trans (le_max_left Cmp 1)) 2)
      (sq_nonneg _) (sq_nonneg M_w)
  have hQ_bdd := bddAbove_leftInvDualBlocks_of_lowerBound L hm fun i ↦ (hwmM i).1
  have hcp := isCompPreservingDualFusionFrame_leftInvDualOp
    hSysV.isFusionFrame hL hW_def hWbess hQ_bdd
  have hWf : IsFusionFrame W w :=
    (isQDualFusionFrame_iff.mp (isCompPreservingDualFusionFrame_iff.mp hcp).1).2.1
  have hSysW : IsFusionFrameSystem W w ψ :=
    isFusionFrameSystem_iff.mpr ⟨hWf, A_unif, B_unif, hA_unif_pos, hAB_unif, hψ_unif⟩
  obtain ⟨_, Av, Bv, hAv, hABv, hφ_ex⟩ := isFusionFrameSystem_iff.mp hSysV
  have hφB : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (φ i) Bv := fun i ↦ by
    obtain ⟨_, Bφi, _, hBi, hfr⟩ := hφ_ex i
    exact hfr.isBesselFamily.mono hBi
  have hψB : ∀ i, InnerProductSpace.IsBesselFamily 𝕜 (ψ i) B_unif := fun i ↦ by
    obtain ⟨_, Bψi, _, hBi, hfr⟩ := hψ_unif i
    exact hfr.isBesselFamily.mono hBi
  have hloc_eq : ∀ (i : I) {x : H} (_ : x ∈ V i),
      localMixedOp φ ψ i x = leftInvDualBlocks L w i x := fun i {x} hx ↦ by
    have hs_mix := hasSum_localMixedOp i (hφB i) (hψB i) x
    have hs_dual := ((V i).subtypeL).hasSum ((hdual i).hasSum ⟨x, hx⟩)
    have hs_L := (leftInvDualBlocks L w i).hasSum hs_dual
    rw [Submodule.subtypeL_apply] at hs_L
    refine hs_mix.unique (hs_L.congr_fun fun j ↦ ?_)
    rw [Submodule.subtypeL_apply, Submodule.coe_smul, map_smul]
    rfl
  have hblk_kv : ∀ g ∈ subspaceDirectSumSubmodule V,
      localMixedBlockCLM hφB hψB g = leftInvDualOp L w hQ_bdd g := fun g hg ↦ by
    ext i
    rw [localMixedBlockCLM_apply, leftInvDualOp_apply]
    exact hloc_eq i (hg i)
  have hQdual_mix : IsQDualFusionFrame V v W w (localMixedBlockCLM hφB hψB) := by
    obtain ⟨hVf', hWf', hDC⟩ := isQDualFusionFrame_iff.mp
      (isCompPreservingDualFusionFrame_iff.mp hcp).1
    refine isQDualFusionFrame_iff.mpr ⟨hVf', hWf', ?_⟩
    ext f
    have hCV_mem : fusionAnalysisCLM V v f ∈ subspaceDirectSumSubmodule V := fun i ↦ by
      rw [isFusionAnalysisOp_iff.mp hVf'.isBesselFusionSeq.isFusionAnalysisOp_fusionAnalysisCLM f i]
      exact Submodule.smul_mem (V i) _ ((V i).starProjection_apply_mem f)
    rw [comp_apply, comp_apply, hblk_kv _ hCV_mem]
    exact DFunLike.congr_fun hDC f
  have hcp_mix : IsCompPreservingDualFusionFrame V v W w (localMixedBlockCLM hφB hψB) := by
    refine isCompPreservingDualFusionFrame_iff.mpr ⟨hQdual_mix, fun j ↦ ?_⟩
    have hcp_range := (isCompPreservingDualFusionFrame_iff.mp hcp).2 j
    have heq_map :
        ((localMixedBlockCLM hφB hψB).comp (coordProjCLM 𝕜 (fun _ : I ↦ H) j)).comp
          (subspaceDirectSumSubmodule V).subtypeL =
        ((leftInvDualOp L w hQ_bdd).comp (coordProjCLM 𝕜 (fun _ : I ↦ H) j)).comp
          (subspaceDirectSumSubmodule V).subtypeL := by
      refine ContinuousLinearMap.ext fun g ↦ ?_
      have hproj_mem :
          coordProjCLM 𝕜 (fun _ : I ↦ H) j (g : AmbientDirectSum H I) ∈
            subspaceDirectSumSubmodule V := fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; rw [coordProjCLM_apply_self]; exact g.2 k
        · rw [coordProjCLM_apply_ne 𝕜 (fun _ : I ↦ H) j _ hkj]; exact (V k).zero_mem
      exact hblk_kv _ hproj_mem
    rwa [heq_map]
  refine ⟨hpart1, isCompPreservingDualFusionFrameSystem_iff.mpr
    ⟨hSysV, hSysW, localMixedBlockCLM hφB hψB, hcp_mix,
      isBlockDiagOp_blockDiagCLM _ _, fun i ↦ ?_⟩⟩
  ext x
  rw [opMatrixEntry_apply, localMixedBlockCLM_apply, coordAdjointCLM_apply_self, localMixedOp_def]

/-- Fiberwise restriction `L_i = (L ∘ U_Σ⁻¹) ∘ C_{ℓ², i}^* : ℓ²(J i; 𝕜) →L[𝕜] H` of a global
operator `L : ℓ²(Σ k, J k; 𝕜) →L[𝕜] H` to the `i`-th fiber `ℓ²(J i; 𝕜)`. -/
@[expose]
def globalLeftInvBlock {J : I → Type*}
    (L : lp (fun _ : Σ i, J i ↦ 𝕜) 2 →L[𝕜] H) (i : I) :
    lp (fun _ : J i ↦ 𝕜) 2 →L[𝕜] H :=
  (L.comp (sigmaLpEquiv 𝕜).symm.toLinearIsometry.toContinuousLinearMap).comp
    (coordAdjointCLM 𝕜 (fun k ↦ lp (fun _ : J k ↦ 𝕜) 2) i)

private lemma isBesselFusionSeq_range_globalLeftInvBlock {J : I → Type*}
    {w : I → ℝ} {m M_w : ℝ} (hw : IsSemiNormalizedWeights w m M_w)
    (L : lp (fun _ : Σ i, J i ↦ 𝕜) 2 →L[𝕜] H)
    (hLi_closed : ∀ i : I, IsClosed ((globalLeftInvBlock L i).range : Set H))
    [∀ i, (globalLeftInvBlock L i).range.HasOrthogonalProjection]
    (hMP : BddAbove (Set.range fun i ↦ ‖(globalLeftInvBlock L i).moorePenrose (hLi_closed i)‖)) :
    IsBesselFusionSeq (fun i ↦ (globalLeftInvBlock L i).range) w := by
  obtain ⟨hm, hmM_w, hwmM⟩ := isSemiNormalizedWeights_iff.mp hw
  obtain ⟨Cmp, hCmp⟩ := hMP
  let M_mp : ℝ := max Cmp 1
  let W : I → Submodule 𝕜 H := fun i ↦ (globalLeftInvBlock L i).range
  let B_W : ℝ := max (M_w ^ 2 * M_mp ^ 2) 1 * max (‖L‖ ^ 2) 1
  have hBW_pos : 0 < B_W := by positivity
  refine isBesselFusionSeq_iff.mpr ⟨B_W, isBesselFusionSeqWithBound_iff.mpr
    ⟨hBW_pos, fun i ↦ hm.trans_le (hwmM i).1,
      InnerProductSpace.isGBesselWithBound_iff.mpr ⟨hBW_pos.le, fun g ↦ ?_⟩⟩⟩
  set d := sigmaLpEquiv 𝕜 (L.adjoint g)
  have hterm_le : ∀ i : I,
      ‖FusionFrame.fusionGFamily W w i g‖ ^ 2 ≤
        max (M_w ^ 2 * M_mp ^ 2) 1 *
          ‖(d : ∀ k, lp (fun _ : J k ↦ 𝕜) 2) i‖ ^ 2 := fun i ↦ by
    set yi : H := (W i).starProjection g
    have hyi_mem : yi ∈ (globalLeftInvBlock L i).range := (W i).starProjection_apply_mem g
    set ci : lp (fun _ : J i ↦ 𝕜) 2 :=
      (globalLeftInvBlock L i).moorePenrose (hLi_closed i) yi
    have hLi_ci : globalLeftInvBlock L i ci = yi :=
      (globalLeftInvBlock L i).apply_moorePenrose_of_mem_range (hLi_closed i) hyi_mem
    have hci_norm : ‖ci‖ ≤ M_mp * ‖yi‖ :=
      ((globalLeftInvBlock L i).moorePenrose (hLi_closed i)).le_opNorm yi |>.trans
        (mul_le_mul_of_nonneg_right ((hCmp ⟨i, rfl⟩).trans (le_max_left Cmp 1)) (norm_nonneg yi))
    have hinner : ⟪ci, (d : ∀ k, lp (fun _ : J k ↦ 𝕜) 2) i⟫_𝕜 = (‖yi‖ : 𝕜) ^ 2 := by
      classical
      calc ⟪ci, (d : ∀ k, lp (fun _ : J k ↦ 𝕜) 2) i⟫_𝕜
          = ⟪coordAdjointCLM 𝕜 (fun k ↦ lp (fun _ : J k ↦ 𝕜) 2) i ci, d⟫_𝕜 := by
            rw [coordAdjointCLM_eq_single, lp.inner_single_left]
        _ = ⟪(sigmaLpEquiv 𝕜).symm
              (coordAdjointCLM 𝕜 (fun k ↦ lp (fun _ : J k ↦ 𝕜) 2) i ci),
              L.adjoint g⟫_𝕜 := by
            dsimp only [d]
            rw [← (sigmaLpEquiv 𝕜).inner_map_map, (sigmaLpEquiv 𝕜).apply_symm_apply]
        _ = ⟪globalLeftInvBlock L i ci, g⟫_𝕜 := by
            rw [L.adjoint_inner_right]; rfl
        _ = ⟪yi, g⟫_𝕜 := by rw [hLi_ci]
        _ = (‖yi‖ : 𝕜) ^ 2 := by
            conv_lhs => rw [show g = yi + (g - yi) from (add_sub_cancel _ _).symm]
            rw [inner_add_right]
            have h0 : ⟪yi, g - yi⟫_𝕜 = 0 :=
              (Submodule.mem_orthogonal (W i) (g - yi)).mp
                ((W i).sub_starProjection_mem_orthogonal g) yi
                ((W i).starProjection_apply_mem g)
            rw [h0, add_zero, inner_self_eq_norm_sq_to_K]
    have hcs : ‖yi‖ ^ 2 ≤ ‖ci‖ * ‖(d : ∀ k, lp (fun _ : J k ↦ 𝕜) 2) i‖ := by
      have h1 := norm_inner_le_norm (𝕜 := 𝕜) ci ((d : ∀ k, lp (fun _ : J k ↦ 𝕜) 2) i)
      rwa [hinner, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
    have hyi_sq : ‖yi‖ ^ 2 ≤ (M_mp * ‖(d : ∀ k, lp (fun _ : J k ↦ 𝕜) 2) i‖) ^ 2 := by
      have hprod := hcs.trans (mul_le_mul_of_nonneg_right hci_norm (norm_nonneg _))
      nlinarith [sq_nonneg (‖yi‖ - M_mp * ‖(d : ∀ k, lp (fun _ : J k ↦ 𝕜) 2) i‖)]
    have hwi : 0 < w i := hm.trans_le (hwmM i).1
    rw [FusionFrame.fusionGFamily_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hwi, mul_pow]
    calc w i ^ 2 * ‖yi‖ ^ 2
        ≤ M_w ^ 2 * (M_mp * ‖(d : ∀ k, lp (fun _ : J k ↦ 𝕜) 2) i‖) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ hwi.le (hwmM i).2 2) hyi_sq (sq_nonneg _) (sq_nonneg _)
      _ = (M_w ^ 2 * M_mp ^ 2) * ‖(d : ∀ k, lp (fun _ : J k ↦ 𝕜) 2) i‖ ^ 2 := by ring
      _ ≤ max (M_w ^ 2 * M_mp ^ 2) 1 * ‖(d : ∀ k, lp (fun _ : J k ↦ 𝕜) 2) i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hd_sum : Summable (fun i : I ↦ ‖(d : ∀ k, lp (fun _ : J k ↦ 𝕜) 2) i‖ ^ 2) := by
    have hs := (memℓp_gen_iff (p := 2) (by rw [h2]; positivity)).mp d.2
    simpa only [h2, Real.rpow_two] using hs
  have hd_norm : ‖d‖ ^ 2 = ∑' i : I, ‖(d : ∀ k, lp (fun _ : J k ↦ 𝕜) 2) i‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) d
    rw [h2] at hn; simpa only [Real.rpow_two] using hn
  have hsum_fg := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le
    (hd_sum.mul_left (max (M_w ^ 2 * M_mp ^ 2) 1))
  refine ⟨hsum_fg, ?_⟩
  calc (∑' i, ‖FusionFrame.fusionGFamily W w i g‖ ^ 2)
      ≤ ∑' i, max (M_w ^ 2 * M_mp ^ 2) 1 * ‖(d : ∀ k, lp (fun _ : J k ↦ 𝕜) 2) i‖ ^ 2 :=
        hsum_fg.tsum_le_tsum hterm_le (hd_sum.mul_left _)
    _ = max (M_w ^ 2 * M_mp ^ 2) 1 * ‖d‖ ^ 2 := by rw [tsum_mul_left, hd_norm]
    _ = max (M_w ^ 2 * M_mp ^ 2) 1 * ‖L.adjoint g‖ ^ 2 := by
        rw [show d = sigmaLpEquiv 𝕜 (L.adjoint g) from rfl, (sigmaLpEquiv 𝕜).norm_map]
    _ ≤ max (M_w ^ 2 * M_mp ^ 2) 1 * (‖L‖ ^ 2 * ‖g‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ‖L.adjoint g‖ ^ 2 ≤ (‖L.adjoint‖ * ‖g‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (L.adjoint.le_opNorm g) 2
          _ = ‖L‖ ^ 2 * ‖g‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, mul_pow]
    _ ≤ B_W * ‖g‖ ^ 2 := by
        dsimp only [B_W]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖g‖)) (by positivity)

/-- Constructing a dual fusion frame system from a Bessel fusion system `(V, v, φ)` with global
frame `vφ`, semi-normalized weights `w`, and a bounded left-inverse `L` of `C_{vφ}` whose fiberwise
restrictions `L_i : ℓ²(J i; 𝕜) →L[𝕜] H` have closed range and uniformly bounded Moore–Penrose
pseudoinverses. -/
theorem dualFusionFrameSystem_of_global_leftInverse {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v w : I → ℝ} {m M_w : ℝ}
    {φ : ∀ i, J i → ↥(V i)}
    (hSysV : IsBesselFusionSystem V v φ)
    {A_g B_g : ℝ}
    (hvφ : InnerProductSpace.IsHilbertFrame 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) A_g B_g)
    (hw : IsSemiNormalizedWeights w m M_w)
    {L : lp (fun _ : Σ i, J i ↦ 𝕜) 2 →L[𝕜] H}
    (hL : L.comp hvφ.isBesselFamily.analysisCLM = 1)
    (hLi_closed : ∀ i : I, IsClosed ((globalLeftInvBlock L i).range : Set H))
    (hMP : BddAbove (Set.range fun i ↦
      ‖(globalLeftInvBlock L i).moorePenrose (hLi_closed i)‖)) :
    let W (i : I) : Submodule 𝕜 H := (globalLeftInvBlock L i).range
    have hW_proj : ∀ i, (W i).HasOrthogonalProjection := fun i ↦ by
      have : CompleteSpace ↥(W i) := (hLi_closed i).completeSpace_coe
      infer_instance
    let ψ (i : I) (j : J i) : ↥(W i) :=
      ⟨(((w i)⁻¹ : ℝ) : 𝕜) • globalLeftInvBlock L i (lpBasis 𝕜 (J i) j),
        ⟨(((w i)⁻¹ : ℝ) : 𝕜) • lpBasis 𝕜 (J i) j, by simp⟩⟩
    (∀ i, globalLeftInvBlock L i ≠ 0 →
      InnerProductSpace.IsHilbertFrame 𝕜 (ψ i)
        (‖(globalLeftInvBlock L i).moorePenrose (hLi_closed i)‖⁻¹ ^ 2 / w i ^ 2)
        (‖globalLeftInvBlock L i‖ ^ 2 / w i ^ 2)) ∧
    IsDualFusionFrameSystem V v φ W w ψ := by
  obtain ⟨hm, hmM_w, hwmM⟩ := isSemiNormalizedWeights_iff.mp hw
  let W (i : I) : Submodule 𝕜 H := (globalLeftInvBlock L i).range
  have hW_comp : ∀ i, CompleteSpace ↥(W i) := fun i ↦ (hLi_closed i).completeSpace_coe
  have hW_proj : ∀ i, (W i).HasOrthogonalProjection := fun _ ↦ inferInstance
  let ψ (i : I) (j : J i) : ↥(W i) :=
    ⟨(((w i)⁻¹ : ℝ) : 𝕜) • globalLeftInvBlock L i (lpBasis 𝕜 (J i) j),
      ⟨(((w i)⁻¹ : ℝ) : 𝕜) • lpBasis 𝕜 (J i) j, by simp⟩⟩
  have hbasis_scale (i : I) :
      InnerProductSpace.IsHilbertFrame 𝕜
        (fun j : J i ↦ (((w i)⁻¹ : ℝ) : 𝕜) • lpBasis 𝕜 (J i) j)
        (1 / w i ^ 2) (1 / w i ^ 2) :=
    isHilbertFrame_inv_smul
      (InnerProductSpace.isParsevalFrame_iff.mp (lpBasis 𝕜 (J i)).isParsevalFrame)
      (hm.trans_le (hwmM i).1)
  have hpart1 : ∀ i, globalLeftInvBlock L i ≠ 0 →
      InnerProductSpace.IsHilbertFrame 𝕜 (ψ i)
        (‖(globalLeftInvBlock L i).moorePenrose (hLi_closed i)‖⁻¹ ^ 2 / w i ^ 2)
        (‖globalLeftInvBlock L i‖ ^ 2 / w i ^ 2) := fun i hne ↦ by
    have hfr := isHilbertFrame_image_closed_range (hbasis_scale i) (globalLeftInvBlock L i)
      (hLi_closed i) (norm_pos_iff.mpr (moorePenrose_ne_zero_of_ne_zero (hLi_closed i) hne))
      le_rfl hne
    rw [mul_one_div, mul_one_div] at hfr
    obtain ⟨hp, hle, hfb⟩ := InnerProductSpace.isHilbertFrame_iff.mp hfr
    refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨hp, hle, fun y ↦ ?_⟩
    have hfun : (fun j : J i ↦ ‖⟪ψ i j, y⟫_𝕜‖ ^ 2) =
        fun j : J i ↦ ‖⟪(⟨globalLeftInvBlock L i ((((w i)⁻¹ : ℝ) : 𝕜) • lpBasis 𝕜 (J i) j),
          ⟨(((w i)⁻¹ : ℝ) : 𝕜) • lpBasis 𝕜 (J i) j, rfl⟩⟩ : ↥(W i)), y⟫_𝕜‖ ^ 2 :=
      funext fun j ↦ by congr 3; exact Subtype.ext (map_smul (globalLeftInvBlock L i) _ _).symm
    simpa only [hfun] using hfb y
  have ⟨Cmp, hCmp⟩ := hMP
  let M_mp : ℝ := max Cmp 1
  have hM_mp_pos : 0 < M_mp := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMw_pos : 0 < M_w := hm.trans_le hmM_w
  let A_unif : ℝ := M_mp⁻¹ ^ 2 / M_w ^ 2
  let B_unif : ℝ := max (‖L‖ ^ 2 / m ^ 2) A_unif
  have hA_unif_pos : 0 < A_unif := by positivity
  have hAB_unif : A_unif ≤ B_unif := le_max_right _ _
  have hψ_unif : ∀ i, ∃ Aᵢ Bᵢ, A_unif ≤ Aᵢ ∧ Bᵢ ≤ B_unif ∧
      InnerProductSpace.IsHilbertFrame 𝕜 (ψ i) Aᵢ Bᵢ := fun i ↦ by
    by_cases hne : globalLeftInvBlock L i = 0
    · refine ⟨A_unif, B_unif, le_rfl, le_rfl,
        InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA_unif_pos, hAB_unif, fun y ↦ ?_⟩⟩
      have hy0 : y = 0 := Subtype.ext <| by
        obtain ⟨v0, hv0⟩ := y.2; change globalLeftInvBlock L i v0 = (y : H) at hv0
        rw [hne, zero_apply] at hv0; exact hv0.symm
      subst hy0; simp
    · have hMP_pos : 0 < ‖(globalLeftInvBlock L i).moorePenrose (hLi_closed i)‖ :=
        norm_pos_iff.mpr (moorePenrose_ne_zero_of_ne_zero (hLi_closed i) hne)
      have hwi : 0 < w i := hm.trans_le (hwmM i).1
      have hLi_norm : ‖globalLeftInvBlock L i‖ ≤ ‖L‖ :=
        (globalLeftInvBlock L i).opNorm_le_bound (norm_nonneg L) fun c ↦ by
          dsimp only [globalLeftInvBlock]
          rw [comp_apply, comp_apply]
          calc ‖L ((sigmaLpEquiv 𝕜).symm
                (coordAdjointCLM 𝕜 (fun k ↦ lp (fun _ : J k ↦ 𝕜) 2) i c))‖
              ≤ ‖L‖ * ‖(sigmaLpEquiv 𝕜).symm
                  (coordAdjointCLM 𝕜 (fun k ↦ lp (fun _ : J k ↦ 𝕜) 2) i c)‖ := L.le_opNorm _
            _ = ‖L‖ * ‖c‖ := by
                rw [(sigmaLpEquiv 𝕜).symm.norm_map, norm_coordAdjointCLM_apply]
      refine ⟨_, _, ?_, ?_, hpart1 i hne⟩
      · change M_mp⁻¹ ^ 2 / M_w ^ 2 ≤
          ‖(globalLeftInvBlock L i).moorePenrose (hLi_closed i)‖⁻¹ ^ 2 / w i ^ 2
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul
          (pow_le_pow_left₀ (by positivity)
            (inv_anti₀ hMP_pos ((hCmp ⟨i, rfl⟩).trans (le_max_left Cmp 1))) 2)
          (inv_anti₀ (sq_pos_of_pos hwi) (pow_le_pow_left₀ hwi.le (hwmM i).2 2))
          (by positivity) (by positivity)
      · refine ( ?_ : ‖globalLeftInvBlock L i‖ ^ 2 / w i ^ 2 ≤ ‖L‖ ^ 2 / m ^ 2).trans
          (le_max_left _ _)
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) hLi_norm 2)
          (inv_anti₀ (sq_pos_of_pos hm) (pow_le_pow_left₀ hm.le (hwmM i).1 2))
          (by positivity) (sq_nonneg ‖L‖)
  have hLi_basis : ∀ (i : I) (j : J i),
      globalLeftInvBlock L i (lpBasis 𝕜 (J i) j) = L (lpBasis 𝕜 (Σ k, J k) ⟨i, j⟩) :=
    fun i j ↦ by
      classical
      dsimp only [globalLeftInvBlock]
      rw [comp_apply, comp_apply]
      congr 1
      ext ⟨k, l⟩
      change ((sigmaLpEquiv 𝕜).symm
        (coordAdjointCLM 𝕜 (fun k ↦ lp (fun _ : J k ↦ 𝕜) 2) i (lpBasis 𝕜 (J i) j))) ⟨k, l⟩ =
        (lpBasis 𝕜 (Σ k, J k) ⟨i, j⟩) ⟨k, l⟩
      rw [sigmaLpEquiv_symm_apply, lpBasis_apply]
      by_cases hki : k = i
      · subst hki
        rw [coordAdjointCLM_apply_self, lpBasis_apply]
        by_cases hlj : l = j
        · subst hlj; simp
        · have hne_p : (⟨k, l⟩ : Σ m, J m) ≠ ⟨k, j⟩ :=
            fun h ↦ hlj (eq_of_heq (Sigma.mk.inj h).2)
          simp [hlj, hne_p, Pi.single_eq_of_ne]
      · have hne_p : (⟨k, l⟩ : Σ m, J m) ≠ ⟨i, j⟩ := fun h ↦ hki (Sigma.mk.inj h).1
        rw [coordAdjointCLM_apply_ne 𝕜 _ i _ hki]
        simp [hne_p, Pi.single_eq_of_ne]
  have hwψ_eq : ∀ p : Σ i, J i,
      (w p.1 : 𝕜) • (ψ p.1 p.2 : H) = L (lpBasis 𝕜 (Σ k, J k) p) := fun ⟨i, j⟩ ↦ by
    have hwi : (w i : 𝕜) ≠ 0 := by exact_mod_cast (hm.trans_le (hwmM i).1).ne'
    change (w i : 𝕜) • ((((w i)⁻¹ : ℝ) : 𝕜) • globalLeftInvBlock L i (lpBasis 𝕜 (J i) j)) =
      L (lpBasis 𝕜 (Σ k, J k) ⟨i, j⟩)
    rw [smul_smul, RCLike.ofReal_inv, mul_inv_cancel₀ hwi, one_smul, hLi_basis i j]
  have hwψ_bess : InnerProductSpace.IsBesselFamily 𝕜
      (fun p : Σ i, J i ↦ (w p.1 : 𝕜) • (ψ p.1 p.2 : H)) (1 * ‖L‖ ^ 2) := by
    have hb_std := (InnerProductSpace.isParsevalFrame_iff.mp
      (lpBasis 𝕜 (Σ k, J k)).isParsevalFrame).isBesselFamily
    rw [InnerProductSpace.isBesselFamily_iff]
    refine ⟨by positivity, fun g ↦ ?_⟩
    obtain ⟨hs, hle⟩ := (InnerProductSpace.isBesselFamily_iff.mp hb_std).2 (L.adjoint g)
    have hfun : (fun p : Σ i, J i ↦ ‖⟪(w p.1 : 𝕜) • (ψ p.1 p.2 : H), g⟫_𝕜‖ ^ 2) =
        fun p : Σ i, J i ↦ ‖⟪lpBasis 𝕜 (Σ k, J k) p, L.adjoint g⟫_𝕜‖ ^ 2 := funext fun p ↦ by
      rw [hwψ_eq p, ContinuousLinearMap.adjoint_inner_right]
    rw [hfun]
    refine ⟨hs, hle.trans ?_⟩
    calc 1 * ‖L.adjoint g‖ ^ 2
        ≤ 1 * (‖L.adjoint‖ * ‖g‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (L.adjoint.le_opNorm g) 2) zero_le_one
      _ = 1 * ‖L‖ ^ 2 * ‖g‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]; ring
  have hWbess : IsBesselFusionSeq W w :=
    isBesselFusionSeq_range_globalLeftInvBlock hw L hLi_closed hMP
  have hSysW_bess : IsBesselFusionSystem W w ψ :=
    isBesselFusionSystem_iff.mpr ⟨hWbess, A_unif, B_unif, hA_unif_pos, hAB_unif, hψ_unif⟩
  have hrec : ∀ g : H,
      HasSum (fun p : Σ i, J i ↦
        ⟪(v p.1 : 𝕜) • (φ p.1 p.2 : H), g⟫_𝕜 • ((w p.1 : 𝕜) • (ψ p.1 p.2 : H))) g := fun g ↦ by
    set cg := hvφ.isBesselFamily.analysisCLM g
    have hs_b := (lpBasis 𝕜 (Σ i, J i)).hasSum_repr_symm cg
    rw [show (lpBasis 𝕜 (Σ i, J i)).repr.symm cg = cg by rw [lpBasis_def]; rfl] at hs_b
    have hs_L := L.hasSum hs_b
    rw [show L cg = g by
      simpa only [cg, comp_apply, one_apply_eq_self] using DFunLike.congr_fun hL g] at hs_L
    exact hs_L.congr_fun fun p ↦ by rw [map_smul, ← hwψ_eq p]; simp [cg]
  have hwψ_fr : ∃ A_wψ B_wψ : ℝ,
      InnerProductSpace.IsHilbertFrame 𝕜
        (fun p : Σ i, J i ↦ (w p.1 : 𝕜) • (ψ p.1 p.2 : H)) A_wψ B_wψ := by
    obtain ⟨hAg, hABg, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hvφ
    have hBg_pos : 0 < B_g := hAg.trans_le hABg
    have hwψ_bess' := hwψ_bess.mono (le_max_left (1 * ‖L‖ ^ 2) B_g⁻¹)
    refine ⟨B_g⁻¹, max (1 * ‖L‖ ^ 2) B_g⁻¹, InnerProductSpace.isHilbertFrame_iff.mpr
      ⟨inv_pos.mpr hBg_pos, le_max_right _ _, fun g ↦
        ⟨hwψ_bess'.summable g, ?_, hwψ_bess'.tsum_le g⟩⟩⟩
    have hs_syn := hwψ_bess'.hasSum_synthesisCLM (hvφ.isBesselFamily.analysisCLM g)
    simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs_syn
    have hin : ⟪g, g⟫_𝕜 =
        ⟪hvφ.isBesselFamily.analysisCLM g, hwψ_bess'.analysisCLM g⟫_𝕜 := by
      have hsyn_eq := hs_syn.unique (hrec g)
      calc ⟪g, g⟫_𝕜 = ⟪hwψ_bess'.synthesisCLM (hvφ.isBesselFamily.analysisCLM g), g⟫_𝕜 := by
            rw [hsyn_eq]
        _ = ⟪hvφ.isBesselFamily.analysisCLM g, hwψ_bess'.analysisCLM g⟫_𝕜 := by
            rw [← hwψ_bess'.adjoint_synthesisCLM, ContinuousLinearMap.adjoint_inner_right]
    have hcs : ‖g‖ ^ 2 ≤
        ‖hvφ.isBesselFamily.analysisCLM g‖ * ‖hwψ_bess'.analysisCLM g‖ := by
      have h1 := norm_inner_le_norm (𝕜 := 𝕜)
        (hvφ.isBesselFamily.analysisCLM g) (hwψ_bess'.analysisCLM g)
      rwa [← hin, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
    have hana_vφ : ‖hvφ.isBesselFamily.analysisCLM g‖ ≤ Real.sqrt B_g * ‖g‖ :=
      (hvφ.isBesselFamily.analysisCLM).le_opNorm g |>.trans
        (mul_le_mul_of_nonneg_right hvφ.isBesselFamily.norm_analysisCLM_le (norm_nonneg g))
    have hana_wψ_sq :
        ‖hwψ_bess'.analysisCLM g‖ ^ 2 =
          ∑' p : Σ i, J i, ‖⟪(w p.1 : 𝕜) • (ψ p.1 p.2 : H), g⟫_𝕜‖ ^ 2 := by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity)
        (hwψ_bess'.analysisCLM g)
      rw [h2] at hn
      simpa only [Real.rpow_two, InnerProductSpace.IsBesselFamily.analysisCLM_apply] using hn
    have hprod := hcs.trans (mul_le_mul_of_nonneg_right hana_vφ (norm_nonneg _))
    have hg_sq : ‖g‖ ^ 2 ≤ B_g * ‖hwψ_bess'.analysisCLM g‖ ^ 2 := by
      have hsq : 0 ≤ (‖g‖ - Real.sqrt B_g * ‖hwψ_bess'.analysisCLM g‖) ^ 2 := sq_nonneg _
      have hexp : (‖g‖ - Real.sqrt B_g * ‖hwψ_bess'.analysisCLM g‖) ^ 2 =
          ‖g‖ ^ 2 - 2 * ((Real.sqrt B_g * ‖g‖) * ‖hwψ_bess'.analysisCLM g‖) +
            (Real.sqrt B_g) ^ 2 * ‖hwψ_bess'.analysisCLM g‖ ^ 2 := by ring
      rw [hexp, Real.sq_sqrt hBg_pos.le] at hsq
      linarith
    rw [← hana_wψ_sq]
    exact (mul_le_mul_of_nonneg_left hg_sq (inv_nonneg.mpr hBg_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hBg_pos.ne' _)
  have hpair : InnerProductSpace.IsDualFramePair 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H))
      (fun p : Σ i, J i ↦ (w p.1 : 𝕜) • (ψ p.1 p.2 : H)) :=
    InnerProductSpace.isDualFramePair_iff.mpr ⟨⟨A_g, B_g, hvφ⟩, hwψ_fr, hrec⟩
  exact ⟨hpart1, (isDualFusionFrameSystem_iff_isDualFramePair hSysV hSysW_bess).mp hpair⟩

end DualSystemsFromLeftInverses

/-- Explicit `ℝ` witness (`I = Fin 2`, `V_i = ⊤`, `v_i = 1 / √2`, `w_i = 1`, `L = D_V`) showing
that `‖L.moorePenrose _‖⁻¹ ^ 2 = 1` strictly exceeds the local frame energy `1 / 2` of `ψ 0`,
confirming that the fiberwise block operator `L_i` replaces `L` in the local lower frame bound. -/
theorem exists_leftInverse_ambient_moorePenrose_bound_strict_gt :
    ∃ (V : Fin 2 → Submodule ℝ ℝ) (_ : ∀ i, (V i).HasOrthogonalProjection)
      (v w : Fin 2 → ℝ) (φ φd : ∀ i : Fin 2, Unit → ↥(V i))
      (L : AmbientDirectSum ℝ (Fin 2) →L[ℝ] ℝ)
      (hL_closed : IsClosed (L.range : Set ℝ)),
      V = (fun _ ↦ ⊤) ∧
      IsFusionFrameSystem V v φ ∧
      (∀ i, InnerProductSpace.IsDualFramePair ℝ (φ i) (φd i)) ∧
      (∀ i, InnerProductSpace.IsHilbertFrame ℝ (φd i) 1 1) ∧
      IsSemiNormalizedWeights w 1 1 ∧
      L.comp (fusionAnalysisCLM V v) = 1 ∧
      (∑ j : Unit,
        ‖⟪(((w 0)⁻¹ : ℝ) • L (coordAdjointCLM ℝ (fun _ : Fin 2 ↦ ℝ) 0 (φd 0 j : ℝ))),
          (1 : ℝ)⟫_ℝ‖ ^ 2) = 1 / 2 ∧
      1 / 2 < ‖L.moorePenrose hL_closed‖⁻¹ ^ 2 * (1 / w 0 ^ 2) * ‖(1 : ℝ)‖ ^ 2 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let V : Fin 2 → Submodule ℝ ℝ := fun _ ↦ ⊤
  let v : Fin 2 → ℝ := fun _ ↦ 1 / Real.sqrt 2
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let φ : ∀ i : Fin 2, Unit → ↥(V i) := fun _ _ ↦ ⟨1, Submodule.mem_top⟩
  have hPars : IsParsevalFusionFrame V v := by
    rw [isParsevalFusionFrame_iff, isFusionFrameWithBounds_iff,
      InnerProductSpace.isGFrameWithBounds_iff]
    refine ⟨fun _ ↦ by positivity, zero_lt_one, le_rfl, fun f ↦ ?_⟩
    have hsum_eq : (∑' i : Fin 2, ‖FusionFrame.fusionGFamily V v i f‖ ^ 2) = 1 * ‖f‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_two]
      simp only [V, v, FusionFrame.fusionGFamily_apply, Submodule.starProjection_top,
        ContinuousLinearMap.id_apply, RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    exact ⟨hasSum_fintype _ |>.summable, hsum_eq.ge, hsum_eq.le⟩
  have hφ_fr : ∀ i : Fin 2, InnerProductSpace.IsHilbertFrame ℝ (φ i) 1 1 := fun i ↦ by
    rw [InnerProductSpace.isHilbertFrame_iff]
    refine ⟨zero_lt_one, le_rfl, fun y ↦ ⟨hasSum_fintype _ |>.summable, ?_, ?_⟩⟩ <;>
      · rw [tsum_fintype, Fintype.sum_unique, Submodule.coe_inner, real_inner_eq_re_inner]
        simp [φ, Submodule.norm_coe]
  have hdual : ∀ i : Fin 2, InnerProductSpace.IsDualFramePair ℝ (φ i) (φ i) := fun i ↦ by
    refine InnerProductSpace.isDualFramePair_iff.mpr ⟨⟨1, 1, hφ_fr i⟩, ⟨1, 1, hφ_fr i⟩, fun y ↦ ?_⟩
    have hs := hasSum_fintype (fun j : Unit ↦ ⟪φ i j, y⟫_ℝ • φ i j)
    rw [Fintype.sum_unique] at hs
    have hy : ⟪φ i (), y⟫_ℝ • φ i () = y := by ext; simp [φ, Submodule.coe_inner]
    rwa [hy] at hs
  have hSysV : IsFusionFrameSystem V v φ := isFusionFrameSystem_iff.mpr
    ⟨(isParsevalFusionFrame_iff.mp hPars).isFusionFrame, 1, 1, zero_lt_one, le_rfl,
      fun i ↦ ⟨1, 1, le_rfl, le_rfl, hφ_fr i⟩⟩
  let L : AmbientDirectSum ℝ (Fin 2) →L[ℝ] ℝ := fusionSynthesisCLM V v
  have hS_one : fusionFrameCLM V v = 1 :=
    ((isParsevalFusionFrame_iff_fusionFrameCLM_eq_one (fun _ ↦ by positivity)).mp hPars).2
  have hLC : L.comp (fusionAnalysisCLM V v) = 1 := by
    dsimp only [L]; rw [← fusionFrameCLM_eq_comp V v, hS_one]
  have hL_range : L.range = ⊤ := Submodule.eq_top_iff'.mpr fun x ↦
    ⟨fusionAnalysisCLM V v x, by
      change (L.comp (fusionAnalysisCLM V v)) x = x; rw [hLC, one_apply_eq_self]⟩
  have hL_closed : IsClosed (L.range : Set ℝ) := by rw [hL_range]; exact isClosed_univ
  have hMP_eq : L.moorePenrose hL_closed = fusionAnalysisCLM V v := by
    have hCV_mem : ∀ x : ℝ, fusionAnalysisCLM V v x ∈ L.kerᗮ := fun x g hg ↦ by
      have hDg : L g = 0 := hg
      rw [← adjoint_fusionSynthesisCLM V v, ContinuousLinearMap.adjoint_inner_right]
      change ⟪L g, x⟫_ℝ = 0; rw [hDg, inner_zero_left]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    set u := L.moorePenrose hL_closed x
    have hu_L : L u = x :=
      L.apply_moorePenrose_of_mem_range hL_closed (by rw [hL_range]; exact Submodule.mem_top)
    have hdiff_ker : u - fusionAnalysisCLM V v x ∈ L.ker := by
      rw [LinearMap.mem_ker, coe_coe, map_sub, hu_L]
      have h1 : L (fusionAnalysisCLM V v x) = x := by
        change (L.comp (fusionAnalysisCLM V v)) x = x; rw [hLC, one_apply_eq_self]
      rw [h1, sub_self]
    have hdiff_orth : u - fusionAnalysisCLM V v x ∈ L.kerᗮ :=
      L.kerᗮ.sub_mem (L.moorePenrose_apply_mem_ker_orthogonal hL_closed x) (hCV_mem x)
    have h0 := (Submodule.mem_orthogonal L.ker _).mp hdiff_orth _ hdiff_ker
    rw [sub_eq_zero.mp (inner_self_eq_zero.mp h0)]
  have hMP_norm : ‖L.moorePenrose hL_closed‖ = 1 := by
    rw [hMP_eq]
    have hC_le : ‖fusionAnalysisCLM V v‖ ≤ 1 := by
      simpa only [Real.sqrt_one] using
        (isParsevalFusionFrame_iff.mp hPars).isBesselFusionSeqWithBound.opNorm_fusionAnalysisCLM_le
    have hL_le : ‖L‖ ≤ 1 := by
      simpa only [Real.sqrt_one] using
        (isParsevalFusionFrame_iff.mp hPars).isBesselFusionSeqWithBound.opNorm_fusionSynthesisCLM_le
    have h1_le : 1 ≤ ‖L‖ * ‖fusionAnalysisCLM V v‖ := by
      calc (1 : ℝ) = ‖(1 : ℝ →L[ℝ] ℝ)‖ := by simp
        _ = ‖L.comp (fusionAnalysisCLM V v)‖ := by rw [hLC]
        _ ≤ ‖L‖ * ‖fusionAnalysisCLM V v‖ := L.opNorm_comp_le _
    exact le_antisymm hC_le (by nlinarith [norm_nonneg (fusionAnalysisCLM V v)])
  have hsum_half :
      (∑ j : Unit,
        ‖⟪(((w 0)⁻¹ : ℝ) • L (coordAdjointCLM ℝ (fun _ : Fin 2 ↦ ℝ) 0 (φ 0 j : ℝ))),
          (1 : ℝ)⟫_ℝ‖ ^ 2) = 1 / 2 := by
    rw [Fintype.sum_unique]
    have hL0 := DFunLike.congr_fun
      (fusionSynthesisCLM_comp_coordAdjointCLM hSysV.isFusionFrame.isBesselFusionSeq 0) (1 : ℝ)
    rw [comp_apply] at hL0; dsimp only [L, φ, w, V, v] at hL0 ⊢; rw [hL0]
    simp [Submodule.starProjection_top, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨V, inferInstance, v, w, φ, φ, L, hL_closed, rfl, hSysV, hdual, hφ_fr,
    isSemiNormalizedWeights_iff.mpr ⟨zero_lt_one, le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩,
    hLC, hsum_half, ?_⟩
  rw [hMP_norm]; norm_num [w]

end Papers.arxiv_2303_01202
