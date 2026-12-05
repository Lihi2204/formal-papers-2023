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

public import Papers.arxiv_2303_01202.FusionFrames
import PaperLib.Analysis.InnerProductSpace.MoorePenrose
import PaperLib.Analysis.InnerProductSpace.BesselCharacterization
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Fusion Frame Operators, Reconstruction, Cascaded Duals, and Characterizations

Formalization of the operator-theoretic half of Section 3 (`Fusion frames`) of *A Survey of Fusion
Frames in Hilbert Spaces* (`arXiv:2303.01202v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- Adjoint, uniqueness, boundedness TFAE, and unconditional convergence properties of fusion frame
  operators (`IsFusionSynthesisOp.adjoint_isFusionAnalysisOp`,
  `IsFusionAnalysisOp.adjoint_isFusionSynthesisOp`, `isBesselFusionSeqWithBound_tfae`,
  `IsBesselFusionSeq.summable_synthesis`, `IsBesselFusionSeq.summable_sq_weight_starProjection`).
- Invertibility, operator-norm bounds, reconstruction formulas, and Loewner characterizations
  (`isPositive_fusionFrameCLM`, `IsFusionFrameWithBounds.isUnit_fusionFrameCLM`,
  `IsFusionFrameWithBounds.opNorm_fusionFrameCLM_le`,
  `IsFusionFrameWithBounds.le_opNorm_fusionFrameCLM`,
  `IsFusionFrameWithBounds.opNorm_fusionFrameEquiv_symm_le`,
  `IsFusionFrameWithBounds.inv_le_opNorm_fusionFrameEquiv_symm`,
  `IsFusionFrame.hasSum_starProjection_symm`, `IsFusionFrame.hasSum_symm_starProjection`,
  `isFusionFrameWithBounds_iff_loewner`,
  `isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul_one`,
  `isParsevalFusionFrame_iff_fusionFrameCLM_eq_one`,
  `IsTightFusionFrameWithBound.hasSum_reconstruction`,
  `IsParsevalFusionFrame.hasSum_reconstruction`).
- Sharp repaired cascaded dual frames, unconditional `[Finite I]` and canonical-dual corollaries,
  and Hilbert-space counterexample without a uniform upper bound on local duals
  (`global_dual_frame_of_fusionFrameSystem`, `global_dual_frame_of_fusionFrameSystem_of_finite`,
  `global_dual_frame_of_canonical_local_duals`,
  `fusionFrameCLM_eq_synthesis_comp_analysis_of_dual`,
  `exists_fusionFrameSystem_dual_not_bessel`).
- Synthesis surjectivity, analysis injectivity/closed-range, and `ker(D)ᗮ` frame-bound
  characterizations (`isFusionFrame_tfae`,
  `isFusionFrameWithBounds_iff_complete_and_synthesis_ker_orthogonal`).

## Source correspondence

Corresponds to `Main.tex:463-654` of `Main.tex`
(`arXiv:2303.01202v1`):
- Lemma `\ref{adjointlemma}`, Theorem `\ref{synthesisthm}`, and Remark `\ref{unconditional}`
  (`Main.tex:469-520`)
- Theorem `\ref{fusionframethm}` and Eq. `\eqref{fusionframereconstruction}` (`Main.tex:522-567`)
- Lemma `\ref{globalisfusionre}` (`Main.tex:569-588`)
- Corollary `\ref{charoffusfr}` and Corollary `\ref{tightfusionchar}` (`Main.tex:590-611`)
- Theorem `\ref{fusionframechar}` and Proposition `\ref{L Caracterizacion fusion frames}`
  (`Main.tex:613-654`)

## Formalization Notes

- In Lemma `\ref{globalisfusionre}` (`Main.tex:569-588`), over an infinite index set `I`, assuming
  only fiberwise dual frames `φd i` without a uniform upper frame bound `sup_i B_i^d < ∞` (which
  the survey itself explicitly imposes in Subsection 6.3 at `Main.tex:1700-1702`) does not ensure
  that `vφd` or `S_V⁻¹ vφd` is Bessel or a frame (`exists_fusionFrameSystem_dual_not_bessel`). We
  prove the sharp repaired lemma (`global_dual_frame_of_fusionFrameSystem`,
  `fusionFrameCLM_eq_synthesis_comp_analysis_of_dual`) together with unconditional corollaries for
  `[Finite I]` and for canonical local dual frames.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2303_01202

/-! ### Fusion Frame Operators (`Lemma \ref{adjointlemma}`, `Theorem \ref{synthesisthm}`) -/

section FusionOperatorsSection

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma norm_fusionGFamily_apply_sq'' (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) (i : I) (f : H) :
    ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 = v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 := by
  rw [FusionFrame.fusionGFamily_apply, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]

private lemma starProjection_inner_eq (U : Submodule 𝕜 H) [U.HasOrthogonalProjection]
    (x y : H) : ⟪U.starProjection x, y⟫_𝕜 = ⟪x, U.starProjection y⟫_𝕜 :=
  U.starProjection_isSymmetric x y

section BridgesAndAdjoint
variable [CompleteSpace H]
variable {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}

private lemma adjoint_fusionGFamily' (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) (i : I) :
    (FusionFrame.fusionGFamily V v i).adjoint = FusionFrame.fusionGFamily V v i := by
  ext f
  refine ext_inner_right 𝕜 fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, FusionFrame.fusionGFamily_apply,
    FusionFrame.fusionGFamily_apply, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
    starProjection_inner_eq (V i) f g]

private lemma adjoint_fusionGFamily_self_apply' (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) (i : I) (f : H) :
    (FusionFrame.fusionGFamily V v i).adjoint (FusionFrame.fusionGFamily V v i f) =
      ((v i : 𝕜) ^ 2) • (V i).starProjection f := by
  rw [adjoint_fusionGFamily', FusionFrame.fusionGFamily_apply, FusionFrame.fusionGFamily_apply,
    map_smul, smul_smul, ← sq,
    (V i).starProjection_eq_self_iff.mpr ((V i).starProjection_apply_mem f)]

/-- If `(V, v)` is a Bessel fusion sequence, `fusionSynthesisCLM V v` satisfies
`IsFusionSynthesisOp V v`. -/
theorem IsBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM
    (hV : IsBesselFusionSeq V v) : IsFusionSynthesisOp V v (fusionSynthesisCLM V v) := by
  rw [isFusionSynthesisOp_iff]
  intro f
  rw [fusionSynthesisCLM_def]
  have hs := InnerProductSpace.hasSum_gSynthesisCLM hV.isGBessel f
  have hterm : (fun i ↦ (FusionFrame.fusionGFamily V v i).adjoint (f i)) =
      fun i ↦ (v i : 𝕜) • (V i).starProjection (f i) := by
    funext i
    rw [adjoint_fusionGFamily', FusionFrame.fusionGFamily_apply]
  rwa [hterm] at hs

omit [CompleteSpace H] in
/-- If `(V, v)` is a Bessel fusion sequence, `fusionAnalysisCLM V v` satisfies
`IsFusionAnalysisOp V v`. -/
theorem IsBesselFusionSeq.isFusionAnalysisOp_fusionAnalysisCLM
    (hV : IsBesselFusionSeq V v) : IsFusionAnalysisOp V v (fusionAnalysisCLM V v) := by
  rw [isFusionAnalysisOp_iff]
  intro x i
  rw [fusionAnalysisCLM_def, InnerProductSpace.gAnalysisCLM_apply hV.isGBessel,
    FusionFrame.fusionGFamily_apply]

/-- If `(V, v)` is a Bessel fusion sequence, `fusionFrameCLM V v` satisfies
`IsFusionFrameOp V v`. -/
theorem IsBesselFusionSeq.isFusionFrameOp_fusionFrameCLM
    (hV : IsBesselFusionSeq V v) : IsFusionFrameOp V v (fusionFrameCLM V v) := by
  rw [isFusionFrameOp_iff]
  intro x
  rw [fusionFrameCLM_def]
  have hs := InnerProductSpace.hasSum_gFrameCLM hV.isGBessel x
  have hterm : (fun i ↦ (FusionFrame.fusionGFamily V v i).adjoint
      (FusionFrame.fusionGFamily V v i x)) =
      fun i ↦ ((v i : 𝕜) ^ 2) • (V i).starProjection x :=
    funext fun i ↦ adjoint_fusionGFamily_self_apply' V v i x
  rwa [hterm] at hs

omit [CompleteSpace H] in
/-- Uniqueness of the bounded fusion synthesis operator. -/
theorem IsFusionSynthesisOp.eq_of_isFusionSynthesisOp {D₁ D₂ : AmbientDirectSum H I →L[𝕜] H}
    (h₁ : IsFusionSynthesisOp V v D₁) (h₂ : IsFusionSynthesisOp V v D₂) : D₁ = D₂ := by
  ext f
  exact ((isFusionSynthesisOp_iff.mp h₁) f).unique ((isFusionSynthesisOp_iff.mp h₂) f)

omit [CompleteSpace H] in
/-- Uniqueness of the bounded fusion analysis operator. -/
theorem IsFusionAnalysisOp.eq_of_isFusionAnalysisOp {C₁ C₂ : H →L[𝕜] AmbientDirectSum H I}
    (h₁ : IsFusionAnalysisOp V v C₁) (h₂ : IsFusionAnalysisOp V v C₂) : C₁ = C₂ := by
  ext x i
  rw [isFusionAnalysisOp_iff.mp h₁ x i, isFusionAnalysisOp_iff.mp h₂ x i]

omit [CompleteSpace H] in
/-- Uniqueness of the bounded fusion frame operator. -/
theorem IsFusionFrameOp.eq_of_isFusionFrameOp {S₁ S₂ : H →L[𝕜] H}
    (h₁ : IsFusionFrameOp V v S₁) (h₂ : IsFusionFrameOp V v S₂) : S₁ = S₂ := by
  ext x
  exact ((isFusionFrameOp_iff.mp h₁) x).unique ((isFusionFrameOp_iff.mp h₂) x)

/-- Any operator satisfying `IsFusionSynthesisOp V v D` coincides with `fusionSynthesisCLM V v`
when `(V, v)` is a Bessel fusion sequence. -/
theorem IsBesselFusionSeq.eq_fusionSynthesisCLM (hV : IsBesselFusionSeq V v)
    {D : AmbientDirectSum H I →L[𝕜] H} (hD : IsFusionSynthesisOp V v D) :
    D = fusionSynthesisCLM V v :=
  hD.eq_of_isFusionSynthesisOp hV.isFusionSynthesisOp_fusionSynthesisCLM

omit [CompleteSpace H] in
/-- Any operator satisfying `IsFusionAnalysisOp V v C` coincides with `fusionAnalysisCLM V v`
when `(V, v)` is a Bessel fusion sequence. -/
theorem IsBesselFusionSeq.eq_fusionAnalysisCLM (hV : IsBesselFusionSeq V v)
    {C : H →L[𝕜] AmbientDirectSum H I} (hC : IsFusionAnalysisOp V v C) :
    C = fusionAnalysisCLM V v :=
  hC.eq_of_isFusionAnalysisOp hV.isFusionAnalysisOp_fusionAnalysisCLM

/-- Any operator satisfying `IsFusionFrameOp V v S` coincides with `fusionFrameCLM V v`
when `(V, v)` is a Bessel fusion sequence. -/
theorem IsBesselFusionSeq.eq_fusionFrameCLM (hV : IsBesselFusionSeq V v)
    {S : H →L[𝕜] H} (hS : IsFusionFrameOp V v S) :
    S = fusionFrameCLM V v :=
  hS.eq_of_isFusionFrameOp hV.isFusionFrameOp_fusionFrameCLM

/-- If `D` is a bounded fusion synthesis operator for `(V, v)`, then `D.adjoint` is a bounded
fusion analysis operator for `(V, v)`. -/
theorem IsFusionSynthesisOp.adjoint_isFusionAnalysisOp {D : AmbientDirectSum H I →L[𝕜] H}
    (hD : IsFusionSynthesisOp V v D) : IsFusionAnalysisOp V v D.adjoint := by
  classical
  rw [isFusionAnalysisOp_iff]
  intro g i
  have hsingle (y : H) : D (lp.single 2 i y) = (v i : 𝕜) • (V i).starProjection y := by
    refine ((isFusionSynthesisOp_iff.mp hD) (lp.single 2 i y)).unique ?_
    have hs := hasSum_single
      (f := fun j : I ↦ (v j : 𝕜) • (V j).starProjection ((lp.single 2 i y : I → H) j))
      i fun j hj ↦ by simp [Pi.single_eq_of_ne hj]
    simpa only [lp.coeFn_single, Pi.single_eq_same] using hs
  refine ext_inner_right 𝕜 fun y ↦ ?_
  calc ⟪(D.adjoint g : I → H) i, y⟫_𝕜
      = ⟪D.adjoint g, (lp.single 2 i y : AmbientDirectSum H I)⟫_𝕜 :=
        (lp.inner_single_right i y (D.adjoint g)).symm
    _ = ⟪g, D (lp.single 2 i y)⟫_𝕜 := ContinuousLinearMap.adjoint_inner_left D _ _
    _ = ⟪g, (v i : 𝕜) • (V i).starProjection y⟫_𝕜 := by rw [hsingle]
    _ = ⟪(v i : 𝕜) • (V i).starProjection g, y⟫_𝕜 := by
        rw [inner_smul_right, inner_smul_left, RCLike.conj_ofReal,
          starProjection_inner_eq (V i) g y]

/-- If `C` is a bounded fusion analysis operator for `(V, v)`, then `C.adjoint` is a bounded
fusion synthesis operator for `(V, v)`. -/
theorem IsFusionAnalysisOp.adjoint_isFusionSynthesisOp {C : H →L[𝕜] AmbientDirectSum H I}
    (hC : IsFusionAnalysisOp V v C) : IsFusionSynthesisOp V v C.adjoint := by
  classical
  rw [isFusionSynthesisOp_iff]
  intro f
  have hsingle (i : I) :
      C.adjoint (lp.single 2 i (f i)) = (v i : 𝕜) • (V i).starProjection (f i) := by
    set fi : H := f i
    refine ext_inner_right 𝕜 fun g ↦ ?_
    calc ⟪C.adjoint (lp.single 2 i fi), g⟫_𝕜
        = ⟪(lp.single 2 i fi : AmbientDirectSum H I), C g⟫_𝕜 :=
          ContinuousLinearMap.adjoint_inner_left C _ _
      _ = ⟪fi, (C g : I → H) i⟫_𝕜 := lp.inner_single_left i fi (C g)
      _ = ⟪fi, (v i : 𝕜) • (V i).starProjection g⟫_𝕜 := by
          rw [isFusionAnalysisOp_iff.mp hC g i]
      _ = ⟪(v i : 𝕜) • (V i).starProjection fi, g⟫_𝕜 := by
          rw [inner_smul_right, inner_smul_left, RCLike.conj_ofReal,
            starProjection_inner_eq (V i) fi g]
  have hs := C.adjoint.hasSum (lp.hasSum_single (E := fun _ ↦ H) (p := 2) ENNReal.ofNat_ne_top f)
  simpa only [hsingle] using hs

omit [CompleteSpace H] in
/-- Composing a bounded fusion synthesis operator `D` with a bounded fusion analysis operator `C`
yields a bounded fusion frame operator `D ∘L C`. -/
theorem IsFusionSynthesisOp.comp_isFusionAnalysisOp_isFusionFrameOp
    {D : AmbientDirectSum H I →L[𝕜] H} {C : H →L[𝕜] AmbientDirectSum H I}
    (hD : IsFusionSynthesisOp V v D) (hC : IsFusionAnalysisOp V v C) :
    IsFusionFrameOp V v (D.comp C) := by
  rw [isFusionFrameOp_iff]
  intro x
  have hterm : (fun i ↦ (v i : 𝕜) • (V i).starProjection ((C x : I → H) i)) =
      fun i ↦ ((v i : 𝕜) ^ 2) • (V i).starProjection x := by
    funext i
    rw [isFusionAnalysisOp_iff.mp hC x i, map_smul, smul_smul, ← sq,
      (V i).starProjection_eq_self_iff.mpr ((V i).starProjection_apply_mem x)]
  simpa only [comp_apply, hterm] using (isFusionSynthesisOp_iff.mp hD) (C x)

/-- If `D` satisfies `IsFusionSynthesisOp V v D`, then `D ∘L D.adjoint` satisfies
`IsFusionFrameOp V v` and is self-adjoint. -/
theorem IsFusionSynthesisOp.comp_adjoint_isFusionFrameOp_and_isSelfAdjoint
    {D : AmbientDirectSum H I →L[𝕜] H} (hD : IsFusionSynthesisOp V v D) :
    IsFusionFrameOp V v (D.comp D.adjoint) ∧ IsSelfAdjoint (D.comp D.adjoint) :=
  ⟨hD.comp_isFusionAnalysisOp_isFusionFrameOp hD.adjoint_isFusionAnalysisOp,
    (ContinuousLinearMap.isPositive_self_comp_adjoint D).isSelfAdjoint⟩

/-- If `C` satisfies `IsFusionAnalysisOp V v C`, then `C.adjoint ∘L C` satisfies
`IsFusionFrameOp V v` and is self-adjoint. -/
theorem IsFusionAnalysisOp.adjoint_comp_isFusionFrameOp_and_isSelfAdjoint
    {C : H →L[𝕜] AmbientDirectSum H I} (hC : IsFusionAnalysisOp V v C) :
    IsFusionFrameOp V v (C.adjoint.comp C) ∧ IsSelfAdjoint (C.adjoint.comp C) :=
  ⟨hC.adjoint_isFusionSynthesisOp.comp_isFusionAnalysisOp_isFusionFrameOp hC,
    (ContinuousLinearMap.isPositive_adjoint_comp_self C).isSelfAdjoint⟩

/-- Adjoint of `fusionSynthesisCLM V v` is `fusionAnalysisCLM V v`. -/
theorem adjoint_fusionSynthesisCLM (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : I → ℝ) : (fusionSynthesisCLM V v).adjoint = fusionAnalysisCLM V v := by
  rw [fusionSynthesisCLM_def, InnerProductSpace.adjoint_gSynthesisCLM, fusionAnalysisCLM_def]

/-- Adjoint of `fusionAnalysisCLM V v` is `fusionSynthesisCLM V v`. -/
theorem adjoint_fusionAnalysisCLM (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : I → ℝ) : (fusionAnalysisCLM V v).adjoint = fusionSynthesisCLM V v := by
  rw [fusionAnalysisCLM_def, ← InnerProductSpace.gSynthesisCLM_def, fusionSynthesisCLM_def]

/-- Factorization `fusionFrameCLM V v = (fusionSynthesisCLM V v).comp (fusionAnalysisCLM V v)`. -/
theorem fusionFrameCLM_eq_comp (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : I → ℝ) : fusionFrameCLM V v = (fusionSynthesisCLM V v).comp (fusionAnalysisCLM V v) := by
  rw [fusionFrameCLM_def, InnerProductSpace.gFrameCLM_def, fusionSynthesisCLM_def,
    fusionAnalysisCLM_def]

/-- `fusionFrameCLM V v` is self-adjoint. -/
theorem isSelfAdjoint_fusionFrameCLM (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) : IsSelfAdjoint (fusionFrameCLM V v) := by
  rw [fusionFrameCLM_def]
  exact InnerProductSpace.isSelfAdjoint_gFrameCLM (FusionFrame.fusionGFamily V v)

/-- `fusionFrameCLM V v` is a positive operator. -/
theorem isPositive_fusionFrameCLM (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) :
    (fusionFrameCLM V v).IsPositive := by
  rw [fusionFrameCLM_def]
  exact InnerProductSpace.isPositive_gFrameCLM (FusionFrame.fusionGFamily V v)

end BridgesAndAdjoint

section SynthesisThm
variable [CompleteSpace H]
variable {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {B_V : ℝ}

/-- Norm bound `‖fusionSynthesisCLM V v‖ ≤ √B_V` for a `B_V`-Bessel fusion sequence. -/
theorem IsBesselFusionSeqWithBound.opNorm_fusionSynthesisCLM_le
    (hV : IsBesselFusionSeqWithBound V v B_V) :
    ‖fusionSynthesisCLM V v‖ ≤ Real.sqrt B_V := by
  rw [fusionSynthesisCLM_def]
  exact hV.isGBesselWithBound.opNorm_gSynthesisCLM_le

omit [CompleteSpace H] in
/-- Norm bound `‖fusionAnalysisCLM V v‖ ≤ √B_V` for a `B_V`-Bessel fusion sequence. -/
theorem IsBesselFusionSeqWithBound.opNorm_fusionAnalysisCLM_le
    (hV : IsBesselFusionSeqWithBound V v B_V) :
    ‖fusionAnalysisCLM V v‖ ≤ Real.sqrt B_V := by
  rw [fusionAnalysisCLM_def]
  exact hV.isGBesselWithBound.opNorm_gAnalysisCLM_le

/-- Norm bound `‖fusionFrameCLM V v‖ ≤ B_V` for a `B_V`-Bessel fusion sequence. -/
theorem IsBesselFusionSeqWithBound.opNorm_fusionFrameCLM_le
    (hV : IsBesselFusionSeqWithBound V v B_V) :
    ‖fusionFrameCLM V v‖ ≤ B_V := by
  rw [fusionFrameCLM_def]
  exact hV.isGBesselWithBound.opNorm_gFrameCLM_le

/-- Four-way equivalence characterizing Bessel fusion sequences with bound `B_V > 0` in terms of
bounded synthesis, analysis, and fusion frame operators. -/
theorem isBesselFusionSeqWithBound_tfae (hB : 0 < B_V) (hv : ∀ i, 0 < v i) :
    List.TFAE
      [ IsBesselFusionSeqWithBound V v B_V,
        ∃ D : AmbientDirectSum H I →L[𝕜] H,
          IsFusionSynthesisOp V v D ∧ ‖D‖ ≤ Real.sqrt B_V,
        ∃ C : H →L[𝕜] AmbientDirectSum H I,
          IsFusionAnalysisOp V v C ∧ ‖C‖ ≤ Real.sqrt B_V,
        ∃ S : H →L[𝕜] H, IsFusionFrameOp V v S ∧ ‖S‖ ≤ B_V ] := by
  tfae_have 1 → 2 := fun hV ↦
    ⟨fusionSynthesisCLM V v,
      (isBesselFusionSeq_iff.mpr ⟨B_V, hV⟩).isFusionSynthesisOp_fusionSynthesisCLM,
      hV.opNorm_fusionSynthesisCLM_le⟩
  tfae_have 2 → 3 := fun ⟨D, hD, hDn⟩ ↦
    ⟨D.adjoint, hD.adjoint_isFusionAnalysisOp, by simpa only [LinearIsometryEquiv.norm_map]⟩
  tfae_have 3 → 4 := fun ⟨C, hC, hCn⟩ ↦ by
    refine ⟨C.adjoint.comp C,
      hC.adjoint_isFusionSynthesisOp.comp_isFusionAnalysisOp_isFusionFrameOp hC, ?_⟩
    rw [ContinuousLinearMap.norm_adjoint_comp_self]
    exact (mul_le_mul hCn hCn (norm_nonneg _) (Real.sqrt_nonneg B_V)).trans_eq
      (Real.mul_self_sqrt hB.le)
  tfae_have 4 → 1 := fun ⟨S, hS, hSn⟩ ↦ by
    rw [isBesselFusionSeqWithBound_iff, InnerProductSpace.isGBesselWithBound_iff]
    refine ⟨hB, hv, hB.le, fun f ↦ ?_⟩
    have hs := (RCLike.reCLM (K := 𝕜)).hasSum ((innerSL 𝕜 f).hasSum (isFusionFrameOp_iff.mp hS f))
    have hterm :
        (fun i ↦ RCLike.reCLM ((innerSL 𝕜 f) (((v i : 𝕜) ^ 2) • (V i).starProjection f))) =
          fun i ↦ ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 := funext fun i ↦ by
      rw [RCLike.reCLM_apply, innerSL_apply_apply, inner_smul_right, ← RCLike.ofReal_pow,
        RCLike.re_ofReal_mul, inner_re_symm, (V i).re_inner_starProjection_eq_normSq f,
        ← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply,
        norm_fusionGFamily_apply_sq'']
    rw [hterm] at hs
    refine ⟨hs.summable, hs.tsum_eq.symm ▸ ?_⟩
    rw [RCLike.reCLM_apply, innerSL_apply_apply]
    calc RCLike.re ⟪f, S f⟫_𝕜 ≤ ‖⟪f, S f⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖f‖ * ‖S f‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (‖S‖ * ‖f‖) := mul_le_mul_of_nonneg_left (S.le_opNorm f) (norm_nonneg _)
      _ = ‖S‖ * ‖f‖ ^ 2 := by ring
      _ ≤ B_V * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right hSn (sq_nonneg _)
  tfae_finish

/-- For any Bessel fusion sequence `(V, v)` and `f ∈ K_H^2`, `∑_i v_i π_{V_i} f_i` converges
unconditionally. -/
theorem IsBesselFusionSeq.summable_synthesis (hV : IsBesselFusionSeq V v)
    (f : AmbientDirectSum H I) :
    Summable (fun i ↦ (v i : 𝕜) • (V i).starProjection (f i)) :=
  ((isFusionSynthesisOp_iff.mp hV.isFusionSynthesisOp_fusionSynthesisCLM) f).summable

/-- For any Bessel fusion sequence `(V, v)` and `f ∈ K_H^2`, `∑_i v_i^2 π_{V_i} f_i` converges
unconditionally in `H`. -/
theorem IsBesselFusionSeq.summable_sq_weight_starProjection (hV : IsBesselFusionSeq V v)
    (f : AmbientDirectSum H I) :
    Summable (fun i ↦ ((v i : 𝕜) ^ 2) • (V i).starProjection (f i)) := by
  classical
  obtain ⟨B_V, hBV⟩ := isBesselFusionSeq_iff.mp hV
  let gfun : I → H := fun i ↦ if V i = ⊥ then 0 else (v i : 𝕜) • f i
  have hnorm_le : ∀ i, ‖gfun i‖ ^ 2 ≤ B_V * ‖f i‖ ^ 2 := fun i ↦ by
    dsimp only [gfun]
    split_ifs with hbot
    · rw [norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hBV.pos.le (sq_nonneg _)
    · have hvle : v i ≤ Real.sqrt B_V := hBV.weight_le_sqrt_of_ne_bot hbot
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hBV.weight_pos i), mul_pow]
      have hvsq : v i ^ 2 ≤ B_V := by
        calc v i ^ 2 ≤ (Real.sqrt B_V) ^ 2 :=
              pow_le_pow_left₀ (hBV.weight_pos i).le hvle 2
          _ = B_V := Real.sq_sqrt hBV.pos.le
      exact mul_le_mul_of_nonneg_right hvsq (sq_nonneg _)
  have hf_sum : Summable (fun i ↦ ‖f i‖ ^ 2) :=
    InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp f.2
  have hg_sum : Summable (fun i ↦ ‖gfun i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hnorm_le (hf_sum.const_smul B_V)
  let g : AmbientDirectSum H I := InnerProductSpace.lpOfSummableNormSq hg_sum
  have hs := ((isFusionSynthesisOp_iff.mp hV.isFusionSynthesisOp_fusionSynthesisCLM) g).summable
  have hterm : (fun i ↦ (v i : 𝕜) • (V i).starProjection (g i)) =
      fun i ↦ ((v i : 𝕜) ^ 2) • (V i).starProjection (f i) := funext fun i ↦ by
    rw [show g i = gfun i from InnerProductSpace.lpOfSummableNormSq_apply hg_sum i]
    dsimp only [gfun]
    split_ifs with hbot
    · have hp0 : (V i).starProjection (f i) = 0 := by
        have hmem : (V i).starProjection (f i) ∈ (⊥ : Submodule 𝕜 H) :=
          hbot ▸ (V i).starProjection_apply_mem (f i)
        exact (Submodule.mem_bot 𝕜).mp hmem
      simp [hp0]
    · rw [map_smul, smul_smul, ← sq]
  rwa [← hterm]

end SynthesisThm

end FusionOperatorsSection

/-! ### Invertibility, Reconstruction, Loewner Bounds, and Cascaded Duals -/

section InvertibilityAndDuals

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma completeSpace_of_hasOrthogonalProjection' (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] : CompleteSpace ↥U := by
  have hcl : IsClosed (U : Set H) := by
    rw [← U.range_starProjection]
    exact U.isIdempotentElem_starProjection.isClosed_range
  exact hcl.completeSpace_coe

private lemma ringInverse_fusionFrameCLM_eq_equiv_symm {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} (hV : IsFusionFrame V v) :
    Ring.inverse (fusionFrameCLM V v) = ((fusionFrameEquiv hV).symm : H →L[𝕜] H) := by
  let u : (H →L[𝕜] H)ˣ :=
    { val := fusionFrameCLM V v
      inv := ((fusionFrameEquiv hV).symm : H →L[𝕜] H)
      val_inv := by
        ext f
        change fusionFrameCLM V v ((fusionFrameEquiv hV).symm f) = f
        rw [← coe_fusionFrameEquiv hV]
        exact (fusionFrameEquiv hV).apply_symm_apply f
      inv_val := by
        ext f
        change (fusionFrameEquiv hV).symm (fusionFrameCLM V v f) = f
        rw [← fusionFrameEquiv_apply hV f]
        exact (fusionFrameEquiv hV).symm_apply_apply f }
  exact Ring.inverse_unit u

section FusionFrameThmAndLoewner
variable {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A_V B_V : ℝ}

/-- The fusion frame operator of a fusion frame is invertible. -/
theorem IsFusionFrameWithBounds.isUnit_fusionFrameCLM
    (hV : IsFusionFrameWithBounds V v A_V B_V) :
    IsUnit (fusionFrameCLM V v) := by
  rw [fusionFrameCLM_def]
  exact InnerProductSpace.isGFrame_iff_isUnit_gFrameCLM.mp hV.isFusionFrame.isGFrame

/-- Upper operator-norm bound `‖S_V‖ ≤ B_V`. -/
theorem IsFusionFrameWithBounds.opNorm_fusionFrameCLM_le
    (hV : IsFusionFrameWithBounds V v A_V B_V) :
    ‖fusionFrameCLM V v‖ ≤ B_V :=
  hV.isBesselFusionSeqWithBound.opNorm_fusionFrameCLM_le

/-- Lower operator-norm bound `A_V ≤ ‖S_V‖` on a nontrivial Hilbert space `H`. -/
theorem IsFusionFrameWithBounds.le_opNorm_fusionFrameCLM [Nontrivial H]
    (hV : IsFusionFrameWithBounds V v A_V B_V) :
    A_V ≤ ‖fusionFrameCLM V v‖ := by
  obtain ⟨f, hf⟩ := exists_ne (0 : H)
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have h1 := hV.isGFrameWithBounds.mul_norm_le_norm_gFrameCLM f
  rw [← fusionFrameCLM_def] at h1
  exact le_of_mul_le_mul_right (h1.trans ((fusionFrameCLM V v).le_opNorm f)) hf_pos

/-- Upper operator-norm bound `‖S_V⁻¹‖ ≤ A_V⁻¹`. -/
theorem IsFusionFrameWithBounds.opNorm_fusionFrameEquiv_symm_le
    (hV : IsFusionFrameWithBounds V v A_V B_V) :
    ‖((fusionFrameEquiv hV.isFusionFrame).symm : H →L[𝕜] H)‖ ≤ A_V⁻¹ := by
  rw [← ringInverse_fusionFrameCLM_eq_equiv_symm hV.isFusionFrame, fusionFrameCLM_def]
  exact hV.isGFrameWithBounds.opNorm_ringInverse_gFrameCLM_le

/-- Lower operator-norm bound `B_V⁻¹ ≤ ‖S_V⁻¹‖` on a nontrivial Hilbert space `H`. -/
theorem IsFusionFrameWithBounds.inv_le_opNorm_fusionFrameEquiv_symm [Nontrivial H]
    (hV : IsFusionFrameWithBounds V v A_V B_V) :
    B_V⁻¹ ≤ ‖((fusionFrameEquiv hV.isFusionFrame).symm : H →L[𝕜] H)‖ := by
  obtain ⟨f, hf⟩ := exists_ne (0 : H)
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let Sinv : H →L[𝕜] H := ((fusionFrameEquiv hV.isFusionFrame).symm : H →L[𝕜] H)
  have hfix : fusionFrameCLM V v (Sinv f) = f := by
    rw [← coe_fusionFrameEquiv hV.isFusionFrame]
    exact (fusionFrameEquiv hV.isFusionFrame).apply_symm_apply f
  have hnorm : ‖f‖ ≤ B_V * (‖Sinv‖ * ‖f‖) := by
    calc ‖f‖ = ‖fusionFrameCLM V v (Sinv f)‖ := by rw [hfix]
      _ ≤ ‖fusionFrameCLM V v‖ * ‖Sinv f‖ := (fusionFrameCLM V v).le_opNorm _
      _ ≤ B_V * ‖Sinv f‖ := mul_le_mul_of_nonneg_right hV.opNorm_fusionFrameCLM_le (norm_nonneg _)
      _ ≤ B_V * (‖Sinv‖ * ‖f‖) := mul_le_mul_of_nonneg_left (Sinv.le_opNorm f) hV.upper_pos.le
  have h1 : 1 ≤ B_V * ‖Sinv‖ := by
    have hmul : 1 * ‖f‖ ≤ (B_V * ‖Sinv‖) * ‖f‖ := by linarith
    exact le_of_mul_le_mul_right hmul hf_pos
  exact (inv_le_iff_one_le_mul₀' hV.upper_pos).mpr h1

/-- First unconditional fusion frame reconstruction formula `f = ∑_i v_i^2 π_{V_i} S_V⁻¹ f`. -/
theorem IsFusionFrame.hasSum_starProjection_symm (hV : IsFusionFrame V v) (f : H) :
    HasSum (fun i ↦ (v i ^ 2 : 𝕜) • (V i).starProjection ((fusionFrameEquiv hV).symm f)) f := by
  have hs := (isFusionFrameOp_iff.mp hV.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM)
    ((fusionFrameEquiv hV).symm f)
  have hfix : fusionFrameCLM V v ((fusionFrameEquiv hV).symm f) = f := by
    rw [← coe_fusionFrameEquiv hV]
    exact (fusionFrameEquiv hV).apply_symm_apply f
  rw [hfix] at hs
  simpa only [RCLike.ofReal_pow] using hs

/-- Second unconditional fusion frame reconstruction formula `f = ∑_i v_i^2 S_V⁻¹ π_{V_i} f`. -/
theorem IsFusionFrame.hasSum_symm_starProjection (hV : IsFusionFrame V v) (f : H) :
    HasSum (fun i ↦ (v i ^ 2 : 𝕜) • (fusionFrameEquiv hV).symm ((V i).starProjection f)) f := by
  have hs := (isFusionFrameOp_iff.mp hV.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM) f
  have hs' := ((fusionFrameEquiv hV).symm : H →L[𝕜] H).hasSum hs
  have hfix : ((fusionFrameEquiv hV).symm : H →L[𝕜] H) (fusionFrameCLM V v f) = f := by
    change (fusionFrameEquiv hV).symm (fusionFrameCLM V v f) = f
    rw [← fusionFrameEquiv_apply hV f]
    exact (fusionFrameEquiv hV).symm_apply_apply f
  rw [hfix] at hs'
  refine hs'.congr_fun fun i ↦ ?_
  simp

/-- Assuming `0 < A_V ≤ B_V` and `0 < v_i`, `(V, v)` is an `(A_V, B_V)`-fusion frame if and only
if it is a Bessel fusion sequence satisfying `A_V • 1 ≤ S_V ≤ B_V • 1`. -/
theorem isFusionFrameWithBounds_iff_loewner (hA : 0 < A_V) (hAB : A_V ≤ B_V) (hv : ∀ i, 0 < v i) :
    IsFusionFrameWithBounds V v A_V B_V ↔
      IsBesselFusionSeq V v ∧
        (A_V : 𝕜) • (1 : H →L[𝕜] H) ≤ fusionFrameCLM V v ∧
        fusionFrameCLM V v ≤ (B_V : 𝕜) • (1 : H →L[𝕜] H) := by
  refine ⟨fun hV ↦ ⟨hV.isFusionFrame.isBesselFusionSeq, ?_⟩, fun ⟨hBess, hlow, hupp⟩ ↦ ?_⟩
  · rw [fusionFrameCLM_def, ContinuousLinearMap.one_def]
    exact ⟨hV.isGFrameWithBounds.smul_id_le_gFrameCLM, hV.isGFrameWithBounds.gFrameCLM_le_smul_id⟩
  · rw [isFusionFrameWithBounds_iff]
    refine ⟨hv, (InnerProductSpace.isGFrameWithBounds_iff_smul_id_le_gFrameCLM hBess.isGBessel
      hA hAB).mpr ?_⟩
    rw [← fusionFrameCLM_def, ← ContinuousLinearMap.one_def]
    exact ⟨hlow, hupp⟩

/-- Assuming `0 < A_V` and `0 < v_i`, `(V, v)` is an `A_V`-tight fusion frame if and only if it is
a Bessel fusion sequence with `S_V = A_V • 1`. -/
theorem isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul_one
    (hA : 0 < A_V) (hv : ∀ i, 0 < v i) :
    IsTightFusionFrameWithBound V v A_V ↔
      IsBesselFusionSeq V v ∧ fusionFrameCLM V v = (A_V : 𝕜) • (1 : H →L[𝕜] H) := by
  rw [isTightFusionFrameWithBound_iff, isFusionFrameWithBounds_iff_loewner hA le_rfl hv]
  exact ⟨fun ⟨hB, hle, hge⟩ ↦ ⟨hB, le_antisymm hge hle⟩,
    fun ⟨hB, heq⟩ ↦ ⟨hB, heq.ge, heq.le⟩⟩

/-- Assuming `0 < v_i`, `(V, v)` is a Parseval fusion frame if and only if it is a Bessel fusion
sequence with `S_V = 1`. -/
theorem isParsevalFusionFrame_iff_fusionFrameCLM_eq_one (hv : ∀ i, 0 < v i) :
    IsParsevalFusionFrame V v ↔ IsBesselFusionSeq V v ∧ fusionFrameCLM V v = 1 := by
  rw [isParsevalFusionFrame_iff, ← isTightFusionFrameWithBound_iff,
    isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul_one zero_lt_one hv,
    RCLike.ofReal_one, one_smul]

/-- For an `A_V`-tight fusion frame, `f = A_V⁻¹ • ∑_i v_i^2 π_{V_i} f` unconditionally. -/
theorem IsTightFusionFrameWithBound.hasSum_reconstruction
    (hV : IsTightFusionFrameWithBound V v A_V) (f : H) :
    HasSum (fun i ↦ (A_V⁻¹ : 𝕜) • ((v i ^ 2 : 𝕜) • (V i).starProjection f)) f := by
  have hVb := hV.isFusionFrameWithBounds
  have hS : fusionFrameCLM V v = (A_V : 𝕜) • (1 : H →L[𝕜] H) :=
    ((isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul_one hVb.lower_pos
      hVb.weight_pos).mp hV).2
  have hs :=
    (isFusionFrameOp_iff.mp hVb.isFusionFrame.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM) f
  rw [hS, smul_apply, one_apply_eq_self] at hs
  have hs' := (((A_V : 𝕜)⁻¹) • ContinuousLinearMap.id 𝕜 H).hasSum hs
  have hAK : (A_V : 𝕜) ≠ 0 := by exact_mod_cast hVb.lower_pos.ne'
  have hfix : (((A_V : 𝕜)⁻¹) • ContinuousLinearMap.id 𝕜 H) ((A_V : 𝕜) • f) = f := by
    rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hAK, one_smul]
  rw [hfix] at hs'
  simpa only [smul_apply, ContinuousLinearMap.id_apply, RCLike.ofReal_inv, RCLike.ofReal_pow]
    using hs'

/-- For a Parseval fusion frame, `f = ∑_i v_i^2 π_{V_i} f` unconditionally. -/
theorem IsParsevalFusionFrame.hasSum_reconstruction (hV : IsParsevalFusionFrame V v) (f : H) :
    HasSum (fun i ↦ (v i ^ 2 : 𝕜) • (V i).starProjection f) f := by
  have hs := hV.isTightFusionFrameWithBound.hasSum_reconstruction f
  simpa only [inv_one, RCLike.ofReal_one, one_smul] using hs

end FusionFrameThmAndLoewner

section GlobalFusionDual
variable {J : I → Type*} {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
  {v : I → ℝ} {φ φd : ∀ i, J i → ↥(V i)}

local instance instCompleteSpaceVi (i : I) : CompleteSpace ↥(V i) :=
  completeSpace_of_hasOrthogonalProjection' (V i)

omit [CompleteSpace H] in
/-- A fusion frame system yields a fusion frame `(V, v)`. -/
theorem IsFusionFrameSystem.isFusionFrame (hSys : IsFusionFrameSystem V v φ) :
    IsFusionFrame V v :=
  (isFusionFrameSystem_iff.mp hSys).1

/-- If `(V, v, φ)` is a fusion frame system, `φd i` is a dual frame of `φ i` for every `i`, and
the local dual frames admit a uniform upper frame bound `B_d`, then `(S_V⁻¹ (v_i φ^d_{ij}))` is a
dual frame of `(v_i φ_{ij})`. -/
theorem global_dual_frame_of_fusionFrameSystem (hSys : IsFusionFrameSystem V v φ)
    (hdual : ∀ i, InnerProductSpace.IsDualFramePair 𝕜 (φ i) (φd i))
    (hBd : ∃ B_d, ∀ i, ∃ Aᵢd Bᵢd, Bᵢd ≤ B_d ∧
      InnerProductSpace.IsHilbertFrame 𝕜 (φd i) Aᵢd Bᵢd) :
    InnerProductSpace.IsDualFramePair 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H))
      (fun p : Σ i, J i ↦ (fusionFrameEquiv hSys.isFusionFrame).symm
        ((v p.1 : 𝕜) • (φd p.1 p.2 : H))) := by
  obtain ⟨hV, A, B, hA, hAB, hφ⟩ := isFusionFrameSystem_iff.mp hSys
  obtain ⟨A_V, B_V, hVb⟩ := isFusionFrame_iff.mp hV
  obtain ⟨B_d, hφd⟩ := hBd
  choose Aᵢ Bᵢ hAᵢ hBᵢ hφ_frame using hφ
  choose Aᵢd Bᵢd hBᵢd hφd_frame using hφd
  let Λ := subspaceGFamily V v
  have hΛ : InnerProductSpace.IsGFrameWithBounds Λ A_V B_V :=
    hVb.isGFrameWithBounds_subspaceGFamily
  have hΛΓ : InnerProductSpace.IsDualGFramePair Λ (InnerProductSpace.canonicalDualGFrame Λ) :=
    hΛ.isGFrame.isDualGFramePair_canonicalDualGFrame
  have hpair := hΛΓ.cascade_isDualFramePair hdual hA hAB hφ_frame hAᵢ hBᵢ
    (fun i ↦ (hφd_frame i).isBesselFamily) hBᵢd
  have hleft : (fun p : Σ i, J i ↦ (Λ p.1).adjoint (φ p.1 p.2)) =
      fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H) :=
    funext fun p ↦ adjoint_subspaceGFamily_apply V v p.1 (φ p.1 p.2)
  have hright : (fun p : Σ i, J i ↦
      (InnerProductSpace.canonicalDualGFrame Λ p.1).adjoint (φd p.1 p.2)) =
      fun p : Σ i, J i ↦ (fusionFrameEquiv hSys.isFusionFrame).symm
        ((v p.1 : 𝕜) • (φd p.1 p.2 : H)) := funext fun p ↦ by
    rw [InnerProductSpace.canonicalDualGFrame_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply,
      (InnerProductSpace.isSelfAdjoint_ringInverse_gFrameCLM Λ).adjoint_eq,
      gFrameCLM_subspaceGFamily, ringInverse_fusionFrameCLM_eq_equiv_symm hSys.isFusionFrame,
      adjoint_subspaceGFamily_apply]
    rfl
  rwa [hleft, hright] at hpair

/-- Under a uniform upper bound on local dual frames, `(S_V⁻¹ (v_i φ^d_{ij}))` is a frame for `H`.
-/
theorem exists_isHilbertFrame_global_dual_of_fusionFrameSystem
    (hSys : IsFusionFrameSystem V v φ)
    (hdual : ∀ i, InnerProductSpace.IsDualFramePair 𝕜 (φ i) (φd i))
    (hBd : ∃ B_d, ∀ i, ∃ Aᵢd Bᵢd, Bᵢd ≤ B_d ∧
      InnerProductSpace.IsHilbertFrame 𝕜 (φd i) Aᵢd Bᵢd) :
    ∃ A' B', InnerProductSpace.IsHilbertFrame 𝕜
      (fun p : Σ i, J i ↦ (fusionFrameEquiv hSys.isFusionFrame).symm
        ((v p.1 : 𝕜) • (φd p.1 p.2 : H))) A' B' :=
  (global_dual_frame_of_fusionFrameSystem hSys hdual hBd).exists_isHilbertFrame_right

/-- Under a uniform upper bound on local dual frames,
`f = ∑_i ∑_j ⟪v_i φ_{ij}, f⟫ S_V⁻¹ (v_i φ^d_{ij})` unconditionally for every `f : H`. -/
theorem hasSum_global_dual_frame_of_fusionFrameSystem
    (hSys : IsFusionFrameSystem V v φ)
    (hdual : ∀ i, InnerProductSpace.IsDualFramePair 𝕜 (φ i) (φd i))
    (hBd : ∃ B_d, ∀ i, ∃ Aᵢd Bᵢd, Bᵢd ≤ B_d ∧
      InnerProductSpace.IsHilbertFrame 𝕜 (φd i) Aᵢd Bᵢd) (f : H) :
    HasSum (fun p : Σ i, J i ↦ ⟪(v p.1 : 𝕜) • (φ p.1 p.2 : H), f⟫_𝕜 •
      ((fusionFrameEquiv hSys.isFusionFrame).symm ((v p.1 : 𝕜) • (φd p.1 p.2 : H)))) f :=
  (global_dual_frame_of_fusionFrameSystem hSys hdual hBd).hasSum f

/-- Over any finite index type `[Finite I]`, arbitrary fiberwise dual frames `φd i` of a fusion
frame system `(V, v, φ)` unconditionally induce a global dual frame `(S_V⁻¹ (v_i φ^d_{ij}))`. -/
theorem global_dual_frame_of_fusionFrameSystem_of_finite [Finite I]
    (hSys : IsFusionFrameSystem V v φ)
    (hdual : ∀ i, InnerProductSpace.IsDualFramePair 𝕜 (φ i) (φd i)) :
    InnerProductSpace.IsDualFramePair 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H))
      (fun p : Σ i, J i ↦ (fusionFrameEquiv hSys.isFusionFrame).symm
        ((v p.1 : 𝕜) • (φd p.1 p.2 : H))) := by
  have : Fintype I := Fintype.ofFinite I
  choose Aᵢd Bᵢd hφd using fun i ↦ (hdual i).exists_isHilbertFrame_right
  refine global_dual_frame_of_fusionFrameSystem hSys hdual
    ⟨∑ i : I, Bᵢd i, fun i ↦ ⟨Aᵢd i, Bᵢd i, ?_, hφd i⟩⟩
  exact Finset.single_le_sum (fun j _ ↦ by
    have hf := InnerProductSpace.isHilbertFrame_iff.mp (hφd j)
    exact hf.1.le.trans hf.2.1) (Finset.mem_univ i)

/-- For canonical local dual frames `(hφ i).dualFamily`, the uniform upper frame bound `A⁻¹` holds
automatically for arbitrary index sets `I`, yielding a global dual frame unconditionally. -/
theorem global_dual_frame_of_canonical_local_duals
    (hV : IsFusionFrame V v) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) {Aᵢ Bᵢ : I → ℝ}
    (hφ : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (φ i) (Aᵢ i) (Bᵢ i))
    (hCA : ∀ i, A ≤ Aᵢ i) (hBD : ∀ i, Bᵢ i ≤ B) :
    let hSys : IsFusionFrameSystem V v φ :=
      isFusionFrameSystem_iff.mpr ⟨hV, A, B, hA, hAB, fun i ↦ ⟨Aᵢ i, Bᵢ i, hCA i, hBD i, hφ i⟩⟩
    InnerProductSpace.IsDualFramePair 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H))
      (fun p : Σ i, J i ↦ (fusionFrameEquiv hSys.isFusionFrame).symm
        ((v p.1 : 𝕜) • (((hφ p.1).dualFamily p.2 : ↥(V p.1)) : H))) := by
  intro hSys
  refine global_dual_frame_of_fusionFrameSystem hSys
    (fun i ↦ (hφ i).isDualFramePair_dualFamily)
    ⟨A⁻¹, fun i ↦ ⟨(Bᵢ i)⁻¹, (Aᵢ i)⁻¹, inv_anti₀ hA (hCA i), (hφ i).isHilbertFrame_dualFamily⟩⟩

/-- Under a uniform upper bound on local dual frames, both `vφ` and `vφd` are Bessel families for
`H`, and `S_V = D_{vφd} ∘L C_{vφ} = D_{vφ} ∘L C_{vφd}`. -/
theorem fusionFrameCLM_eq_synthesis_comp_analysis_of_dual
    (hSys : IsFusionFrameSystem V v φ)
    (hdual : ∀ i, InnerProductSpace.IsDualFramePair 𝕜 (φ i) (φd i))
    (hBd : ∃ B_d, ∀ i, ∃ Aᵢd Bᵢd, Bᵢd ≤ B_d ∧
      InnerProductSpace.IsHilbertFrame 𝕜 (φd i) Aᵢd Bᵢd) :
    let vφ : (Σ i, J i) → H := fun p ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)
    let vφd : (Σ i, J i) → H := fun p ↦ (v p.1 : 𝕜) • (φd p.1 p.2 : H)
    ∃ (B₁ B₂ : ℝ) (hvφ : InnerProductSpace.IsBesselFamily 𝕜 vφ B₁)
      (hvφd : InnerProductSpace.IsBesselFamily 𝕜 vφd B₂),
      fusionFrameCLM V v = hvφd.synthesisCLM.comp hvφ.analysisCLM ∧
        fusionFrameCLM V v = hvφ.synthesisCLM.comp hvφd.analysisCLM := by
  obtain ⟨hV, A, B, hA, hAB, hφ⟩ := isFusionFrameSystem_iff.mp hSys
  obtain ⟨A_V, B_V, hVb⟩ := isFusionFrame_iff.mp hV
  obtain ⟨B_d, hφd⟩ := hBd
  choose Aᵢ Bᵢ hAᵢ hBᵢ hφ_frame using hφ
  choose Aᵢd Bᵢd hBᵢd hφd_frame using hφd
  let Λ := subspaceGFamily V v
  have hΛ : InnerProductSpace.IsGFrameWithBounds Λ A_V B_V :=
    hVb.isGFrameWithBounds_subspaceGFamily
  have hvφ_fr : InnerProductSpace.IsHilbertFrame 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) (A * A_V) (B * B_V) :=
    isHilbertFrame_weightedSigma_of_isFusionFrameWithBounds hVb hA hAB hφ_frame hAᵢ hBᵢ
  have hvφ_bess : InnerProductSpace.IsBesselFamily 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) (B * B_V) :=
    hvφ_fr.isBesselFamily
  have hvφd_bess_raw := hΛ.isGBesselWithBound.cascade_isBesselFamily (le_max_right B_d 0)
    (fun i ↦ (hφd_frame i).isBesselFamily) (fun i ↦ (hBᵢd i).trans (le_max_left B_d 0))
  have hfun_d : (fun p : Σ i, J i ↦ (Λ p.1).adjoint (φd p.1 p.2)) =
      fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φd p.1 p.2 : H) :=
    funext fun p ↦ adjoint_subspaceGFamily_apply V v p.1 (φd p.1 p.2)
  have hvφd_bess : InnerProductSpace.IsBesselFamily 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φd p.1 p.2 : H)) (max B_d 0 * B_V) := by
    rwa [← hfun_d]
  have hEq : fusionFrameCLM V v = hvφd_bess.synthesisCLM.comp hvφ_bess.analysisCLM := by
    ext f
    have hs_dc := hvφd_bess.hasSum_synthesisCLM (hvφ_bess.analysisCLM f)
    simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs_dc
    have hfib : ∀ i : I, HasSum (fun j : J i ↦
        ⟪(v i : 𝕜) • (φ i j : H), f⟫_𝕜 • ((v i : 𝕜) • (φd i j : H)))
        (((v i : 𝕜) ^ 2) • (V i).starProjection f) := fun i ↦ by
      let T : ↥(V i) →L[𝕜] H := ((v i : 𝕜) ^ 2) • (V i).subtypeL
      have hloc := (hdual i).hasSum ((V i).orthogonalProjectionOnto f)
      have hT := T.hasSum hloc
      have hterm : (fun j : J i ↦ T (⟪φ i j, (V i).orthogonalProjectionOnto f⟫_𝕜 • φd i j)) =
          fun j : J i ↦ ⟪(v i : 𝕜) • (φ i j : H), f⟫_𝕜 • ((v i : 𝕜) • (φd i j : H)) := by
        funext j
        dsimp only [T]
        rw [smul_apply, Submodule.subtypeL_apply, Submodule.coe_smul,
          inner_smul_left, RCLike.conj_ofReal,
          ← (V i).inner_orthogonalProjectionOnto_eq_of_mem_left (φ i j) f, smul_smul, smul_smul]
        congr 1
        ring
      have hlim : T ((V i).orthogonalProjectionOnto f) =
          ((v i : 𝕜) ^ 2) • (V i).starProjection f := by
        dsimp only [T]
        rw [smul_apply, Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply]
      rwa [hterm, hlim] at hT
    have hs_sv := (isFusionFrameOp_iff.mp hV.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM) f
    exact (HasSum.sigma_of_hasSum hs_sv hfib hs_dc.summable).unique hs_dc
  refine ⟨B * B_V, max B_d 0 * B_V, hvφ_bess, hvφd_bess, hEq, ?_⟩
  have hadj := congr_arg ContinuousLinearMap.adjoint hEq
  rw [(isSelfAdjoint_fusionFrameCLM V v).adjoint_eq, ContinuousLinearMap.adjoint_comp,
    ← hvφ_bess.synthesisCLM_def, hvφd_bess.adjoint_synthesisCLM] at hadj
  exact hadj

end GlobalFusionDual

/-- **Counterexample to un-bounded fiberwise duals on any nontrivial Hilbert space `H`**: on any
nontrivial Hilbert space `H` (including infinite-dimensional spaces such as `ℓ²(ℕ, 𝕜)`), there
exists a `ℕ`-indexed Parseval fusion frame system `(V, v, φ)` and fiberwise dual frames `φd n`
without a uniform upper bound such that neither `(v_n φ^d_{n, j})` nor
`(S_V⁻¹ (v_n φ^d_{n, j}))` is a Bessel family or frame for `H`. -/
theorem exists_fusionFrameSystem_dual_not_bessel [Nontrivial H] :
    ∃ (S : Set H) (v : ℕ → ℝ)
      (φ φd : ∀ _ : ℕ, (↥S ⊕ Unit) → ↥(⊤ : Submodule 𝕜 H))
      (hSys : IsFusionFrameSystem (fun _ : ℕ ↦ (⊤ : Submodule 𝕜 H)) v φ),
      IsParsevalFusionFrame (fun _ : ℕ ↦ (⊤ : Submodule 𝕜 H)) v ∧
      (∀ n, InnerProductSpace.IsDualFramePair 𝕜 (φ n) (φd n)) ∧
      (∀ B : ℝ, ¬ InnerProductSpace.IsBesselFamily 𝕜
        (fun p : Σ _ : ℕ, ↥S ⊕ Unit ↦ (v p.1 : 𝕜) • (φd p.1 p.2 : H)) B) ∧
      (∀ B : ℝ, ¬ InnerProductSpace.IsBesselFamily 𝕜
        (fun p : Σ _ : ℕ, ↥S ⊕ Unit ↦ (fusionFrameEquiv hSys.isFusionFrame).symm
          ((v p.1 : 𝕜) • (φd p.1 p.2 : H))) B) ∧
      (∀ A B : ℝ, ¬ InnerProductSpace.IsHilbertFrame 𝕜
        (fun p : Σ _ : ℕ, ↥S ⊕ Unit ↦ (fusionFrameEquiv hSys.isFusionFrame).symm
          ((v p.1 : 𝕜) • (φd p.1 p.2 : H))) A B) := by
  obtain ⟨w, bw, _⟩ := exists_hilbertBasis 𝕜 H
  have hw_ne : Nonempty w := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hrepr := bw.hasSum_repr x
    exact hx (hrepr.unique hasSum_empty)
  obtain ⟨i₀⟩ := hw_ne
  let J : ℕ → Type _ := fun _ ↦ Sum w Unit
  let v : ℕ → ℝ := fun n ↦ (1 / Real.sqrt 2) ^ (n + 1)
  have hPars : IsParsevalFusionFrame (fun _ : ℕ ↦ (⊤ : Submodule 𝕜 H)) v :=
    isParsevalFusionFrame_inv_sqrt_two
  let φ : ∀ n, J n → ↥(⊤ : Submodule 𝕜 H) :=
    fun _ ↦ Sum.elim (fun k ↦ ⟨bw k, Submodule.mem_top⟩) (fun _ ↦ 0)
  let φd : ∀ n, J n → ↥(⊤ : Submodule 𝕜 H) := fun n ↦ Sum.elim
    (fun k ↦ ⟨bw k, Submodule.mem_top⟩)
    (fun _ ↦ ⟨(((2 : ℝ) ^ (n + 1) : ℝ) : 𝕜) • bw i₀, Submodule.mem_top⟩)
  have hbw_norm_sq : ∀ y : ↥(⊤ : Submodule 𝕜 H),
      HasSum (fun k : w ↦ ‖⟪(⟨bw k, Submodule.mem_top⟩ : ↥(⊤ : Submodule 𝕜 H)), y⟫_𝕜‖ ^ 2)
        (‖y‖ ^ 2) := fun y ↦ by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum : Summable (fun k : w ↦ ‖(bw.repr (y : H) : w → 𝕜) k‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using
        (lp.memℓp (bw.repr (y : H))).summable (by rw [h2]; positivity)
    have htsum : (∑' k : w, ‖(bw.repr (y : H) : w → 𝕜) k‖ ^ 2) = ‖y‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (bw.repr (y : H))
      rw [h2] at hn
      simpa [Real.rpow_two, bw.repr.norm_map, Submodule.norm_coe] using hn.symm
    have hs := hsum.hasSum
    rw [htsum] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [Submodule.coe_inner, bw.repr_apply_apply]
  have hφ_frame : ∀ n : ℕ, InnerProductSpace.IsHilbertFrame 𝕜 (φ n) 1 1 := fun n ↦ by
    rw [InnerProductSpace.isHilbertFrame_iff]
    refine ⟨zero_lt_one, le_rfl, fun y ↦ ?_⟩
    have hs1 : HasSum (fun k : w ↦ ‖⟪φ n (Sum.inl k), y⟫_𝕜‖ ^ 2) (‖y‖ ^ 2) := hbw_norm_sq y
    have hs2 : HasSum (fun u : Unit ↦ ‖⟪φ n (Sum.inr u), y⟫_𝕜‖ ^ 2) 0 := by
      simp [φ]
    have hs : HasSum (fun j : J n ↦ ‖⟪φ n j, y⟫_𝕜‖ ^ 2) (‖y‖ ^ 2) := by
      have h0 : HasSum (fun j : J n ↦ ‖⟪φ n j, y⟫_𝕜‖ ^ 2) (‖y‖ ^ 2 + 0) :=
        HasSum.sum (f := fun j : J n ↦ ‖⟪φ n j, y⟫_𝕜‖ ^ 2) hs1 hs2
      rwa [add_zero] at h0
    refine ⟨hs.summable, ?_, ?_⟩ <;> rw [hs.tsum_eq, one_mul]
  let mkTop : H →L[𝕜] ↥(⊤ : Submodule 𝕜 H) :=
    { toFun := fun x ↦ ⟨x, Submodule.mem_top⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_id.subtype_mk _ }
  have hdual : ∀ n : ℕ, InnerProductSpace.IsDualFramePair 𝕜 (φ n) (φd n) := fun n ↦ by
    let c : ℝ := ((2 : ℝ) ^ (n + 1)) ^ 2
    have hc_pos : 0 < c := by positivity
    have hφd_fr : InnerProductSpace.IsHilbertFrame 𝕜 (φd n) 1 (1 + c) := by
      rw [InnerProductSpace.isHilbertFrame_iff]
      refine ⟨zero_lt_one, by linarith, fun y ↦ ?_⟩
      have hs1 : HasSum (fun k : w ↦ ‖⟪φd n (Sum.inl k), y⟫_𝕜‖ ^ 2) (‖y‖ ^ 2) := hbw_norm_sq y
      have hs2 : HasSum (fun u : Unit ↦ ‖⟪φd n (Sum.inr u), y⟫_𝕜‖ ^ 2)
          (c * ‖⟪bw i₀, (y : H)⟫_𝕜‖ ^ 2) := by
        have h1 := hasSum_fintype (fun u : Unit ↦ ‖⟪φd n (Sum.inr u), y⟫_𝕜‖ ^ 2)
        have hval : (∑ u : Unit, ‖⟪φd n (Sum.inr u), y⟫_𝕜‖ ^ 2) =
            c * ‖⟪bw i₀, (y : H)⟫_𝕜‖ ^ 2 := by
          rw [Fintype.sum_unique]
          dsimp only [φd, Sum.elim_inr, c]
          rw [Submodule.coe_inner, inner_smul_left, RCLike.conj_ofReal, norm_mul,
            RCLike.norm_ofReal, mul_pow, sq_abs]
        rwa [hval] at h1
      have hs : HasSum (fun j : J n ↦ ‖⟪φd n j, y⟫_𝕜‖ ^ 2)
          (‖y‖ ^ 2 + c * ‖⟪bw i₀, (y : H)⟫_𝕜‖ ^ 2) :=
        HasSum.sum (f := fun j : J n ↦ ‖⟪φd n j, y⟫_𝕜‖ ^ 2) hs1 hs2
      refine ⟨hs.summable, ?_, ?_⟩
      · rw [hs.tsum_eq, one_mul]
        nlinarith [sq_nonneg ‖⟪bw i₀, (y : H)⟫_𝕜‖]
      · rw [hs.tsum_eq]
        have hle_y : ‖⟪bw i₀, (y : H)⟫_𝕜‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          calc ‖⟪bw i₀, (y : H)⟫_𝕜‖ ^ 2
              ≤ (‖bw i₀‖ * ‖(y : H)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
            _ = ‖y‖ ^ 2 := by rw [bw.orthonormal.1 i₀, one_mul, Submodule.norm_coe]
        nlinarith
    refine InnerProductSpace.isDualFramePair_iff.mpr
      ⟨⟨1, 1, hφ_frame n⟩, ⟨1, 1 + c, hφd_fr⟩, fun y ↦ ?_⟩
    have hrep := bw.hasSum_repr (y : H)
    have hs1 : HasSum (fun k : w ↦ ⟪φ n (Sum.inl k), y⟫_𝕜 • φd n (Sum.inl k)) y := by
      have hsub : HasSum (fun k : w ↦ mkTop ((bw.repr (y : H) k) • bw k)) (mkTop (y : H)) :=
        mkTop.hasSum hrep
      refine hsub.congr_fun fun k ↦ ?_
      ext
      simp [mkTop, φ, φd, bw.repr_apply_apply]
    have hs2 : HasSum (fun u : Unit ↦ ⟪φ n (Sum.inr u), y⟫_𝕜 • φd n (Sum.inr u)) 0 := by
      simp [φ]
    have hs_tot : HasSum (fun j : J n ↦ ⟪φ n j, y⟫_𝕜 • φd n j) (y + 0) :=
      HasSum.sum (f := fun j : J n ↦ ⟪φ n j, y⟫_𝕜 • φd n j) hs1 hs2
    rwa [add_zero] at hs_tot
  have hSys : IsFusionFrameSystem (fun _ : ℕ ↦ (⊤ : Submodule 𝕜 H)) v φ :=
    isFusionFrameSystem_iff.mpr
      ⟨(isParsevalFusionFrame_iff.mp hPars).isFusionFrame, 1, 1, zero_lt_one, le_rfl,
        fun n ↦ ⟨1, 1, le_rfl, le_rfl, hφ_frame n⟩⟩
  have hv_pos : ∀ n : ℕ, 0 < v n := fun _ ↦ by positivity
  have hS_one : fusionFrameCLM (fun _ : ℕ ↦ (⊤ : Submodule 𝕜 H)) v = 1 :=
    ((isParsevalFusionFrame_iff_fusionFrameCLM_eq_one hv_pos).mp hPars).2
  have hSinv_id : ∀ x : H, (fusionFrameEquiv hSys.isFusionFrame).symm x = x := fun x ↦ by
    apply (fusionFrameEquiv hSys.isFusionFrame).injective
    rw [(fusionFrameEquiv hSys.isFusionFrame).apply_symm_apply, fusionFrameEquiv_apply, hS_one,
      one_apply_eq_self]
  have hnotB : ∀ B : ℝ, ¬ InnerProductSpace.IsBesselFamily 𝕜
      (fun p : Σ n, J n ↦ (v p.1 : 𝕜) • (φd p.1 p.2 : H)) B := fun B hB ↦ by
    have hinj : Function.Injective (fun n : ℕ ↦ (⟨n, Sum.inr ()⟩ : Σ m, J m)) :=
      fun _ _ h ↦ (Sigma.mk.inj h).1
    have hsum_nat := (hB.summable (bw i₀)).comp_injective hinj
    have hge : ∀ n : ℕ, (1 : ℝ) ≤
        ‖⟪(v n : 𝕜) • (φd n (Sum.inr ()) : H), bw i₀⟫_𝕜‖ ^ 2 := fun n ↦ by
      dsimp only [v, φd, Sum.elim_inr]
      rw [smul_smul, inner_smul_left, inner_self_eq_norm_sq_to_K, bw.orthonormal.1 i₀,
        RCLike.ofReal_one, one_pow, mul_one, RCLike.norm_conj, ← RCLike.ofReal_mul,
        RCLike.norm_ofReal, sq_abs]
      have hsq2 : ((1 / Real.sqrt 2 : ℝ) * 2) ^ 2 = 2 := by
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hpow : ((1 / Real.sqrt 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1)) ^ 2 =
          (2 : ℝ) ^ (n + 1) := by
        rw [← mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul, hsq2]
      rw [hpow]
      exact one_le_pow₀ (by norm_num)
    have hle0 : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hsum_nat.tendsto_atTop_zero
        (Eventually.of_forall hge)
    norm_num at hle0
  have hnotB_inv : ∀ B : ℝ, ¬ InnerProductSpace.IsBesselFamily 𝕜
      (fun p : Σ n, J n ↦ (fusionFrameEquiv hSys.isFusionFrame).symm
        ((v p.1 : 𝕜) • (φd p.1 p.2 : H))) B := fun B hB ↦ by
    have hfun : (fun p : Σ n, J n ↦ (fusionFrameEquiv hSys.isFusionFrame).symm
        ((v p.1 : 𝕜) • (φd p.1 p.2 : H))) =
        fun p : Σ n, J n ↦ (v p.1 : 𝕜) • (φd p.1 p.2 : H) :=
      funext fun p ↦ hSinv_id _
    rw [hfun] at hB
    exact hnotB B hB
  exact ⟨w, v, φ, φd, hSys, hPars, hdual, hnotB, hnotB_inv,
    fun A B hf ↦ hnotB_inv B hf.isBesselFamily⟩

end InvertibilityAndDuals

/-! ### Synthesis and Analysis Operator Characterizations -/

section FusionFrameChar

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}

omit [CompleteSpace H] in
private lemma memℓp_norm_sq_tsum (c : AmbientDirectSum H I) :
    Summable (fun i ↦ ‖(c : I → H) i‖ ^ 2) ∧ ‖c‖ ^ 2 = ∑' i, ‖(c : I → H) i‖ ^ 2 := by
  have hs : Summable (fun i ↦ ‖(c : I → H) i‖ ^ 2) :=
    InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp c.2
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
  rw [h2] at hnorm
  simpa only [Real.rpow_two] using And.intro hs hnorm

/-- Assuming `0 < v_i`, `(V, v)` is a fusion frame for `H` if and only if its synthesis operator
is bounded and surjective, if and only if its analysis operator is bounded, injective, and has
closed range. -/
theorem isFusionFrame_tfae (hv : ∀ i, 0 < v i) :
    List.TFAE
      [ IsFusionFrame V v,
        ∃ D : AmbientDirectSum H I →L[𝕜] H,
          IsFusionSynthesisOp V v D ∧ Function.Surjective D,
        ∃ C : H →L[𝕜] AmbientDirectSum H I,
          IsFusionAnalysisOp V v C ∧ Function.Injective C ∧ IsClosed (Set.range C) ] := by
  tfae_have 1 → 2 := fun hV ↦ by
    refine ⟨fusionSynthesisCLM V v,
      hV.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM, fun f ↦ ?_⟩
    refine ⟨fusionAnalysisCLM V v ((fusionFrameEquiv hV).symm f), ?_⟩
    rw [← comp_apply, ← fusionFrameCLM_eq_comp, ← coe_fusionFrameEquiv hV]
    exact (fusionFrameEquiv hV).apply_symm_apply f
  tfae_have 2 → 3 := fun ⟨D, hD, hDsurj⟩ ↦ by
    have hDrange : LinearMap.range D.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hDsurj
    have hDclosed : IsClosed (LinearMap.range D.toLinearMap : Set H) := by
      rw [hDrange]
      exact isClosed_univ
    have hCclosed : IsClosed (Set.range D.adjoint) := by
      simpa only [LinearMap.coe_range, coe_coe] using
        D.isClosed_range_adjoint_of_isClosed_range hDclosed
    have hCker : LinearMap.ker D.adjoint.toLinearMap = ⊥ := by
      rw [← D.orthogonal_range, hDrange, Submodule.top_orthogonal_eq_bot]
    exact ⟨D.adjoint, hD.adjoint_isFusionAnalysisOp, LinearMap.ker_eq_bot.mp hCker, hCclosed⟩
  tfae_have 3 → 1 := fun ⟨C, hC, hCinj, hCclosed⟩ ↦ by
    let R : Submodule 𝕜 (AmbientDirectSum H I) := LinearMap.range C.toLinearMap
    have hRclosed : IsClosed (R : Set (AmbientDirectSum H I)) := by
      simpa only [R, LinearMap.coe_range, coe_coe] using hCclosed
    have : CompleteSpace ↥R := hRclosed.completeSpace_coe
    let C' : H →L[𝕜] ↥R := C.codRestrict R fun x ↦ ⟨x, rfl⟩
    have hC'inj : Function.Injective C' := fun x y h ↦ hCinj (congrArg Subtype.val h)
    have hC'surj : Function.Surjective C' := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
    have hC'ker : LinearMap.ker C'.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hC'inj
    have hC'rng : LinearMap.range C'.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hC'surj
    let e : H ≃L[𝕜] ↥R := ContinuousLinearEquiv.ofBijective C' hC'ker hC'rng
    let M : ℝ := max ‖(e.symm : ↥R →L[𝕜] H)‖ 1
    let K : ℝ := max ‖C‖ 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let A_V : ℝ := M⁻¹ ^ 2
    let B_V : ℝ := max (K ^ 2) A_V
    refine isFusionFrame_iff.mpr ⟨A_V, B_V, isFusionFrameWithBounds_iff.mpr
      ⟨hv, InnerProductSpace.isGFrameWithBounds_iff.mpr
        ⟨sq_pos_of_pos (inv_pos.mpr hM), le_max_right _ _, fun f ↦ ?_⟩⟩⟩
    have hCnorm := memℓp_norm_sq_tsum (C f)
    have hterm : (fun i ↦ ‖(C f : I → H) i‖ ^ 2) =
        fun i ↦ ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 := funext fun i ↦ by
      rw [isFusionAnalysisOp_iff.mp hC f i, norm_fusionGFamily_apply_sq'', norm_smul,
        RCLike.norm_ofReal, mul_pow, sq_abs]
    rw [hterm] at hCnorm
    refine ⟨hCnorm.1, ?_, ?_⟩
    · have hef : e f = C' f :=
        DFunLike.congr_fun (ContinuousLinearEquiv.coe_ofBijective C' hC'ker hC'rng) f
      have hfnorm : ‖f‖ ≤ M * ‖C f‖ := by
        calc ‖f‖ = ‖e.symm (e f)‖ := by rw [e.symm_apply_apply f]
          _ = ‖e.symm (C' f)‖ := by rw [hef]
          _ ≤ ‖(e.symm : ↥R →L[𝕜] H)‖ * ‖C' f‖ := (e.symm : ↥R →L[𝕜] H).le_opNorm _
          _ = ‖(e.symm : ↥R →L[𝕜] H)‖ * ‖C f‖ := rfl
          _ ≤ M * ‖C f‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      have hinv : M⁻¹ * ‖f‖ ≤ ‖C f‖ := (inv_mul_le_iff₀ hM).mpr hfnorm
      calc A_V * ‖f‖ ^ 2 = (M⁻¹ * ‖f‖) ^ 2 := by ring
        _ ≤ ‖C f‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hM).le (norm_nonneg _)) hinv 2
        _ = ∑' i, ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 := hCnorm.2
    · have hCupp : ‖C f‖ ≤ K * ‖f‖ :=
        (C.le_opNorm f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      calc (∑' i, ‖FusionFrame.fusionGFamily V v i f‖ ^ 2) = ‖C f‖ ^ 2 := hCnorm.2.symm
        _ ≤ (K * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hCupp 2
        _ = K ^ 2 * ‖f‖ ^ 2 := by ring
        _ ≤ B_V * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  tfae_finish

/-- Assuming `0 < A_V ≤ B_V` and `0 < v_i`, `(V, v)` is an `(A_V, B_V)`-fusion frame if and only
if `(V_i)` is complete and the synthesis operator `D` satisfies
`A_V ‖f‖² ≤ ‖D f‖² ≤ B_V ‖f‖²` on `ker(D)ᗮ`. -/
theorem isFusionFrameWithBounds_iff_complete_and_synthesis_ker_orthogonal
    {A_V B_V : ℝ} (hA : 0 < A_V) (hAB : A_V ≤ B_V) (hv : ∀ i, 0 < v i) :
    IsFusionFrameWithBounds V v A_V B_V ↔
      (⨆ i, V i).topologicalClosure = ⊤ ∧
        ∃ D : AmbientDirectSum H I →L[𝕜] H, IsFusionSynthesisOp V v D ∧
          ∀ f ∈ (LinearMap.ker D.toLinearMap)ᗮ,
            A_V * ‖f‖ ^ 2 ≤ ‖D f‖ ^ 2 ∧ ‖D f‖ ^ 2 ≤ B_V * ‖f‖ ^ 2 := by
  classical
  refine ⟨fun hV ↦ ?_, fun ⟨hcomp, D, hD, hbounds⟩ ↦ ?_⟩
  · refine ⟨hV.isFusionFrame.closure_iSup_eq_top, fusionSynthesisCLM V v,
      hV.isFusionFrame.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM, fun f hf ↦ ?_⟩
    have hupp : ‖fusionSynthesisCLM V v f‖ ^ 2 ≤ B_V * ‖f‖ ^ 2 := by
      have hn : ‖fusionSynthesisCLM V v f‖ ≤ Real.sqrt B_V * ‖f‖ :=
        ((fusionSynthesisCLM V v).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right hV.isBesselFusionSeqWithBound.opNorm_fusionSynthesisCLM_le
            (norm_nonneg _))
      calc ‖fusionSynthesisCLM V v f‖ ^ 2 ≤ (Real.sqrt B_V * ‖f‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = B_V * ‖f‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (hA.trans_le hAB).le]
    refine ⟨?_, hupp⟩
    have hDsurj : Function.Surjective (fusionSynthesisCLM V v) := by
      intro y
      refine ⟨fusionAnalysisCLM V v ((fusionFrameEquiv hV.isFusionFrame).symm y), ?_⟩
      rw [← comp_apply, ← fusionFrameCLM_eq_comp, ← coe_fusionFrameEquiv hV.isFusionFrame]
      exact (fusionFrameEquiv hV.isFusionFrame).apply_symm_apply y
    have hDclosed : IsClosed (LinearMap.range (fusionSynthesisCLM V v).toLinearMap : Set H) := by
      rw [LinearMap.range_eq_top.mpr hDsurj]
      exact isClosed_univ
    have hCrange : LinearMap.range (fusionAnalysisCLM V v).toLinearMap =
        (LinearMap.ker (fusionSynthesisCLM V v).toLinearMap)ᗮ := by
      rw [← adjoint_fusionSynthesisCLM]
      exact (fusionSynthesisCLM V v).range_adjoint_eq_orthogonal_ker_of_isClosed_range hDclosed
    rw [← hCrange] at hf
    obtain ⟨x, hf⟩ := hf
    rw [ContinuousLinearMap.coe_coe] at hf
    subst hf
    have hDf : fusionSynthesisCLM V v (fusionAnalysisCLM V v x) = fusionFrameCLM V v x := by
      rw [fusionFrameCLM_eq_comp, comp_apply]
    rw [hDf]
    by_cases hf0 : ‖fusionAnalysisCLM V v x‖ = 0
    · rw [hf0, zero_pow two_ne_zero, mul_zero]
      exact sq_nonneg _
    have hfpos : 0 < ‖fusionAnalysisCLM V v x‖ ^ 2 :=
      sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0))
    have hCnorm := memℓp_norm_sq_tsum (fusionAnalysisCLM V v x)
    have hterm : (fun i ↦ ‖(fusionAnalysisCLM V v x : I → H) i‖ ^ 2) =
        fun i ↦ ‖FusionFrame.fusionGFamily V v i x‖ ^ 2 := funext fun i ↦ by
      rw [isFusionAnalysisOp_iff.mp
        hV.isFusionFrame.isBesselFusionSeq.isFusionAnalysisOp_fusionAnalysisCLM x i,
        norm_fusionGFamily_apply_sq'', norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
    rw [hterm] at hCnorm
    have hx_le : A_V * ‖x‖ ^ 2 ≤ ‖fusionAnalysisCLM V v x‖ ^ 2 := by
      rw [hCnorm.2]
      exact hV.isGFrameWithBounds.lower_le x
    have hinner : ‖fusionAnalysisCLM V v x‖ ^ 2 ≤ ‖fusionFrameCLM V v x‖ * ‖x‖ := by
      have hre : ‖fusionAnalysisCLM V v x‖ ^ 2 =
          RCLike.re ⟪fusionFrameCLM V v x, x⟫_𝕜 := by
        rw [fusionFrameCLM_eq_comp, comp_apply, ← adjoint_fusionAnalysisCLM,
          ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
      rw [hre]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hpow4 : (‖fusionAnalysisCLM V v x‖ ^ 2) ^ 2 ≤
        ‖fusionFrameCLM V v x‖ ^ 2 * ‖x‖ ^ 2 := by
      calc (‖fusionAnalysisCLM V v x‖ ^ 2) ^ 2
          ≤ (‖fusionFrameCLM V v x‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hinner 2
        _ = ‖fusionFrameCLM V v x‖ ^ 2 * ‖x‖ ^ 2 := by ring
    have hmul : A_V * (‖fusionAnalysisCLM V v x‖ ^ 2) ^ 2 ≤
        ‖fusionFrameCLM V v x‖ ^ 2 * ‖fusionAnalysisCLM V v x‖ ^ 2 := by
      calc A_V * (‖fusionAnalysisCLM V v x‖ ^ 2) ^ 2
          ≤ A_V * (‖fusionFrameCLM V v x‖ ^ 2 * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hpow4 hA.le
        _ = ‖fusionFrameCLM V v x‖ ^ 2 * (A_V * ‖x‖ ^ 2) := by ring
        _ ≤ ‖fusionFrameCLM V v x‖ ^ 2 * ‖fusionAnalysisCLM V v x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hx_le (sq_nonneg _)
    have hsq : A_V * ‖fusionAnalysisCLM V v x‖ ^ 2 * ‖fusionAnalysisCLM V v x‖ ^ 2 ≤
        ‖fusionFrameCLM V v x‖ ^ 2 * ‖fusionAnalysisCLM V v x‖ ^ 2 := by
      linarith [hmul]
    exact le_of_mul_le_mul_right hsq hfpos
  · let K : Submodule 𝕜 (AmbientDirectSum H I) := LinearMap.ker D.toLinearMap
    have hKclosed : IsClosed (K : Set (AmbientDirectSum H I)) :=
      isClosed_singleton.preimage D.continuous
    have : CompleteSpace ↥K := hKclosed.completeSpace_coe
    have hD_all : ∀ f : AmbientDirectSum H I, ‖D f‖ ^ 2 ≤ B_V * ‖f‖ ^ 2 := fun f ↦ by
      have hker : D (K.starProjection f) = 0 := K.starProjection_apply_mem f
      have hperp : f - K.starProjection f ∈ Kᗮ := K.sub_starProjection_mem_orthogonal f
      have hDeq : D f = D (f - K.starProjection f) := by
        rw [map_sub, hker, sub_zero]
      have hpyth := K.norm_sq_eq_add_norm_sq_starProjection f
      have hle_f : ‖f - K.starProjection f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [← K.starProjection_orthogonal_val f]
        linarith [sq_nonneg ‖K.starProjection f‖]
      rw [hDeq]
      exact (hbounds _ hperp).2.trans (mul_le_mul_of_nonneg_left hle_f (hA.trans_le hAB).le)
    have hDnorm : ‖D‖ ≤ Real.sqrt B_V :=
      ContinuousLinearMap.opNorm_le_bound D (Real.sqrt_nonneg B_V) fun f ↦ by
        rw [← Real.sqrt_sq (norm_nonneg (D f)),
          ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg B_V) (norm_nonneg f))]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, Real.sq_sqrt (hA.trans_le hAB).le]
        exact hD_all f
    have h21 : (∃ D' : AmbientDirectSum H I →L[𝕜] H,
        IsFusionSynthesisOp V v D' ∧ ‖D'‖ ≤ Real.sqrt B_V) ↔
        IsBesselFusionSeqWithBound V v B_V :=
      (isBesselFusionSeqWithBound_tfae (V := V) (v := v) (hA.trans_le hAB) hv).out 2 1
    have hBess : IsBesselFusionSeqWithBound V v B_V := h21.mp ⟨D, hD, hDnorm⟩
    have : CompleteSpace ↥Kᗮ := K.isClosed_orthogonal.completeSpace_coe
    let Dperp : ↥Kᗮ →L[𝕜] H := D.comp Kᗮ.subtypeL
    let cA : ℝ≥0 := ⟨Real.sqrt A_V, Real.sqrt_nonneg A_V⟩
    have hDperp_anti : AntilipschitzWith cA⁻¹ Dperp :=
      Dperp.antilipschitz_of_bound fun g ↦ by
        rw [NNReal.coe_inv]
        refine (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hA)).mpr ?_
        change Real.sqrt A_V * ‖g‖ ≤ ‖Dperp g‖
        rw [← Real.sqrt_sq (norm_nonneg (Dperp g)), ← Real.sqrt_sq (norm_nonneg g),
          ← Real.sqrt_mul hA.le]
        exact Real.sqrt_le_sqrt (hbounds (g : AmbientDirectSum H I) g.2).1
    have hrange_eq : Set.range D = Set.range Dperp := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨f, rfl⟩
        refine ⟨⟨f - K.starProjection f, K.sub_starProjection_mem_orthogonal f⟩, ?_⟩
        have hker : D (K.starProjection f) = 0 := K.starProjection_apply_mem f
        change D (f - K.starProjection f) = D f
        rw [map_sub, hker, sub_zero]
      · rintro _ ⟨g, rfl⟩
        exact ⟨g, rfl⟩
    have hDclosed : IsClosed (Set.range D) := by
      rw [hrange_eq]
      exact hDperp_anti.isClosed_range Dperp.uniformContinuous
    have hVi_le : ∀ i : I, V i ≤ LinearMap.range D.toLinearMap := fun i u hu ↦ by
      refine ⟨lp.single 2 i (((v i : ℝ)⁻¹ : 𝕜) • u), ?_⟩
      have hs := (isFusionSynthesisOp_iff.mp hD) (lp.single 2 i (((v i : ℝ)⁻¹ : 𝕜) • u))
      have hsingle : HasSum (fun j ↦ (v j : 𝕜) • (V j).starProjection
          ((lp.single 2 i (((v i : ℝ)⁻¹ : 𝕜) • u) : I → H) j)) u := by
        have hinv : (v i : 𝕜) * (((v i : ℝ)⁻¹ : 𝕜)) = 1 := by
          exact_mod_cast mul_inv_cancel₀ (hv i).ne'
        have hid : (v i : 𝕜) • (V i).starProjection (((v i : ℝ)⁻¹ : 𝕜) • u) = u := by
          rw [map_smul, (V i).starProjection_eq_self_iff.mpr hu, smul_smul, hinv, one_smul]
        have hs0 := hasSum_single
          (f := fun j : I ↦ (v j : 𝕜) • (V j).starProjection
            ((lp.single 2 i (((v i : ℝ)⁻¹ : 𝕜) • u) : I → H) j))
          i fun j hj ↦ by simp [Pi.single_eq_of_ne hj]
        simpa only [lp.coeFn_single, Pi.single_eq_same, hid] using hs0
      exact hs.unique hsingle
    have htop_range : LinearMap.range D.toLinearMap = ⊤ := by
      have hsub : (((⨆ i, V i : Submodule 𝕜 H) : Set H)) ⊆ Set.range D := by
        have hle : (⨆ i, V i : Submodule 𝕜 H) ≤ LinearMap.range D.toLinearMap := iSup_le hVi_le
        have hcoe : ((⨆ i, V i : Submodule 𝕜 H) : Set H) ⊆
            (LinearMap.range D.toLinearMap : Set H) := hle
        simpa only [LinearMap.coe_range, coe_coe] using hcoe
      have hcl : closure (((⨆ i, V i : Submodule 𝕜 H) : Set H)) ⊆ Set.range D :=
        closure_minimal hsub hDclosed
      rw [← Submodule.topologicalClosure_coe, hcomp, Submodule.top_coe] at hcl
      rw [eq_top_iff]
      intro y _
      exact hcl (Set.mem_univ y)
    have hDclosed_lm : IsClosed (D.range : Set H) := by
      rw [htop_range]
      exact isClosed_univ
    let Dpinv : H →L[𝕜] AmbientDirectSum H I := D.moorePenrose hDclosed_lm
    have hDDpinv : D ∘L Dpinv = 1 := by
      ext y
      exact D.apply_moorePenrose_of_mem_range hDclosed_lm (by
        change y ∈ LinearMap.range D.toLinearMap
        rw [htop_range]
        trivial)
    have hDpinv_bound : ∀ y : H, A_V * ‖Dpinv y‖ ^ 2 ≤ ‖y‖ ^ 2 := fun y ↦ by
      have hy : D (Dpinv y) = y := congrArg (fun T : H →L[𝕜] H ↦ T y) hDDpinv
      have hmem : Dpinv y ∈ Kᗮ := D.moorePenrose_apply_mem_ker_orthogonal hDclosed_lm y
      simpa only [hy] using (hbounds (Dpinv y) hmem).1
    have hDpinv_norm_sq : ‖Dpinv‖ ^ 2 ≤ A_V⁻¹ := by
      have hle : ‖Dpinv‖ ≤ (Real.sqrt A_V)⁻¹ :=
        ContinuousLinearMap.opNorm_le_bound Dpinv (inv_nonneg.mpr (Real.sqrt_nonneg A_V))
          fun y ↦ by
            rw [← Real.sqrt_sq (norm_nonneg (Dpinv y)),
              ← Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg A_V)) (norm_nonneg y))]
            refine Real.sqrt_le_sqrt ?_
            rw [mul_pow, inv_pow, Real.sq_sqrt hA.le]
            exact (le_inv_mul_iff₀ hA).mpr (hDpinv_bound y)
      calc ‖Dpinv‖ ^ 2 ≤ ((Real.sqrt A_V)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = A_V⁻¹ := by rw [inv_pow, Real.sq_sqrt hA.le]
    have hC : IsFusionAnalysisOp V v D.adjoint := hD.adjoint_isFusionAnalysisOp
    have hinv_adj : Dpinv.adjoint.comp D.adjoint = 1 := by
      have h1 := congrArg ContinuousLinearMap.adjoint hDDpinv
      simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.one_def,
        ContinuousLinearMap.adjoint_id] using h1
    rw [isFusionFrameWithBounds_iff, InnerProductSpace.isGFrameWithBounds_iff]
    refine ⟨hv, hA, hAB, fun x ↦ ?_⟩
    have hCnorm := memℓp_norm_sq_tsum (D.adjoint x)
    have hterm : (fun i ↦ ‖(D.adjoint x : I → H) i‖ ^ 2) =
        fun i ↦ ‖FusionFrame.fusionGFamily V v i x‖ ^ 2 := funext fun i ↦ by
      rw [isFusionAnalysisOp_iff.mp hC x i, norm_fusionGFamily_apply_sq'', norm_smul,
        RCLike.norm_ofReal, mul_pow, sq_abs]
    rw [hterm] at hCnorm
    have hupper := hBess.isGBesselWithBound.tsum_le x
    refine ⟨hCnorm.1, ?_, hupper⟩
    have hx_eq : Dpinv.adjoint (D.adjoint x) = x :=
      congrArg (fun T : H →L[𝕜] H ↦ T x) hinv_adj
    have hx_le : ‖x‖ ^ 2 ≤ A_V⁻¹ * ‖D.adjoint x‖ ^ 2 := by
      have hn : ‖x‖ ≤ ‖Dpinv‖ * ‖D.adjoint x‖ := by
        calc ‖x‖ = ‖Dpinv.adjoint (D.adjoint x)‖ := by rw [hx_eq]
          _ ≤ ‖Dpinv.adjoint‖ * ‖D.adjoint x‖ := Dpinv.adjoint.le_opNorm _
          _ = ‖Dpinv‖ * ‖D.adjoint x‖ := by rw [LinearIsometryEquiv.norm_map]
      calc ‖x‖ ^ 2 ≤ (‖Dpinv‖ * ‖D.adjoint x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = ‖Dpinv‖ ^ 2 * ‖D.adjoint x‖ ^ 2 := by ring
        _ ≤ A_V⁻¹ * ‖D.adjoint x‖ ^ 2 := mul_le_mul_of_nonneg_right hDpinv_norm_sq (sq_nonneg _)
    rw [← hCnorm.2]
    exact (le_inv_mul_iff₀ hA).mp hx_le

end FusionFrameChar

end Papers.arxiv_2303_01202
