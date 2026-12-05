module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "On the
   relation of the frame-related operators of fusion frame systems", arXiv:2303.15129 (v1),
   https://arxiv.org/abs/2303.15129v1, DOI: https://doi.org/10.1007/s43670-023-00049-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FusionFrame.LocalGlobal
public import PaperLib.Analysis.InnerProductSpace.FusionFrame.Operators

/-!
# Preliminaries on Frames, Fusion Frames, and Fusion Frame Reconstruction

Formalization of Section 2 of Lukas Köhldorfer and Peter Balazs, *On the
relation of the frame-related operators of fusion frame systems*, `arXiv:2303.15129v1`
(`main_arxiv.tex`, lines 143–359). All results are proved under
standard Lean axioms over an arbitrary `RCLike` scalar field `𝕜` and arbitrary index types.

## Main declarations

* Moore–Penrose pseudoinverse of an invertible operator: `moorePenrose_continuousLinearEquiv`.
* Classical Bessel synthesis, frame reconstruction, dual frames, tightness, painless RKHS frames,
  and operator characterizations: `isBesselFamily_iff_exists_synthesis_opNorm_le`,
  `hasSum_frame_reconstruction_left`, `hasSum_frame_reconstruction_right`,
  `canonicalDualFrame_bounds`, `frameOperator_canonicalDualFrame`, `IsDualFrame`,
  `isDualFrame_def`, `isDualFrame_iff`, `isDualFrame_canonicalDualFrame`,
  `isTightFrame_iff_frameOperator_eq_smul`, `hasSum_tightFrame_reconstruction`,
  `painlessFrame_exists_real_multiplier`, `hilbertFrame_char_tfae`, `rieszBasis_char_tfae`,
  `moorePenrose_frameSynthesis`, `moorePenrose_frameAnalysis`, `rieszBasis_synthesis_inv`,
  `rieszBasis_analysis_inv`.
* One-dimensional projection identity, Bessel fusion synthesis, fusion frame reconstruction,
  tightness, painless RKHS fusion frames, and operator characterizations:
  `norm_inner_sq_eq_norm_sq_mul_starProjection_span`,
  `isBesselFusionSequenceWithBound_iff_exists_synthesis_opNorm_le`,
  `hasSum_fusionFrame_reconstruction_left`, `hasSum_fusionFrame_reconstruction_right`,
  `isTightFusionFrame_iff_fusionFrame_eq_smul`, `painlessFusionFrame_exists_real_multiplier`,
  `fusionFrame_char_tfae`, `fusionRieszBasis_char_tfae`, `moorePenrose_fusionSynthesis`,
  `moorePenrose_fusionAnalysis`, `fusionRieszBasis_synthesis_inv`, `fusionRieszBasis_analysis_inv`.
* Coordinate subspaces and inverse of fusion Riesz synthesis on subspaces: `coordSubspace`,
  `coordSubspace_def`, `mem_coordSubspace_iff`, `single_mem_coordSubspace`,
  `isClosed_coordSubspace`, `fusionSynthesisEquiv_symm_coe_eq_single`,
  `mapsTo_fusionSynthesisEquiv_symm_coordSubspace`.
* Local-to-global frame theorem and centralized versus distributed reconstruction:
  `fusionFrame_iff_globalFrame_iInf_iSup`, `globalFrame_bounds_of_fusionFrame_iInf_iSup`,
  `fusionFrame_bounds_of_globalFrame_iInf_iSup`, `fusionFrame_iff_globalFrame`,
  `globalFrame_bounds_of_fusionFrame`, `fusionFrame_bounds_of_globalFrame`,
  `hasSum_centralized_reconstruction`, `hasSum_centralized_reconstruction_outer`,
  `tsum_centralized_reconstruction`, `hasSum_distributed_reconstruction_local`,
  `hasSum_distributed_reconstruction_outer`, `tsum_distributed_reconstruction`.

## Source correspondence

Cites `main_arxiv.tex` (Section 2 `\label{sec2}`):
* Lines 146–150: `moorePenrose_continuousLinearEquiv` (with
  `ContinuousLinearMap.ker_moorePenrose`, `ContinuousLinearMap.range_moorePenrose`,
  `ContinuousLinearMap.apply_moorePenrose_of_mem_range`, and
  `ContinuousLinearMap.moorePenrose_adjoint`).
* Lines 167–180: `isBesselFamily_iff_exists_synthesis_opNorm_le`,
  `hasSum_frame_reconstruction_left`, `hasSum_frame_reconstruction_right`,
  `canonicalDualFrame_bounds`, `frameOperator_canonicalDualFrame`, `IsDualFrame`,
  `isDualFrame_canonicalDualFrame`, `isTightFrame_iff_frameOperator_eq_smul`,
  `hasSum_tightFrame_reconstruction`, `painlessFrame_exists_real_multiplier`.
* Theorem 2.1 (`\label{framechar}`, lines 185–216): `hilbertFrame_char_tfae`,
  `rieszBasis_char_tfae`, `moorePenrose_frameSynthesis`, `moorePenrose_frameAnalysis`,
  `rieszBasis_synthesis_inv`, `rieszBasis_analysis_inv`.
* Lines 231–236 and 261–267: `norm_inner_sq_eq_norm_sq_mul_starProjection_span`,
  `isBesselFusionSequenceWithBound_iff_exists_synthesis_opNorm_le`,
  `hasSum_fusionFrame_reconstruction_left`, `hasSum_fusionFrame_reconstruction_right`,
  `isTightFusionFrame_iff_fusionFrame_eq_smul`, `painlessFusionFrame_exists_real_multiplier`.
* Theorem 2.2 (`\label{fusionframecar}`, lines 272–289):
  `fusionFrame_char_tfae`, `fusionRieszBasis_char_tfae`, `moorePenrose_fusionSynthesis`,
  `moorePenrose_fusionAnalysis`, `fusionRieszBasis_synthesis_inv`, `fusionRieszBasis_analysis_inv`.
* Lemma 2.3 (`\label{inverseoperators}`, lines 291–309): `coordSubspace`,
  `coordSubspace_def`, `mem_coordSubspace_iff`, `single_mem_coordSubspace`,
  `isClosed_coordSubspace`, `fusionSynthesisEquiv_symm_coe_eq_single`,
  `mapsTo_fusionSynthesisEquiv_symm_coordSubspace`.
* Theorem 2.4 (`\label{start}`, lines 316–323): `fusionFrame_iff_globalFrame_iInf_iSup`,
  `globalFrame_bounds_of_fusionFrame_iInf_iSup`, `fusionFrame_bounds_of_globalFrame_iInf_iSup`,
  `fusionFrame_iff_globalFrame`, `globalFrame_bounds_of_fusionFrame`,
  `fusionFrame_bounds_of_globalFrame`.
* Definition 2.5 and lines 349–358:
  `hasSum_centralized_reconstruction`, `hasSum_centralized_reconstruction_outer`,
  `tsum_centralized_reconstruction`, `hasSum_distributed_reconstruction_local`,
  `hasSum_distributed_reconstruction_outer`, `tsum_distributed_reconstruction`.

## Formalization Notes

None.
-/

public section

open Filter Set ContinuousLinearMap InnerProductSpace PaperLib.InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate lp Topology

namespace Papers.arxiv_2303_15129

/-! ### Moore–Penrose pseudoinverse of an invertible bounded operator -/

section MoorePenroseEquiv

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The Moore–Penrose pseudoinverse of a bounded linear equivalence coincides with its inverse. -/
theorem moorePenrose_continuousLinearEquiv (e : H₁ ≃L[𝕜] H₂)
    (he : IsClosed ((e : H₁ →L[𝕜] H₂).range : Set H₂) := by
      rw [LinearMap.range_eq_top.mpr e.surjective]; exact isClosed_univ) :
    (e : H₁ →L[𝕜] H₂).moorePenrose he = e.symm.toContinuousLinearMap := by
  symm
  rw [← ContinuousLinearMap.eq_moorePenrose_iff_isMoorePenroseInverse]
  exact ⟨by ext x; simp, by ext y; simp, fun u v ↦ by simp, fun u v ↦ by simp⟩

end MoorePenroseEquiv

/-! ### Classical frame reconstruction, painless RKHS frames, and operator characterizations -/

section ClassicalFrames

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {ψ : ι → H} {A B : ℝ}

private lemma frameOperatorCLM_eq_gFrameCLM (ψ : ι → H) :
    frameOperatorCLM 𝕜 ψ = gFrameCLM (scalarGFamily 𝕜 ψ) := by
  rw [frameOperatorCLM_def, frameSynthesisCLM_def, frameAnalysisCLM_def, ← gFrameCLM_def]

/-- A vector family `ψ` is `B`-Bessel (`0 ≤ B`) iff it admits a bounded synthesis operator on
`ℓ²(ι, 𝕜)` of operator norm at most `√B`. -/
theorem isBesselFamily_iff_exists_synthesis_opNorm_le (hB : 0 ≤ B) :
    IsBesselFamily 𝕜 ψ B ↔ ∃ D : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H,
      (∀ c, HasSum (fun i ↦ c i • ψ i) (D c)) ∧ ‖D‖ ≤ Real.sqrt B := by
  refine ⟨fun hψ ↦ ⟨frameSynthesisCLM 𝕜 ψ, hasSum_frameSynthesisCLM ⟨B, hψ⟩, ?_⟩, ?_⟩
  · rw [frameSynthesisCLM_eq_isBesselFamily_synthesisCLM hψ]; exact hψ.norm_synthesisCLM_le
  · rintro ⟨D, hD, hnorm⟩
    have hD' : ∀ c : lp (fun _ : ι ↦ 𝕜) 2,
        HasSum (fun i ↦ (scalarGFamily 𝕜 ψ i).adjoint (c i)) (D c) := by
      simpa only [adjoint_scalarGFamily_apply] using hD
    have hGB : IsGBessel (scalarGFamily 𝕜 ψ) := isGBessel_iff_exists_synthesisCLM.mpr ⟨D, hD'⟩
    have heq : D = gSynthesisCLM (scalarGFamily 𝕜 ψ) := eq_gSynthesisCLM_of_hasSum hD'
    rw [← isGBesselWithBound_scalarGFamily_iff, isGBesselWithBound_iff]
    refine ⟨hB, fun f ↦ ⟨hGB.summable f, ?_⟩⟩
    rw [← norm_gAnalysisCLM_apply_sq hGB f, ← adjoint_gSynthesisCLM, ← heq]
    calc ‖D.adjoint f‖ ^ 2 ≤ (‖D.adjoint‖ * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (D.adjoint.le_opNorm f) 2
      _ = ‖D‖ ^ 2 * ‖f‖ ^ 2 := by rw [ContinuousLinearMap.adjoint.norm_map, mul_pow]
      _ ≤ (Real.sqrt B) ^ 2 * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg D) hnorm 2) (sq_nonneg ‖f‖)
      _ = B * ‖f‖ ^ 2 := by rw [Real.sq_sqrt hB]

/-- Unconditional classical frame reconstruction `f = ∑' i, ⟪S_ψ⁻¹ (ψ i), f⟫_𝕜 • ψ i`. -/
theorem hasSum_frame_reconstruction_left (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B) (f : H) :
    HasSum (fun i ↦ ⟪Ring.inverse (frameOperatorCLM 𝕜 ψ) (ψ i), f⟫_𝕜 • ψ i) f := by
  simpa only [canonicalDualFrame_apply] using hasSum_canonicalDualFrame_reconstruct_left hψ f

/-- Unconditional classical frame reconstruction `f = ∑' i, ⟪ψ i, f⟫_𝕜 • S_ψ⁻¹ (ψ i)`. -/
theorem hasSum_frame_reconstruction_right (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B) (f : H) :
    HasSum (fun i ↦ ⟪ψ i, f⟫_𝕜 • Ring.inverse (frameOperatorCLM 𝕜 ψ) (ψ i)) f := by
  simpa only [canonicalDualFrame_apply] using hasSum_canonicalDualFrame_reconstruct_right hψ f

/-- The canonical dual frame of an `(A, B)`-Hilbert frame is a `(B⁻¹, A⁻¹)`-Hilbert frame. -/
theorem canonicalDualFrame_bounds (hψ : IsHilbertFrame 𝕜 ψ A B) :
    IsHilbertFrame 𝕜 (canonicalDualFrame 𝕜 ψ) B⁻¹ A⁻¹ := isHilbertFrame_canonicalDualFrame hψ

/-- The frame operator of the canonical dual frame equals `S_ψ⁻¹`. -/
theorem frameOperator_canonicalDualFrame (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B) :
    frameOperatorCLM 𝕜 (canonicalDualFrame 𝕜 ψ) = Ring.inverse (frameOperatorCLM 𝕜 ψ) := by
  have hGF : IsGFrame (scalarGFamily 𝕜 ψ) := isGFrame_scalarGFamily_iff.mpr hψ
  have hinv : (frameOperatorCLM 𝕜 ψ).comp (Ring.inverse (frameOperatorCLM 𝕜 ψ)) = 1 := by
    rw [frameOperatorCLM_eq_gFrameCLM]; exact gFrameCLM_comp_ringInverse hGF
  rw [frameOperatorCLM_def, frameSynthesisCLM_canonicalDualFrame hψ,
    frameAnalysisCLM_canonicalDualFrame hψ, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (frameSynthesisCLM 𝕜 ψ), ← frameOperatorCLM_def, hinv]
  ext f; simp

omit [CompleteSpace H] in variable (𝕜) in
/-- Two families `ψ, φ : ι → H` form a dual frame pair if both are Hilbert frames and every `f : H`
is reconstructed unconditionally via both `∑' i, ⟪φ i, f⟫_𝕜 • ψ i` and `∑' i, ⟪ψ i, f⟫_𝕜 • φ i`. -/
def IsDualFrame (ψ φ : ι → H) : Prop :=
  (∃ A B, IsHilbertFrame 𝕜 ψ A B) ∧ (∃ A B, IsHilbertFrame 𝕜 φ A B) ∧
    ∀ f : H, HasSum (fun i ↦ ⟪φ i, f⟫_𝕜 • ψ i) f ∧ HasSum (fun i ↦ ⟪ψ i, f⟫_𝕜 • φ i) f

omit [CompleteSpace H] in variable (𝕜) in
/-- Definitional equation for `IsDualFrame`. -/
theorem isDualFrame_def (ψ φ : ι → H) : IsDualFrame 𝕜 ψ φ =
    ((∃ A B, IsHilbertFrame 𝕜 ψ A B) ∧ (∃ A B, IsHilbertFrame 𝕜 φ A B) ∧
      ∀ f : H, HasSum (fun i ↦ ⟪φ i, f⟫_𝕜 • ψ i) f ∧ HasSum (fun i ↦ ⟪ψ i, f⟫_𝕜 • φ i) f) := by rfl

omit [CompleteSpace H] in
/-- Characterization of `IsDualFrame`. -/
@[simp, grind =] theorem isDualFrame_iff {φ : ι → H} : IsDualFrame 𝕜 ψ φ ↔
    (∃ A B, IsHilbertFrame 𝕜 ψ A B) ∧ (∃ A B, IsHilbertFrame 𝕜 φ A B) ∧
      ∀ f : H, HasSum (fun i ↦ ⟪φ i, f⟫_𝕜 • ψ i) f ∧ HasSum (fun i ↦ ⟪ψ i, f⟫_𝕜 • φ i) f := by rfl

/-- The canonical dual frame `canonicalDualFrame 𝕜 ψ` is a dual frame of any Hilbert frame `ψ`. -/
theorem isDualFrame_canonicalDualFrame (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B) :
    IsDualFrame 𝕜 ψ (canonicalDualFrame 𝕜 ψ) := by
  obtain ⟨A₀, B₀, hAB⟩ := hψ
  exact ⟨⟨A₀, B₀, hAB⟩, ⟨B₀⁻¹, A₀⁻¹, isHilbertFrame_canonicalDualFrame hAB⟩, fun f ↦
    ⟨hasSum_canonicalDualFrame_reconstruct_left ⟨A₀, B₀, hAB⟩ f,
      hasSum_canonicalDualFrame_reconstruct_right ⟨A₀, B₀, hAB⟩ f⟩⟩

/-- A Hilbert frame `ψ` is `A`-tight (`0 < A`) if and only if `frameOperatorCLM 𝕜 ψ = A • id`. -/
theorem isTightFrame_iff_frameOperator_eq_smul (hψ : ∃ A₀ B₀, IsHilbertFrame 𝕜 ψ A₀ B₀)
    (hA : 0 < A) :
    IsTightFrame 𝕜 ψ A ↔ frameOperatorCLM 𝕜 ψ = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  rw [frameOperatorCLM_eq_gFrameCLM]; exact isTightFrame_iff_frameCLM_eq_smul hψ hA

/-- Simplified frame reconstruction `f = ∑' i, A⁻¹ • ⟪ψ i, f⟫_𝕜 • ψ i` for an `A`-tight frame. -/
theorem hasSum_tightFrame_reconstruction (hψ : IsTightFrame 𝕜 ψ A) (f : H) :
    HasSum (fun i ↦ (A⁻¹ : 𝕜) • ⟪ψ i, f⟫_𝕜 • ψ i) f := by
  have hfr : IsHilbertFrame 𝕜 ψ A A := isTightFrame_iff.mp hψ
  have hA : 0 < A := (isHilbertFrame_iff.mp hfr).1
  have hS := (isTightFrame_iff_frameOperator_eq_smul ⟨A, A, hfr⟩ hA).mp hψ
  have hs := ((A⁻¹ : 𝕜) • ContinuousLinearMap.id 𝕜 H).hasSum
    (hasSum_frameOperatorCLM ⟨A, hfr.isBesselFamily⟩ f)
  have htarget : ((A⁻¹ : 𝕜) • ContinuousLinearMap.id 𝕜 H) (frameOperatorCLM 𝕜 ψ f) = f := by
    rw [hS, smul_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, inv_mul_cancel₀ hA.ne',
      RCLike.ofReal_one, one_smul]
  simpa only [smul_apply, ContinuousLinearMap.id_apply, htarget] using hs

/-- For a painless `(A, B)`-Hilbert frame `ψ` on a scalar RKHS `[RKHS 𝕜 H X 𝕜]`, there exists a
real-valued multiplier `m : X → ℝ` bounded by `A ≤ m x ≤ B` such that `S_ψ` acts pointwise by `m x`
and `S_ψ⁻¹` acts pointwise by `(m x)⁻¹`. -/
theorem painlessFrame_exists_real_multiplier {X : Type*} [RKHS 𝕜 H X 𝕜]
    (hψ : IsHilbertFrame 𝕜 ψ A B) (hp : IsPainlessFrame (𝕜 := 𝕜) (X := X) ψ) :
    ∃ m : X → ℝ, (∀ x : X, A ≤ m x ∧ m x ≤ B) ∧
      (∀ (f : H) (x : X), (frameOperatorCLM 𝕜 ψ f) x = (m x : 𝕜) * f x) ∧
      (∀ (f : H) (x : X), (Ring.inverse (frameOperatorCLM 𝕜 ψ) f) x = ((m x)⁻¹ : 𝕜) * f x) := by
  obtain ⟨hA, hAB, hbf⟩ := isHilbertFrame_iff.mp hψ
  have hbounds : ∀ f : H, A * ‖f‖ ^ 2 ≤ RCLike.re ⟪frameOperatorCLM 𝕜 ψ f, f⟫_𝕜 ∧
      RCLike.re ⟪frameOperatorCLM 𝕜 ψ f, f⟫_𝕜 ≤ B * ‖f‖ ^ 2 := fun f ↦ by
    rw [frameOperatorCLM_eq_isBesselFamily_frameCLM hψ.isBesselFamily,
      hψ.isBesselFamily.re_inner_frameCLM_self]
    exact (hbf f).2
  exact exists_real_multiplier_bounds_of_isMultiplicationOperator
    (isSelfAdjoint_frameOperatorCLM 𝕜 ψ) hA hAB hbounds
    ((isPainlessFrame_iff.mp hp).2.of_eq (frameOperatorCLM_eq_gFrameCLM ψ).symm)

variable (𝕜) in
/-- Operator characterization of classical Hilbert frames via bounded surjective synthesis and
bounded injective closed-range analysis operators. -/
theorem hilbertFrame_char_tfae (ψ : ι → H) : List.TFAE [
    ∃ A B, IsHilbertFrame 𝕜 ψ A B,
    ∃ D : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H,
      (∀ c, HasSum (fun i ↦ c i • ψ i) (D c)) ∧ Function.Surjective D,
    ∃ C : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2, (∀ f i, (C f : ι → 𝕜) i = ⟪ψ i, f⟫_𝕜) ∧
      Function.Injective C ∧ IsClosed (LinearMap.range C.toLinearMap : Set (lp (fun _ : ι ↦ 𝕜) 2))
  ] := isHilbertFrame_tfae 𝕜 ψ

variable (𝕜) in
/-- Operator characterization of classical Riesz bases via bounded bijective synthesis and analysis
operators. -/
theorem rieszBasis_char_tfae (ψ : ι → H) : List.TFAE [
    ∃ α β, IsRieszBasis 𝕜 ψ α β,
    ∃ D : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H,
      (∀ c, HasSum (fun i ↦ c i • ψ i) (D c)) ∧ Function.Bijective D,
    ∃ C : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2,
      (∀ f i, (C f : ι → 𝕜) i = ⟪ψ i, f⟫_𝕜) ∧ Function.Bijective C
  ] := isRieszBasis_tfae 𝕜 ψ

/-- Explicit Moore–Penrose pseudoinverse formula `D_ψ⁺ = C_ψ ∘ S_ψ⁻¹` for a Hilbert frame `ψ`. -/
theorem moorePenrose_frameSynthesis (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B) :
    (frameSynthesisCLM 𝕜 ψ).moorePenrose (isClosed_range_frameSynthesisCLM hψ) =
      (frameAnalysisCLM 𝕜 ψ).comp (Ring.inverse (frameOperatorCLM 𝕜 ψ)) :=
  moorePenrose_frameSynthesisCLM hψ (isClosed_range_frameSynthesisCLM hψ)

/-- Explicit Moore–Penrose pseudoinverse formula `C_ψ⁺ = S_ψ⁻¹ ∘ D_ψ` for a Hilbert frame `ψ`. -/
theorem moorePenrose_frameAnalysis (hψ : ∃ A B, IsHilbertFrame 𝕜 ψ A B) :
    (frameAnalysisCLM 𝕜 ψ).moorePenrose (isClosed_range_frameAnalysisCLM hψ) =
      (Ring.inverse (frameOperatorCLM 𝕜 ψ)).comp (frameSynthesisCLM 𝕜 ψ) :=
  moorePenrose_frameAnalysisCLM hψ (isClosed_range_frameAnalysisCLM hψ)

/-- Explicit inverse formula `D_ψ⁻¹ = C_ψ ∘ S_ψ⁻¹` for a classical Riesz basis `ψ`. -/
theorem rieszBasis_synthesis_inv (hψ : ∃ α β, IsRieszBasis 𝕜 ψ α β) :
    (frameSynthesisEquiv hψ).symm.toContinuousLinearMap =
      (frameAnalysisCLM 𝕜 ψ).comp (Ring.inverse (frameOperatorCLM 𝕜 ψ)) :=
  frameSynthesisEquiv_symm_toCLM hψ

/-- Explicit inverse formula `C_ψ⁻¹ = S_ψ⁻¹ ∘ D_ψ` for a classical Riesz basis `ψ`. -/
theorem rieszBasis_analysis_inv (hψ : ∃ α β, IsRieszBasis 𝕜 ψ α β) :
    (frameAnalysisEquiv hψ).symm.toContinuousLinearMap =
      (Ring.inverse (frameOperatorCLM 𝕜 ψ)).comp (frameSynthesisCLM 𝕜 ψ) :=
  frameAnalysisEquiv_symm_toCLM hψ

end ClassicalFrames

/-! ### Fusion frame reconstruction, painless RKHS fusion frames, and operator characterizations -/

section FusionFrames

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ} {A B : ℝ}

omit [CompleteSpace H] in
/-- Reformulation of squared inner products via orthogonal projection onto one-dimensional spans:
`‖⟪u, f⟫_𝕜‖ ^ 2 = ‖u‖ ^ 2 * ‖(𝕜 ∙ u).starProjection f‖ ^ 2`. -/
theorem norm_inner_sq_eq_norm_sq_mul_starProjection_span (u f : H) :
    ‖⟪u, f⟫_𝕜‖ ^ 2 = ‖u‖ ^ 2 * ‖(𝕜 ∙ u).starProjection f‖ ^ 2 := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    rw [Submodule.starProjection_singleton, norm_smul, norm_div, RCLike.norm_ofReal,
      abs_of_nonneg (sq_nonneg ‖u‖)]
    field_simp [hnorm]

/-- For positive weights `hv : ∀ i, 0 < v i` and `0 ≤ B`, `(V, v)` is a `B`-Bessel fusion sequence
iff it admits a bounded fusion synthesis operator of operator norm at most `√B`. -/
theorem isBesselFusionSequenceWithBound_iff_exists_synthesis_opNorm_le
    (hv : ∀ i, 0 < v i) (hB : 0 ≤ B) : IsBesselFusionSequenceWithBound V v B ↔
      ∃ D : lp (fun i ↦ V i) 2 →L[𝕜] H,
        (∀ g, HasSum (fun i ↦ (v i : 𝕜) • (g i : H)) (D g)) ∧ ‖D‖ ≤ Real.sqrt B := by
  refine ⟨fun hV ↦ ⟨fusionSynthesisCLM V v, hasSum_fusionSynthesisCLM hV.isBesselFusionSequence,
      ?_⟩, ?_⟩
  · rw [fusionSynthesisCLM_def]
    exact (isBesselFusionSequenceWithBound_iff_isGBesselWithBound.mp hV).2.opNorm_gSynthesisCLM_le
  · rintro ⟨D, hD, hnorm⟩
    have hD' : ∀ g : lp (fun i ↦ V i) 2,
        HasSum (fun i ↦ (fusionGFamily V v i).adjoint (g i)) (D g) := by
      simpa only [adjoint_fusionGFamily_apply] using hD
    have hGB : IsGBessel (fusionGFamily V v) := isGBessel_iff_exists_synthesisCLM.mpr ⟨D, hD'⟩
    have heq : D = gSynthesisCLM (fusionGFamily V v) := eq_gSynthesisCLM_of_hasSum hD'
    rw [isBesselFusionSequenceWithBound_iff_isGBesselWithBound, and_iff_right hv,
      isGBesselWithBound_iff]
    refine ⟨hB, fun f ↦ ⟨hGB.summable f, ?_⟩⟩
    rw [← norm_gAnalysisCLM_apply_sq hGB f, ← adjoint_gSynthesisCLM, ← heq]
    calc ‖D.adjoint f‖ ^ 2 ≤ (‖D.adjoint‖ * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (D.adjoint.le_opNorm f) 2
      _ = ‖D‖ ^ 2 * ‖f‖ ^ 2 := by rw [ContinuousLinearMap.adjoint.norm_map, mul_pow]
      _ ≤ (Real.sqrt B) ^ 2 * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg D) hnorm 2) (sq_nonneg ‖f‖)
      _ = B * ‖f‖ ^ 2 := by rw [Real.sq_sqrt hB]

/-- Unconditional fusion frame reconstruction `f = ∑' i, v_i^2 • π_{V_i} (S_V⁻¹ f)`. -/
theorem hasSum_fusionFrame_reconstruction_left (hV : IsFusionFrame V v) (f : H) :
    HasSum (fun i ↦ ((v i ^ 2 : ℝ) : 𝕜) •
      (V i).starProjection (Ring.inverse (fusionFrameCLM V v) f)) f :=
  hasSum_fusionFrame_reconstruct_left hV f

/-- Unconditional fusion frame reconstruction `f = ∑' i, v_i^2 • S_V⁻¹ (π_{V_i} f)`. -/
theorem hasSum_fusionFrame_reconstruction_right (hV : IsFusionFrame V v) (f : H) :
    HasSum (fun i ↦ ((v i ^ 2 : ℝ) : 𝕜) •
      Ring.inverse (fusionFrameCLM V v) ((V i).starProjection f)) f :=
  hasSum_fusionFrame_reconstruct_right hV f

/-- A fusion frame `(V, v)` is `A`-tight (`0 < A`) if and only if `fusionFrameCLM V v = A • id`. -/
theorem isTightFusionFrame_iff_fusionFrame_eq_smul (hV : IsFusionFrame V v) (hA : 0 < A) :
    IsTightFusionFrameWithBound V v A ↔
      fusionFrameCLM V v = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H :=
  hV.isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul hA

/-- For a painless `(A, B)`-fusion frame `(V, v)` on a scalar RKHS `[RKHS 𝕜 H X 𝕜]`, there exists a
real-valued multiplier `m : X → ℝ` bounded by `A ≤ m x ≤ B` such that `S_V` acts pointwise by `m x`
and `S_V⁻¹` acts pointwise by `(m x)⁻¹`. -/
theorem painlessFusionFrame_exists_real_multiplier {X : Type*} [RKHS 𝕜 H X 𝕜]
    (hV : IsFusionFrameWithBounds V v A B) (hp : IsPainlessFusionFrame (𝕜 := 𝕜) (X := X) V v) :
    ∃ m : X → ℝ, (∀ x : X, A ≤ m x ∧ m x ≤ B) ∧
      (∀ (f : H) (x : X), (fusionFrameCLM V v f) x = (m x : 𝕜) * f x) ∧
      (∀ (f : H) (x : X), (Ring.inverse (fusionFrameCLM V v) f) x = ((m x)⁻¹ : 𝕜) * f x) := by
  have hGB : IsGBessel (fusionGFamily V v) :=
    (isBesselFusionSequence_iff_isGBessel.mp hV.isBesselFusionSequence).2
  have heq : fusionFrameCLM V v = gFrameCLM (fusionGFamily V v) := by
    rw [fusionFrameCLM_def, fusionSynthesisCLM_def, fusionAnalysisCLM_def, ← gFrameCLM_def]
  have hbounds : ∀ f : H, A * ‖f‖ ^ 2 ≤ RCLike.re ⟪fusionFrameCLM V v f, f⟫_𝕜 ∧
      RCLike.re ⟪fusionFrameCLM V v f, f⟫_𝕜 ≤ B * ‖f‖ ^ 2 := fun f ↦ by
    rw [heq, re_inner_gFrameCLM_self hGB f]
    simp_rw [norm_fusionGFamily_apply_sq]
    exact ⟨hV.lower_le f, hV.le_upper f⟩
  exact exists_real_multiplier_bounds_of_isMultiplicationOperator
    (isSelfAdjoint_fusionFrameCLM V v) hV.lower_pos hV.le hbounds
    (isPainlessFusionFrame_iff.mp hp).2

/-- Operator characterization of fusion frames with positive weights via bounded surjective
synthesis and bounded injective closed-range analysis operators. -/
theorem fusionFrame_char_tfae (hv : ∀ i, 0 < v i) : List.TFAE [
    IsFusionFrame V v,
    ∃ D : lp (fun i ↦ V i) 2 →L[𝕜] H,
      (∀ g, HasSum (fun i ↦ (v i : 𝕜) • (g i : H)) (D g)) ∧ Function.Surjective D,
    ∃ C : H →L[𝕜] lp (fun i ↦ V i) 2,
      (∀ f i, (C f : ∀ j, V j) i = (v i : 𝕜) • (V i).orthogonalProjectionOnto f) ∧
        Function.Injective C ∧ IsClosed (LinearMap.range C.toLinearMap : Set (lp (fun i ↦ V i) 2))
  ] := isFusionFrame_tfae hv

/-- Operator characterization of fusion Riesz bases with positive weights via bounded bijective
synthesis and analysis operators. -/
theorem fusionRieszBasis_char_tfae (hv : ∀ i, 0 < v i) : List.TFAE [
    IsFusionRieszBasis V v,
    ∃ D : lp (fun i ↦ V i) 2 →L[𝕜] H,
      (∀ g, HasSum (fun i ↦ (v i : 𝕜) • (g i : H)) (D g)) ∧ Function.Bijective D,
    ∃ C : H →L[𝕜] lp (fun i ↦ V i) 2,
      (∀ f i, (C f : ∀ j, V j) i = (v i : 𝕜) • (V i).orthogonalProjectionOnto f) ∧
        Function.Bijective C
  ] := isFusionRieszBasis_tfae hv

/-- Moore–Penrose pseudoinverse formula `D_V⁺ = C_V ∘ S_V⁻¹` for a fusion frame `(V, v)`. -/
theorem moorePenrose_fusionSynthesis (hV : IsFusionFrame V v) :
    (fusionSynthesisCLM V v).moorePenrose (isClosed_range_fusionSynthesisCLM hV) =
      (fusionAnalysisCLM V v).comp (Ring.inverse (fusionFrameCLM V v)) :=
  moorePenrose_fusionSynthesisCLM hV (isClosed_range_fusionSynthesisCLM hV)

/-- Moore–Penrose pseudoinverse formula `C_V⁺ = S_V⁻¹ ∘ D_V` for a fusion frame `(V, v)`. -/
theorem moorePenrose_fusionAnalysis (hV : IsFusionFrame V v) :
    (fusionAnalysisCLM V v).moorePenrose (isClosed_range_fusionAnalysisCLM hV) =
      (Ring.inverse (fusionFrameCLM V v)).comp (fusionSynthesisCLM V v) :=
  moorePenrose_fusionAnalysisCLM hV (isClosed_range_fusionAnalysisCLM hV)

/-- Explicit inverse formula `D_V⁻¹ = C_V ∘ S_V⁻¹` for a fusion Riesz basis `(V, v)`. -/
theorem fusionRieszBasis_synthesis_inv (hV : IsFusionRieszBasis V v) :
    (fusionSynthesisEquiv hV).symm.toContinuousLinearMap =
      (fusionAnalysisCLM V v).comp (Ring.inverse (fusionFrameCLM V v)) :=
  fusionSynthesisEquiv_symm_toCLM hV

/-- Explicit inverse formula `C_V⁻¹ = S_V⁻¹ ∘ D_V` for a fusion Riesz basis `(V, v)`. -/
theorem fusionRieszBasis_analysis_inv (hV : IsFusionRieszBasis V v) :
    (fusionAnalysisEquiv hV).symm.toContinuousLinearMap =
      (Ring.inverse (fusionFrameCLM V v)).comp (fusionSynthesisCLM V v) :=
  fusionAnalysisEquiv_symm_toCLM hV

end FusionFrames

/-! ### Coordinate subspaces and action of `D_V⁻¹` on `V_i` -/

section InverseFusionSynthesisOnSubspace

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The `i`-th coordinate subspace `{g : lp (fun j ↦ V j) 2 | ∀ j, j ≠ i → g j = 0}` of the
Hilbert direct sum `lp (fun j ↦ V j) 2`. -/
def coordSubspace (V : ι → Submodule 𝕜 H) (i : ι) : Submodule 𝕜 (lp (fun j ↦ V j) 2) where
  carrier := {g : lp (fun j ↦ V j) 2 | ∀ j, j ≠ i → g j = 0}
  add_mem' hf hg j hji := by rw [lp.coeFn_add, Pi.add_apply, hf j hji, hg j hji, add_zero]
  zero_mem' j _ := by rw [lp.coeFn_zero, Pi.zero_apply]
  smul_mem' c f hf j hji := by rw [lp.coeFn_smul, Pi.smul_apply, hf j hji, smul_zero]

/-- Explicit carrier formula for `coordSubspace V i`. -/
theorem coordSubspace_def (V : ι → Submodule 𝕜 H) (i : ι) :
    (coordSubspace V i : Set (lp (fun j ↦ V j) 2)) =
      {g : lp (fun j ↦ V j) 2 | ∀ j, j ≠ i → g j = 0} := by rfl

/-- Membership characterization for `coordSubspace V i`. -/
@[simp, grind =] theorem mem_coordSubspace_iff {V : ι → Submodule 𝕜 H} {i : ι}
    {g : lp (fun j ↦ V j) 2} : g ∈ coordSubspace V i ↔ ∀ j, j ≠ i → g j = 0 := by rfl

/-- Any single-coordinate sequence `lp.single 2 i x` belongs to `coordSubspace V i`. -/
theorem single_mem_coordSubspace [DecidableEq ι] (V : ι → Submodule 𝕜 H) (i : ι) (x : V i) :
    lp.single 2 i x ∈ coordSubspace V i := by
  rw [mem_coordSubspace_iff]; exact fun j hji ↦ lp.single_apply_ne (E := fun k ↦ V k) 2 i x hji

/-- The coordinate subspace `coordSubspace V i` is closed in `lp (fun j ↦ V j) 2`. -/
theorem isClosed_coordSubspace (V : ι → Submodule 𝕜 H) (i : ι) :
    IsClosed (coordSubspace V i : Set (lp (fun j ↦ V j) 2)) := by
  have heq : (coordSubspace V i : Set (lp (fun j ↦ V j) 2)) =
      ⋂ (j : ι) (_ : j ≠ i), (lp.evalCLM 𝕜 (fun k ↦ V k) 2 j) ⁻¹' {(0 : V j)} := by
    ext g
    simp only [SetLike.mem_coe, mem_coordSubspace_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    rfl
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (lp.evalCLM 𝕜 (fun k ↦ V k) 2 j).continuous

section Complete

variable [CompleteSpace H] {V : ι → Submodule 𝕜 H} [∀ j, CompleteSpace (V j)] {v : ι → ℝ}

/-- For a fusion Riesz basis `(V, v)` and `g : V i`, the inverse synthesis operator maps `(g : H)`
to the single-coordinate vector `lp.single 2 i ((v i)⁻¹ • g)`. -/
theorem fusionSynthesisEquiv_symm_coe_eq_single [DecidableEq ι]
    (hV : IsFusionRieszBasis V v) (i : ι) (g : V i) :
    (fusionSynthesisEquiv hV).symm (g : H) = lp.single 2 i (((v i)⁻¹ : 𝕜) • g) := by
  apply (fusionSynthesisEquiv hV).injective
  rw [(fusionSynthesisEquiv hV).apply_symm_apply, fusionSynthesisEquiv_apply,
    fusionSynthesisCLM_single hV.isFusionFrame.isBesselFusionSequence,
    Submodule.coe_smul_of_tower, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
    mul_inv_cancel₀ (hV.weight_pos i).ne', RCLike.ofReal_one, one_smul]

/-- For a fusion Riesz basis `(V, v)`, `D_V⁻¹` maps each subspace `V i` into the `i`-th coordinate
subspace `coordSubspace V i`. -/
theorem mapsTo_fusionSynthesisEquiv_symm_coordSubspace (hV : IsFusionRieszBasis V v) (i : ι) :
    Set.MapsTo (fusionSynthesisEquiv hV).symm (V i : Set H)
      (coordSubspace V i : Set (lp (fun j ↦ V j) 2)) := by
  classical
  intro x hx
  change (fusionSynthesisEquiv hV).symm ((⟨x, hx⟩ : V i) : H) ∈ coordSubspace V i
  rw [fusionSynthesisEquiv_symm_coe_eq_single hV i ⟨x, hx⟩]
  exact single_mem_coordSubspace V i _

end Complete

end InverseFusionSynthesisOnSubspace

/-! ### Local-to-global theorem and centralized versus distributed reconstruction -/

section LocalToGlobalAndReconstruction

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ}
  {J : ι → Type*} {φ : ∀ i, J i → V i} {A B A_V B_V A_g B_g : ℝ}

private lemma nonempty_of_pos_iInf {A_i : ι → ℝ} (hA_pos : 0 < ⨅ i, A_i i) : Nonempty ι := by
  by_contra! h
  rw [iInf, Set.range_eq_empty_iff.mpr h, Real.sInf_empty] at hA_pos
  exact lt_irrefl 0 hA_pos

omit [∀ i, CompleteSpace (V i)] in
private lemma bddBelow_of_localFrames {A_i B_i : ι → ℝ}
    (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) (A_i i) (B_i i)) : BddBelow (Set.range A_i) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact (isHilbertFrame_iff.mp (hφ i)).1.le⟩

/-- Local-to-global frame equivalence with infimum/supremum local bounds `0 < ⨅ i, A_i i` and
`BddAbove (Set.range B_i)`: `(V, v)` is a fusion frame iff `globalFrame V v φ` is a Hilbert frame.
-/
theorem fusionFrame_iff_globalFrame_iInf_iSup {A_i B_i : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) (A_i i) (B_i i))
    (hA_pos : 0 < ⨅ i, A_i i) (hB_bdd : BddAbove (Set.range B_i)) :
    IsFusionFrame V v ↔ ∃ A_g B_g, IsHilbertFrame 𝕜 (globalFrame V v φ) A_g B_g := by
  have := nonempty_of_pos_iInf hA_pos
  exact isFusionFrame_iff_isHilbertFrame_globalFrame_iInf_iSup hv hφ hA_pos
    (bddBelow_of_localFrames hφ) hB_bdd

/-- Quantitative forward global frame bounds `(A_V * ⨅ i, A_i i, B_V * ⨆ i, B_i i)` from
fusion frame bounds `(A_V, B_V)` and per-index local frame bounds `(A_i i, B_i i)`. -/
theorem globalFrame_bounds_of_fusionFrame_iInf_iSup {A_i B_i : ι → ℝ}
    (hV : IsFusionFrameWithBounds V v A_V B_V) (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) (A_i i) (B_i i))
    (hA_pos : 0 < ⨅ i, A_i i) (hB_bdd : BddAbove (Set.range B_i)) :
    IsHilbertFrame 𝕜 (globalFrame V v φ) (A_V * ⨅ i, A_i i) (B_V * ⨆ i, B_i i) := by
  have := nonempty_of_pos_iInf hA_pos
  exact isHilbertFrame_globalFrame_of_isFusionFrameWithBounds_iInf_iSup hV hφ hA_pos
    (bddBelow_of_localFrames hφ) hB_bdd

/-- Quantitative converse fusion frame bounds `(A_g / ⨆ i, B_i i, B_g / ⨅ i, A_i i)` from
global frame bounds `(A_g, B_g)` and per-index local frame bounds `(A_i i, B_i i)`. -/
theorem fusionFrame_bounds_of_globalFrame_iInf_iSup {A_i B_i : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) (A_i i) (B_i i))
    (hA_pos : 0 < ⨅ i, A_i i) (hB_bdd : BddAbove (Set.range B_i))
    (hg : IsHilbertFrame 𝕜 (globalFrame V v φ) A_g B_g) :
    IsFusionFrameWithBounds V v (A_g / ⨆ i, B_i i) (B_g / ⨅ i, A_i i) := by
  have := nonempty_of_pos_iInf hA_pos
  exact isFusionFrameWithBounds_of_isHilbertFrame_globalFrame_iInf_iSup hv hφ hA_pos
    (bddBelow_of_localFrames hφ) hB_bdd hg

/-- Local-to-global frame equivalence with common local frame bounds `0 < A ≤ B`. -/
theorem fusionFrame_iff_globalFrame (hv : ∀ i, 0 < v i) (hA : 0 < A) (hAB : A ≤ B)
    (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) A B) :
    IsFusionFrame V v ↔ ∃ A_g B_g, IsHilbertFrame 𝕜 (globalFrame V v φ) A_g B_g :=
  isFusionFrame_iff_isHilbertFrame_globalFrame hv hA hAB hφ

/-- Quantitative forward global frame bounds `(A_V * A, B_V * B)` with common local bounds. -/
theorem globalFrame_bounds_of_fusionFrame (hV : IsFusionFrameWithBounds V v A_V B_V)
    (hA : 0 < A) (hAB : A ≤ B) (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) A B) :
    IsHilbertFrame 𝕜 (globalFrame V v φ) (A_V * A) (B_V * B) :=
  isHilbertFrame_globalFrame_of_isFusionFrameWithBounds hV hA hAB hφ

/-- Quantitative converse fusion frame bounds `(A_g / B, B_g / A)` with common local bounds. -/
theorem fusionFrame_bounds_of_globalFrame (hv : ∀ i, 0 < v i) (hA : 0 < A) (hAB : A ≤ B)
    (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) A B) (hg : IsHilbertFrame 𝕜 (globalFrame V v φ) A_g B_g) :
    IsFusionFrameWithBounds V v (A_g / B) (B_g / A) :=
  isFusionFrameWithBounds_of_isHilbertFrame_globalFrame hv hA hAB hφ hg

section Reconstruction

variable [CompleteSpace H]

/-- Unconditional centralized reconstruction of `f : H` over `Σ i, J i` via `globalFrame V v φ`. -/
theorem hasSum_centralized_reconstruction (h : IsFusionFrameSystem V v φ) (f : H) :
    HasSum (fun p : Σ i, J i ↦ ⟪globalFrame V v φ p, f⟫_𝕜 •
      Ring.inverse (frameOperatorCLM 𝕜 (globalFrame V v φ)) (globalFrame V v φ p)) f :=
  hasSum_frame_reconstruction_right h.exists_isHilbertFrame_globalFrame f

/-- Iterated outer `HasSum` form of centralized reconstruction over `i : ι` and `j : J i`. -/
theorem hasSum_centralized_reconstruction_outer (h : IsFusionFrameSystem V v φ) (f : H) :
    HasSum (fun i : ι ↦ ∑' j : J i, ⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜 •
      Ring.inverse (frameOperatorCLM 𝕜 (globalFrame V v φ)) (globalFrame V v φ ⟨i, j⟩)) f := by
  have hs := hasSum_centralized_reconstruction h f
  exact hs.sigma fun i ↦ (hs.summable.comp_injective sigma_mk_injective).hasSum

/-- Iterated `tsum` equation for centralized reconstruction in a fusion frame system. -/
theorem tsum_centralized_reconstruction (h : IsFusionFrameSystem V v φ) (f : H) :
    (∑' i : ι, ∑' j : J i, ⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜 •
      Ring.inverse (frameOperatorCLM 𝕜 (globalFrame V v φ)) (globalFrame V v φ ⟨i, j⟩)) = f :=
  (hasSum_centralized_reconstruction_outer h f).tsum_eq

/-- Local reconstruction step of distributed reconstruction in a fusion frame system: for each
subspace index `i : ι`, summing `⟪v_i φ_{ij}, f⟫_𝕜 • S_V⁻¹ (S_{φ^{(i)}}⁻¹ (v_i φ_{ij}))` over
`j : J i` converges unconditionally to `v_i^2 • S_V⁻¹ (π_{V_i} f)`. -/
theorem hasSum_distributed_reconstruction_local (h : IsFusionFrameSystem V v φ) (f : H) (i : ι) :
    HasSum (fun j : J i ↦ ⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜 • Ring.inverse (fusionFrameCLM V v)
      ((Ring.inverse (frameOperatorCLM 𝕜 (φ i)) ((v i : 𝕜) • φ i j) : V i) : H))
      (((v i ^ 2 : ℝ) : 𝕜) • Ring.inverse (fusionFrameCLM V v) ((V i).starProjection f)) := by
  let g : V i := (V i).orthogonalProjectionOnto f
  have hloc := hasSum_frame_reconstruction_right (h.exists_localFrame_bounds i) g
  let L : V i →L[𝕜] H :=
    ((v i ^ 2 : ℝ) : 𝕜) • (Ring.inverse (fusionFrameCLM V v)).comp (V i).subtypeL
  have hs := L.hasSum hloc
  have hLg : L g =
      ((v i ^ 2 : ℝ) : 𝕜) • Ring.inverse (fusionFrameCLM V v) ((V i).starProjection f) := by
    simp [L, g, Submodule.coe_orthogonalProjectionOnto_apply]
  have hterm : (fun j : J i ↦ L (⟪φ i j, g⟫_𝕜 •
      Ring.inverse (frameOperatorCLM 𝕜 (φ i)) (φ i j))) =
      fun j : J i ↦ ⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜 • Ring.inverse (fusionFrameCLM V v)
        ((Ring.inverse (frameOperatorCLM 𝕜 (φ i)) ((v i : 𝕜) • φ i j) : V i) : H) := by
    funext j
    simp only [L, g, smul_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      map_smul, Submodule.coe_smul_of_tower, inner_globalFrame_eq, smul_smul, sq,
      RCLike.ofReal_mul]
    congr 1; ring
  rwa [hLg, hterm] at hs

/-- Outer fusion step of distributed reconstruction in a fusion frame system: summing the local
reconstructions over `i : ι` converges unconditionally to `f`. -/
theorem hasSum_distributed_reconstruction_outer (h : IsFusionFrameSystem V v φ) (f : H) :
    HasSum (fun i : ι ↦ ∑' j : J i, ⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜 •
      Ring.inverse (fusionFrameCLM V v)
        ((Ring.inverse (frameOperatorCLM 𝕜 (φ i)) ((v i : 𝕜) • φ i j) : V i) : H)) f :=
  (hasSum_fusionFrame_reconstruction_right h.isFusionFrame f).congr_fun fun i ↦
    (hasSum_distributed_reconstruction_local h f i).tsum_eq

/-- Iterated `tsum` equation for distributed reconstruction in a fusion frame system. -/
theorem tsum_distributed_reconstruction (h : IsFusionFrameSystem V v φ) (f : H) :
    (∑' i : ι, ∑' j : J i, ⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜 •
      Ring.inverse (fusionFrameCLM V v)
        ((Ring.inverse (frameOperatorCLM 𝕜 (φ i)) ((v i : 𝕜) • φ i j) : V i) : H)) = f :=
  (hasSum_distributed_reconstruction_outer h f).tsum_eq

end Reconstruction

end LocalToGlobalAndReconstruction

end Papers.arxiv_2303_15129

end
