module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Fakhr-dine Nhari, Abdeslam
   Touri, "Continuous generalized atomic subspaces for operators in Hilbert spaces",
   arXiv:2306.03108, https://arxiv.org/abs/2306.03108v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03108.WeakIntegrals
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.Count
import PaperLib.Analysis.InnerProductSpace.DouglasFactorization

/-!
# Pair Frame Operators and Direct Sums of Continuous $g$-Fusion Frames

This module formalizes Section 4 of Mohamed Rossafi, Fakhr-dine Nhari, and Abdeslam Touri,
*"Continuous generalized atomic subspaces for operators in Hilbert spaces"* (`arXiv:2306.03108v2`)
under standard Lean axioms, together with a non-degenerate infinite-dimensional witness on
`ℓ²(ℕ, ℂ)` over `(ℕ, Measure.count)`.

## Main declarations

- Pair frame operators and Theorem 13 (`Papers.arxiv_2306_03108`):
  `gFusionPairFrameCLM`, `gFusionPairFrameCLM_def`, `gFusionPairFrameCLM_apply`,
  `inner_gFusionPairFrameCLM_left`, `inner_gFusionPairFrameCLM_eq_integral`,
  `hasWeakIntegral_gFusionPairFrameCLM`, `adjoint_gFusionPairFrameCLM`,
  `opNorm_gFusionPairFrameCLM_le`, `norm_gFusionPairFrameCLM_apply_le`,
  `norm_adjoint_gFusionPairFrameCLM_apply_le`.
- Bounded-belowness, continuous resolution of the identity, and perturbation criteria
  (`Papers.arxiv_2306_03108`):
  `pairFrameCLM_bounded_below_tfae`,
  `isContinuousGFusionFrameWithBounds_of_pair_bounded_below`,
  `isContinuousGFusionFrame_of_pair_bounded_below`,
  `isContinuousGFusionFrame_of_pair_perturbation`,
  `isContinuousGFusionFrame_both_of_pair_contraction`.
- Hilbert direct sums and canonical dual/Parseval pushforwards (`Papers.arxiv_2306_03108`):
  `closedSubmoduleProd`, `closedSubmoduleProd_def`, `mem_closedSubmoduleProd_iff`,
  `starProjection_closedSubmoduleProd`, `prodFiberSeq`, `prodFiberSeq_def`,
  `prodFiberSeq_apply`, `isMeasurableFiberSeq_prodFiberSeq`,
  `isMeasurableGFusionFamily_prod`, `isContinuousGFusionFrameWithBounds_prod`,
  `isContinuousGFusionFrame_prod`, `gFusionFrameCLM_prod_eq_blockOp`,
  `isParsevalContinuousGFusionFrame_prod_invSqrt`,
  `isContinuousGFusionFrameWithBounds_prod_ringInverse`,
  `isContinuousGFusionFrame_prod_ringInverse`, `gFusionFrameCLM_prod_ringInverse_eq`.
- Infinite-dimensional witness (`Papers.arxiv_2306_03108`):
  `lpCoordSubspace`, `lpCoordOp`, `lpCoordWitness_jointly_satisfies_section4`.

## Source correspondence

From `RMOH.tex` (Section 4, lines 447–660):

- Definition 5 (lines 449–455): `gFusionPairFrameCLM`, `gFusionPairFrameCLM_def`,
  `gFusionPairFrameCLM_apply`, `inner_gFusionPairFrameCLM_left`,
  `inner_gFusionPairFrameCLM_eq_integral`, `hasWeakIntegral_gFusionPairFrameCLM`.
- Theorem 13 (lines 456–481): `adjoint_gFusionPairFrameCLM`, `opNorm_gFusionPairFrameCLM_le`,
  `norm_gFusionPairFrameCLM_apply_le`, `norm_adjoint_gFusionPairFrameCLM_apply_le`.
- Theorem 14 (lines 482–524): `pairFrameCLM_bounded_below_tfae`,
  `isContinuousGFusionFrameWithBounds_of_pair_bounded_below`,
  `isContinuousGFusionFrame_of_pair_bounded_below`.
- Theorem 15 (lines 525–546): `isContinuousGFusionFrame_of_pair_perturbation`.
- Theorem 16 (lines 547–572): `isContinuousGFusionFrame_both_of_pair_contraction`.
- Definition 6 (lines 574–591): `closedSubmoduleProd`, `starProjection_closedSubmoduleProd`,
  `prodFiberSeq`, `isMeasurableFiberSeq_prodFiberSeq`.
- Theorem 17 (lines 593–610): `isContinuousGFusionFrameWithBounds_prod`,
  `isContinuousGFusionFrame_prod`, `gFusionFrameCLM_prod_eq_blockOp`.
- Theorem 18 (lines 611–629): `isParsevalContinuousGFusionFrame_prod_invSqrt`.
- Theorem 19 (lines 630–660): `isContinuousGFusionFrameWithBounds_prod_ringInverse`,
  `isContinuousGFusionFrame_prod_ringInverse`, `gFusionFrameCLM_prod_ringInverse_eq`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2306_03108

/-! ### Section 4A: Pair frame operators and Theorem 13 -/

section PairFrameOperator

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)]
  [∀ w, InnerProductSpace 𝕜 (U_w w)] [∀ w, CompleteSpace (U_w w)]
  {e : ℕ → ∀ w : Θ, U_w w}

/-- **Frame operator for a pair of continuous $g$-fusion Bessel families** `(F, χ, v)` and
`(G, ξ, s)`: `S_{ξχ} := T_ξ ∘L T_χ^* : U →L[𝕜] U`. -/
@[expose] noncomputable def gFusionPairFrameCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ)
    (G : Θ → ClosedSubmodule 𝕜 U) (ξ : ∀ w : Θ, U →L[𝕜] U_w w) (s : Θ → ℝ) : U →L[𝕜] U :=
  gFusionSynthesisCLM he μ G ξ s ∘L gFusionAnalysisCLM he μ F χ v

theorem gFusionPairFrameCLM_def (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ)
    (G : Θ → ClosedSubmodule 𝕜 U) (ξ : ∀ w : Θ, U →L[𝕜] U_w w) (s : Θ → ℝ) :
    gFusionPairFrameCLM he μ F χ v G ξ s =
      gFusionSynthesisCLM he μ G ξ s ∘L gFusionAnalysisCLM he μ F χ v := rfl

@[simp, grind =]
theorem gFusionPairFrameCLM_apply (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ)
    (G : Θ → ClosedSubmodule 𝕜 U) (ξ : ∀ w : Θ, U →L[𝕜] U_w w) (s : Θ → ℝ) (f : U) :
    gFusionPairFrameCLM he μ F χ v G ξ s f =
      gFusionSynthesisCLM he μ G ξ s (gFusionAnalysisCLM he μ F χ v f) := rfl

/-- Adjoint relation `⟪S_{ξχ} f, g⟫_𝕜 = ⟪T_χ^* f, T_ξ^* g⟫_𝕜`. -/
theorem inner_gFusionPairFrameCLM_left (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ)
    (G : Θ → ClosedSubmodule 𝕜 U) (ξ : ∀ w : Θ, U →L[𝕜] U_w w) (s : Θ → ℝ) (f g : U) :
    ⟪gFusionPairFrameCLM he μ F χ v G ξ s f, g⟫_𝕜 =
      ⟪gFusionAnalysisCLM he μ F χ v f, gFusionAnalysisCLM he μ G ξ s g⟫_𝕜 := by
  rw [gFusionPairFrameCLM_apply, gFusionSynthesisCLM_def,
    InnerProductSpace.inner_contGSynthesisCLM_left]; rfl

/-- **Theorem 13 (Adjoint symmetry)**: `(S_{ξχ})^* = S_{χξ}`. -/
@[simp]
theorem adjoint_gFusionPairFrameCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ)
    (G : Θ → ClosedSubmodule 𝕜 U) (ξ : ∀ w : Θ, U →L[𝕜] U_w w) (s : Θ → ℝ) :
    (gFusionPairFrameCLM he μ F χ v G ξ s).adjoint = gFusionPairFrameCLM he μ G ξ s F χ v := by
  rw [gFusionPairFrameCLM_def, ContinuousLinearMap.adjoint_comp,
    adjoint_gFusionSynthesisCLM, adjoint_gFusionAnalysisCLM, gFusionPairFrameCLM_def]

variable {μ : Measure Θ} {F : Θ → ClosedSubmodule 𝕜 U} {χ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ}
  {G : Θ → ClosedSubmodule 𝕜 U} {ξ : ∀ w : Θ, U →L[𝕜] U_w w} {s : Θ → ℝ}

/-- Sesquilinear integral representation of `gFusionPairFrameCLM`:
`⟪S_{ξχ} f, g⟫_𝕜 = ∫ w, (v w * s w : 𝕜) * ⟪π_{G(w)} (ξ_w^* (χ_w (π_{F(w)} f))), g⟫_𝕜 ∂μ`. -/
theorem inner_gFusionPairFrameCLM_eq_integral (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hχ : IsContinuousGFusionBessel e μ F χ v) (hξ : IsContinuousGFusionBessel e μ G ξ s)
    (f g : U) :
    ⟪gFusionPairFrameCLM he μ F χ v G ξ s f, g⟫_𝕜 =
      ∫ w, (v w * s w : 𝕜) *
        ⟪(G w : Submodule 𝕜 U).starProjection
          ((ξ w).adjoint (χ w ((F w : Submodule 𝕜 U).starProjection f))), g⟫_𝕜 ∂μ := by
  rw [inner_gFusionPairFrameCLM_left, inner_gFusionAnalysisCLM_apply he hχ hξ f g]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc, ← RCLike.ofReal_mul,
    ← (ξ w).adjoint_inner_left, ← Submodule.inner_starProjection_left_eq_right]

/-- Weak-integral representation of `gFusionPairFrameCLM`. -/
theorem hasWeakIntegral_gFusionPairFrameCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hχ : IsContinuousGFusionBessel e μ F χ v) (hξ : IsContinuousGFusionBessel e μ G ξ s)
    (f : U) :
    HasWeakIntegral 𝕜 μ
      (fun w ↦ (v w * s w : 𝕜) •
        (G w : Submodule 𝕜 U).starProjection
          ((ξ w).adjoint (χ w ((F w : Submodule 𝕜 U).starProjection f))))
      (gFusionPairFrameCLM he μ F χ v G ξ s f) := by
  have h := hasWeakIntegral_gFusionSynthesisCLM_mk he hξ
    (fun w ↦ (v w : 𝕜) • χ w ((F w : Submodule 𝕜 U).starProjection f))
    (hχ.isMeasurableGFusionFamily.2.isSquareIntegrableFiberSection_apply
      hχ.isContinuousGBessel f)
  rw [← gFusionAnalysisCLM_apply he hχ f, ← gFusionPairFrameCLM_apply] at h
  refine h.congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp only [map_smul, smul_smul, mul_comm (s w : 𝕜) (v w : 𝕜)]

/-- **Theorem 13 (Operator norm bound)**: `‖S_{ξχ}‖ ≤ √(D₁ * D₂)`. -/
theorem opNorm_gFusionPairFrameCLM_le (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {D₁ D₂ : ℝ} (hχ : IsContinuousGFusionBesselWithBound e μ F χ v D₁)
    (hξ : IsContinuousGFusionBesselWithBound e μ G ξ s D₂) :
    ‖gFusionPairFrameCLM he μ F χ v G ξ s‖ ≤ Real.sqrt (D₁ * D₂) := by
  rw [gFusionPairFrameCLM_def, mul_comm D₁ D₂, Real.sqrt_mul hξ.nonneg]
  exact (opNorm_comp_le _ _).trans
    (mul_le_mul (opNorm_gFusionSynthesisCLM_le he hξ) (opNorm_gFusionAnalysisCLM_le he hχ)
      (norm_nonneg _) (Real.sqrt_nonneg D₂))

/-- **Theorem 13 (Pointwise norm bound)**:
`‖S_{ξχ} f‖ ≤ √D₂ * √(∫ w, (v w) ^ 2 * ‖χ w (π_{F(w)} f)‖ ^ 2 ∂μ)`. -/
theorem norm_gFusionPairFrameCLM_apply_le (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {D₂ : ℝ} (hχ : IsContinuousGFusionBessel e μ F χ v)
    (hξ : IsContinuousGFusionBesselWithBound e μ G ξ s D₂) (f : U) :
    ‖gFusionPairFrameCLM he μ F χ v G ξ s f‖ ≤
      Real.sqrt D₂ *
        Real.sqrt (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) := by
  have han : ‖gFusionAnalysisCLM he μ F χ v f‖ =
      Real.sqrt (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_gFusionAnalysisCLM_apply_sq he hχ f]
  calc ‖gFusionPairFrameCLM he μ F χ v G ξ s f‖
      = ‖gFusionSynthesisCLM he μ G ξ s (gFusionAnalysisCLM he μ F χ v f)‖ := rfl
    _ ≤ ‖gFusionSynthesisCLM he μ G ξ s‖ * ‖gFusionAnalysisCLM he μ F χ v f‖ :=
        (gFusionSynthesisCLM he μ G ξ s).le_opNorm _
    _ ≤ Real.sqrt D₂ *
          Real.sqrt (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) := by
        rw [han]
        exact mul_le_mul_of_nonneg_right (opNorm_gFusionSynthesisCLM_le he hξ)
          (Real.sqrt_nonneg _)

/-- **Theorem 13 (Adjoint pointwise norm bound)**:
`‖S_{ξχ}^* g‖ ≤ √D₁ * √(∫ w, (s w) ^ 2 * ‖ξ w (π_{G(w)} g)‖ ^ 2 ∂μ)`. -/
theorem norm_adjoint_gFusionPairFrameCLM_apply_le (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {D₁ : ℝ} (hχ : IsContinuousGFusionBesselWithBound e μ F χ v D₁)
    (hξ : IsContinuousGFusionBessel e μ G ξ s) (g : U) :
    ‖(gFusionPairFrameCLM he μ F χ v G ξ s).adjoint g‖ ≤
      Real.sqrt D₁ *
        Real.sqrt (∫ w, (s w) ^ 2 * ‖ξ w ((G w : Submodule 𝕜 U).starProjection g)‖ ^ 2 ∂μ) := by
  rw [adjoint_gFusionPairFrameCLM]
  exact norm_gFusionPairFrameCLM_apply_le he hξ hχ g

end PairFrameOperator

/-! ### Section 4B: Theorems 14, 15, and 16 -/

section PairFrameCriteria

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)]
  [∀ w, InnerProductSpace 𝕜 (U_w w)] [∀ w, CompleteSpace (U_w w)]
  {e : ℕ → ∀ w : Θ, U_w w} {μ : Measure Θ} {F : Θ → ClosedSubmodule 𝕜 U}
  {χ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ} {G : Θ → ClosedSubmodule 𝕜 U}
  {ξ : ∀ w : Θ, U →L[𝕜] U_w w} {s : Θ → ℝ}

/-- **Theorem 14 (Equivalence of bounded-belowness and continuous resolution of the identity)**:
For two continuous $g$-fusion Bessel families `(F, χ, v)` and `(G, ξ, s)`, `S_{ξχ}` is bounded
below if and only if there exists `K : U →L[𝕜] U` such that
`w ↦ (v w * s w : 𝕜) • (K ∘L π_{G(w)} ∘L ξ_w^* ∘L χ_w ∘L π_{F(w)})` is a continuous resolution of
the identity on `U`. -/
theorem pairFrameCLM_bounded_below_tfae (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {D₁ D₂ : ℝ} (hχ : IsContinuousGFusionBesselWithBound e μ F χ v D₁)
    (hξ : IsContinuousGFusionBesselWithBound e μ G ξ s D₂) :
    [∃ M > (0 : ℝ), ∀ f : U, M * ‖f‖ ≤ ‖gFusionPairFrameCLM he μ F χ v G ξ s f‖,
      ∃ K : U →L[𝕜] U, IsContinuousResolutionOfIdentity μ
        (fun w ↦ (v w * s w : 𝕜) •
          (K ∘L (G w : Submodule 𝕜 U).starProjection ∘L (ξ w).adjoint ∘L
            (χ w) ∘L (F w : Submodule 𝕜 U).starProjection))].TFAE := by
  let S := gFusionPairFrameCLM he μ F χ v G ξ s
  have hweak : ∀ f : U, HasWeakIntegral 𝕜 μ
      (fun w ↦ (v w * s w : 𝕜) •
        (G w : Submodule 𝕜 U).starProjection
          ((ξ w).adjoint (χ w ((F w : Submodule 𝕜 U).starProjection f)))) (S f) :=
    hasWeakIntegral_gFusionPairFrameCLM he hχ.isContinuousGFusionBessel
      hξ.isContinuousGFusionBessel
  tfae_have 1 → 2 := by
    rintro ⟨M, hM, hlow⟩
    have hnorm_le : ∀ f : U,
        ‖(1 : U →L[𝕜] U).adjoint f‖ ≤ M⁻¹ * ‖S.adjoint.adjoint f‖ := fun f ↦ by
      rw [adjoint_one, adjoint_adjoint, one_apply_eq_self]
      exact (le_inv_mul_iff₀ hM).mpr (hlow f)
    obtain ⟨L, hSL, -⟩ :=
      ((ContinuousLinearMap.douglas_range_le_tfae (1 : U →L[𝕜] U) S.adjoint
        (inv_nonneg.mpr hM.le)).out 1 3).mp hnorm_le
    have hLS : L.adjoint ∘L S = 1 := by
      simpa only [adjoint_comp, adjoint_adjoint, adjoint_one] using congrArg adjoint hSL
    refine ⟨L.adjoint, fun f ↦ ?_⟩
    have hmap := (hweak f).map_clm L.adjoint
    have hLSf : L.adjoint (S f) = f := by
      simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hLS f
    rw [hLSf] at hmap
    refine hmap.congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [smul_apply, comp_apply, map_smul]
  tfae_have 2 → 1 := by
    rintro ⟨K, hres⟩
    have hKS : K ∘L S = 1 := by
      ext f
      have h1 : HasWeakIntegral 𝕜 μ
          (fun w ↦ K ((v w * s w : 𝕜) •
            (G w : Submodule 𝕜 U).starProjection
              ((ξ w).adjoint (χ w ((F w : Submodule 𝕜 U).starProjection f))))) (K (S f)) :=
        (hweak f).map_clm K
      have h2 : HasWeakIntegral 𝕜 μ
          (fun w ↦ K ((v w * s w : 𝕜) •
            (G w : Submodule 𝕜 U).starProjection
              ((ξ w).adjoint (χ w ((F w : Submodule 𝕜 U).starProjection f))))) f := by
        refine (hres f).congr_ae (Eventually.of_forall fun w ↦ ?_)
        simp only [smul_apply, comp_apply, map_smul]
      exact h1.unique h2
    have hSK : S.adjoint ∘L K.adjoint = 1 := by
      simpa only [adjoint_comp, adjoint_one] using congrArg adjoint hKS
    have hex : ∃ D : U →L[𝕜] U, S.adjoint ∘L D = 1 ∧ ‖D‖ ≤ ‖K.adjoint‖ :=
      ⟨K.adjoint, hSK, le_rfl⟩
    have hnorm_le :=
      ((ContinuousLinearMap.douglas_range_le_tfae (1 : U →L[𝕜] U) S.adjoint
        (norm_nonneg K.adjoint)).out 3 1).mp hex
    let M : ℝ := (‖K.adjoint‖ + 1)⁻¹
    refine ⟨M, inv_pos.mpr (by positivity), fun f ↦ ?_⟩
    have hf := hnorm_le f
    rw [adjoint_one, adjoint_adjoint, one_apply_eq_self] at hf
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  tfae_finish

/-- **Theorem 14 (Explicit frame bounds)**: if `S_{ξχ}` is bounded below by `M > 0` and
`M ^ 2 / D₂ ≤ D₁` with `0 < D₂`, then `(F, χ, v)` is a continuous $g$-fusion frame with bounds
`(M ^ 2 / D₂, D₁)`. -/
theorem isContinuousGFusionFrameWithBounds_of_pair_bounded_below
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {D₁ D₂ M : ℝ} (hχ : IsContinuousGFusionBesselWithBound e μ F χ v D₁)
    (hξ : IsContinuousGFusionBesselWithBound e μ G ξ s D₂)
    (hD₂ : 0 < D₂) (hM : 0 < M) (hMD : M ^ 2 / D₂ ≤ D₁)
    (hlow : ∀ f : U, M * ‖f‖ ≤ ‖gFusionPairFrameCLM he μ F χ v G ξ s f‖) :
    IsContinuousGFusionFrameWithBounds e μ F χ v (M ^ 2 / D₂) D₁ := by
  rw [isContinuousGFusionFrameWithBounds_iff_integral]
  refine ⟨hχ.1, div_pos (sq_pos_of_pos hM) hD₂, hMD,
    fun f ↦ ⟨hχ.integrable f, ?_, hχ.integral_le f⟩⟩
  set I : ℝ := ∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun w ↦ by positivity
  have h1 : M * ‖f‖ ≤ Real.sqrt D₂ * Real.sqrt I :=
    (hlow f).trans (norm_gFusionPairFrameCLM_apply_le he hχ.isContinuousGFusionBessel hξ f)
  have h2 : (M * ‖f‖) ^ 2 ≤ (Real.sqrt D₂ * Real.sqrt I) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hD₂.le, Real.sq_sqrt hI0] at h2
  exact (div_mul_eq_mul_div (M ^ 2) D₂ (‖f‖ ^ 2)).le.trans ((div_le_iff₀' hD₂).mpr h2)

/-- **Theorem 14 (Second part)**: if either equivalent condition holds (i.e. `S_{ξχ}` is bounded
below), then `(F, χ, v)` is a continuous $g$-fusion frame for `U`. -/
theorem isContinuousGFusionFrame_of_pair_bounded_below
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {D₁ D₂ : ℝ} (hχ : IsContinuousGFusionBesselWithBound e μ F χ v D₁)
    (hξ : IsContinuousGFusionBesselWithBound e μ G ξ s D₂)
    (hbdd : ∃ M > (0 : ℝ), ∀ f : U, M * ‖f‖ ≤ ‖gFusionPairFrameCLM he μ F χ v G ξ s f‖) :
    IsContinuousGFusionFrame e μ F χ v := by
  by_cases hU : Nontrivial U
  · obtain ⟨M, hM, hlow⟩ := hbdd
    obtain ⟨f₀, hf₀⟩ := exists_ne (0 : U)
    have hf₀_pos : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀
    set I₀ : ℝ := ∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f₀)‖ ^ 2 ∂μ
    have hI₀0 : 0 ≤ I₀ := integral_nonneg fun w ↦ by positivity
    have hD₂ : 0 < D₂ := by
      by_contra! hle
      have hsqrt : Real.sqrt D₂ = 0 := Real.sqrt_eq_zero_of_nonpos hle
      have h1 := (hlow f₀).trans
        (norm_gFusionPairFrameCLM_apply_le he hχ.isContinuousGFusionBessel hξ f₀)
      rw [hsqrt, zero_mul] at h1
      linarith [mul_pos hM hf₀_pos]
    have hsq : M ^ 2 * ‖f₀‖ ^ 2 ≤ D₂ * I₀ := by
      have h1 := (hlow f₀).trans
        (norm_gFusionPairFrameCLM_apply_le he hχ.isContinuousGFusionBessel hξ f₀)
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rwa [mul_pow, mul_pow, Real.sq_sqrt hD₂.le, Real.sq_sqrt hI₀0] at h2
    have hMD : M ^ 2 / D₂ ≤ D₁ := by
      have h3 : (M ^ 2 / D₂) * ‖f₀‖ ^ 2 ≤ D₁ * ‖f₀‖ ^ 2 :=
        ((div_mul_eq_mul_div (M ^ 2) D₂ (‖f₀‖ ^ 2)).le.trans ((div_le_iff₀' hD₂).mpr hsq)).trans
          (hχ.integral_le f₀)
      exact le_of_mul_le_mul_right h3 (sq_pos_of_pos hf₀_pos)
    exact (isContinuousGFusionFrameWithBounds_of_pair_bounded_below he hχ hξ hD₂ hM hMD
      hlow).isContinuousGFusionFrame
  · rw [not_nontrivial_iff_subsingleton] at hU
    refine ⟨1, max D₁ 1, ?_⟩
    rw [isContinuousGFusionFrameWithBounds_iff_integral]
    refine ⟨hχ.1, zero_lt_one, le_max_right _ _, fun f ↦ ?_⟩
    have hf0 : f = 0 := Subsingleton.elim f 0
    subst hf0
    simp

/-- **Theorem 15**: if `λ₁ < 1`, `-1 < λ₂`, and
`‖f - S_{ξχ} f‖ ≤ λ₁ * ‖f‖ + λ₂ * ‖S_{ξχ} f‖` for all `f : U`, then `(F, χ, v)` is a continuous
$g$-fusion frame for `U`. -/
theorem isContinuousGFusionFrame_of_pair_perturbation
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {D₁ D₂ «λ₁» «λ₂» : ℝ} (hχ : IsContinuousGFusionBesselWithBound e μ F χ v D₁)
    (hξ : IsContinuousGFusionBesselWithBound e μ G ξ s D₂)
    (h₁ : «λ₁» < 1) (h₂ : -1 < «λ₂»)
    (hineq : ∀ f : U, ‖f - gFusionPairFrameCLM he μ F χ v G ξ s f‖ ≤
      «λ₁» * ‖f‖ + «λ₂» * ‖gFusionPairFrameCLM he μ F χ v G ξ s f‖) :
    IsContinuousGFusionFrame e μ F χ v := by
  have hden : 0 < 1 + «λ₂» := by linarith
  have hnum : 0 < 1 - «λ₁» := by linarith
  refine isContinuousGFusionFrame_of_pair_bounded_below he hχ hξ
    ⟨(1 - «λ₁») / (1 + «λ₂»), div_pos hnum hden, fun f ↦ ?_⟩
  have htri : ‖f‖ - ‖gFusionPairFrameCLM he μ F χ v G ξ s f‖ ≤
      ‖f - gFusionPairFrameCLM he μ F χ v G ξ s f‖ := norm_sub_norm_le _ _
  have hlin : (1 - «λ₁») * ‖f‖ ≤ (1 + «λ₂») * ‖gFusionPairFrameCLM he μ F χ v G ξ s f‖ := by
    linarith [hineq f]
  exact (div_mul_eq_mul_div (1 - «λ₁») (1 + «λ₂») ‖f‖).le.trans ((div_le_iff₀' hden).mpr hlin)

/-- **Theorem 16**: if `0 ≤ lam < 1` and `‖f - S_{ξχ} f‖ ≤ lam * ‖f‖` for all `f : U`, then both
`(F, χ, v)` and `(G, ξ, s)` are continuous $g$-fusion frames for `U`. -/
theorem isContinuousGFusionFrame_both_of_pair_contraction
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {D₁ D₂ lam : ℝ} (hχ : IsContinuousGFusionBesselWithBound e μ F χ v D₁)
    (hξ : IsContinuousGFusionBesselWithBound e μ G ξ s D₂)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hineq : ∀ f : U, ‖f - gFusionPairFrameCLM he μ F χ v G ξ s f‖ ≤ lam * ‖f‖) :
    IsContinuousGFusionFrame e μ F χ v ∧ IsContinuousGFusionFrame e μ G ξ s := by
  refine ⟨isContinuousGFusionFrame_of_pair_perturbation («λ₂» := 0) he hχ hξ hlam1 (by norm_num)
    fun f ↦ ?_, ?_⟩
  · simpa only [zero_mul, add_zero] using hineq f
  · set S := gFusionPairFrameCLM he μ F χ v G ξ s
    have hnorm_sub : ‖(1 : U →L[𝕜] U) - S‖ ≤ lam :=
      opNorm_le_bound _ hlam0 fun f ↦ by
        simpa only [sub_apply, one_apply_eq_self] using hineq f
    have hadj_eq : ((1 : U →L[𝕜] U) - S).adjoint =
        (1 : U →L[𝕜] U) - gFusionPairFrameCLM he μ G ξ s F χ v := by
      rw [map_sub, adjoint_one, adjoint_gFusionPairFrameCLM]
    have hnorm_adj : ‖(1 : U →L[𝕜] U) - gFusionPairFrameCLM he μ G ξ s F χ v‖ ≤ lam := by
      rw [← hadj_eq, LinearIsometryEquiv.norm_map]
      exact hnorm_sub
    refine isContinuousGFusionFrame_of_pair_perturbation («λ₂» := 0) he hξ hχ hlam1 (by norm_num)
      fun f ↦ ?_
    simp only [zero_mul, add_zero]
    have hf : f - gFusionPairFrameCLM he μ G ξ s F χ v f =
        ((1 : U →L[𝕜] U) - gFusionPairFrameCLM he μ G ξ s F χ v) f := rfl
    rw [hf]
    exact (((1 : U →L[𝕜] U) - gFusionPairFrameCLM he μ G ξ s F χ v).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hnorm_adj (norm_nonneg f))

end PairFrameCriteria

/-! ### Section 4C: Direct sums and Theorems 17, 18, and 19 -/

section DirectSum

variable {𝕜 U X Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]

/-- **Direct sum of closed subspaces** `V ⊕ W` inside the Hilbert direct sum `WithLp 2 (U × X)`. -/
@[expose] def closedSubmoduleProd (V : ClosedSubmodule 𝕜 U) (W : ClosedSubmodule 𝕜 X) :
    ClosedSubmodule 𝕜 (WithLp 2 (U × X)) where
  toSubmodule :=
    { carrier := {p : WithLp 2 (U × X) | p.fst ∈ V ∧ p.snd ∈ W}
      add_mem' := fun hp hq ↦ ⟨V.add_mem hp.1 hq.1, W.add_mem hp.2 hq.2⟩
      zero_mem' := ⟨V.zero_mem, W.zero_mem⟩
      smul_mem' := fun c _ hp ↦ ⟨V.smul_mem c hp.1, W.smul_mem c hp.2⟩ }
  isClosed' :=
    (V.isClosed.preimage (WithLp.fstL 2 𝕜 U X).continuous).inter
      (W.isClosed.preimage (WithLp.sndL 2 𝕜 U X).continuous)

theorem closedSubmoduleProd_def (V : ClosedSubmodule 𝕜 U) (W : ClosedSubmodule 𝕜 X) :
    closedSubmoduleProd V W =
      ⟨{ carrier := {p : WithLp 2 (U × X) | p.fst ∈ V ∧ p.snd ∈ W}
         add_mem' := fun hp hq ↦ ⟨V.add_mem hp.1 hq.1, W.add_mem hp.2 hq.2⟩
         zero_mem' := ⟨V.zero_mem, W.zero_mem⟩
         smul_mem' := fun c _ hp ↦ ⟨V.smul_mem c hp.1, W.smul_mem c hp.2⟩ },
       (V.isClosed.preimage (WithLp.fstL 2 𝕜 U X).continuous).inter
         (W.isClosed.preimage (WithLp.sndL 2 𝕜 U X).continuous)⟩ := rfl

@[simp, grind =]
theorem mem_closedSubmoduleProd_iff {V : ClosedSubmodule 𝕜 U} {W : ClosedSubmodule 𝕜 X}
    {p : WithLp 2 (U × X)} :
    p ∈ closedSubmoduleProd V W ↔ p.fst ∈ V ∧ p.snd ∈ W := Iff.rfl

/-- The orthogonal projection onto `V ⊕ W` in `WithLp 2 (U × X)` is `π_V ⊕ π_W`. -/
theorem starProjection_closedSubmoduleProd [CompleteSpace U] [CompleteSpace X]
    (V : ClosedSubmodule 𝕜 U) (W : ClosedSubmodule 𝕜 X) :
    (closedSubmoduleProd V W : Submodule 𝕜 (WithLp 2 (U × X))).starProjection =
      ContinuousLinearMap.blockOp
        (V : Submodule 𝕜 U).starProjection 0 0 (W : Submodule 𝕜 X).starProjection := by
  ext p
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [ClosedSubmodule.mem_toSubmodule_iff, mem_closedSubmoduleProd_iff]
    simp only [blockOp_apply, zero_apply, add_zero, zero_add, WithLp.toLp_fst, WithLp.toLp_snd]
    exact ⟨Submodule.starProjection_apply_mem (V : Submodule 𝕜 U) p.fst,
      Submodule.starProjection_apply_mem (W : Submodule 𝕜 X) p.snd⟩
  · intro q hq
    rw [ClosedSubmodule.mem_toSubmodule_iff, mem_closedSubmoduleProd_iff] at hq
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_fst, WithLp.ofLp_snd, Prod.fst_sub, Prod.snd_sub,
      blockOp_apply, zero_apply, add_zero, zero_add]
    rw [Submodule.starProjection_inner_eq_zero p.fst q.fst hq.1,
      Submodule.starProjection_inner_eq_zero p.snd q.snd hq.2, add_zero]

/-- Fiberwise interleaved sequence on `WithLp 2 (U_w w × X_w w)` induced by `e₁` and `e₂`. -/
@[expose] def prodFiberSeq {Θ : Type*} {U_w X_w : Θ → Type*}
    [∀ w, NormedAddCommGroup (U_w w)] [∀ w, NormedAddCommGroup (X_w w)]
    (e₁ : ℕ → ∀ w : Θ, U_w w) (e₂ : ℕ → ∀ w : Θ, X_w w)
    (n : ℕ) (w : Θ) : WithLp 2 (U_w w × X_w w) :=
  InnerProductSpace.interleaveFiberSeq e₁ e₂ n w

theorem prodFiberSeq_def {Θ : Type*} {U_w X_w : Θ → Type*}
    [∀ w, NormedAddCommGroup (U_w w)] [∀ w, NormedAddCommGroup (X_w w)]
    (e₁ : ℕ → ∀ w : Θ, U_w w) (e₂ : ℕ → ∀ w : Θ, X_w w) :
    prodFiberSeq e₁ e₂ = InnerProductSpace.interleaveFiberSeq e₁ e₂ := rfl

@[simp, grind =]
theorem prodFiberSeq_apply {Θ : Type*} {U_w X_w : Θ → Type*}
    [∀ w, NormedAddCommGroup (U_w w)] [∀ w, NormedAddCommGroup (X_w w)]
    (e₁ : ℕ → ∀ w : Θ, U_w w) (e₂ : ℕ → ∀ w : Θ, X_w w) (n : ℕ) (w : Θ) :
    prodFiberSeq e₁ e₂ n w = InnerProductSpace.interleaveFiberSeq e₁ e₂ n w := rfl

/-- Interleaving two measurable fiber sequences produces a measurable fiber sequence on the
product bundle `WithLp 2 (U_w w × X_w w)`. -/
theorem isMeasurableFiberSeq_prodFiberSeq [MeasurableSpace Θ] {U_w X_w : Θ → Type*}
    [∀ w, NormedAddCommGroup (U_w w)] [∀ w, InnerProductSpace 𝕜 (U_w w)]
    [∀ w, NormedAddCommGroup (X_w w)] [∀ w, InnerProductSpace 𝕜 (X_w w)]
    {e₁ : ℕ → ∀ w : Θ, U_w w} {e₂ : ℕ → ∀ w : Θ, X_w w}
    (he₁ : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e₁)
    (he₂ : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e₂) :
    InnerProductSpace.IsMeasurableFiberSeq 𝕜 (prodFiberSeq e₁ e₂) :=
  he₁.prod he₂

section CompleteProd

variable [CompleteSpace U] [CompleteSpace X] [MeasurableSpace Θ]
  {U_w X_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)] [∀ w, InnerProductSpace 𝕜 (U_w w)]
  [∀ w, NormedAddCommGroup (X_w w)] [∀ w, InnerProductSpace 𝕜 (X_w w)]
  {e₁ : ℕ → ∀ w : Θ, U_w w} {e₂ : ℕ → ∀ w : Θ, X_w w}
  {μ : Measure Θ} {F : Θ → ClosedSubmodule 𝕜 U} {χ : ∀ w : Θ, U →L[𝕜] U_w w}
  {G : Θ → ClosedSubmodule 𝕜 X} {ξ : ∀ w : Θ, X →L[𝕜] X_w w} {v : Θ → ℝ}

omit [MeasurableSpace Θ] in
private lemma weightedProjFamily_prod_apply (w : Θ) (p : WithLp 2 (U × X)) :
    weightedProjFamily (fun w ↦ closedSubmoduleProd (F w) (G w))
      (fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)) v w p =
      WithLp.toLp 2 (weightedProjFamily F χ v w p.fst, weightedProjFamily G ξ v w p.snd) := by
  rw [weightedProjFamily_apply, starProjection_closedSubmoduleProd]
  apply WithLp.ofLp_injective 2
  exact Prod.ext (by simp) (by simp)

omit [MeasurableSpace Θ] in
private lemma norm_weightedProjFamily_prod_apply_sq (w : Θ) (p : WithLp 2 (U × X)) :
    (v w) ^ 2 *
      ‖ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)
        ((closedSubmoduleProd (F w) (G w) : Submodule 𝕜 (WithLp 2 (U × X))).starProjection
          p)‖ ^ 2 =
      (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection p.fst)‖ ^ 2 +
        (v w) ^ 2 * ‖ξ w ((G w : Submodule 𝕜 X).starProjection p.snd)‖ ^ 2 := by
  rw [← norm_weightedProjFamily_apply_sq (fun w ↦ closedSubmoduleProd (F w) (G w))
      (fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)) v w p,
    weightedProjFamily_prod_apply, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_weightedProjFamily_apply_sq]

/-- Direct sum of two measurable $g$-fusion families is measurable with respect to
`prodFiberSeq e₁ e₂`. -/
theorem isMeasurableGFusionFamily_prod
    (hF : IsMeasurableGFusionFamily e₁ μ F χ v)
    (hG : IsMeasurableGFusionFamily e₂ μ G ξ v) :
    IsMeasurableGFusionFamily (prodFiberSeq e₁ e₂) μ
      (fun w ↦ closedSubmoduleProd (F w) (G w))
      (fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)) v := by
  refine ⟨fun p ↦ ?_, ?_⟩
  · have heq :
        (fun w ↦ (closedSubmoduleProd (F w) (G w) : Submodule 𝕜 (WithLp 2 (U × X))).starProjection
          p) =
        fun w ↦
          WithLp.inlL 2 𝕜 U X ((F w : Submodule 𝕜 U).starProjection p.fst) +
            WithLp.inrL 2 𝕜 U X ((G w : Submodule 𝕜 X).starProjection p.snd) := by
      ext w
      rw [starProjection_closedSubmoduleProd]
      apply WithLp.ofLp_injective 2
      exact Prod.ext (by simp) (by simp)
    rw [heq]
    exact ((WithLp.inlL 2 𝕜 U X).continuous.comp_aestronglyMeasurable (hF.1 p.fst)).add
      ((WithLp.inrL 2 𝕜 U X).continuous.comp_aestronglyMeasurable (hG.1 p.snd))
  · intro p n
    simp only [weightedProjFamily_prod_apply]
    by_cases hn : n % 2 = 0
    · have hn' : n = 2 * (n / 2) := by omega
      have heq :
          (fun w ↦ ⟪prodFiberSeq e₁ e₂ n w,
            WithLp.toLp 2 (weightedProjFamily F χ v w p.fst,
              weightedProjFamily G ξ v w p.snd)⟫_𝕜) =
          fun w ↦ ⟪e₁ (n / 2) w, weightedProjFamily F χ v w p.fst⟫_𝕜 := by
        ext w
        rw [prodFiberSeq_apply, hn', InnerProductSpace.interleaveFiberSeq_even,
          WithLp.prod_inner_apply]
        simp
      rw [heq]
      exact hF.2 p.fst (n / 2)
    · have hn' : n = 2 * (n / 2) + 1 := by omega
      have heq :
          (fun w ↦ ⟪prodFiberSeq e₁ e₂ n w,
            WithLp.toLp 2 (weightedProjFamily F χ v w p.fst,
              weightedProjFamily G ξ v w p.snd)⟫_𝕜) =
          fun w ↦ ⟪e₂ (n / 2) w, weightedProjFamily G ξ v w p.snd⟫_𝕜 := by
        ext w
        conv_lhs => rw [prodFiberSeq_apply, hn', InnerProductSpace.interleaveFiberSeq_odd]
        rw [WithLp.prod_inner_apply]
        simp
      rw [heq]
      exact hG.2 p.snd (n / 2)

/-- **Theorem 17 (Frame bounds of direct sum)**: the direct sum of continuous $g$-fusion frames
with bounds `(A, B)` and `(C, D)` is a continuous $g$-fusion frame for `WithLp 2 (U × X)` with
bounds `(min A C, max B D)`. -/
theorem isContinuousGFusionFrameWithBounds_prod
    {A B C D : ℝ} (hF : IsContinuousGFusionFrameWithBounds e₁ μ F χ v A B)
    (hG : IsContinuousGFusionFrameWithBounds e₂ μ G ξ v C D) :
    IsContinuousGFusionFrameWithBounds (prodFiberSeq e₁ e₂) μ
      (fun w ↦ closedSubmoduleProd (F w) (G w))
      (fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)) v (min A C) (max B D) := by
  rw [isContinuousGFusionFrameWithBounds_iff_integral]
  refine ⟨isMeasurableGFusionFamily_prod hF.1 hG.1,
    lt_min hF.lower_pos hG.lower_pos,
    (min_le_left A C).trans (hF.le.trans (le_max_left B D)),
    fun p ↦ ?_⟩
  simp_rw [norm_weightedProjFamily_prod_apply_sq]
  have hint1 := hF.integrable p.fst
  have hint2 := hG.integrable p.snd
  refine ⟨hint1.add hint2, ?_, ?_⟩
  · rw [integral_add hint1 hint2, WithLp.prod_norm_sq_eq_of_L2]
    have hAC : min A C ≤ A ∧ min A C ≤ C := ⟨min_le_left A C, min_le_right A C⟩
    nlinarith [hF.lower_le p.fst, hG.lower_le p.snd, sq_nonneg ‖p.fst‖, sq_nonneg ‖p.snd‖]
  · rw [integral_add hint1 hint2, WithLp.prod_norm_sq_eq_of_L2]
    have hBD : B ≤ max B D ∧ D ≤ max B D := ⟨le_max_left B D, le_max_right B D⟩
    nlinarith [hF.le_upper p.fst, hG.le_upper p.snd, sq_nonneg ‖p.fst‖, sq_nonneg ‖p.snd‖]

/-- **Theorem 17 (Direct sum of continuous $g$-fusion frames)**. -/
theorem isContinuousGFusionFrame_prod
    (hF : IsContinuousGFusionFrame e₁ μ F χ v)
    (hG : IsContinuousGFusionFrame e₂ μ G ξ v) :
    IsContinuousGFusionFrame (prodFiberSeq e₁ e₂) μ
      (fun w ↦ closedSubmoduleProd (F w) (G w))
      (fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)) v := by
  obtain ⟨A, B, hAB⟩ := hF
  obtain ⟨C, D, hCD⟩ := hG
  exact (isContinuousGFusionFrameWithBounds_prod hAB hCD).isContinuousGFusionFrame

variable [∀ w, CompleteSpace (U_w w)] [∀ w, CompleteSpace (X_w w)]

/-- **Theorem 17 (Frame operator of direct sum)**: `S_{χ ⊕ ξ} = S_χ ⊕ S_ξ`. -/
theorem gFusionFrameCLM_prod_eq_blockOp
    (he₁ : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e₁)
    (he₂ : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e₂)
    (hF : IsContinuousGFusionBessel e₁ μ F χ v)
    (hG : IsContinuousGFusionBessel e₂ μ G ξ v) :
    gFusionFrameCLM (isMeasurableFiberSeq_prodFiberSeq he₁ he₂) μ
        (fun w ↦ closedSubmoduleProd (F w) (G w))
        (fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)) v =
      ContinuousLinearMap.blockOp
        (gFusionFrameCLM he₁ μ F χ v) 0 0 (gFusionFrameCLM he₂ μ G ξ v) := by
  obtain ⟨B₁, hB₁⟩ := hF
  obtain ⟨B₂, hB₂⟩ := hG
  have hbess_prod : IsContinuousGFusionBessel (prodFiberSeq e₁ e₂) μ
      (fun w ↦ closedSubmoduleProd (F w) (G w))
      (fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)) v := by
    refine ⟨max B₁ B₂, ?_⟩
    rw [isContinuousGFusionBesselWithBound_iff_integral]
    refine ⟨isMeasurableGFusionFamily_prod hB₁.1 hB₂.1, le_max_of_le_left hB₁.nonneg, fun p ↦ ?_⟩
    simp_rw [norm_weightedProjFamily_prod_apply_sq]
    refine ⟨(hB₁.integrable p.fst).add (hB₂.integrable p.snd), ?_⟩
    rw [integral_add (hB₁.integrable p.fst) (hB₂.integrable p.snd), WithLp.prod_norm_sq_eq_of_L2]
    have hmax : B₁ ≤ max B₁ B₂ ∧ B₂ ≤ max B₁ B₂ := ⟨le_max_left B₁ B₂, le_max_right B₁ B₂⟩
    nlinarith [hB₁.integral_le p.fst, hB₂.integral_le p.snd, sq_nonneg ‖p.fst‖, sq_nonneg ‖p.snd‖]
  ext p
  refine ext_inner_right 𝕜 fun q ↦ ?_
  rw [inner_gFusionFrameCLM_eq_integral _ hbess_prod p q,
    WithLp.prod_inner_apply (ContinuousLinearMap.blockOp _ 0 0 _ p) q]
  dsimp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  simp only [zero_apply, add_zero, zero_add]
  change ∫ (w : Θ), _ ∂μ =
    ⟪(gFusionFrameCLM he₁ μ F χ v) p.fst, q.fst⟫_𝕜 +
      ⟪(gFusionFrameCLM he₂ μ G ξ v) p.snd, q.snd⟫_𝕜
  rw [inner_gFusionFrameCLM_eq_integral he₁ hB₁.isContinuousGFusionBessel p.fst q.fst,
    inner_gFusionFrameCLM_eq_integral he₂ hB₂.isContinuousGFusionBessel p.snd q.snd]
  have hint1 :=
    (hasWeakIntegral_gFusionFrameCLM he₁ hB₁.isContinuousGFusionBessel p.fst).integrable_inner q.fst
  have hint2 :=
    (hasWeakIntegral_gFusionFrameCLM he₂ hB₂.isContinuousGFusionBessel p.snd).integrable_inner q.snd
  simp only [inner_smul_left, map_pow, RCLike.conj_ofReal] at hint1 hint2
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  have hproj :
      (closedSubmoduleProd (F w) (G w) : Submodule 𝕜 (WithLp 2 (U × X))).starProjection
        ((ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)).adjoint
          ((ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w))
            ((closedSubmoduleProd (F w) (G w) : Submodule 𝕜 (WithLp 2 (U × X))).starProjection
              p))) =
      WithLp.toLp 2
        ((F w : Submodule 𝕜 U).starProjection
          ((χ w).adjoint (χ w ((F w : Submodule 𝕜 U).starProjection p.fst))),
         (G w : Submodule 𝕜 X).starProjection
          ((ξ w).adjoint (ξ w ((G w : Submodule 𝕜 X).starProjection p.snd)))) := by
    rw [starProjection_closedSubmoduleProd, adjoint_blockOp]
    apply WithLp.ofLp_injective 2
    exact Prod.ext (by simp) (by simp)
  simp only [blockOp_apply, zero_apply, add_zero, zero_add] at hproj
  dsimp only
  rw [hproj, WithLp.prod_inner_apply]
  exact mul_add _ _ _

private lemma isSelfAdjoint_and_isUnit_sqrt_of_nonneg_of_isUnit {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    {S : H →L[𝕜] H} (hS0 : 0 ≤ S) (hS_unit : IsUnit S) :
    IsSelfAdjoint (CFC.sqrt S) ∧ IsUnit (CFC.sqrt S) := by
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt S) :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg S)).isSelfAdjoint
  have hmul : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS0
  obtain ⟨u, hu⟩ := hS_unit
  have hcomm_u : (u : H →L[𝕜] H) * CFC.sqrt S = CFC.sqrt S * (u : H →L[𝕜] H) := by
    calc (u : H →L[𝕜] H) * CFC.sqrt S
        = S * CFC.sqrt S := by rw [hu]
      _ = (CFC.sqrt S * CFC.sqrt S) * CFC.sqrt S := congrArg (· * CFC.sqrt S) hmul.symm
      _ = CFC.sqrt S * (CFC.sqrt S * CFC.sqrt S) := mul_assoc _ _ _
      _ = CFC.sqrt S * S := congrArg (CFC.sqrt S * ·) hmul
      _ = CFC.sqrt S * (u : H →L[𝕜] H) := by rw [hu]
  have hcomm_inv : (↑u⁻¹ : H →L[𝕜] H) * CFC.sqrt S = CFC.sqrt S * ↑u⁻¹ := by
    calc (↑u⁻¹ : H →L[𝕜] H) * CFC.sqrt S
        = (↑u⁻¹ : H →L[𝕜] H) * (CFC.sqrt S * ((u : H →L[𝕜] H) * ↑u⁻¹)) := by
          rw [u.mul_inv, mul_one]
      _ = (↑u⁻¹ : H →L[𝕜] H) * ((CFC.sqrt S * (u : H →L[𝕜] H)) * ↑u⁻¹) := by
          simp only [mul_assoc]
      _ = (↑u⁻¹ : H →L[𝕜] H) * (((u : H →L[𝕜] H) * CFC.sqrt S) * ↑u⁻¹) :=
          congrArg (fun z ↦ (↑u⁻¹ : H →L[𝕜] H) * (z * ↑u⁻¹)) hcomm_u.symm
      _ = ((↑u⁻¹ : H →L[𝕜] H) * (u : H →L[𝕜] H)) * (CFC.sqrt S * ↑u⁻¹) := by
          simp only [mul_assoc]
      _ = CFC.sqrt S * ↑u⁻¹ := by
          rw [u.inv_mul, one_mul]
  refine ⟨hsqrt_sa, ⟨⟨CFC.sqrt S, CFC.sqrt S * ↑u⁻¹, ?_, ?_⟩, rfl⟩⟩
  · rw [← mul_assoc, hmul, ← hu, u.mul_inv]
  · rw [← hcomm_inv, mul_assoc, hmul, ← hu, u.inv_mul]

private lemma isSelfAdjoint_ringInverse_of_isSelfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {A : H →L[𝕜] H} (hA_sa : IsSelfAdjoint A) (hA_unit : IsUnit A) :
    IsSelfAdjoint (Ring.inverse A) := by
  obtain ⟨u, rfl⟩ := hA_unit
  rw [Ring.inverse_unit u, IsSelfAdjoint]
  calc star (↑u⁻¹ : H →L[𝕜] H)
      = (↑u⁻¹ : H →L[𝕜] H) * star ((↑u⁻¹ : H →L[𝕜] H) * (u : H →L[𝕜] H)) := by
        rw [star_mul, hA_sa.star_eq, ← mul_assoc, u.inv_mul, one_mul]
    _ = ↑u⁻¹ := by rw [u.inv_mul, star_one, mul_one]

/-- **Theorem 18**: if `(F ⊕ G, χ ⊕ ξ, v)` is a continuous $g$-fusion frame for
`WithLp 2 (U × X)` with frame operator `S`, then pushing forward along
`S^{-1/2} := Ring.inverse (CFC.sqrt S)` yields a continuous Parseval $g$-fusion frame for
`WithLp 2 (U × X)`. -/
theorem isParsevalContinuousGFusionFrame_prod_invSqrt
    [NormedSpace ℝ U] [IsScalarTower ℝ 𝕜 U] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    (he₁₂ : InnerProductSpace.IsMeasurableFiberSeq 𝕜 (prodFiberSeq e₁ e₂))
    (hframe : IsContinuousGFusionFrame (prodFiberSeq e₁ e₂) μ
      (fun w ↦ closedSubmoduleProd (F w) (G w))
      (fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)) v) :
    let F_prod := fun w ↦ closedSubmoduleProd (F w) (G w)
    let χ_prod := fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)
    let S := gFusionFrameCLM he₁₂ μ F_prod χ_prod v
    let S_neg_half := Ring.inverse (CFC.sqrt S)
    IsParsevalContinuousGFusionFrame (prodFiberSeq e₁ e₂) μ
      (fun w ↦ closureMapClosedSubmodule S_neg_half (F_prod w))
      (fun w ↦ (χ_prod w) ∘L (F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection ∘L
        S_neg_half) v := by
  intro F_prod χ_prod S S_neg_half
  have hS0 : 0 ≤ S :=
    nonneg_iff_isPositive.mpr (isPositive_gFusionFrameCLM he₁₂ μ F_prod χ_prod v)
  have hS_unit : IsUnit S :=
    (isContinuousGFusionFrame_iff_isUnit_gFusionFrameCLM he₁₂
      hframe.isMeasurableGFusionFamily).mp hframe
  obtain ⟨hsqrt_sa, hsqrt_unit⟩ := isSelfAdjoint_and_isUnit_sqrt_of_nonneg_of_isUnit hS0 hS_unit
  have hSnh_unit : IsUnit S_neg_half := by
    obtain ⟨u, hu⟩ := hsqrt_unit
    change IsUnit (Ring.inverse (CFC.sqrt S))
    rw [← hu, Ring.inverse_unit u]
    exact u⁻¹.isUnit
  have hSnh_sa : IsSelfAdjoint S_neg_half :=
    isSelfAdjoint_ringInverse_of_isSelfAdjoint hsqrt_sa hsqrt_unit
  have hSnh_adj : S_neg_half.adjoint = S_neg_half := hSnh_sa.adjoint_eq
  have hSnh_S_Snh : S_neg_half * S * S_neg_half = 1 := by
    calc S_neg_half * S * S_neg_half
        = (S_neg_half * CFC.sqrt S) * (CFC.sqrt S * S_neg_half) := by
          nth_rw 1 [← CFC.sqrt_mul_sqrt_self S hS0]; simp only [mul_assoc]
      _ = 1 := by
          rw [Ring.inverse_mul_cancel _ hsqrt_unit, Ring.mul_inverse_cancel _ hsqrt_unit, mul_one]
  have hmeas : IsMeasurableGFusionFamily (prodFiberSeq e₁ e₂) μ
      (fun w ↦ closureMapClosedSubmodule S_neg_half (F_prod w))
      (fun w ↦ (χ_prod w) ∘L (F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection ∘L
        S_neg_half) v := by
    have hm := hframe.isMeasurableGFusionFamily.closureMap_of_isUnit hSnh_unit
    rwa [hSnh_adj] at hm
  have hwproj : ∀ w p,
      (v w) ^ 2 *
        ‖((χ_prod w) ∘L (F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection ∘L S_neg_half)
          ((closureMapClosedSubmodule S_neg_half (F_prod w) :
            Submodule 𝕜 (WithLp 2 (U × X))).starProjection p)‖ ^ 2 =
        (v w) ^ 2 *
          ‖χ_prod w
            ((F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection (S_neg_half p))‖ ^ 2 := by
    intro w p
    have hwp := DFunLike.congr_fun
      (congrFun (weightedProjFamily_closureMap_comp_adjoint F_prod χ_prod v S_neg_half) w) p
    rw [hSnh_adj] at hwp
    have hnorm := congrArg (fun z ↦ ‖z‖ ^ 2) hwp
    simpa only [norm_weightedProjFamily_apply_sq, comp_apply] using hnorm
  rw [isParsevalContinuousGFusionFrame_iff_integral]
  refine ⟨hmeas, fun p ↦ ?_⟩
  simp_rw [hwproj]
  refine ⟨hframe.isContinuousGFusionBessel.integrable (S_neg_half p), ?_⟩
  rw [← re_inner_gFusionFrameCLM_self he₁₂ hframe.isContinuousGFusionBessel (S_neg_half p),
    ← S_neg_half.adjoint_inner_left, hSnh_adj]
  have hid : S_neg_half (S (S_neg_half p)) = p := by
    simpa only [mul_apply_eq_comp, comp_apply, one_apply_eq_self] using
      DFunLike.congr_fun hSnh_S_Snh p
  rw [hid, inner_self_eq_norm_sq]

/-- **Theorem 19 (Frame bounds under `S^{-1}`)**: pushing a continuous $g$-fusion frame
`(F ⊕ G, χ ⊕ ξ, v)` with bounds `(A₁, B₁)` forward along `Ring.inverse S` yields a continuous
$g$-fusion frame with bounds `(B₁⁻¹, max B₁⁻¹ (B₁ * ‖Ring.inverse S‖ ^ 2))`. -/
theorem isContinuousGFusionFrameWithBounds_prod_ringInverse
    (he₁₂ : InnerProductSpace.IsMeasurableFiberSeq 𝕜 (prodFiberSeq e₁ e₂))
    {A₁ B₁ : ℝ} (hframe : IsContinuousGFusionFrameWithBounds (prodFiberSeq e₁ e₂) μ
      (fun w ↦ closedSubmoduleProd (F w) (G w))
      (fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)) v A₁ B₁) :
    let F_prod := fun w ↦ closedSubmoduleProd (F w) (G w)
    let χ_prod := fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)
    let S := gFusionFrameCLM he₁₂ μ F_prod χ_prod v
    let S_inv := Ring.inverse S
    IsContinuousGFusionFrameWithBounds (prodFiberSeq e₁ e₂) μ
      (fun w ↦ closureMapClosedSubmodule S_inv (F_prod w))
      (fun w ↦ (χ_prod w) ∘L (F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection ∘L S_inv)
      v B₁⁻¹ (max B₁⁻¹ (B₁ * ‖S_inv‖ ^ 2)) := by
  intro F_prod χ_prod S S_inv
  have hS_unit : IsUnit S :=
    (isContinuousGFusionFrame_iff_isUnit_gFusionFrameCLM he₁₂ hframe.1).mp
      hframe.isContinuousGFusionFrame
  have hSinv_unit : IsUnit S_inv := by
    obtain ⟨u, hu⟩ := hS_unit
    change IsUnit (Ring.inverse S)
    rw [← hu, Ring.inverse_unit u]
    exact u⁻¹.isUnit
  have hSinv_sa : IsSelfAdjoint S_inv :=
    isSelfAdjoint_ringInverse_gFusionFrameCLM he₁₂ μ F_prod χ_prod v
  have hSinv_adj : S_inv.adjoint = S_inv := hSinv_sa.adjoint_eq
  have hmeas : IsMeasurableGFusionFamily (prodFiberSeq e₁ e₂) μ
      (fun w ↦ closureMapClosedSubmodule S_inv (F_prod w))
      (fun w ↦ (χ_prod w) ∘L (F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection ∘L S_inv)
      v := by
    have hm := hframe.1.closureMap_of_isUnit hSinv_unit
    rwa [hSinv_adj] at hm
  have hwproj : ∀ w p,
      (v w) ^ 2 *
        ‖((χ_prod w) ∘L (F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection ∘L S_inv)
          ((closureMapClosedSubmodule S_inv (F_prod w) :
            Submodule 𝕜 (WithLp 2 (U × X))).starProjection p)‖ ^ 2 =
        (v w) ^ 2 *
          ‖χ_prod w
            ((F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection (S_inv p))‖ ^ 2 := by
    intro w p
    have hwp := DFunLike.congr_fun
      (congrFun (weightedProjFamily_closureMap_comp_adjoint F_prod χ_prod v S_inv) w) p
    rw [hSinv_adj] at hwp
    have hnorm := congrArg (fun z ↦ ‖z‖ ^ 2) hwp
    simpa only [norm_weightedProjFamily_apply_sq, comp_apply] using hnorm
  rw [isContinuousGFusionFrameWithBounds_iff_integral]
  refine ⟨hmeas, inv_pos.mpr hframe.upper_pos, le_max_left _ _, fun p ↦ ?_⟩
  simp_rw [hwproj]
  refine ⟨hframe.integrable (S_inv p), ?_, ?_⟩
  · by_cases hp : p = 0
    · subst hp; simp
    · have hp_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
      have hbess := hframe.isContinuousGFusionBesselWithBound.isContinuousGFusionBessel
      have hre : ‖p‖ ^ 2 = RCLike.re ⟪S (S_inv p), p⟫_𝕜 := by
        rw [gFusionFrameCLM_ringInverse_apply he₁₂ hframe.isContinuousGFusionFrame p,
          inner_self_eq_norm_sq]
      rw [inner_gFusionFrameCLM_left] at hre
      have hcs : ‖p‖ ^ 2 ≤
          ‖gFusionAnalysisCLM he₁₂ μ F_prod χ_prod v (S_inv p)‖ *
            ‖gFusionAnalysisCLM he₁₂ μ F_prod χ_prod v p‖ :=
        hre.le.trans ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _))
      have hcs_sq : (‖p‖ ^ 2) ^ 2 ≤
          (∫ w, (v w) ^ 2 *
            ‖χ_prod w ((F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection
              (S_inv p))‖ ^ 2 ∂μ) *
          (∫ w, (v w) ^ 2 *
            ‖χ_prod w ((F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection p)‖ ^ 2 ∂μ) := by
        have hsq := pow_le_pow_left₀ (sq_nonneg ‖p‖) hcs 2
        rwa [mul_pow, norm_gFusionAnalysisCLM_apply_sq he₁₂ hbess (S_inv p),
          norm_gFusionAnalysisCLM_apply_sq he₁₂ hbess p] at hsq
      set J : ℝ := ∫ w, (v w) ^ 2 *
        ‖χ_prod w ((F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection (S_inv p))‖ ^ 2 ∂μ
      have hJ0 : 0 ≤ J := integral_nonneg fun w ↦ by positivity
      have hprod : (‖p‖ ^ 2) ^ 2 ≤ (J * B₁) * ‖p‖ ^ 2 := by
        have hstep : (‖p‖ ^ 2) ^ 2 ≤ J * (B₁ * ‖p‖ ^ 2) :=
          hcs_sq.trans (mul_le_mul_of_nonneg_left (hframe.le_upper p) hJ0)
        linarith [show J * (B₁ * ‖p‖ ^ 2) = (J * B₁) * ‖p‖ ^ 2 by ring]
      rw [sq (‖p‖ ^ 2)] at hprod
      have hcancel : ‖p‖ ^ 2 ≤ J * B₁ := le_of_mul_le_mul_right hprod hp_pos
      rw [inv_mul_le_iff₀' hframe.upper_pos]
      linarith [show B₁ * J = J * B₁ by ring]
  · have hup1 := hframe.le_upper (S_inv p)
    have hnorm_Sinv : ‖S_inv p‖ ^ 2 ≤ ‖S_inv‖ ^ 2 * ‖p‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (S_inv.le_opNorm p) 2
    have hup2 : B₁ * ‖S_inv p‖ ^ 2 ≤ (B₁ * ‖S_inv‖ ^ 2) * ‖p‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hnorm_Sinv hframe.upper_pos.le).trans_eq (by ring)
    exact hup1.trans (hup2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

/-- **Theorem 19 (Existence of continuous $g$-fusion frame under `S^{-1}`)**: pushing a
continuous $g$-fusion frame `(F ⊕ G, χ ⊕ ξ, v)` forward along `Ring.inverse S` yields a
continuous $g$-fusion frame for `WithLp 2 (U × X)`. -/
theorem isContinuousGFusionFrame_prod_ringInverse
    (he₁₂ : InnerProductSpace.IsMeasurableFiberSeq 𝕜 (prodFiberSeq e₁ e₂))
    (hframe : IsContinuousGFusionFrame (prodFiberSeq e₁ e₂) μ
      (fun w ↦ closedSubmoduleProd (F w) (G w))
      (fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)) v) :
    let F_prod := fun w ↦ closedSubmoduleProd (F w) (G w)
    let χ_prod := fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)
    let S := gFusionFrameCLM he₁₂ μ F_prod χ_prod v
    let S_inv := Ring.inverse S
    IsContinuousGFusionFrame (prodFiberSeq e₁ e₂) μ
      (fun w ↦ closureMapClosedSubmodule S_inv (F_prod w))
      (fun w ↦ (χ_prod w) ∘L (F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection ∘L S_inv)
      v := by
  obtain ⟨A₁, B₁, hAB⟩ := hframe
  exact (isContinuousGFusionFrameWithBounds_prod_ringInverse he₁₂ hAB).isContinuousGFusionFrame

/-- **Theorem 19 (Frame operator identity)**: the frame operator of the `S^{-1}`-pushed
continuous $g$-fusion frame equals `Ring.inverse S`. -/
theorem gFusionFrameCLM_prod_ringInverse_eq
    (he₁₂ : InnerProductSpace.IsMeasurableFiberSeq 𝕜 (prodFiberSeq e₁ e₂))
    (hframe : IsContinuousGFusionFrame (prodFiberSeq e₁ e₂) μ
      (fun w ↦ closedSubmoduleProd (F w) (G w))
      (fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)) v) :
    let F_prod := fun w ↦ closedSubmoduleProd (F w) (G w)
    let χ_prod := fun w ↦ ContinuousLinearMap.blockOp (χ w) 0 0 (ξ w)
    let S := gFusionFrameCLM he₁₂ μ F_prod χ_prod v
    let S_inv := Ring.inverse S
    gFusionFrameCLM he₁₂ μ
        (fun w ↦ closureMapClosedSubmodule S_inv (F_prod w))
        (fun w ↦ (χ_prod w) ∘L (F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection ∘L S_inv)
        v = S_inv := by
  intro F_prod χ_prod S S_inv
  have hSinv_sa : IsSelfAdjoint S_inv :=
    isSelfAdjoint_ringInverse_gFusionFrameCLM he₁₂ μ F_prod χ_prod v
  have hSinv_adj : S_inv.adjoint = S_inv := hSinv_sa.adjoint_eq
  have hbess_prod := hframe.isContinuousGFusionBessel
  have hbess_inv :=
    (isContinuousGFusionFrame_prod_ringInverse he₁₂ hframe).isContinuousGFusionBessel
  ext p
  refine ext_inner_right 𝕜 fun q ↦ ?_
  rw [inner_gFusionFrameCLM_left,
    inner_gFusionAnalysisCLM_apply he₁₂ hbess_inv hbess_inv p q]
  have hwp : ∀ w z,
      weightedProjFamily
        (fun w ↦ closureMapClosedSubmodule S_inv (F_prod w))
        (fun w ↦ (χ_prod w) ∘L (F_prod w : Submodule 𝕜 (WithLp 2 (U × X))).starProjection ∘L S_inv)
        v w z = weightedProjFamily F_prod χ_prod v w (S_inv z) := by
    intro w z
    have h := DFunLike.congr_fun
      (congrFun (weightedProjFamily_closureMap_comp_adjoint F_prod χ_prod v S_inv) w) z
    rwa [hSinv_adj] at h
  dsimp only [S_inv, S, F_prod, χ_prod] at hwp
  simp only [weightedProjFamily_apply, comp_apply] at hwp
  dsimp only
  simp only [comp_apply]
  simp_rw [hwp]
  rw [← inner_gFusionAnalysisCLM_apply he₁₂ hbess_prod hbess_prod (S_inv p) (S_inv q),
    ← inner_gFusionFrameCLM_left,
    gFusionFrameCLM_ringInverse_apply he₁₂ hframe p,
    ← S_inv.adjoint_inner_left, hSinv_adj]

end CompleteProd

end DirectSum

/-! ### Section 4D: Non-degenerate infinite-dimensional witness on `ℓ²(ℕ, ℂ)` -/

section Witness

/-- Coordinate subspace `ℂ · e_n` in `U := lp (fun _ : ℕ ↦ ℂ) 2`. -/
@[expose] noncomputable def lpCoordSubspace (n : ℕ) : ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  toSubmodule := Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)}
  isClosed' := by
    have : FiniteDimensional ℂ
        ↥(Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)}) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
    exact (Submodule.span ℂ
      {lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)}).isClosed_of_finiteDimensional

/-- Coordinate evaluation functional `f ↦ ⟪e_n, f⟫_ℂ = f n` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
@[expose] noncomputable def lpCoordOp (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
  innerSL ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))

private lemma lp_inner_single_one_left (n : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), f⟫_ℂ = f n := by
  simp [lp.inner_single_left]

private lemma starProjection_lpCoordSubspace_apply (n : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    (lpCoordSubspace n : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).starProjection f =
      f n • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · exact Submodule.mem_span_singleton.mpr ⟨f n, rfl⟩
  · intro y hy
    rw [ClosedSubmodule.mem_toSubmodule_iff] at hy
    change y ∈ Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)} at hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_smul_right, ← inner_conj_symm, lp_inner_single_one_left]
    have hcoord : (f - f n • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) n = 0 := by
      simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
        lp.single_apply_self, smul_eq_mul, mul_one, sub_self]
    rw [hcoord, map_zero, mul_zero]

private lemma lpCoordOp_starProjection_apply (n : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpCoordOp n ((lpCoordSubspace n : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).starProjection f) =
      f n := by
  rw [lpCoordOp, innerSL_apply_apply, lp_inner_single_one_left,
    starProjection_lpCoordSubspace_apply]
  simp [lp.single_apply]

/-- **Concrete infinite-dimensional witness**: on `U := lp (fun _ : ℕ ↦ ℂ) 2` over
`(ℕ, Measure.count)` with `F n := span {e_n}`, `χ n := ⟪e_n, ·⟫`, and `v n := 1`:
1. `U` is infinite-dimensional over `ℂ`;
2. `(F, χ, v)` is a continuous Parseval $g$-fusion frame;
3. `(F, χ, v)` is a continuous Parseval $g$-atomic subspace (continuous $K$-$g$-fusion frame) for
   `K = 1`;
4. `(F, χ, v)` jointly satisfies the hypotheses and conclusions of Theorems 14–19 (including
   bounded-belowness, continuous resolution of the identity, perturbation and contraction
   criteria, direct sum Parsevality, and canonical dual/Parseval pushforwards). -/
theorem lpCoordWitness_jointly_satisfies_section4 :
    let U := lp (fun _ : ℕ ↦ ℂ) 2
    let e : ℕ → ∀ _ : ℕ, ℂ := fun _ _ ↦ (1 : ℂ)
    let he : InnerProductSpace.IsMeasurableFiberSeq ℂ e :=
      InnerProductSpace.isMeasurableFiberSeq_const_field
    let he₁₂ : InnerProductSpace.IsMeasurableFiberSeq ℂ (prodFiberSeq e e) :=
      isMeasurableFiberSeq_prodFiberSeq he he
    let v : ℕ → ℝ := fun _ ↦ 1
    let S_pair := gFusionPairFrameCLM he Measure.count lpCoordSubspace lpCoordOp v
      lpCoordSubspace lpCoordOp v
    let F_prod := fun n ↦ closedSubmoduleProd (lpCoordSubspace n) (lpCoordSubspace n)
    let χ_prod := fun n ↦ ContinuousLinearMap.blockOp (lpCoordOp n) 0 0 (lpCoordOp n)
    let S_prod := gFusionFrameCLM he₁₂ Measure.count F_prod χ_prod v
    ¬ FiniteDimensional ℂ U ∧
      IsParsevalContinuousGFusionFrame e Measure.count lpCoordSubspace lpCoordOp v ∧
      IsParsevalContinuousKGFusionFrame e Measure.count (1 : U →L[ℂ] U)
        lpCoordSubspace lpCoordOp v ∧
      (∃ M > (0 : ℝ), ∀ f : U, M * ‖f‖ ≤ ‖S_pair f‖) ∧
      (∃ K : U →L[ℂ] U, IsContinuousResolutionOfIdentity Measure.count
        (fun n ↦ (v n * v n : ℂ) •
          (K ∘L (lpCoordSubspace n : Submodule ℂ U).starProjection ∘L
            (lpCoordOp n).adjoint ∘L (lpCoordOp n) ∘L
            (lpCoordSubspace n : Submodule ℂ U).starProjection))) ∧
      (∀ f : U, ‖f - S_pair f‖ ≤ (1 / 2 : ℝ) * ‖f‖ + (0 : ℝ) * ‖S_pair f‖) ∧
      (∀ f : U, ‖f - S_pair f‖ ≤ (1 / 2 : ℝ) * ‖f‖) ∧
      IsParsevalContinuousGFusionFrame (prodFiberSeq e e) Measure.count F_prod χ_prod v ∧
      IsParsevalContinuousGFusionFrame (prodFiberSeq e e) Measure.count
        (fun n ↦ closureMapClosedSubmodule (Ring.inverse (CFC.sqrt S_prod)) (F_prod n))
        (fun n ↦ (χ_prod n) ∘L (F_prod n : Submodule ℂ (WithLp 2 (U × U))).starProjection ∘L
          Ring.inverse (CFC.sqrt S_prod)) v ∧
      (IsContinuousGFusionFrame (prodFiberSeq e e) Measure.count
        (fun n ↦ closureMapClosedSubmodule (Ring.inverse S_prod) (F_prod n))
        (fun n ↦ (χ_prod n) ∘L (F_prod n : Submodule ℂ (WithLp 2 (U × U))).starProjection ∘L
          Ring.inverse S_prod) v ∧
       gFusionFrameCLM he₁₂ Measure.count
        (fun n ↦ closureMapClosedSubmodule (Ring.inverse S_prod) (F_prod n))
        (fun n ↦ (χ_prod n) ∘L (F_prod n : Submodule ℂ (WithLp 2 (U × U))).starProjection ∘L
          Ring.inverse S_prod) v = Ring.inverse S_prod) := by
  intro U e he he₁₂ v S_pair F_prod χ_prod S_prod
  have hinf : ¬ FiniteDimensional ℂ U := by
    intro hfd
    let N := Module.finrank ℂ U + 1
    have hli : LinearIndependent ℂ
        (fun k : Fin N ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k : ℕ) (1 : ℂ)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have hn := congr_arg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ u (k : ℕ)) hg
      simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
        lp.single_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        lp.coeFn_zero, Pi.zero_apply] at hn
      have hsum : (∑ x : Fin N, if (k : ℕ) = (x : ℕ) then g x else 0) = g k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro x _ hxk
          simp [Fin.val_inj.ne.mpr hxk.symm]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rwa [hsum] at hn
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    change N ≤ Module.finrank ℂ U at hle
    omega
  have hparseval :
      IsParsevalContinuousGFusionFrame e Measure.count lpCoordSubspace lpCoordOp v := by
    rw [isParsevalContinuousGFusionFrame_iff_integral]
    refine ⟨⟨fun _ ↦ MeasureTheory.StronglyMeasurable.of_discrete.aestronglyMeasurable,
      fun _ _ ↦ MeasureTheory.StronglyMeasurable.of_discrete.aestronglyMeasurable⟩, fun f ↦ ?_⟩
    have hterm :
        (fun n : ℕ ↦
          (v n) ^ 2 * ‖lpCoordOp n ((lpCoordSubspace n : Submodule ℂ U).starProjection f)‖ ^ 2) =
          fun n : ℕ ↦ ‖f n‖ ^ 2 := by
      ext n
      simp [v, lpCoordOp_starProjection_apply]
    rw [hterm]
    have hsumm : Summable (fun n : ℕ ↦ ‖f n‖ ^ 2) := by
      have h := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      refine h.congr fun n ↦ ?_
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2, Real.rpow_two]
    have hsumm_norm : Summable (fun n : ℕ ↦ ‖‖f n‖ ^ 2‖) := by
      refine hsumm.congr fun n ↦ ?_
      exact (Real.norm_of_nonneg (sq_nonneg _)).symm
    have hint : Integrable (fun n : ℕ ↦ ‖f n‖ ^ 2) Measure.count :=
      integrable_count_iff.mpr hsumm_norm
    refine ⟨hint, ?_⟩
    rw [integral_countable hint]
    have hcount_real : ∀ n : ℕ, (Measure.count : Measure ℕ).real {n} = 1 := fun n ↦ by
      simp [Measure.real]
    simp_rw [hcount_real, one_smul]
    have hnorm_sq : ‖f‖ ^ 2 = ∑' n : ℕ, ‖f n‖ ^ 2 := by
      rw [← Real.rpow_two ‖f‖]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [← h2, lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      refine tsum_congr fun n ↦ ?_
      rw [h2, Real.rpow_two]
    exact hnorm_sq.symm
  have hkg : IsParsevalContinuousKGFusionFrame e Measure.count (1 : U →L[ℂ] U)
      lpCoordSubspace lpCoordOp v := by
    rw [isParsevalContinuousKGFusionFrame_iff, ContinuousLinearMap.one_def,
      isContinuousKGFusionFrameWithBounds_id_iff, ← isParsevalContinuousGFusionFrame_iff]
    exact hparseval
  have hS_eq : gFusionFrameCLM he Measure.count lpCoordSubspace lpCoordOp v = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    refine ext_inner_right ℂ fun g ↦ ?_
    have hpol := inner_map_polarization
      ((gFusionFrameCLM he Measure.count lpCoordSubspace lpCoordOp v :
        lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
        lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (g : lp (fun _ : ℕ ↦ ℂ) 2) (f : lp (fun _ : ℕ ↦ ℂ) 2)
    have hdiag (x : U) :
        ⟪gFusionFrameCLM he Measure.count lpCoordSubspace lpCoordOp v x, x⟫_ℂ = ⟪x, x⟫_ℂ := by
      have hre := re_inner_gFusionFrameCLM_self he
        hparseval.isContinuousGFusionFrame.isContinuousGFusionBessel x
      rw [hparseval.integral_eq x] at hre
      have him :
          (⟪gFusionFrameCLM he Measure.count lpCoordSubspace lpCoordOp v x, x⟫_ℂ).im = 0 :=
        Complex.conj_eq_iff_im.mp <| by
          rw [inner_conj_symm,
            ← (gFusionFrameCLM he Measure.count lpCoordSubspace lpCoordOp v).adjoint_inner_left,
            (isSelfAdjoint_gFusionFrameCLM he Measure.count lpCoordSubspace lpCoordOp v).adjoint_eq]
      exact Complex.ext
        (hre.trans (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm)
        (him.trans (Complex.conj_eq_iff_im.mp (inner_conj_symm x x)).symm)
    have hpol1 := inner_map_polarization
      ((1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
        lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (g : lp (fun _ : ℕ ↦ ℂ) 2) (f : lp (fun _ : ℕ ↦ ℂ) 2)
    change ⟪gFusionFrameCLM he Measure.count lpCoordSubspace lpCoordOp v f, g⟫_ℂ = ⟪f, g⟫_ℂ
    refine hpol.trans ?_
    simp only [coe_coe, hdiag]
    simpa only [coe_coe, one_apply_eq_self] using hpol1.symm
  have hSpair_eq : S_pair = 1 := hS_eq
  have hbdd : ∃ M > (0 : ℝ), ∀ f : U, M * ‖f‖ ≤ ‖S_pair f‖ :=
    ⟨1, zero_lt_one, fun f ↦ by simp [hSpair_eq]⟩
  have hres : ∃ K : U →L[ℂ] U, IsContinuousResolutionOfIdentity Measure.count
      (fun n ↦ (v n * v n : ℂ) •
        (K ∘L (lpCoordSubspace n : Submodule ℂ U).starProjection ∘L
          (lpCoordOp n).adjoint ∘L (lpCoordOp n) ∘L
          (lpCoordSubspace n : Submodule ℂ U).starProjection)) :=
    (((pairFrameCLM_bounded_below_tfae he
      hparseval.isContinuousGFusionBesselWithBound
      hparseval.isContinuousGFusionBesselWithBound).out 1 2).mp hbdd)
  have hprod_parseval :
      IsParsevalContinuousGFusionFrame (prodFiberSeq e e)
        Measure.count F_prod χ_prod v := by
    rw [isParsevalContinuousGFusionFrame_iff]
    simpa only [min_self, max_self] using
      isContinuousGFusionFrameWithBounds_prod hparseval hparseval
  refine ⟨hinf, hparseval, hkg, hbdd, hres, ?_, ?_, hprod_parseval, ?_, ?_, ?_⟩
  · intro f; simp [hSpair_eq]
  · intro f; simp [hSpair_eq]
  · exact isParsevalContinuousGFusionFrame_prod_invSqrt he₁₂
      hprod_parseval.isContinuousGFusionFrame
  · exact isContinuousGFusionFrame_prod_ringInverse he₁₂
      hprod_parseval.isContinuousGFusionFrame
  · exact gFusionFrameCLM_prod_ringInverse_eq he₁₂
      hprod_parseval.isContinuousGFusionFrame

end Witness

end Papers.arxiv_2306_03108
