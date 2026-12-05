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

public import Papers.arxiv_2303_01202.Defs
public import PaperLib.Analysis.GeneralizedFrame.InducedFamily
public import PaperLib.Analysis.GeneralizedFrame.DualCascade

/-!
# Fusion Frames: Rank-1 Correspondence, Fusion Frame Systems, and Weights

Formalization of the first half of Section 3 (`Fusion frames`) of *A Survey of Fusion Frames in
Hilbert Spaces* (`arXiv:2303.01202v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- Rank-1 correspondence, non-existence of two-subspace Parseval fusion frames of rank-2
  subspaces in `EuclideanSpace ℝ (Fin 3)`, and completeness (`starProjection_span_singleton`,
  `isHilbertFrame_iff_isFusionFrameWithBounds_span`,
  `isFusionFrameWithBounds_iff_isHilbertFrame_of_finrank_eq_one`,
  `isFusionFrame_iff_exists_unit_frame_of_finrank_eq_one`,
  `not_isParsevalFusionFrame_two_finrank_two_euclideanFinThree`,
  `isGComplete_fusionGFamily_iff_closure_iSup_eq_top`, `IsFusionFrame.closure_iSup_eq_top`).
- Local-to-global equivalence and tight/Parseval correspondence for fusion frame systems
  (`isFusionFrameWithBounds_of_isHilbertFrame_weightedSigma`,
  `isHilbertFrame_weightedSigma_of_isFusionFrameWithBounds`,
  `isFusionFrame_iff_isHilbertFrame_weightedSigma`,
  `isFusionFrame_iff_isHilbertFrame_weightedSigma_sInf_sSup`,
  `isTightFusionFrameWithBound_iff_isTightFrame_weightedSigma`).
- Weight bounds, non-semi-normalized tight/Parseval witnesses, and semi-normalized weight
  stability (`IsBesselFusionSeqWithBound.weight_le_sqrt`,
  `isTightFusionFrameWithBound_one_third_inv_pow_two`, `not_isParsevalFusionFrame_inv_pow_two`,
  `not_isSemiNormalizedWeights_inv_pow_two`, `isParsevalFusionFrame_inv_sqrt_two`,
  `not_isSemiNormalizedWeights_inv_sqrt_two`, `IsBesselFusionSeqWithBound.mul_semiNormalized`,
  `IsFusionFrameWithBounds.mul_semiNormalized`, `isFusionFrame_mul_weights_iff`,
  `isBesselFusionSeq_mul_weights_iff`).

## Source correspondence

Corresponds to the first half of Section 3 (`Main.tex:312-462`) of
`Main.tex` (`arXiv:2303.01202v1`):
- Eq. `\eqref{mot1}` and Remark `\ref{rank1fusion}` (`Main.tex:316-391`)
- Theorem `\ref{fusframesysTHM}` and Corollary `\ref{parsfusion}` (`Main.tex:401-432`)
- Lemma `\ref{weights}` and following remark (`Main.tex:436-443`)
- Lemma `\ref{weights2}` (`Main.tex:445-462`)

## Formalization Notes

- In the remark after Lemma `\ref{weights}` (`Main.tex:442`), `(H, 2^{-n})_{n=1}^∞` satisfies
  `∑_{n=1}^∞ 4^{-n} = 1/3` and is therefore a `(1/3)`-tight fusion frame rather than Parseval; we
  formalize both this exact `(1/3)`-tightness/non-Parseval property and the Parseval witness
  `(H, (1/√2)^n)_{n=1}^∞`.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2303_01202

/-! ### Basic Fusion Frame Bridges -/

section BasicBridges

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma norm_fusionGFamily_apply_sq' (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) (i : I) (f : H) :
    ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 = v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 := by
  rw [FusionFrame.fusionGFamily_apply, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]

private lemma completeSpace_of_hasOrthogonalProjection [CompleteSpace H] (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] : CompleteSpace ↥U := by
  have hcl : IsClosed (U : Set H) := by
    rw [← U.range_starProjection]
    exact U.isIdempotentElem_starProjection.isClosed_range
  exact hcl.completeSpace_coe

local instance instCompleteSpaceSubmodule [CompleteSpace H] (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] : CompleteSpace ↥U :=
  completeSpace_of_hasOrthogonalProjection U

section CompleteBridges
variable [CompleteSpace H]

/-- Adjoint of `subspaceGFamily V v i` scales the subspace inclusion by `v i`. -/
theorem adjoint_subspaceGFamily_apply (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) (i : I) (u : ↥(V i)) :
    (subspaceGFamily V v i).adjoint u = (v i : 𝕜) • (u : H) := by
  refine ext_inner_right 𝕜 fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, subspaceGFamily_apply, inner_smul_right,
    inner_smul_left, RCLike.conj_ofReal, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- Identification between `gFrameCLM (subspaceGFamily V v)` and `fusionFrameCLM V v`. -/
theorem gFrameCLM_subspaceGFamily (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) :
    InnerProductSpace.gFrameCLM (subspaceGFamily V v) = fusionFrameCLM V v := by
  have hnorm (i : I) (f : H) :
      ‖subspaceGFamily V v i f‖ ^ 2 = ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 := by
    rw [subspaceGFamily_apply, FusionFrame.fusionGFamily_apply, norm_smul, norm_smul,
      ← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
  by_cases hB : InnerProductSpace.IsGBessel (FusionFrame.fusionGFamily V v)
  · have hBsub : InnerProductSpace.IsGBessel (subspaceGFamily V v) := by
      obtain ⟨B, hB0⟩ := InnerProductSpace.isGBessel_iff.mp hB
      obtain ⟨hBnonneg, hBsum⟩ := InnerProductSpace.isGBesselWithBound_iff.mp hB0
      refine InnerProductSpace.isGBessel_iff.mpr ⟨B, InnerProductSpace.isGBesselWithBound_iff.mpr
        ⟨hBnonneg, fun f ↦ ?_⟩⟩
      simpa only [hnorm] using hBsum f
    ext f
    have hs1 := InnerProductSpace.hasSum_gFrameCLM hBsub f
    have hs2 := InnerProductSpace.hasSum_gFrameCLM hB f
    have hadj_f (i : I) :
        (FusionFrame.fusionGFamily V v i).adjoint = FusionFrame.fusionGFamily V v i := by
      ext x
      refine ext_inner_right 𝕜 fun y ↦ ?_
      have hsym : ⟪(V i).starProjection x, y⟫_𝕜 = ⟪x, (V i).starProjection y⟫_𝕜 :=
        (V i).starProjection_isSymmetric x y
      rw [ContinuousLinearMap.adjoint_inner_left, FusionFrame.fusionGFamily_apply,
        FusionFrame.fusionGFamily_apply, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
        hsym]
    have hterm : (fun i ↦ (subspaceGFamily V v i).adjoint (subspaceGFamily V v i f)) =
        fun i ↦ (FusionFrame.fusionGFamily V v i).adjoint (FusionFrame.fusionGFamily V v i f) := by
      funext i
      rw [adjoint_subspaceGFamily_apply, subspaceGFamily_apply, Submodule.coe_smul,
        Submodule.coe_orthogonalProjectionOnto_apply, smul_smul, ← sq, hadj_f,
        FusionFrame.fusionGFamily_apply, FusionFrame.fusionGFamily_apply, map_smul, smul_smul,
        ← sq, (V i).starProjection_eq_self_iff.mpr ((V i).starProjection_apply_mem f)]
    rw [hterm] at hs1
    rw [fusionFrameCLM_def]
    exact hs1.unique hs2
  · have hBsub : ¬ InnerProductSpace.IsGBessel (subspaceGFamily V v) := fun h ↦ hB <| by
      obtain ⟨B, hB0⟩ := InnerProductSpace.isGBessel_iff.mp h
      obtain ⟨hBnonneg, hBsum⟩ := InnerProductSpace.isGBesselWithBound_iff.mp hB0
      refine InnerProductSpace.isGBessel_iff.mpr ⟨B, InnerProductSpace.isGBesselWithBound_iff.mpr
        ⟨hBnonneg, fun f ↦ ?_⟩⟩
      simpa only [← hnorm] using hBsum f
    rw [fusionFrameCLM_def, InnerProductSpace.gFrameCLM_def, InnerProductSpace.gFrameCLM_def,
      InnerProductSpace.gAnalysisCLM_of_not_isGBessel hB,
      InnerProductSpace.gAnalysisCLM_of_not_isGBessel hBsub, comp_zero, comp_zero]

end CompleteBridges

variable {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A B : ℝ}

/-- Every `(A, B)`-fusion frame is a `B`-Bessel fusion sequence. -/
theorem IsFusionFrameWithBounds.isBesselFusionSeqWithBound
    (hV : IsFusionFrameWithBounds V v A B) : IsBesselFusionSeqWithBound V v B := by
  rw [isFusionFrameWithBounds_iff] at hV
  rw [isBesselFusionSeqWithBound_iff]
  exact ⟨hV.2.upper_pos, hV.1, hV.2.isGBesselWithBound⟩

/-- Every `(A, B)`-fusion frame is a fusion frame. -/
theorem IsFusionFrameWithBounds.isFusionFrame (hV : IsFusionFrameWithBounds V v A B) :
    IsFusionFrame V v :=
  isFusionFrame_iff.mpr ⟨A, B, hV⟩

/-- Every fusion frame is a Bessel fusion sequence. -/
theorem IsFusionFrame.isBesselFusionSeq (hV : IsFusionFrame V v) : IsBesselFusionSeq V v := by
  obtain ⟨_, B, hAB⟩ := isFusionFrame_iff.mp hV
  exact isBesselFusionSeq_iff.mpr ⟨B, hAB.isBesselFusionSeqWithBound⟩

/-- Every `B`-Bessel fusion sequence induces a `B`-g-Bessel family `FusionFrame.fusionGFamily V v`.
-/
theorem IsBesselFusionSeqWithBound.isGBesselWithBound (hV : IsBesselFusionSeqWithBound V v B) :
    InnerProductSpace.IsGBesselWithBound (FusionFrame.fusionGFamily V v) B :=
  (isBesselFusionSeqWithBound_iff.mp hV).2.2

/-- Every Bessel fusion sequence induces a g-Bessel family `FusionFrame.fusionGFamily V v`. -/
theorem IsBesselFusionSeq.isGBessel (hV : IsBesselFusionSeq V v) :
    InnerProductSpace.IsGBessel (FusionFrame.fusionGFamily V v) := by
  obtain ⟨_, hB⟩ := isBesselFusionSeq_iff.mp hV
  exact hB.isGBesselWithBound.isGBessel

/-- Every `(A, B)`-fusion frame induces an `(A, B)`-g-frame `FusionFrame.fusionGFamily V v`. -/
theorem IsFusionFrameWithBounds.isGFrameWithBounds (hV : IsFusionFrameWithBounds V v A B) :
    InnerProductSpace.IsGFrameWithBounds (FusionFrame.fusionGFamily V v) A B :=
  (isFusionFrameWithBounds_iff.mp hV).2

/-- Every `(A, B)`-fusion frame induces an `(A, B)`-g-frame `subspaceGFamily V v`. -/
theorem IsFusionFrameWithBounds.isGFrameWithBounds_subspaceGFamily
    (hV : IsFusionFrameWithBounds V v A B) :
    InnerProductSpace.IsGFrameWithBounds (subspaceGFamily V v) A B := by
  have hnorm (i : I) (f : H) :
      ‖subspaceGFamily V v i f‖ ^ 2 = ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 := by
    rw [subspaceGFamily_apply, FusionFrame.fusionGFamily_apply, norm_smul, norm_smul,
      ← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
  rw [InnerProductSpace.isGFrameWithBounds_iff]
  refine ⟨hV.isGFrameWithBounds.lower_pos, hV.isGFrameWithBounds.le, fun f ↦ ?_⟩
  simpa only [hnorm] using (InnerProductSpace.isGFrameWithBounds_iff.mp hV.isGFrameWithBounds).2.2 f

/-- Every fusion frame induces a g-frame `FusionFrame.fusionGFamily V v`. -/
theorem IsFusionFrame.isGFrame (hV : IsFusionFrame V v) :
    InnerProductSpace.IsGFrame (FusionFrame.fusionGFamily V v) := by
  obtain ⟨_, _, hAB⟩ := isFusionFrame_iff.mp hV
  exact hAB.isGFrameWithBounds.isGFrame

/-- Every `A`-tight fusion frame has equal fusion frame bounds `(A, A)`. -/
theorem IsTightFusionFrameWithBound.isFusionFrameWithBounds
    (hV : IsTightFusionFrameWithBound V v A) : IsFusionFrameWithBounds V v A A :=
  isTightFusionFrameWithBound_iff.mp hV

/-- Every Parseval fusion frame is `1`-tight. -/
theorem IsParsevalFusionFrame.isTightFusionFrameWithBound (hV : IsParsevalFusionFrame V v) :
    IsTightFusionFrameWithBound V v 1 :=
  isTightFusionFrameWithBound_iff.mpr (isParsevalFusionFrame_iff.mp hV)

/-- Positivity of every weight `v i` for a Bessel fusion sequence. -/
theorem IsBesselFusionSeqWithBound.weight_pos (hV : IsBesselFusionSeqWithBound V v B) (i : I) :
    0 < v i :=
  (isBesselFusionSeqWithBound_iff.mp hV).2.1 i

/-- Positivity of every weight `v i` for a fusion frame. -/
theorem IsFusionFrameWithBounds.weight_pos (hV : IsFusionFrameWithBounds V v A B) (i : I) :
    0 < v i :=
  (isFusionFrameWithBounds_iff.mp hV).1 i

/-- Positivity of the upper bound of a Bessel fusion sequence. -/
theorem IsBesselFusionSeqWithBound.pos (hV : IsBesselFusionSeqWithBound V v B) : 0 < B :=
  (isBesselFusionSeqWithBound_iff.mp hV).1

/-- Positivity of the lower bound of an `(A, B)`-fusion frame. -/
theorem IsFusionFrameWithBounds.lower_pos (hV : IsFusionFrameWithBounds V v A B) : 0 < A :=
  hV.isGFrameWithBounds.lower_pos

/-- Ordering `A ≤ B` between the lower and upper bounds of an `(A, B)`-fusion frame. -/
theorem IsFusionFrameWithBounds.le (hV : IsFusionFrameWithBounds V v A B) : A ≤ B :=
  hV.isGFrameWithBounds.le

/-- Positivity of the upper bound of an `(A, B)`-fusion frame. -/
theorem IsFusionFrameWithBounds.upper_pos (hV : IsFusionFrameWithBounds V v A B) : 0 < B :=
  hV.isGFrameWithBounds.upper_pos

end BasicBridges

/-! ### Rank-1 Subspaces, Rank-2 Non-Existence in ℝ³, and Completeness -/

section RankOneAndCompleteness

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma starProjection_eq_of_eq {U W : Submodule 𝕜 H} [U.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (h : U = W) (x : H) :
    U.starProjection x = W.starProjection x := by
  subst h
  rfl

/-- Explicit orthogonal projection formula onto a 1-dimensional subspace spanned by `u ≠ 0`:
`π_{span{u}} x = ⟪‖u‖⁻¹ • u, x⟫_𝕜 • (‖u‖⁻¹ • u)`. -/
theorem starProjection_span_singleton {u : H} (hu : u ≠ 0) (x : H) :
    (Submodule.span 𝕜 {u}).starProjection x =
      ⟪(‖u‖⁻¹ : 𝕜) • u, x⟫_𝕜 • ((‖u‖⁻¹ : 𝕜) • u) := by
  set e : H := (‖u‖⁻¹ : 𝕜) • u
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hu),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have he_mem : e ∈ Submodule.span 𝕜 {u} :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  have horth_e : ⟪x - ⟪e, x⟫_𝕜 • e, e⟫_𝕜 = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, he_norm,
      RCLike.ofReal_one, one_pow, mul_one, inner_conj_symm, sub_self]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.smul_mem _ _ he_mem) ?_
  intro w hw
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  have huK : (‖u‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu
  have hu_eq : u = (‖u‖ : 𝕜) • e := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ huK, one_smul]
  rw [inner_smul_right, hu_eq, inner_smul_right, horth_e, mul_zero, mul_zero]

/-- Norm identity `‖π_{span{u}} x‖ = ‖⟪u, x⟫_𝕜‖ / ‖u‖` for any nonzero `u : H`. -/
theorem norm_starProjection_span_singleton {u : H} (hu : u ≠ 0) (x : H) :
    ‖(Submodule.span 𝕜 {u}).starProjection x‖ = ‖⟪u, x⟫_𝕜‖ / ‖u‖ := by
  have he_norm : ‖(‖u‖⁻¹ : 𝕜) • u‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hu),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  rw [starProjection_span_singleton hu x, norm_smul, he_norm, mul_one, inner_smul_left,
    RCLike.conj_inv, RCLike.conj_ofReal, norm_mul, norm_inv, RCLike.norm_ofReal,
    abs_of_pos (norm_pos_iff.mpr hu), inv_mul_eq_div]

/-- Weighted projection energy identity `‖u‖ ^ 2 * ‖π_{span{u}} x‖ ^ 2 = ‖⟪u, x⟫_𝕜‖ ^ 2`. -/
theorem sq_norm_mul_norm_starProjection_span_singleton {u : H} (hu : u ≠ 0) (x : H) :
    ‖u‖ ^ 2 * ‖(Submodule.span 𝕜 {u}).starProjection x‖ ^ 2 = ‖⟪u, x⟫_𝕜‖ ^ 2 := by
  rw [norm_starProjection_span_singleton hu x, div_pow, mul_div_cancel₀ _
    (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne']

/-- A family `φ : I → H` of nonzero vectors is an `(A, B)`-frame if and only if
`(span{φ i}, ‖φ i‖)_{i ∈ I}` is an `(A, B)`-fusion frame. -/
theorem isHilbertFrame_iff_isFusionFrameWithBounds_span {φ : I → H} (hφ : ∀ i, φ i ≠ 0)
    (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame 𝕜 φ A B ↔
      IsFusionFrameWithBounds (fun i ↦ Submodule.span 𝕜 {φ i}) (fun i ↦ ‖φ i‖) A B := by
  have hwt : ∀ i, 0 < ‖φ i‖ := fun i ↦ norm_pos_iff.mpr (hφ i)
  have hfun (x : H) : (fun i ↦ ‖(Submodule.span 𝕜 {φ i}).starProjection x‖ ^ 2 * ‖φ i‖ ^ 2) =
      fun i ↦ ‖⟪φ i, x⟫_𝕜‖ ^ 2 := funext fun i ↦ by
    rw [mul_comm, sq_norm_mul_norm_starProjection_span_singleton (hφ i) x]
  simp only [InnerProductSpace.isHilbertFrame_iff, isFusionFrameWithBounds_iff,
    InnerProductSpace.isGFrameWithBounds_iff, norm_fusionGFamily_apply_sq']
  refine ⟨fun ⟨hA, hAB, h⟩ ↦ ⟨hwt, hA, hAB, fun x ↦ ?_⟩,
    fun ⟨_, hA, hAB, h⟩ ↦ ⟨hA, hAB, fun x ↦ ?_⟩⟩
  · simpa only [mul_comm (‖φ _‖ ^ 2), hfun x] using h x
  · simpa only [mul_comm (‖φ _‖ ^ 2), hfun x] using h x

/-- A family `φ : I → H` of nonzero vectors is a frame if and only if
`(span{φ i}, ‖φ i‖)_{i ∈ I}` is a fusion frame. -/
theorem exists_isHilbertFrame_iff_isFusionFrame_span {φ : I → H} (hφ : ∀ i, φ i ≠ 0) :
    (∃ A B, InnerProductSpace.IsHilbertFrame 𝕜 φ A B) ↔
      IsFusionFrame (fun i ↦ Submodule.span 𝕜 {φ i}) (fun i ↦ ‖φ i‖) := by
  simp_rw [isFusionFrame_iff, isHilbertFrame_iff_isFusionFrameWithBounds_span hφ]

/-- If `dim(V_i) = 1`, `v_i > 0`, and `φ i ∈ V i \ {0}`, then `(V, v)` has fusion frame bounds
`(A, B)` if and only if `(v_i / ‖φ_i‖) φ_i` is an `(A, B)`-frame for `H`. -/
theorem isFusionFrameWithBounds_iff_isHilbertFrame_of_finrank_eq_one
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    (hdim : ∀ i, Module.finrank 𝕜 (V i) = 1) {v : I → ℝ} (hv : ∀ i, 0 < v i)
    {φ : I → H} (hφ : ∀ i, φ i ∈ V i ∧ φ i ≠ 0) (A B : ℝ) :
    IsFusionFrameWithBounds V v A B ↔
      InnerProductSpace.IsHilbertFrame 𝕜
        (fun i ↦ ((v i / ‖φ i‖ : ℝ) : 𝕜) • φ i) A B := by
  have hspan : ∀ i, Submodule.span 𝕜 {φ i} = V i := fun i ↦ by
    have : FiniteDimensional 𝕜 (V i) := Module.finite_of_finrank_eq_succ (hdim i)
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hφ i).1)) ?_
    rw [finrank_span_singleton (hφ i).2, hdim i]
  have heq (x : H) :
      (fun i ↦ v i ^ 2 * ‖(V i).starProjection x‖ ^ 2) =
        fun i ↦ ‖⟪((v i / ‖φ i‖ : ℝ) : 𝕜) • φ i, x⟫_𝕜‖ ^ 2 := funext fun i ↦ by
    have hnorm0 : ‖φ i‖ ≠ 0 := norm_ne_zero_iff.mpr (hφ i).2
    rw [← starProjection_eq_of_eq (hspan i) x, inner_smul_left, RCLike.conj_ofReal, norm_mul,
      RCLike.norm_ofReal, abs_of_pos (div_pos (hv i) (norm_pos_iff.mpr (hφ i).2)), mul_pow,
      div_pow, ← sq_norm_mul_norm_starProjection_span_singleton (hφ i).2 x]
    field_simp [hnorm0]
  simp only [isFusionFrameWithBounds_iff, InnerProductSpace.isGFrameWithBounds_iff,
    InnerProductSpace.isHilbertFrame_iff, norm_fusionGFamily_apply_sq']
  refine ⟨fun ⟨_, hA, hAB, h⟩ ↦ ⟨hA, hAB, fun x ↦ ?_⟩,
    fun ⟨hA, hAB, h⟩ ↦ ⟨hv, hA, hAB, fun x ↦ ?_⟩⟩
  · simpa only [heq x] using h x
  · simpa only [heq x] using h x

/-- If `dim(V_i) = 1`, `v_i > 0`, and `φ i ∈ V i \ {0}`, then `(V, v)` is a fusion frame if and
only if `(v_i / ‖φ_i‖) φ_i` is a frame for `H`. -/
theorem isFusionFrame_iff_isHilbertFrame_of_finrank_eq_one
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    (hdim : ∀ i, Module.finrank 𝕜 (V i) = 1) {v : I → ℝ} (hv : ∀ i, 0 < v i)
    {φ : I → H} (hφ : ∀ i, φ i ∈ V i ∧ φ i ≠ 0) :
    IsFusionFrame V v ↔
      ∃ A B, InnerProductSpace.IsHilbertFrame 𝕜
        (fun i ↦ ((v i / ‖φ i‖ : ℝ) : 𝕜) • φ i) A B := by
  simp_rw [isFusionFrame_iff,
    isFusionFrameWithBounds_iff_isHilbertFrame_of_finrank_eq_one hdim hv hφ]

/-- If `dim(V_i) = 1` for all `i`, there exist unit vectors `e_i ∈ V_i` such that `(V, v)` is a
fusion frame if and only if `∀ i, 0 < v i` and `(v_i e_i)_{i ∈ I}` is a frame for `H`. -/
theorem isFusionFrame_iff_exists_unit_frame_of_finrank_eq_one
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    (hdim : ∀ i, Module.finrank 𝕜 (V i) = 1) (v : I → ℝ) :
    ∃ e : I → H, (∀ i, e i ∈ V i ∧ ‖e i‖ = 1) ∧
      (IsFusionFrame V v ↔ (∀ i, 0 < v i) ∧
        ∃ A B, InnerProductSpace.IsHilbertFrame 𝕜 (fun i ↦ (v i : 𝕜) • e i) A B) := by
  have hex : ∀ i, ∃ u : H, u ∈ V i ∧ ‖u‖ = 1 := fun i ↦ by
    have : FiniteDimensional 𝕜 ↥(V i) := Module.finite_of_finrank_eq_succ (hdim i)
    have hnt : Nontrivial ↥(V i) := Module.finrank_pos_iff.mp (by rw [hdim i]; exact zero_lt_one)
    obtain ⟨w, hw⟩ := exists_ne (0 : ↥(V i))
    have hw0 : (w : H) ≠ 0 := mt (fun h ↦ Subtype.ext h) hw
    refine ⟨(‖(w : H)‖⁻¹ : 𝕜) • (w : H), Submodule.smul_mem _ _ w.2, ?_⟩
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hw0),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  choose e he using hex
  refine ⟨e, he, ⟨fun hV ↦ ?_, fun ⟨hv, hFr⟩ ↦ ?_⟩⟩
  · have hv : ∀ i, 0 < v i := by
      obtain ⟨_, _, hAB⟩ := isFusionFrame_iff.mp hV
      exact hAB.weight_pos
    refine ⟨hv, ?_⟩
    have he0 : ∀ i, e i ∈ V i ∧ e i ≠ 0 := fun i ↦
      ⟨(he i).1, norm_ne_zero_iff.mp (by rw [(he i).2]; exact one_ne_zero)⟩
    have hEq := isFusionFrame_iff_isHilbertFrame_of_finrank_eq_one hdim hv he0
    simpa only [(fun i ↦ by rw [(he i).2, div_one] : ∀ i, v i / ‖e i‖ = v i)] using hEq.mp hV
  · have he0 : ∀ i, e i ∈ V i ∧ e i ≠ 0 := fun i ↦
      ⟨(he i).1, norm_ne_zero_iff.mp (by rw [(he i).2]; exact one_ne_zero)⟩
    have hEq := isFusionFrame_iff_isHilbertFrame_of_finrank_eq_one hdim hv he0
    refine hEq.mpr ?_
    simpa only [(fun i ↦ by rw [(he i).2, div_one] : ∀ i, v i / ‖e i‖ = v i)] using hFr

/-- There is no Parseval fusion frame of two 2-dimensional subspaces in
`EuclideanSpace ℝ (Fin 3)` for any choice of weights. -/
theorem not_isParsevalFusionFrame_two_finrank_two_euclideanFinThree
    (V : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
    (hdim : ∀ i, Module.finrank ℝ (V i) = 2) (v : Fin 2 → ℝ) :
    ¬ IsParsevalFusionFrame V v := by
  intro hP
  have hPb : IsFusionFrameWithBounds V v 1 1 := isParsevalFusionFrame_iff.mp hP
  have hv : ∀ i, 0 < v i := hPb.weight_pos
  have hsum_eq : ∀ x : EuclideanSpace ℝ (Fin 3),
      v 0 ^ 2 * ‖(V 0).starProjection x‖ ^ 2 + v 1 ^ 2 * ‖(V 1).starProjection x‖ ^ 2 =
        ‖x‖ ^ 2 := fun x ↦ by
    have h := hPb.isGFrameWithBounds.lower_le x
    have h' := hPb.isGFrameWithBounds.le_upper x
    have hts : (∑' i : Fin 2, ‖FusionFrame.fusionGFamily V v i x‖ ^ 2) =
        v 0 ^ 2 * ‖(V 0).starProjection x‖ ^ 2 + v 1 ^ 2 * ‖(V 1).starProjection x‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_two, norm_fusionGFamily_apply_sq',
        norm_fusionGFamily_apply_sq']
    rw [hts, one_mul] at h h'
    exact le_antisymm h' h
  have (i : Fin 2) : FiniteDimensional ℝ (V i) := Module.finite_of_finrank_eq_succ (hdim i)
  have hsup_le : Module.finrank ℝ ↥(V 0 ⊔ V 1) ≤ 3 := by
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le (V 0 ⊔ V 1)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (V 0) (V 1)
  rw [hdim 0, hdim 1] at hadd
  have hinf_pos : 0 < Module.finrank ℝ ↥(V 0 ⊓ V 1) := by omega
  have : Nontrivial ↥(V 0 ⊓ V 1) := Module.finrank_pos_iff.mp hinf_pos
  obtain ⟨f, hf0⟩ := exists_ne (0 : ↥(V 0 ⊓ V 1))
  have hf_ne : (f : EuclideanSpace ℝ (Fin 3)) ≠ 0 := mt (fun h ↦ Subtype.ext h) hf0
  have hnorm_pos : 0 < ‖(f : EuclideanSpace ℝ (Fin 3))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hf_ne)
  have hf_sum := hsum_eq (f : EuclideanSpace ℝ (Fin 3))
  rw [(V 0).starProjection_eq_self_iff.mpr f.2.1,
    (V 1).starProjection_eq_self_iff.mpr f.2.2] at hf_sum
  have hweights : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have hmul : (v 0 ^ 2 + v 1 ^ 2) * ‖(f : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
        1 * ‖(f : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
      linarith [hf_sum]
    exact mul_right_cancel₀ hnorm_pos.ne' hmul
  by_cases hVeq : V 0 = V 1
  · have hnotTop : V 0 ≠ ⊤ := fun htop ↦ by
      have hd := hdim 0
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hd
      omega
    have horthNe : (V 0)ᗮ ≠ ⊥ := fun hbot ↦ hnotTop ((Submodule.orthogonal_eq_bot_iff).mp hbot)
    obtain ⟨g, hgmem, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horthNe
    have hg0' : (V 0).starProjection g = 0 := (V 0).starProjection_apply_eq_zero_iff.mpr hgmem
    have hg1' : (V 1).starProjection g = 0 :=
      (V 1).starProjection_apply_eq_zero_iff.mpr (hVeq ▸ hgmem)
    have hg_sum := hsum_eq g
    rw [hg0', hg1'] at hg_sum
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at hg_sum
    exact hg0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hg_sum.symm))
  · have hnotLe : ¬ V 0 ≤ V 1 := fun hle ↦
      hVeq (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim 0, hdim 1]))
    obtain ⟨g, hg0, hg1⟩ := IsConcreteLE.not_le_iff_exists.mp hnotLe
    have hp0 : (V 0).starProjection g = g := (V 0).starProjection_eq_self_iff.mpr hg0
    have hp1_lt : ‖(V 1).starProjection g‖ < ‖g‖ :=
      lt_of_le_of_ne ((V 1).norm_starProjection_apply_le g)
        (mt ((V 1).mem_iff_norm_starProjection g).mpr hg1)
    have hp1_sq : ‖(V 1).starProjection g‖ ^ 2 < ‖g‖ ^ 2 :=
      pow_lt_pow_left₀ hp1_lt (norm_nonneg _) two_ne_zero
    have hv1_pos : 0 < v 1 ^ 2 := sq_pos_of_pos (hv 1)
    have hlt : v 0 ^ 2 * ‖(V 0).starProjection g‖ ^ 2 + v 1 ^ 2 * ‖(V 1).starProjection g‖ ^ 2 <
        (v 0 ^ 2 + v 1 ^ 2) * ‖g‖ ^ 2 := by
      rw [hp0]
      nlinarith
    rw [hsum_eq g, hweights, one_mul] at hlt
    exact lt_irrefl _ hlt

section CompleteSpaceCompleteness
variable [CompleteSpace H]

/-- Under `0 < v i`, the fusion g-family is g-complete if and only if
`(⨆ i, V i).topologicalClosure = ⊤`. -/
theorem isGComplete_fusionGFamily_iff_closure_iSup_eq_top
    (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    {v : I → ℝ} (hv : ∀ i, 0 < v i) :
    InnerProductSpace.IsGComplete (FusionFrame.fusionGFamily V v) ↔
      (⨆ i, V i).topologicalClosure = ⊤ := by
  rw [InnerProductSpace.isGComplete_iff, ← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.orthogonal_eq_top_iff, Submodule.eq_bot_iff]
  refine ⟨fun h g hg ↦ h g fun i ↦ ?_, fun h g hg ↦ h g ?_⟩
  · rw [Submodule.mem_orthogonal] at hg
    have hgV : g ∈ (V i)ᗮ := fun x hx ↦ hg x (le_iSup V i hx)
    rw [FusionFrame.fusionGFamily_apply, (V i).starProjection_apply_eq_zero_iff.mpr hgV, smul_zero]
  · rw [Submodule.mem_orthogonal]
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem i u hu =>
      have hproj0 : (V i).starProjection g = 0 := by
        have h0 := hg i
        rw [FusionFrame.fusionGFamily_apply] at h0
        exact (smul_eq_zero.mp h0).resolve_left (by exact_mod_cast (hv i).ne')
      exact (Submodule.mem_orthogonal (V i) g).mp
        ((V i).starProjection_apply_eq_zero_iff.mp hproj0) u hu
    | zero => exact inner_zero_left g
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]

/-- Every fusion frame `(V, v)` is complete in `H`, i.e., `(⨆ i, V i).topologicalClosure = ⊤`. -/
theorem IsFusionFrame.closure_iSup_eq_top {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} (hV : IsFusionFrame V v) :
    (⨆ i, V i).topologicalClosure = ⊤ := by
  obtain ⟨_, _, hAB⟩ := isFusionFrame_iff.mp hV
  exact (isGComplete_fusionGFamily_iff_closure_iSup_eq_top V hAB.weight_pos).mp
    hAB.isGFrameWithBounds.isGComplete

end CompleteSpaceCompleteness

/-- Every fusion frame `(V, v)` induces a g-complete family `FusionFrame.fusionGFamily V v`. -/
theorem IsFusionFrame.isGComplete {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} (hV : IsFusionFrame V v) :
    InnerProductSpace.IsGComplete (FusionFrame.fusionGFamily V v) :=
  hV.isGFrame.isGComplete

end RankOneAndCompleteness

/-! ### Fusion Frame Systems -/

section FusionFrameSystems

variable {𝕜 H I : Type*} {J : I → Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma weightedSigma_inner_eq {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) (φ : ∀ i, J i → ↥(V i))
    (i : I) (j : J i) (f : H) :
    ‖⟪(v i : 𝕜) • (φ i j : H), f⟫_𝕜‖ ^ 2 =
      v i ^ 2 * ‖⟪φ i j, (V i).orthogonalProjectionOnto f⟫_𝕜‖ ^ 2 := by
  rw [inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs,
    ← (V i).inner_orthogonalProjectionOnto_eq_of_mem_left (φ i j) f]

/-- If the global cascaded family `(v_i φ_{ij})` is an `(A_g, B_g)`-frame and the local frames
`φ i` have uniform bounds `0 < A ≤ A_i ≤ B_i ≤ B`, then `(V, v)` is an `(A_g / B, B_g / A)`-fusion
frame. -/
theorem isFusionFrameWithBounds_of_isHilbertFrame_weightedSigma
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {v : I → ℝ} (hv : ∀ i, 0 < v i) {φ : ∀ i, J i → ↥(V i)} {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {Aᵢ Bᵢ : I → ℝ} (hφ : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (φ i) (Aᵢ i) (Bᵢ i))
    (hCA : ∀ i, A ≤ Aᵢ i) (hBD : ∀ i, Bᵢ i ≤ B) {A_g B_g : ℝ}
    (hgl : InnerProductSpace.IsHilbertFrame 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) A_g B_g) :
    IsFusionFrameWithBounds V v (A_g / B) (B_g / A) := by
  have hB : 0 < B := hA.trans_le hAB
  obtain ⟨hAg, hAgBg, hgl_f⟩ := InnerProductSpace.isHilbertFrame_iff.mp hgl
  have hlow_le : A_g / B ≤ B_g / A :=
    (div_le_div_of_nonneg_right hAgBg hB.le).trans
      (div_le_div_of_nonneg_left (hAg.trans_le hAgBg).le hA hAB)
  rw [isFusionFrameWithBounds_iff]
  refine ⟨hv, InnerProductSpace.isGFrameWithBounds_iff.mpr ⟨div_pos hAg hB, hlow_le, fun f ↦ ?_⟩⟩
  have hsig : Summable (fun p : Σ i, J i ↦ ‖⟪(v p.1 : 𝕜) • (φ p.1 p.2 : H), f⟫_𝕜‖ ^ 2) :=
    (hgl_f f).1
  have hfib : ∀ i : I, Summable (fun j : J i ↦ ‖⟪(v i : 𝕜) • (φ i j : H), f⟫_𝕜‖ ^ 2) := fun i ↦
    by
      simp_rw [weightedSigma_inner_eq]
      exact ((hφ i).isBesselFamily.summable ((V i).orthogonalProjectionOnto f)).mul_left _
  have houter : Summable (fun i : I ↦ ∑' j : J i, ‖⟪(v i : 𝕜) • (φ i j : H), f⟫_𝕜‖ ^ 2) :=
    ((summable_sigma_of_nonneg fun _ ↦ sq_nonneg _).mp hsig).2
  have hfib_low : ∀ i : I,
      A * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤
        ∑' j : J i, ‖⟪(v i : 𝕜) • (φ i j : H), f⟫_𝕜‖ ^ 2 := fun i ↦ by
    simp_rw [weightedSigma_inner_eq]
    rw [tsum_mul_left]
    have hloc := ((InnerProductSpace.isHilbertFrame_iff.mp (hφ i)).2.2
      ((V i).orthogonalProjectionOnto f)).2.1
    rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply] at hloc
    calc A * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2)
        = v i ^ 2 * (A * ‖(V i).starProjection f‖ ^ 2) := by ring
      _ ≤ v i ^ 2 * (Aᵢ i * ‖(V i).starProjection f‖ ^ 2) := by
          gcongr
          exact hCA i
      _ ≤ v i ^ 2 * ∑' j : J i, ‖⟪φ i j, (V i).orthogonalProjectionOnto f⟫_𝕜‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hloc (sq_nonneg _)
  have hfib_upp : ∀ i : I,
      (∑' j : J i, ‖⟪(v i : 𝕜) • (φ i j : H), f⟫_𝕜‖ ^ 2) ≤
        B * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := fun i ↦ by
    simp_rw [weightedSigma_inner_eq]
    rw [tsum_mul_left]
    have hloc := ((InnerProductSpace.isHilbertFrame_iff.mp (hφ i)).2.2
      ((V i).orthogonalProjectionOnto f)).2.2
    rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply] at hloc
    calc v i ^ 2 * (∑' j : J i, ‖⟪φ i j, (V i).orthogonalProjectionOnto f⟫_𝕜‖ ^ 2)
        ≤ v i ^ 2 * (Bᵢ i * ‖(V i).starProjection f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hloc (sq_nonneg _)
      _ ≤ v i ^ 2 * (B * ‖(V i).starProjection f‖ ^ 2) := by
          gcongr
          exact hBD i
      _ = B * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := by ring
  have hsummV : Summable (fun i : I ↦ ‖FusionFrame.fusionGFamily V v i f‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) (houter.const_smul A⁻¹)
    rw [norm_fusionGFamily_apply_sq']
    exact (le_inv_mul_iff₀ hA).mpr (hfib_low i)
  refine ⟨hsummV, ?_, ?_⟩
  · have hsig_eq : (∑' p : Σ i, J i, ‖⟪(v p.1 : 𝕜) • (φ p.1 p.2 : H), f⟫_𝕜‖ ^ 2) =
        ∑' i : I, ∑' j : J i, ‖⟪(v i : 𝕜) • (φ i j : H), f⟫_𝕜‖ ^ 2 := hsig.tsum_sigma' hfib
    have hsum_le : A_g * ‖f‖ ^ 2 ≤ B * ∑' i, ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 := by
      calc A_g * ‖f‖ ^ 2 ≤ ∑' p : Σ i, J i, ‖⟪(v p.1 : 𝕜) • (φ p.1 p.2 : H), f⟫_𝕜‖ ^ 2 :=
            (hgl_f f).2.1
        _ = ∑' i : I, ∑' j : J i, ‖⟪(v i : 𝕜) • (φ i j : H), f⟫_𝕜‖ ^ 2 := hsig_eq
        _ ≤ ∑' i : I, B * ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 := by
            refine houter.tsum_le_tsum (fun i ↦ ?_) (hsummV.const_smul B)
            rw [norm_fusionGFamily_apply_sq']
            exact hfib_upp i
        _ = B * ∑' i, ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 := tsum_mul_left
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    linarith [hsum_le]
  · have hsig_eq : (∑' p : Σ i, J i, ‖⟪(v p.1 : 𝕜) • (φ p.1 p.2 : H), f⟫_𝕜‖ ^ 2) =
        ∑' i : I, ∑' j : J i, ‖⟪(v i : 𝕜) • (φ i j : H), f⟫_𝕜‖ ^ 2 := hsig.tsum_sigma' hfib
    have hsum_le : A * ∑' i, ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 ≤ B_g * ‖f‖ ^ 2 := by
      calc A * ∑' i, ‖FusionFrame.fusionGFamily V v i f‖ ^ 2
          = ∑' i : I, A * ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 := tsum_mul_left.symm
        _ ≤ ∑' i : I, ∑' j : J i, ‖⟪(v i : 𝕜) • (φ i j : H), f⟫_𝕜‖ ^ 2 := by
            refine (hsummV.const_smul A).tsum_le_tsum (fun i ↦ ?_) houter
            rw [norm_fusionGFamily_apply_sq']
            exact hfib_low i
        _ = ∑' p : Σ i, J i, ‖⟪(v p.1 : 𝕜) • (φ p.1 p.2 : H), f⟫_𝕜‖ ^ 2 := hsig_eq.symm
        _ ≤ B_g * ‖f‖ ^ 2 := (hgl_f f).2.2
    rw [div_mul_eq_mul_div, le_div_iff₀ hA]
    linarith [hsum_le]

section CompleteSystems
variable [CompleteSpace H]

local instance instCompleteSpaceSubmoduleSys (U : Submodule 𝕜 H) [U.HasOrthogonalProjection] :
    CompleteSpace ↥U :=
  completeSpace_of_hasOrthogonalProjection U

/-- If `(V, v)` is an `(A_V, B_V)`-fusion frame and `φ i` are frames for `V i` with uniform bounds
`0 < A ≤ A_i ≤ B_i ≤ B`, then `(v_i φ_{ij})` is an `(A * A_V, B * B_V)`-frame for `H`. -/
theorem isHilbertFrame_weightedSigma_of_isFusionFrameWithBounds
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {v : I → ℝ} {A_V B_V : ℝ} (hV : IsFusionFrameWithBounds V v A_V B_V)
    {φ : ∀ i, J i → ↥(V i)} {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) {Aᵢ Bᵢ : I → ℝ}
    (hφ : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (φ i) (Aᵢ i) (Bᵢ i))
    (hCA : ∀ i, A ≤ Aᵢ i) (hBD : ∀ i, Bᵢ i ≤ B) :
    InnerProductSpace.IsHilbertFrame 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) (A * A_V) (B * B_V) := by
  have hcasc := hV.isGFrameWithBounds_subspaceGFamily.cascade_isHilbertFrame
    hA hAB hφ hCA hBD
  have hfun : (fun p : Σ i, J i ↦ (subspaceGFamily V v p.1).adjoint (φ p.1 p.2)) =
      fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H) :=
    funext fun p ↦ adjoint_subspaceGFamily_apply V v p.1 (φ p.1 p.2)
  rwa [hfun] at hcasc

/-- Under uniform local frame bounds `0 < A ≤ A_i ≤ B_i ≤ B` and `0 < v_i`, `(V, v)` is a fusion
frame for `H` if and only if `(v_i φ_{ij})` is a frame for `H`. -/
theorem isFusionFrame_iff_isHilbertFrame_weightedSigma
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {v : I → ℝ} (hv : ∀ i, 0 < v i) {φ : ∀ i, J i → ↥(V i)} {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {Aᵢ Bᵢ : I → ℝ} (hφ : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (φ i) (Aᵢ i) (Bᵢ i))
    (hCA : ∀ i, A ≤ Aᵢ i) (hBD : ∀ i, Bᵢ i ≤ B) :
    IsFusionFrame V v ↔
      ∃ A' B', InnerProductSpace.IsHilbertFrame 𝕜
        (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) A' B' :=
  ⟨fun hV ↦ by
      obtain ⟨_, _, hVb⟩ := isFusionFrame_iff.mp hV
      exact ⟨_, _, isHilbertFrame_weightedSigma_of_isFusionFrameWithBounds hVb hA hAB hφ hCA hBD⟩,
    fun ⟨_, _, hgl⟩ ↦
      (isFusionFrameWithBounds_of_isHilbertFrame_weightedSigma
        hv hA hAB hφ hCA hBD hgl).isFusionFrame⟩

/-- Over a nonempty index type `I`, if `0 < sInf (Set.range Aᵢ)` and `BddAbove (Set.range Bᵢ)`,
then `(V, v)` is a fusion frame if and only if `(v_i φ_{ij})` is a frame for `H`. -/
theorem isFusionFrame_iff_isHilbertFrame_weightedSigma_sInf_sSup [Nonempty I]
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {v : I → ℝ} (hv : ∀ i, 0 < v i) {φ : ∀ i, J i → ↥(V i)} {Aᵢ Bᵢ : I → ℝ}
    (hφ : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (φ i) (Aᵢ i) (Bᵢ i))
    (hA_pos : 0 < sInf (Set.range Aᵢ)) (hB_bdd : BddAbove (Set.range Bᵢ)) :
    IsFusionFrame V v ↔
      ∃ A' B', InnerProductSpace.IsHilbertFrame 𝕜
        (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) A' B' := by
  have hA_bdd : BddBelow (Set.range Aᵢ) := ⟨0, by
    rintro _ ⟨i, rfl⟩
    exact (InnerProductSpace.isHilbertFrame_iff.mp (hφ i)).1.le⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hi₀ := InnerProductSpace.isHilbertFrame_iff.mp (hφ i₀)
  have hAB : sInf (Set.range Aᵢ) ≤ sSup (Set.range Bᵢ) :=
    (csInf_le hA_bdd ⟨i₀, rfl⟩).trans (hi₀.2.1.trans (le_csSup hB_bdd ⟨i₀, rfl⟩))
  exact isFusionFrame_iff_isHilbertFrame_weightedSigma hv hA_pos hAB hφ
    (fun i ↦ csInf_le hA_bdd ⟨i, rfl⟩) (fun i ↦ le_csSup hB_bdd ⟨i, rfl⟩)

/-- If each local family `φ i` is a Parseval frame for `V i` and `0 < v_i`, then `(V, v)` is a
`K`-tight fusion frame if and only if `(v_i φ_{ij})` is a `K`-tight frame for `H`. -/
theorem isTightFusionFrameWithBound_iff_isTightFrame_weightedSigma
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {v : I → ℝ} (hv : ∀ i, 0 < v i) {φ : ∀ i, J i → ↥(V i)}
    (hφ : ∀ i, InnerProductSpace.IsParsevalFrame 𝕜 (φ i)) (K : ℝ) :
    IsTightFusionFrameWithBound V v K ↔
      InnerProductSpace.IsTightFrame 𝕜
        (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) K := by
  have h1 : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (φ i) 1 1 := fun i ↦
    InnerProductSpace.isParsevalFrame_iff.mp (hφ i)
  refine ⟨fun hV ↦ ?_, fun hgl ↦ ?_⟩
  · simpa only [one_mul, InnerProductSpace.isTightFrame_iff] using
      isHilbertFrame_weightedSigma_of_isFusionFrameWithBounds hV.isFusionFrameWithBounds
        zero_lt_one le_rfl h1 (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  · simpa only [div_one, isTightFusionFrameWithBound_iff] using
      isFusionFrameWithBounds_of_isHilbertFrame_weightedSigma hv zero_lt_one le_rfl h1
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (InnerProductSpace.isTightFrame_iff.mp hgl)

end CompleteSystems

end FusionFrameSystems

/-! ### Weight Bounds and Semi-Normalization -/

section Weights

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- For a `B_V`-Bessel fusion sequence `(V, v)`, any index `i` with `V_i ≠ ⊥` satisfies
`v_i ≤ √B_V`. -/
theorem IsBesselFusionSeqWithBound.weight_le_sqrt_of_ne_bot {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {B_V : ℝ}
    (hV : IsBesselFusionSeqWithBound V v B_V) {i : I} (hne : V i ≠ ⊥) :
    v i ≤ Real.sqrt B_V := by
  obtain ⟨f, hfmem, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnorm_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf0)
  have hle := hV.isGBesselWithBound.norm_apply_sq_le i f
  rw [norm_fusionGFamily_apply_sq', (V i).starProjection_eq_self_iff.mpr hfmem] at hle
  have hv_sq : v i ^ 2 ≤ B_V := le_of_mul_le_mul_right hle hnorm_pos
  rw [← Real.sqrt_sq (hV.weight_pos i).le]
  exact Real.sqrt_le_sqrt hv_sq

/-- For any Bessel fusion sequence `(V, v)` with Bessel fusion bound `B_V` and nonzero subspaces
`V_i ≠ ⊥`, every weight satisfies `v_i ≤ √B_V`. -/
theorem IsBesselFusionSeqWithBound.weight_le_sqrt {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {B_V : ℝ}
    (hV : IsBesselFusionSeqWithBound V v B_V) (hne : ∀ i, V i ≠ ⊥) (i : I) :
    v i ≤ Real.sqrt B_V :=
  hV.weight_le_sqrt_of_ne_bot (hne i)

private lemma inv_pow_two_sq_eq (n : ℕ) :
    ((2 : ℝ) ^ (-(n + 1 : ℤ))) ^ 2 = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
  have hcast : (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have heq : (2 : ℝ) ^ (-(n + 1 : ℤ)) = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [hcast, zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  rw [heq, ← pow_mul, mul_comm (n + 1) 2, pow_mul, pow_succ']
  norm_num

private lemma tsum_inv_pow_two_sq :
    (∑' n : ℕ, ((2 : ℝ) ^ (-(n + 1 : ℤ))) ^ 2) = 1 / 3 := by
  simp_rw [inv_pow_two_sq_eq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma summable_inv_pow_two_sq :
    Summable (fun n : ℕ ↦ ((2 : ℝ) ^ (-(n + 1 : ℤ))) ^ 2) := by
  simp_rw [inv_pow_two_sq_eq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma inv_sqrt_two_sq_eq (n : ℕ) :
    ((1 / Real.sqrt 2) ^ (n + 1)) ^ 2 = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [← pow_mul, mul_comm (n + 1) 2, pow_mul, div_pow, one_pow,
    Real.sq_sqrt (by norm_num), pow_succ']

private lemma tsum_inv_sqrt_two_sq :
    (∑' n : ℕ, ((1 / Real.sqrt 2) ^ (n + 1)) ^ 2) = 1 := by
  simp_rw [inv_sqrt_two_sq_eq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma summable_inv_sqrt_two_sq :
    Summable (fun n : ℕ ↦ ((1 / Real.sqrt 2) ^ (n + 1)) ^ 2) := by
  simp_rw [inv_sqrt_two_sq_eq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- Counterexample witness: `(H, 2^{-(n+1)})_{n ∈ ℕ}` is a `(1/3)`-tight fusion frame for `H`. -/
theorem isTightFusionFrameWithBound_one_third_inv_pow_two :
    IsTightFusionFrameWithBound (fun _ : ℕ ↦ (⊤ : Submodule 𝕜 H))
      (fun n : ℕ ↦ (2 : ℝ) ^ (-(n + 1 : ℤ))) (1 / 3) := by
  rw [isTightFusionFrameWithBound_iff, isFusionFrameWithBounds_iff,
    InnerProductSpace.isGFrameWithBounds_iff]
  refine ⟨fun n ↦ by positivity, by norm_num, le_rfl, fun f ↦ ?_⟩
  simp only [norm_fusionGFamily_apply_sq', Submodule.starProjection_top,
    ContinuousLinearMap.id_apply]
  have hs : Summable (fun n : ℕ ↦ ((2 : ℝ) ^ (-(n + 1 : ℤ))) ^ 2 * ‖f‖ ^ 2) :=
    summable_inv_pow_two_sq.mul_right _
  have hts : (∑' n : ℕ, ((2 : ℝ) ^ (-(n + 1 : ℤ))) ^ 2 * ‖f‖ ^ 2) = (1 / 3) * ‖f‖ ^ 2 := by
    rw [tsum_mul_right, tsum_inv_pow_two_sq]
  exact ⟨hs, hts.ge, hts.le⟩

/-- On any nontrivial Hilbert space `H`, `(H, 2^{-(n+1)})_{n ∈ ℕ}` is not a Parseval fusion frame
since `∑_{n=0}^∞ 4^{-(n+1)} = 1/3 ≠ 1`. -/
theorem not_isParsevalFusionFrame_inv_pow_two [Nontrivial H] :
    ¬ IsParsevalFusionFrame (fun _ : ℕ ↦ (⊤ : Submodule 𝕜 H))
      (fun n : ℕ ↦ (2 : ℝ) ^ (-(n + 1 : ℤ))) := by
  intro hP
  obtain ⟨f, hf⟩ := exists_ne (0 : H)
  have h1 := ((isParsevalFusionFrame_iff.mp hP).isGFrameWithBounds.lower_le f)
  have hts : (∑' n : ℕ, ‖FusionFrame.fusionGFamily (fun _ : ℕ ↦ (⊤ : Submodule 𝕜 H))
      (fun n : ℕ ↦ (2 : ℝ) ^ (-(n + 1 : ℤ))) n f‖ ^ 2) = (1 / 3) * ‖f‖ ^ 2 := by
    simp only [norm_fusionGFamily_apply_sq', Submodule.starProjection_top,
      ContinuousLinearMap.id_apply, tsum_mul_right, tsum_inv_pow_two_sq]
  rw [hts, one_mul] at h1
  have hf_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  linarith

/-- The weights `(2^{-(n+1)})_{n ∈ ℕ}` are not semi-normalized. -/
theorem not_isSemiNormalizedWeights_inv_pow_two (m M : ℝ) :
    ¬ IsSemiNormalizedWeights (fun n : ℕ ↦ (2 : ℝ) ^ (-(n + 1 : ℤ))) m M := by
  intro hw
  obtain ⟨hm, _, hbound⟩ := isSemiNormalizedWeights_iff.mp hw
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hm (by norm_num : (1 / 2 : ℝ) < 1)
  have hle := (hbound n).1
  have hcast : (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have heq : (2 : ℝ) ^ (-(n + 1 : ℤ)) = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [hcast, zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  rw [heq] at hle
  have hlt : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n)
  linarith

/-- `(H, (1 / √2)^{n+1})_{n ∈ ℕ}` is a Parseval fusion frame for `H`. -/
theorem isParsevalFusionFrame_inv_sqrt_two :
    IsParsevalFusionFrame (fun _ : ℕ ↦ (⊤ : Submodule 𝕜 H))
      (fun n : ℕ ↦ (1 / Real.sqrt 2) ^ (n + 1)) := by
  rw [isParsevalFusionFrame_iff, isFusionFrameWithBounds_iff,
    InnerProductSpace.isGFrameWithBounds_iff]
  refine ⟨fun n ↦ by positivity, zero_lt_one, le_rfl, fun f ↦ ?_⟩
  simp only [norm_fusionGFamily_apply_sq', Submodule.starProjection_top,
    ContinuousLinearMap.id_apply]
  have hs : Summable (fun n : ℕ ↦ ((1 / Real.sqrt 2) ^ (n + 1)) ^ 2 * ‖f‖ ^ 2) :=
    summable_inv_sqrt_two_sq.mul_right _
  have hts : (∑' n : ℕ, ((1 / Real.sqrt 2) ^ (n + 1)) ^ 2 * ‖f‖ ^ 2) = 1 * ‖f‖ ^ 2 := by
    rw [tsum_mul_right, tsum_inv_sqrt_two_sq]
  exact ⟨hs, hts.ge, hts.le⟩

/-- The Parseval fusion frame weights `((1 / √2)^{n+1})_{n ∈ ℕ}` are not semi-normalized. -/
theorem not_isSemiNormalizedWeights_inv_sqrt_two (m M : ℝ) :
    ¬ IsSemiNormalizedWeights (fun n : ℕ ↦ (1 / Real.sqrt 2) ^ (n + 1)) m M := by
  intro hw
  obtain ⟨hm, _, hbound⟩ := isSemiNormalizedWeights_iff.mp hw
  have hr_pos : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
  have hr_lt : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hm hr_lt
  have hle := (hbound n).1
  have hlt : (1 / Real.sqrt 2 : ℝ) ^ (n + 1) < (1 / Real.sqrt 2 : ℝ) ^ n :=
    pow_lt_pow_right_of_lt_one₀ hr_pos hr_lt (Nat.lt_succ_self n)
  linarith

/-- Scaling a `B`-Bessel fusion sequence by semi-normalized weights `m ≤ w_i ≤ M` multiplies the
Bessel bound by `M ^ 2`. -/
theorem IsBesselFusionSeqWithBound.mul_semiNormalized
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v w : I → ℝ} {B m M : ℝ}
    (hV : IsBesselFusionSeqWithBound V v B) (hw : IsSemiNormalizedWeights w m M) :
    IsBesselFusionSeqWithBound V (fun i ↦ v i * w i) (M ^ 2 * B) := by
  obtain ⟨hm, hmM, hwb⟩ := isSemiNormalizedWeights_iff.mp hw
  have hM : 0 < M := hm.trans_le hmM
  rw [isBesselFusionSeqWithBound_iff, InnerProductSpace.isGBesselWithBound_iff]
  refine ⟨mul_pos (sq_pos_of_pos hM) hV.pos,
    fun i ↦ mul_pos (hV.weight_pos i) (hm.trans_le (hwb i).1),
    (mul_pos (sq_pos_of_pos hM) hV.pos).le, fun f ↦ ?_⟩
  simp only [norm_fusionGFamily_apply_sq']
  have hterm : ∀ i, (v i * w i) ^ 2 * ‖(V i).starProjection f‖ ^ 2 ≤
      M ^ 2 * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := fun i ↦ by
    have hwi : w i ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (hm.le.trans (hwb i).1) (hwb i).2 2
    calc (v i * w i) ^ 2 * ‖(V i).starProjection f‖ ^ 2
        = w i ^ 2 * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := by ring
      _ ≤ M ^ 2 * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hwi (by positivity)
  have hs0 : Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := by
    simpa only [norm_fusionGFamily_apply_sq'] using hV.isGBesselWithBound.summable f
  have hs : Summable (fun i ↦ (v i * w i) ^ 2 * ‖(V i).starProjection f‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm (hs0.const_smul (M ^ 2))
  refine ⟨hs, ?_⟩
  calc (∑' i, (v i * w i) ^ 2 * ‖(V i).starProjection f‖ ^ 2)
      ≤ ∑' i, M ^ 2 * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) :=
        hs.tsum_le_tsum hterm (hs0.const_smul (M ^ 2))
    _ = M ^ 2 * ∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 := tsum_mul_left
    _ ≤ M ^ 2 * (B * ‖f‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
        simpa only [norm_fusionGFamily_apply_sq'] using hV.isGBesselWithBound.tsum_le f
    _ = (M ^ 2 * B) * ‖f‖ ^ 2 := by ring

/-- Scaling an `(A, B)`-fusion frame by semi-normalized weights `m ≤ w_i ≤ M` yields an
`(m ^ 2 * A, M ^ 2 * B)`-fusion frame. -/
theorem IsFusionFrameWithBounds.mul_semiNormalized
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v w : I → ℝ} {A B m M : ℝ}
    (hV : IsFusionFrameWithBounds V v A B) (hw : IsSemiNormalizedWeights w m M) :
    IsFusionFrameWithBounds V (fun i ↦ v i * w i) (m ^ 2 * A) (M ^ 2 * B) := by
  have hBess := hV.isBesselFusionSeqWithBound.mul_semiNormalized hw
  obtain ⟨hm, hmM, hwb⟩ := isSemiNormalizedWeights_iff.mp hw
  have hlow_le : m ^ 2 * A ≤ M ^ 2 * B :=
    mul_le_mul (pow_le_pow_left₀ hm.le hmM 2) hV.le hV.lower_pos.le (sq_nonneg M)
  rw [isFusionFrameWithBounds_iff, InnerProductSpace.isGFrameWithBounds_iff]
  refine ⟨fun i ↦ hBess.weight_pos i, mul_pos (sq_pos_of_pos hm) hV.lower_pos, hlow_le,
    fun f ↦ ?_⟩
  have hs0 : Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := by
    simpa only [norm_fusionGFamily_apply_sq'] using hV.isGFrameWithBounds.summable f
  have hs : Summable (fun i ↦ ‖FusionFrame.fusionGFamily V (fun j ↦ v j * w j) i f‖ ^ 2) :=
    hBess.isGBesselWithBound.summable f
  refine ⟨hs, ?_, hBess.isGBesselWithBound.tsum_le f⟩
  have hterm : ∀ i, m ^ 2 * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤
      ‖FusionFrame.fusionGFamily V (fun j ↦ v j * w j) i f‖ ^ 2 := fun i ↦ by
    rw [norm_fusionGFamily_apply_sq']
    have hwi : m ^ 2 ≤ w i ^ 2 := pow_le_pow_left₀ hm.le (hwb i).1 2
    calc m ^ 2 * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2)
        ≤ w i ^ 2 * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hwi (by positivity)
      _ = (v i * w i) ^ 2 * ‖(V i).starProjection f‖ ^ 2 := by ring
  calc (m ^ 2 * A) * ‖f‖ ^ 2 = m ^ 2 * (A * ‖f‖ ^ 2) := by ring
    _ ≤ m ^ 2 * ∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg m)
        simpa only [norm_fusionGFamily_apply_sq'] using hV.isGFrameWithBounds.lower_le f
    _ = ∑' i, m ^ 2 * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := tsum_mul_left.symm
    _ ≤ ∑' i, ‖FusionFrame.fusionGFamily V (fun j ↦ v j * w j) i f‖ ^ 2 :=
        (hs0.const_smul (m ^ 2)).tsum_le_tsum hterm hs

private lemma isSemiNormalizedWeights_inv {I : Type*} {w : I → ℝ} {m M : ℝ}
    (hw : IsSemiNormalizedWeights w m M) :
    IsSemiNormalizedWeights (fun i ↦ (w i)⁻¹) M⁻¹ m⁻¹ := by
  obtain ⟨hm, hmM, hwb⟩ := isSemiNormalizedWeights_iff.mp hw
  have hM : 0 < M := hm.trans_le hmM
  rw [isSemiNormalizedWeights_iff]
  refine ⟨inv_pos.mpr hM, inv_anti₀ hm hmM, fun i ↦ ?_⟩
  exact ⟨inv_anti₀ (hm.trans_le (hwb i).1) (hwb i).2, inv_anti₀ hm (hwb i).1⟩

/-- For semi-normalized weights `(w_i)`, `(V, v)` is a fusion frame if and only if `(V, v * w)` is
a fusion frame. -/
theorem isFusionFrame_mul_weights_iff
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v w : I → ℝ} {m M : ℝ}
    (hw : IsSemiNormalizedWeights w m M) :
    IsFusionFrame V v ↔ IsFusionFrame V (fun i ↦ v i * w i) := by
  refine ⟨fun hV ↦ ?_, fun hVw ↦ ?_⟩
  · obtain ⟨A, B, hVb⟩ := isFusionFrame_iff.mp hV
    exact (hVb.mul_semiNormalized hw).isFusionFrame
  · obtain ⟨A, B, hVwb⟩ := isFusionFrame_iff.mp hVw
    have hres := hVwb.mul_semiNormalized (isSemiNormalizedWeights_inv hw)
    have hfun : (fun i ↦ v i * w i * (w i)⁻¹) = v := funext fun i ↦ by
      have hw' := isSemiNormalizedWeights_iff.mp hw
      have hwi : w i ≠ 0 := (hw'.1.trans_le (hw'.2.2 i).1).ne'
      field_simp [hwi]
    rw [hfun] at hres
    exact hres.isFusionFrame

/-- For semi-normalized weights `(w_i)`, `(V, v)` is a Bessel fusion sequence if and only if
`(V, v * w)` is a Bessel fusion sequence. -/
theorem isBesselFusionSeq_mul_weights_iff
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v w : I → ℝ} {m M : ℝ}
    (hw : IsSemiNormalizedWeights w m M) :
    IsBesselFusionSeq V v ↔ IsBesselFusionSeq V (fun i ↦ v i * w i) := by
  refine ⟨fun hV ↦ ?_, fun hVw ↦ ?_⟩
  · obtain ⟨B, hVb⟩ := isBesselFusionSeq_iff.mp hV
    exact isBesselFusionSeq_iff.mpr ⟨_, hVb.mul_semiNormalized hw⟩
  · obtain ⟨B, hVwb⟩ := isBesselFusionSeq_iff.mp hVw
    have hres := hVwb.mul_semiNormalized (isSemiNormalizedWeights_inv hw)
    have hfun : (fun i ↦ v i * w i * (w i)⁻¹) = v := funext fun i ↦ by
      have hw' := isSemiNormalizedWeights_iff.mp hw
      have hwi : w i ≠ 0 := (hw'.1.trans_le (hw'.2.2 i).1).ne'
      field_simp [hwi]
    rw [hfun] at hres
    exact isBesselFusionSeq_iff.mpr ⟨_, hres⟩

end Weights

end Papers.arxiv_2303_01202
