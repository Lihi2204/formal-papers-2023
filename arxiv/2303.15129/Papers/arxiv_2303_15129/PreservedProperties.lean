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

public import Papers.arxiv_2303_15129.Basic
public import Papers.arxiv_2303_15129.OperatorIdentities

/-!
# Properties Preserved in Fusion Frame Systems

Formalization of Section 4.2 of Lukas Köhldorfer and Peter Balazs, *On the relation of the
frame-related operators of fusion frame systems*, `arXiv:2303.15129v1`
(`main_arxiv.tex`, lines 763–853), proved under standard Lean
axioms over an arbitrary `RCLike` scalar field `𝕜` and arbitrary index types `ι`, `J i`.
(Corollary 4.12, is formalized in
`Papers/arxiv_2303_15129/TightnessConverses.lean`.)

## Main declarations

* Global versus fusion/local Riesz basis characterization and quantitative Riesz bounds:
  `isRieszBasis_globalFrame_iff`, `isRieszBasis_globalFrame_of_isFusionRieszBasisWithBounds`,
  `isFusionRieszBasisWithBounds_of_isRieszBasis_globalFrame`,
  `isRieszBasis_local_of_isRieszBasis_globalFrame`.
* Coincidence of centralized and distributed reconstruction for fusion Riesz bases and orthonormal
  fusion bases: `distributedDualFamily`, `distributedDualFamily_def`,
  `distributedDualFamily_apply`, `canonicalDualFrame_globalFrame_apply_eq`,
  `canonicalDualFrame_globalFrame_eq_distributedDualFamily`,
  `isFusionRieszBasisWithBounds_of_isOrthonormalFusionBasis`,
  `isFusionRieszBasis_of_isOrthonormalFusionBasis`,
  `canonicalDualFrame_globalFrame_of_isOrthonormalFusionBasis`.
* Frame operator inheritance for Parseval and tight local frames:
  `frameOperatorCLM_globalFrame_of_isParsevalFrame`, `isFusionFrame_sqrtTightWeight`,
  `frameOperatorCLM_globalFrame_of_isTightFrame_per_index` (together with
  `frameOperatorCLM_globalFrame_of_isTightFrame` in `OperatorIdentities`).
* Preservation of Parseval, tight, and painless RKHS structures between fusion and global frames:
  `isParsevalFusionFrame_iff_isParsevalFrame_globalFrame`,
  `isTightFusionFrameWithBound_iff_isTightFrame_globalFrame`,
  `isTightFusionFrame_iff_exists_isTightFrame_globalFrame`,
  `isPainlessFusionFrame_iff_isPainlessFrame_globalFrame_of_isParsevalFrame`,
  `isPainlessFusionFrame_iff_isPainlessFrame_globalFrame_of_isTightFrame`.
* Concrete non-degenerate fusion frame system witness on `EuclideanSpace ℂ (Fin 3)`:
  `exists_nontrivial_fusionFrameSystem_euclideanFinThree`.

## Source correspondence

Cites `main_arxiv.tex` (Section 4.2):
* Theorem 4.8 (`\label{great2}`, lines 769–786): `isRieszBasis_globalFrame_iff`,
  `isRieszBasis_globalFrame_of_isFusionRieszBasisWithBounds`,
  `isFusionRieszBasisWithBounds_of_isRieszBasis_globalFrame`,
  `isRieszBasis_local_of_isRieszBasis_globalFrame`.
* Line 788 and Theorem 4.9 (`\label{fusframesysthm}`, lines 788–808): `distributedDualFamily`,
  `canonicalDualFrame_globalFrame_apply_eq`,
  `canonicalDualFrame_globalFrame_eq_distributedDualFamily`,
  `isFusionRieszBasisWithBounds_of_isOrthonormalFusionBasis`,
  `isFusionRieszBasis_of_isOrthonormalFusionBasis`,
  `canonicalDualFrame_globalFrame_of_isOrthonormalFusionBasis`.
* Corollary 4.10 (`\label{structures}`, lines 828–839):
  `frameOperatorCLM_globalFrame_of_isParsevalFrame` (part 1),
  `frameOperatorCLM_globalFrame_of_isTightFrame` (part 2, in `OperatorIdentities`),
  `isFusionFrame_sqrtTightWeight` and `frameOperatorCLM_globalFrame_of_isTightFrame_per_index`
  (part 3).
* Corollary 4.11 (`\label{structures2}`, lines 845–853):
  `isParsevalFusionFrame_iff_isParsevalFrame_globalFrame` (part 1),
  `isTightFusionFrameWithBound_iff_isTightFrame_globalFrame` (part 2),
  `isTightFusionFrame_iff_exists_isTightFrame_globalFrame` (part 3),
  `isPainlessFusionFrame_iff_isPainlessFrame_globalFrame_of_isParsevalFrame` (part 4),
  `isPainlessFusionFrame_iff_isPainlessFrame_globalFrame_of_isTightFrame` (part 5).

## Formalization Notes

None. (Corollary 4.12, is formalized in
`Papers/arxiv_2303_15129/TightnessConverses.lean`.)
-/

public section

open Filter Set ContinuousLinearMap InnerProductSpace PaperLib.InnerProductSpace
open scoped ENNReal NNReal InnerProduct InnerProductSpace ComplexConjugate lp Topology

namespace Papers.arxiv_2303_15129

section PreservedProperties

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ}
  {J : ι → Type*} {φ : ∀ i, J i → V i} {A B α_V β_V α_g β_g : ℝ}

private lemma frameOperatorCLM_eq_gFrameCLM_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {κ : Type*} (ψ : κ → E) :
    frameOperatorCLM 𝕜 ψ = gFrameCLM (scalarGFamily 𝕜 ψ) := by
  rw [frameOperatorCLM_def, frameSynthesisCLM_def, frameAnalysisCLM_def, gFrameCLM_def]

private lemma isRieszBasis_iff_bijective_frameSynthesisCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {κ : Type*} {ψ : κ → E}
    (hB : ∃ B₀, IsBesselFamily 𝕜 ψ B₀) :
    (∃ α β, IsRieszBasis 𝕜 ψ α β) ↔ Function.Bijective (frameSynthesisCLM 𝕜 ψ) := by
  have hiff : (∃ α β, IsRieszBasis 𝕜 ψ α β) ↔
      ∃ D : lp (fun _ : κ ↦ 𝕜) 2 →L[𝕜] E,
        (∀ c, HasSum (fun i ↦ c i • ψ i) (D c)) ∧ Function.Bijective D :=
    (isRieszBasis_tfae 𝕜 ψ).out 1 2
  rw [hiff]
  refine ⟨fun ⟨D, hD, hbij⟩ ↦ ?_, fun hbij ↦ ⟨frameSynthesisCLM 𝕜 ψ,
    hasSum_frameSynthesisCLM hB, hbij⟩⟩
  have heq : D = frameSynthesisCLM 𝕜 ψ := ContinuousLinearMap.ext fun c ↦
    (hD c).unique (hasSum_frameSynthesisCLM hB c)
  exact heq ▸ hbij

private lemma isFusionRieszBasis_iff_bijective_fusionSynthesisCLM
    (hB : IsBesselFusionSequence V v) :
    IsFusionRieszBasis V v ↔ Function.Bijective (fusionSynthesisCLM V v) := by
  have hv : ∀ i, 0 < v i := (isBesselFusionSequence_iff_isGBessel.mp hB).1
  have hiff : IsFusionRieszBasis V v ↔
      ∃ D : lp (fun i ↦ V i) 2 →L[𝕜] H,
        (∀ g, HasSum (fun i ↦ (v i : 𝕜) • (g i : H)) (D g)) ∧ Function.Bijective D :=
    (isFusionRieszBasis_tfae (𝕜 := 𝕜) (V := V) hv).out 1 2
  rw [hiff]
  refine ⟨fun ⟨D, hD, hbij⟩ ↦ ?_, fun hbij ↦ ⟨fusionSynthesisCLM V v,
    hasSum_fusionSynthesisCLM hB, hbij⟩⟩
  have heq : D = fusionSynthesisCLM V v := ContinuousLinearMap.ext fun g ↦
    (hD g).unique (hasSum_fusionSynthesisCLM hB g)
  exact heq ▸ hbij

private lemma bessel_of_exists_frame {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {κ : Type*} {ψ : κ → E} (hψ : ∃ A₀ B₀, IsHilbertFrame 𝕜 ψ A₀ B₀) :
    ∃ B₀, IsBesselFamily 𝕜 ψ B₀ :=
  let ⟨_, B₀, hAB⟩ := hψ; ⟨B₀, hAB.isBesselFamily⟩

/-! ### Riesz basis preservation and quantitative Riesz bounds -/

/-- In a fusion frame system, the global frame `globalFrame V v φ` is a Riesz basis for `H` if and
only if `(V, v)` is a fusion Riesz basis for `H` and every local frame `φ i` is a Riesz basis for
`V i`. -/
theorem isRieszBasis_globalFrame_iff (h : IsFusionFrameSystem V v φ) :
    (∃ α β, IsRieszBasis 𝕜 (globalFrame V v φ) α β) ↔
      IsFusionRieszBasis V v ∧ ∀ i, ∃ α β, IsRieszBasis 𝕜 (φ i) α β := by
  rw [isRieszBasis_iff_bijective_frameSynthesisCLM
      (bessel_of_exists_frame h.exists_isHilbertFrame_globalFrame),
    isFusionRieszBasis_iff_bijective_fusionSynthesisCLM h.isFusionFrame.isBesselFusionSequence]
  constructor
  · intro hbij_glob
    have hinj_block : Function.Injective (localSynthesisBlockCLM h) := by
      intro x y hxy
      have hU : ∀ z, (sigmaL2Equiv (𝕜 := 𝕜) J).toContinuousLinearEquiv.toContinuousLinearMap
          ((sigmaL2Equiv (𝕜 := 𝕜) J).symm z) = z := fun z ↦
        (sigmaL2Equiv (𝕜 := 𝕜) J).apply_symm_apply z
      have hglob_eq : frameSynthesisCLM 𝕜 (globalFrame V v φ) ((sigmaL2Equiv (𝕜 := 𝕜) J).symm x) =
          frameSynthesisCLM 𝕜 (globalFrame V v φ) ((sigmaL2Equiv (𝕜 := 𝕜) J).symm y) := by
        rw [frameSynthesisCLM_globalFrame h, comp_apply, comp_apply, comp_apply, comp_apply,
          hU x, hU y, hxy]
      exact (sigmaL2Equiv (𝕜 := 𝕜) J).symm.injective (hbij_glob.1 hglob_eq)
    have hinj_loc : ∀ i, Function.Injective (frameSynthesisCLM 𝕜 (φ i)) := by
      rw [← injective_blockDiagCLM_iff _ (isCompletelyBounded_localSynthesis h),
        ← localSynthesisBlockCLM_def]
      exact hinj_block
    have hsurj_loc : ∀ i, Function.Surjective (frameSynthesisCLM 𝕜 (φ i)) :=
      surjective_of_surjective_blockDiagCLM _ (isCompletelyBounded_localSynthesis h)
        (localSynthesisBlockCLM_def h ▸ surjective_localSynthesisBlockCLM h)
    have hφ : ∀ i, ∃ α β, IsRieszBasis 𝕜 (φ i) α β := fun i ↦
      (isRieszBasis_iff_bijective_frameSynthesisCLM
        (bessel_of_exists_frame (h.exists_localFrame_bounds i))).mpr ⟨hinj_loc i, hsurj_loc i⟩
    have hbij_dual : Function.Bijective (localDualAnalysisBlockCLM h) := by
      rw [← localSynthesisBlockCLE_symm_toContinuousLinearMap h hφ]
      exact (localSynthesisBlockCLE h hφ).symm.bijective
    have hbij_V : Function.Bijective (fusionSynthesisCLM V v) := by
      rw [fusionSynthesisCLM_eq_globalFrame h]
      exact hbij_glob.comp ((sigmaL2Equiv (𝕜 := 𝕜) J).symm.bijective.comp hbij_dual)
    exact ⟨hbij_V, hφ⟩
  · rintro ⟨hbij_V, hφ⟩
    rw [frameSynthesisCLM_globalFrame h]
    exact hbij_V.comp ((bijective_localSynthesisBlockCLM h hφ).comp
      (sigmaL2Equiv (𝕜 := 𝕜) J).bijective)

/-- Quantitative forward Riesz bounds in an `(A, B)`-bounded fusion frame system: if `(V, v)` is an
`(α_V, β_V)`-fusion Riesz basis and every local frame `φ i` is a Riesz basis, then
`globalFrame V v φ` is an `(α_V * A, β_V * B)`-Riesz basis. -/
theorem isRieszBasis_globalFrame_of_isFusionRieszBasisWithBounds
    (h : IsFusionFrameSystemWithBounds V v φ A B)
    (hV : IsFusionRieszBasisWithBounds V v α_V β_V)
    (hφ : ∀ i, ∃ α β, IsRieszBasis 𝕜 (φ i) α β) :
    IsRieszBasis 𝕜 (globalFrame V v φ) (α_V * A) (β_V * B) :=
  isRieszBasis_iff_exists_isRieszBasis_and_isHilbertFrame.mpr
    ⟨(isRieszBasis_globalFrame_iff h.isFusionFrameSystem).mpr ⟨hV.isFusionRieszBasis, hφ⟩,
      h.isHilbertFrame_globalFrame hV.isFusionFrameWithBounds⟩

/-- Quantitative converse fusion Riesz bounds in an `(A, B)`-bounded fusion frame system: if
`globalFrame V v φ` is an `(α_g, β_g)`-Riesz basis, then `(V, v)` is an `(α_g / B, β_g / A)`-fusion
Riesz basis. -/
theorem isFusionRieszBasisWithBounds_of_isRieszBasis_globalFrame
    (h : IsFusionFrameSystemWithBounds V v φ A B)
    (hg : IsRieszBasis 𝕜 (globalFrame V v φ) α_g β_g) :
    IsFusionRieszBasisWithBounds V v (α_g / B) (β_g / A) := by
  obtain ⟨hg_rb, hg_fr⟩ := isRieszBasis_iff_exists_isRieszBasis_and_isHilbertFrame.mp hg
  exact isFusionRieszBasisWithBounds_iff_isFusionRieszBasis_and_isFusionFrameWithBounds.mpr
    ⟨((isRieszBasis_globalFrame_iff h.isFusionFrameSystem).mp hg_rb).1,
      isFusionFrameWithBounds_of_isHilbertFrame_globalFrame h.weight_pos h.lower_pos h.le
        h.localFrame hg_fr⟩

/-- If `globalFrame V v φ` is a Riesz basis in a fusion frame system, then every local frame `φ i`
is a Riesz basis for `V i`. -/
theorem isRieszBasis_local_of_isRieszBasis_globalFrame
    (h : IsFusionFrameSystem V v φ) (hg : ∃ α_g β_g, IsRieszBasis 𝕜 (globalFrame V v φ) α_g β_g)
    (i : ι) : ∃ α β, IsRieszBasis 𝕜 (φ i) α β :=
  ((isRieszBasis_globalFrame_iff h).mp hg).2 i

/-! ### Coincidence of centralized and distributed dual families -/

/-- The distributed dual family `(S_V⁻¹ (S_{φ^{(i)}}⁻¹ (v_i • φ_{ij})))_{i, j}` indexed by
`Σ i, J i`, whose inner-product expansion realizes distributed reconstruction in a fusion frame
system. -/
noncomputable def distributedDualFamily (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) {J : ι → Type*} (φ : ∀ i, J i → V i) : (Σ i, J i) → H :=
  fun p ↦ Ring.inverse (fusionFrameCLM V v)
    ((Ring.inverse (frameOperatorCLM 𝕜 (φ p.1)) ((v p.1 : 𝕜) • φ p.1 p.2) : V p.1) : H)

/-- Definitional equation for `distributedDualFamily`. -/
theorem distributedDualFamily_def (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) {J : ι → Type*} (φ : ∀ i, J i → V i) :
    distributedDualFamily V v φ = fun p ↦ Ring.inverse (fusionFrameCLM V v)
      ((Ring.inverse (frameOperatorCLM 𝕜 (φ p.1)) ((v p.1 : 𝕜) • φ p.1 p.2) : V p.1) : H) := by
  rfl

/-- Pointwise evaluation of `distributedDualFamily` at `p : Σ i, J i`. -/
@[simp, grind =] theorem distributedDualFamily_apply (V : ι → Submodule 𝕜 H)
    [∀ i, CompleteSpace (V i)] (v : ι → ℝ) {J : ι → Type*} (φ : ∀ i, J i → V i) (p : Σ i, J i) :
    distributedDualFamily V v φ p = Ring.inverse (fusionFrameCLM V v)
      ((Ring.inverse (frameOperatorCLM 𝕜 (φ p.1)) ((v p.1 : 𝕜) • φ p.1 p.2) : V p.1) : H) := by
  rfl

/-- In a fusion frame system whose underlying fusion frame `(V, v)` is a fusion Riesz basis, the
inverse global frame operator maps each global frame vector `v_i • φ_{ij}` to
`S_V⁻¹ (S_{φ^{(i)}}⁻¹ (v_i • φ_{ij}))`. -/
theorem canonicalDualFrame_globalFrame_apply_eq (h : IsFusionFrameSystem V v φ)
    (hR : IsFusionRieszBasis V v) (i : ι) (j : J i) :
    Ring.inverse (frameOperatorCLM 𝕜 (globalFrame V v φ)) (globalFrame V v φ ⟨i, j⟩) =
      Ring.inverse (fusionFrameCLM V v)
        ((Ring.inverse (frameOperatorCLM 𝕜 (φ i)) ((v i : 𝕜) • φ i j) : V i) : H) := by
  classical
  have hcoe : globalFrame V v φ ⟨i, j⟩ = (((v i : 𝕜) • φ i j : V i) : H) := by
    rw [globalFrame_apply, Submodule.coe_smul_of_tower]
  have hDinv : (fusionSynthesisEquiv hR).symm (globalFrame V v φ ⟨i, j⟩) =
      lp.single 2 i (φ i j) := by
    rw [hcoe, fusionSynthesisEquiv_symm_coe_eq_single hR i ((v i : 𝕜) • φ i j), smul_smul,
      ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, inv_mul_cancel₀ (hR.weight_pos i).ne',
      RCLike.ofReal_one, one_smul]
  have hloc : localFrameInvBlockCLM h (lp.single 2 i (φ i j)) =
      lp.single 2 i (Ring.inverse (frameOperatorCLM 𝕜 (φ i)) (φ i j)) := by
    rw [localFrameInvBlockCLM_def, blockDiagCLM_single]
  have hCinv := DFunLike.congr_fun (fusionAnalysisEquiv_symm_toCLM hR)
    (lp.single 2 i (Ring.inverse (frameOperatorCLM 𝕜 (φ i)) (φ i j)))
  rw [ContinuousLinearEquiv.coe_coe, comp_apply,
    fusionSynthesisCLM_single h.isFusionFrame.isBesselFusionSequence,
    ← Submodule.coe_smul_of_tower, ← map_smul] at hCinv
  rw [ringInverse_frameOperatorCLM_globalFrame_of_isFusionRieszBasis h hR, comp_apply, comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, hDinv, hloc, hCinv]

/-- In a fusion frame system whose underlying fusion frame `(V, v)` is a fusion Riesz basis, the
canonical dual frame of `globalFrame V v φ` coincides with `distributedDualFamily V v φ`. -/
theorem canonicalDualFrame_globalFrame_eq_distributedDualFamily
    (h : IsFusionFrameSystem V v φ) (hR : IsFusionRieszBasis V v) :
    canonicalDualFrame 𝕜 (globalFrame V v φ) = distributedDualFamily V v φ := by
  ext ⟨i, j⟩
  rw [canonicalDualFrame_apply, distributedDualFamily_apply]
  exact canonicalDualFrame_globalFrame_apply_eq h hR i j

omit [CompleteSpace H] [∀ i, CompleteSpace (V i)] in
private lemma pythagoras_sum_subspaces (hV : Pairwise (fun i j ↦ V i ⟂ V j))
    (s : Finset ι) (f : ∀ i, V i) :
    ‖∑ j ∈ s, (f j : H)‖ ^ 2 = ∑ j ∈ s, ‖(f j : H)‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
  simp_rw [inner_sum]
  have hdiag : ∀ i ∈ s, ∑ j ∈ s, ⟪(f i : H), (f j : H)⟫_𝕜 = ⟪(f i : H), (f i : H)⟫_𝕜 := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      exact (hV hji.symm).inner_eq (f i).2 (f j).2
    · intro hni
      exact (hni hi).elim
  rw [Finset.sum_congr rfl hdiag, map_sum]
  simp_rw [inner_self_eq_norm_sq]

omit [CompleteSpace H] in
private lemma starProjection_eq_zero_of_mem_orthogonal {K : Submodule 𝕜 H} [CompleteSpace K]
    {u : H} (hu : u ∈ Kᗮ) : K.starProjection u = 0 := by
  rw [← K.coe_orthogonalProjectionOnto_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hu,
    ZeroMemClass.coe_zero]

omit [CompleteSpace H] in
/-- Any `(A, B)`-fusion frame whose subspaces form an orthonormal fusion basis is an `(A, B)`-fusion
Riesz basis. -/
theorem isFusionRieszBasisWithBounds_of_isOrthonormalFusionBasis
    (hF : IsFusionFrameWithBounds V v A B) (hV : IsOrthonormalFusionBasis V) :
    IsFusionRieszBasisWithBounds V v A B := by
  classical
  refine isFusionRieszBasisWithBounds_iff.mpr
    ⟨hF.weight_pos, hV.iSup_topologicalClosure_eq_top, hF.lower_pos, hF.le, fun s f ↦ ?_⟩
  let g : H := ∑ j ∈ s, (f j : H)
  have hg_norm : ‖g‖ ^ 2 = ∑ j ∈ s, ‖(f j : H)‖ ^ 2 :=
    pythagoras_sum_subspaces hV.pairwise_isOrtho s f
  have hvg_norm : ‖∑ j ∈ s, (v j : 𝕜) • (f j : H)‖ ^ 2 = ∑ j ∈ s, v j ^ 2 * ‖(f j : H)‖ ^ 2 := by
    have hpyth := pythagoras_sum_subspaces hV.pairwise_isOrtho s (fun j ↦ (v j : 𝕜) • f j)
    simp only [Submodule.coe_smul_of_tower, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (hF.weight_pos _), mul_pow] at hpyth
    exact hpyth
  have hproj : ∀ i : ι, (V i).starProjection g = if i ∈ s then (f i : H) else 0 := by
    intro i
    rw [map_sum]
    have hterm : ∀ j ∈ s, (V i).starProjection (f j : H) = if j = i then (f i : H) else 0 := by
      intro j _
      rcases eq_or_ne j i with rfl | hji
      · simp [Submodule.starProjection_eq_self_iff.mpr (f j).2]
      · rw [starProjection_eq_zero_of_mem_orthogonal
          (Submodule.isOrtho_iff_le.mp (hV.pairwise_isOrtho hji) (f j).2)]
        simp [hji]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hi <;> simp [hi]
  have htsum : (∑' i : ι, v i ^ 2 * ‖(V i).starProjection g‖ ^ 2) =
      ∑ j ∈ s, v j ^ 2 * ‖(f j : H)‖ ^ 2 := by
    rw [tsum_eq_sum (s := s)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [hproj j, hj]
    · intro i hi
      simp [hproj i, hi]
  have hlo := hF.lower_le g
  have hhi := hF.le_upper g
  rw [hg_norm, htsum, ← hvg_norm] at hlo hhi
  exact ⟨hlo, hhi⟩

omit [CompleteSpace H] in
/-- Any fusion frame whose subspaces form an orthonormal fusion basis is a fusion Riesz basis. -/
theorem isFusionRieszBasis_of_isOrthonormalFusionBasis
    (hF : IsFusionFrame V v) (hV : IsOrthonormalFusionBasis V) :
    IsFusionRieszBasis V v :=
  let ⟨_, _, hAB⟩ := isFusionFrame_iff.mp hF
  (isFusionRieszBasisWithBounds_of_isOrthonormalFusionBasis hAB hV).isFusionRieszBasis

/-- In a fusion frame system whose subspaces `V` form an orthonormal fusion basis, the canonical
dual frame of `globalFrame V v φ` coincides with `distributedDualFamily V v φ`. -/
theorem canonicalDualFrame_globalFrame_of_isOrthonormalFusionBasis
    (h : IsFusionFrameSystem V v φ) (hV : IsOrthonormalFusionBasis V) :
    canonicalDualFrame 𝕜 (globalFrame V v φ) = distributedDualFamily V v φ :=
  canonicalDualFrame_globalFrame_eq_distributedDualFamily h
    (isFusionRieszBasis_of_isOrthonormalFusionBasis h.isFusionFrame hV)

/-! ### Frame operator inheritance for Parseval and tight local frames -/

/-- If every local frame `φ i` in a fusion frame system is Parseval, then the global frame operator
coincides with the fusion frame operator: `S_{vφ} = S_V`. -/
theorem frameOperatorCLM_globalFrame_of_isParsevalFrame (h : IsFusionFrameSystem V v φ)
    (hParseval : ∀ i, IsParsevalFrame 𝕜 (φ i)) :
    frameOperatorCLM 𝕜 (globalFrame V v φ) = fusionFrameCLM V v := by
  have hTight : ∀ i, IsTightFrame 𝕜 (φ i) 1 :=
    fun i ↦ isTightFrame_iff.mpr (isParsevalFrame_iff.mp (hParseval i))
  simpa using frameOperatorCLM_globalFrame_of_isTightFrame h hTight

omit [CompleteSpace H] in
/-- In a fusion frame system where each local frame `φ i` is `(A_i i)`-tight, the rescaled subspace
family `(V, fun i ↦ √(A_i i) * v i)` is automatically a fusion frame without any extra boundedness
assumption on `A_i`. -/
theorem isFusionFrame_sqrtTightWeight (h : IsFusionFrameSystem V v φ) {A_i : ι → ℝ}
    (hTight : ∀ i, IsTightFrame 𝕜 (φ i) (A_i i)) :
    IsFusionFrame V (fun i ↦ Real.sqrt (A_i i) * v i) := by
  obtain ⟨A₀, B₀, hS⟩ := isFusionFrameSystem_iff.mp h
  obtain ⟨A_V, B_V, hV⟩ := isFusionFrame_iff.mp hS.isFusionFrame
  have hAi_pos : ∀ i, 0 < A_i i :=
    fun i ↦ (isHilbertFrame_iff.mp (isTightFrame_iff.mp (hTight i))).1
  have hw_pos : ∀ i, 0 < Real.sqrt (A_i i) * v i :=
    fun i ↦ mul_pos (Real.sqrt_pos.mpr (hAi_pos i)) (hS.weight_pos i)
  have hterm_bounds : ∀ (f : H) (i : ι),
      A₀ * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤
        (Real.sqrt (A_i i) * v i) ^ 2 * ‖(V i).starProjection f‖ ^ 2 ∧
      (Real.sqrt (A_i i) * v i) ^ 2 * ‖(V i).starProjection f‖ ^ 2 ≤
        B₀ * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := fun f i ↦ by
    rw [mul_pow, Real.sq_sqrt (hAi_pos i).le]
    by_cases hproj : (V i).starProjection f = 0
    · simp [hproj]
    · let g : V i := (V i).orthogonalProjectionOnto f
      have hg_pos : 0 < ‖g‖ ^ 2 := by
        change 0 < ‖(g : H)‖ ^ 2; rw [(V i).coe_orthogonalProjectionOnto_apply f]
        exact sq_pos_of_pos (norm_pos_iff.mpr hproj)
      have hloc_AB := (isHilbertFrame_iff.mp (hS.localFrame i)).2.2 g
      have hloc_Ai := (isHilbertFrame_iff.mp (isTightFrame_iff.mp (hTight i))).2.2 g
      have hA_le : A₀ ≤ A_i i := le_of_mul_le_mul_right (hloc_AB.2.1.trans hloc_Ai.2.2) hg_pos
      have hAi_le : A_i i ≤ B₀ := le_of_mul_le_mul_right (hloc_Ai.2.1.trans hloc_AB.2.2) hg_pos
      have hnonneg : 0 ≤ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 := by positivity
      rw [mul_assoc (A_i i)]
      exact ⟨mul_le_mul_of_nonneg_right hA_le hnonneg, mul_le_mul_of_nonneg_right hAi_le hnonneg⟩
  refine isFusionFrame_iff.mpr ⟨A₀ * A_V, B₀ * B_V, isFusionFrameWithBounds_iff.mpr
    ⟨hw_pos, mul_pos hS.lower_pos hV.lower_pos,
      mul_le_mul hS.le hV.le hV.lower_pos.le hS.upper_pos.le, fun f ↦ ?_⟩⟩
  have hsum_w : Summable (fun i ↦ (Real.sqrt (A_i i) * v i) ^ 2 * ‖(V i).starProjection f‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ (hterm_bounds f i).2)
      ((hV.summable f).mul_left B₀)
  refine ⟨hsum_w, ?_, ?_⟩
  · calc (A₀ * A_V) * ‖f‖ ^ 2 = A₀ * (A_V * ‖f‖ ^ 2) := by ring
      _ ≤ A₀ * ∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hV.lower_le f) hS.lower_pos.le
      _ = ∑' i, A₀ * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := (tsum_mul_left).symm
      _ ≤ ∑' i, (Real.sqrt (A_i i) * v i) ^ 2 * ‖(V i).starProjection f‖ ^ 2 :=
          ((hV.summable f).mul_left A₀).tsum_le_tsum (fun i ↦ (hterm_bounds f i).1) hsum_w
  · calc (∑' i, (Real.sqrt (A_i i) * v i) ^ 2 * ‖(V i).starProjection f‖ ^ 2)
        ≤ ∑' i, B₀ * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) :=
          hsum_w.tsum_le_tsum (fun i ↦ (hterm_bounds f i).2) ((hV.summable f).mul_left B₀)
      _ = B₀ * ∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 := tsum_mul_left
      _ ≤ B₀ * (B_V * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left (hV.le_upper f) hS.upper_pos.le
      _ = (B₀ * B_V) * ‖f‖ ^ 2 := by ring

/-- If each local frame `φ i` in a fusion frame system is `(A_i i)`-tight, then the global frame
operator coincides with the fusion frame operator of `(V, fun i ↦ √(A_i i) * v i)`. -/
theorem frameOperatorCLM_globalFrame_of_isTightFrame_per_index (h : IsFusionFrameSystem V v φ)
    {A_i : ι → ℝ} (hTight : ∀ i, IsTightFrame 𝕜 (φ i) (A_i i)) :
    frameOperatorCLM 𝕜 (globalFrame V v φ) =
      fusionFrameCLM V (fun i ↦ Real.sqrt (A_i i) * v i) := by
  have hW : IsFusionFrame V (fun i ↦ Real.sqrt (A_i i) * v i) :=
    isFusionFrame_sqrtTightWeight h hTight
  have hAi_pos : ∀ i, 0 < A_i i :=
    fun i ↦ (isHilbertFrame_iff.mp (isTightFrame_iff.mp (hTight i))).1
  ext f
  have hglob_eq : frameOperatorCLM 𝕜 (globalFrame V v φ) f =
      fusionSynthesisCLM V v (localFrameBlockCLM h (fusionAnalysisCLM V v f)) := by
    rw [frameOperatorCLM_globalFrame h, comp_apply, comp_apply]
  rw [hglob_eq]
  refine (hasSum_fusionSynthesisCLM h.isFusionFrame.isBesselFusionSequence _).unique
    ((hasSum_fusionFrameCLM hW.isBesselFusionSequence f).congr_fun fun i ↦ ?_)
  have hS_loc : frameOperatorCLM 𝕜 (φ i) = (A_i i : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) :=
    (isTightFrame_iff_frameOperator_eq_smul (h.exists_localFrame_bounds i) (hAi_pos i)).mp
      (hTight i)
  rw [localFrameBlockCLM_apply, fusionAnalysisCLM_apply h.isFusionFrame.isBesselFusionSequence,
    hS_loc, smul_apply, id_apply, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    Submodule.coe_orthogonalProjectionOnto_apply, smul_smul, smul_smul, mul_pow,
    Real.sq_sqrt (hAi_pos i).le]
  congr 1
  push_cast
  ring

/-! ### Preservation of Parseval, tight, and painless RKHS structures -/

omit [CompleteSpace H] in
private lemma nonempty_index_of_nontrivial [Nontrivial H] (hV : IsFusionFrame V v) :
    Nonempty ι := by
  by_contra! hempty
  obtain ⟨f, hf⟩ := exists_ne (0 : H)
  obtain ⟨A_V, _, hAB⟩ := isFusionFrame_iff.mp hV
  have hlo := hAB.lower_le f
  rw [tsum_empty] at hlo
  have hpos : 0 < A_V * ‖f‖ ^ 2 := mul_pos hAB.lower_pos (sq_pos_of_pos (norm_pos_iff.mpr hf))
  linarith

/-- When all local frames `φ i` in a fusion frame system are Parseval, `(V, v)` is a Parseval fusion
frame if and only if `globalFrame V v φ` is a Parseval frame. -/
theorem isParsevalFusionFrame_iff_isParsevalFrame_globalFrame
    (h : IsFusionFrameSystem V v φ) (hParseval : ∀ i, IsParsevalFrame 𝕜 (φ i)) :
    IsParsevalFusionFrame V v ↔ IsParsevalFrame 𝕜 (globalFrame V v φ) := by
  rw [h.isFusionFrame.isParsevalFusionFrame_iff_fusionFrameCLM_eq_id,
    isParsevalFrame_iff_frameCLM_eq_id h.exists_isHilbertFrame_globalFrame,
    ← frameOperatorCLM_eq_gFrameCLM_local,
    frameOperatorCLM_globalFrame_of_isParsevalFrame h hParseval]

/-- When all local frames `φ i` in a fusion frame system are Parseval, `(V, v)` is an `A₀`-tight
fusion frame if and only if `globalFrame V v φ` is an `A₀`-tight frame. -/
theorem isTightFusionFrameWithBound_iff_isTightFrame_globalFrame
    (h : IsFusionFrameSystem V v φ) (hParseval : ∀ i, IsParsevalFrame 𝕜 (φ i)) (A₀ : ℝ) :
    IsTightFusionFrameWithBound V v A₀ ↔ IsTightFrame 𝕜 (globalFrame V v φ) A₀ := by
  by_cases hA₀ : 0 < A₀
  · rw [isTightFusionFrame_iff_fusionFrame_eq_smul h.isFusionFrame hA₀,
      isTightFrame_iff_frameOperator_eq_smul h.exists_isHilbertFrame_globalFrame hA₀,
      frameOperatorCLM_globalFrame_of_isParsevalFrame h hParseval]
  · refine ⟨fun hV ↦ (hA₀ (isTightFusionFrameWithBound_iff.mp hV).lower_pos).elim,
      fun hg ↦ (hA₀ (isHilbertFrame_iff.mp (isTightFrame_iff.mp hg)).1).elim⟩

/-- When all local frames `φ i` in a fusion frame system are `A₀`-tight with a common constant `A₀`,
`(V, v)` is a tight fusion frame if and only if `globalFrame V v φ` is a tight frame. -/
theorem isTightFusionFrame_iff_exists_isTightFrame_globalFrame
    (h : IsFusionFrameSystem V v φ) {A₀ : ℝ} (hTight : ∀ i, IsTightFrame 𝕜 (φ i) A₀) :
    IsTightFusionFrame V v ↔ ∃ c, IsTightFrame 𝕜 (globalFrame V v φ) c := by
  rw [isTightFusionFrame_iff]
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · have hV1 : IsTightFusionFrameWithBound V v 1 := isTightFusionFrameWithBound_iff.mpr <|
      isFusionFrameWithBounds_iff.mpr ⟨h.weight_pos, zero_lt_one, le_rfl, fun f ↦ by
        rw [Subsingleton.elim f 0]; simp⟩
    have hg1 : IsTightFrame 𝕜 (globalFrame V v φ) 1 := isTightFrame_iff.mpr <|
      isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun f ↦ by
        rw [Subsingleton.elim f 0]; simp⟩
    exact ⟨fun _ ↦ ⟨1, hg1⟩, fun _ ↦ ⟨1, hV1⟩⟩
  · obtain ⟨i₀⟩ := nonempty_index_of_nontrivial h.isFusionFrame
    have hA₀ : 0 < A₀ := (isHilbertFrame_iff.mp (isTightFrame_iff.mp (hTight i₀))).1
    have hS := frameOperatorCLM_globalFrame_of_isTightFrame h hTight
    constructor
    · rintro ⟨c, hc⟩
      have hc_pos : 0 < c := (isTightFusionFrameWithBound_iff.mp hc).lower_pos
      have hSV := (isTightFusionFrame_iff_fusionFrame_eq_smul h.isFusionFrame hc_pos).mp hc
      refine ⟨A₀ * c, (isTightFrame_iff_frameOperator_eq_smul
        h.exists_isHilbertFrame_globalFrame (mul_pos hA₀ hc_pos)).mpr ?_⟩
      rw [hS, hSV, smul_smul, RCLike.ofReal_mul]
    · rintro ⟨c, hc⟩
      have hc_pos : 0 < c := (isHilbertFrame_iff.mp (isTightFrame_iff.mp hc)).1
      have hSg := (isTightFrame_iff_frameOperator_eq_smul
        h.exists_isHilbertFrame_globalFrame hc_pos).mp hc
      refine ⟨c / A₀, (isTightFusionFrame_iff_fusionFrame_eq_smul
        h.isFusionFrame (div_pos hc_pos hA₀)).mpr ?_⟩
      have hmul : ((A₀⁻¹ : ℝ) : 𝕜) • ((A₀ : 𝕜) • fusionFrameCLM V v) =
          ((A₀⁻¹ : ℝ) : 𝕜) • ((c : 𝕜) • ContinuousLinearMap.id 𝕜 H) := by
        rw [← hS, hSg]
      rwa [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hA₀.ne', RCLike.ofReal_one, one_smul,
        smul_smul, ← RCLike.ofReal_mul, inv_mul_eq_div] at hmul

/-- On a scalar reproducing kernel Hilbert space, if every local frame `φ i` in a fusion frame
system is Parseval, then `(V, v)` is a painless fusion frame if and only if `globalFrame V v φ` is
a painless frame. -/
theorem isPainlessFusionFrame_iff_isPainlessFrame_globalFrame_of_isParsevalFrame
    {X : Type*} [RKHS 𝕜 H X 𝕜] (h : IsFusionFrameSystem V v φ)
    (hParseval : ∀ i, IsParsevalFrame 𝕜 (φ i)) :
    IsPainlessFusionFrame (𝕜 := 𝕜) (X := X) V v ↔
      IsPainlessFrame (𝕜 := 𝕜) (X := X) (globalFrame V v φ) := by
  rw [isPainlessFusionFrame_iff, and_iff_right h.isFusionFrame, isPainlessFrame_iff,
    and_iff_right h.exists_isHilbertFrame_globalFrame, ← frameOperatorCLM_eq_gFrameCLM_local,
    frameOperatorCLM_globalFrame_of_isParsevalFrame h hParseval]

/-- On a scalar reproducing kernel Hilbert space, if every local frame `φ i` in a fusion frame
system is `A₀`-tight with a common constant `A₀`, then `(V, v)` is a painless fusion frame if and
only if `globalFrame V v φ` is a painless frame. -/
theorem isPainlessFusionFrame_iff_isPainlessFrame_globalFrame_of_isTightFrame
    {X : Type*} [RKHS 𝕜 H X 𝕜] (h : IsFusionFrameSystem V v φ) {A₀ : ℝ}
    (hTight : ∀ i, IsTightFrame 𝕜 (φ i) A₀) :
    IsPainlessFusionFrame (𝕜 := 𝕜) (X := X) V v ↔
      IsPainlessFrame (𝕜 := 𝕜) (X := X) (globalFrame V v φ) := by
  rw [isPainlessFusionFrame_iff, and_iff_right h.isFusionFrame, isPainlessFrame_iff,
    and_iff_right h.exists_isHilbertFrame_globalFrame, ← frameOperatorCLM_eq_gFrameCLM_local]
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · have hmul : ∀ T : H →L[𝕜] H, IsMultiplicationOperator (𝕜 := 𝕜) (X := X) T := fun T ↦
      isMultiplicationOperator_iff.mpr ⟨fun _ ↦ 1, fun f x ↦ by
        rw [Subsingleton.elim (T f) f, one_mul]⟩
    exact ⟨fun _ ↦ hmul _, fun _ ↦ hmul _⟩
  · obtain ⟨i₀⟩ := nonempty_index_of_nontrivial h.isFusionFrame
    have hA₀ : 0 < A₀ := (isHilbertFrame_iff.mp (isTightFrame_iff.mp (hTight i₀))).1
    rw [frameOperatorCLM_globalFrame_of_isTightFrame h hTight,
      isMultiplicationOperator_smul_iff (RCLike.ofReal_ne_zero.mpr hA₀.ne')]

end PreservedProperties

/-! ### Non-degenerate three-dimensional fusion frame system witness -/

section WitnessFinThree

private abbrev H3 : Type := EuclideanSpace ℂ (Fin 3)

/-- Concrete non-degenerate fusion frame system on `EuclideanSpace ℂ (Fin 3)` built from a
two-dimensional subspace `V 0 = span {e₀, e₁}` and a one-dimensional subspace `V 1 = span {e₂}`
with distinct non-unit weights `v 0 = 2`, `v 1 = 3` and non-Parseval local Riesz bases on `V 0`
and `V 1`, jointly satisfying `IsFusionFrameSystemWithBounds V v φ 4 9`,
`IsFusionRieszBasisWithBounds V v 4 9`, `¬ IsTightFusionFrame V v`,
`IsRieszBasis ℂ (globalFrame V v φ) 16 81`, and
`canonicalDualFrame ℂ (globalFrame V v φ) = distributedDualFamily V v φ`. -/
theorem exists_nontrivial_fusionFrameSystem_euclideanFinThree :
    ∃ (V : Fin 2 → Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
      (_ : ∀ i, CompleteSpace (V i)) (v : Fin 2 → ℝ) (J : Fin 2 → Type)
      (φ : ∀ i, J i → V i),
      Module.finrank ℂ (V 0) = 2 ∧ Module.finrank ℂ (V 1) = 1 ∧
      v 0 = 2 ∧ v 1 = 3 ∧
      (∀ i, ¬ IsParsevalFrame ℂ (φ i)) ∧
      (∀ i, ∃ α β, IsRieszBasis ℂ (φ i) α β) ∧
      IsFusionFrameSystemWithBounds V v φ 4 9 ∧
      IsFusionRieszBasisWithBounds V v 4 9 ∧
      ¬ IsTightFusionFrame V v ∧
      IsRieszBasis ℂ (globalFrame V v φ) 16 81 ∧
      canonicalDualFrame ℂ (globalFrame V v φ) = distributedDualFamily V v φ := by
  let e : OrthonormalBasis (Fin 3) ℂ H3 := EuclideanSpace.basisFun (Fin 3) ℂ
  let V₀ : Submodule ℂ H3 := (ℂ ∙ e 0) ⊔ (ℂ ∙ e 1)
  let V₁ : Submodule ℂ H3 := ℂ ∙ e 2
  let V : Fin 2 → Submodule ℂ H3 := ![V₀, V₁]
  let v : Fin 2 → ℝ := ![2, 3]
  let J : Fin 2 → Type := fun i ↦ Fin (2 - i.val)
  have he0_V0 : e 0 ∈ V 0 := Submodule.mem_sup_left (Submodule.mem_span_singleton_self (e 0))
  have he1_V0 : e 1 ∈ V 0 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self (e 1))
  have he2_V1 : e 2 ∈ V 1 := Submodule.mem_span_singleton_self (e 2)
  let φ : ∀ i, J i → V i := fun i ↦ match i with
    | ⟨0, _⟩ => fun j ↦ if j.val = 0 then ⟨(2 : ℂ) • e 0, (V 0).smul_mem 2 he0_V0⟩
        else ⟨(3 : ℂ) • e 1, (V 0).smul_mem 3 he1_V0⟩
    | ⟨1, _⟩ => fun _ ↦ ⟨(2 : ℂ) • e 2, (V 1).smul_mem 2 he2_V1⟩
  have he_inner := orthonormal_iff_ite.mp e.orthonormal
  have he_apply : ∀ k m : Fin 3, (e k : Fin 3 → ℂ) m = if k = m then 1 else 0 := fun k m ↦ by
    simp [e, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
  have hf_decomp : ∀ f : H3, f = (f 0 • e 0 + f 1 • e 1) + f 2 • e 2 := fun f ↦ by
    ext m; fin_cases m <;> simp [he_apply]
  have he_inner_vec : ∀ (k : Fin 3) (w : H3), ⟪e k, w⟫_ℂ = w k := fun k w ↦ by
    conv_lhs => rw [hf_decomp w]
    fin_cases k <;> simp [inner_add_right, inner_smul_right, he_inner]
  have hf_norm_sq : ∀ f : H3, ‖f‖ ^ 2 = ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 + ‖f 2‖ ^ 2 := fun f ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have hp0_mem : ∀ f : H3, f 0 • e 0 + f 1 • e 1 ∈ V₀ :=
    fun f ↦ (V 0).add_mem ((V 0).smul_mem _ he0_V0) ((V 0).smul_mem _ he1_V0)
  have hp1_mem : ∀ f : H3, f 2 • e 2 ∈ V₁ := fun f ↦ (V 1).smul_mem _ he2_V1
  have hV0_mem_iff : ∀ x : H3, x ∈ V₀ ↔ x 2 = 0 := fun x ↦ ⟨fun hx ↦ by
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨cy, rfl⟩ := Submodule.mem_span_singleton.mp hy
      obtain ⟨cz, rfl⟩ := Submodule.mem_span_singleton.mp hz; simp [he_apply],
    fun hx2 ↦ (show x = x 0 • e 0 + x 1 • e 1 by simpa [hx2] using hf_decomp x) ▸ hp0_mem x⟩
  have hV1_mem_iff : ∀ x : H3, x ∈ V₁ ↔ x 0 = 0 ∧ x 1 = 0 := fun x ↦ ⟨fun hx ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx; simp [he_apply],
    fun ⟨hx0, hx1⟩ ↦ (show x = x 2 • e 2 by simpa [hx0, hx1] using hf_decomp x) ▸ hp1_mem x⟩
  have hortho01 : V₀ ⟂ V₁ := fun x hx y hy ↦ by
    have hy' : y = y 2 • e 2 := by
      simpa [((hV1_mem_iff y).mp hy).1, ((hV1_mem_iff y).mp hy).2] using hf_decomp y
    rw [hy', inner_smul_left, he_inner_vec, (hV0_mem_iff x).mp hx, mul_zero]
  have hV_onb : IsOrthonormalFusionBasis V := isOrthonormalFusionBasis_iff.mpr ⟨fun i k hik ↦ by
      fin_cases i <;> fin_cases k
      · exact (hik rfl).elim
      · exact hortho01
      · exact hortho01.symm
      · exact (hik rfl).elim,
    eq_top_iff.mpr fun f _ ↦ Submodule.le_topologicalClosure _ <| hf_decomp f ▸
      Submodule.add_mem _ (le_iSup V 0 (hp0_mem f)) (le_iSup V 1 (hp1_mem f))⟩
  have hproj0 : ∀ f : H3, (V 0).starProjection f = f 0 • e 0 + f 1 • e 1 := fun f ↦ by
    change V₀.starProjection f = _; conv_lhs => rw [hf_decomp f]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr (hp0_mem f),
      starProjection_eq_zero_of_mem_orthogonal
        (Submodule.isOrtho_iff_le.mp hortho01.symm (hp1_mem f)), add_zero]
  have hproj1 : ∀ f : H3, (V 1).starProjection f = f 2 • e 2 := fun f ↦ by
    change V₁.starProjection f = _; conv_lhs => rw [hf_decomp f]
    rw [map_add, starProjection_eq_zero_of_mem_orthogonal
        (Submodule.isOrtho_iff_le.mp hortho01 (hp0_mem f)),
      Submodule.starProjection_eq_self_iff.mpr (hp1_mem f), zero_add]
  have hV_bounds : IsFusionFrameWithBounds V v 4 9 := isFusionFrameWithBounds_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [v], by norm_num, by norm_num, fun f ↦ by
      have hsum : (∑' i : Fin 2, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) =
          4 * (‖f 0‖ ^ 2 + ‖f 1‖ ^ 2) + 9 * ‖f 2‖ ^ 2 := by
        rw [tsum_fintype, Fin.sum_univ_two, hproj0 f, hproj1 f, hf_norm_sq, hf_norm_sq]
        simp [v, he_apply]; ring
      exact ⟨Summable.of_finite, by linarith [hf_norm_sq f, sq_nonneg ‖f 2‖],
        by linarith [hf_norm_sq f, sq_nonneg ‖f 0‖, sq_nonneg ‖f 1‖]⟩⟩
  have hV_rb : IsFusionRieszBasisWithBounds V v 4 9 :=
    isFusionRieszBasisWithBounds_of_isOrthonormalFusionBasis hV_bounds hV_onb
  have hnot_tight : ¬ IsTightFusionFrame V v := by
    rw [isTightFusionFrame_iff]; rintro ⟨c, hc⟩
    have hc0 := hc.tsum_eq (e 0); have hc2 := hc.tsum_eq (e 2)
    rw [tsum_fintype, Fin.sum_univ_two, hproj0 (e 0), hproj1 (e 0)] at hc0
    rw [tsum_fintype, Fin.sum_univ_two, hproj0 (e 2), hproj1 (e 2)] at hc2
    simp [v, he_apply, e.orthonormal.1 0, e.orthonormal.1 2] at hc0 hc2; linarith
  have hφ0_fr : IsHilbertFrame ℂ (φ 0) 4 9 := isHilbertFrame_iff.mpr
    ⟨by norm_num, by norm_num, fun x ↦ by
      have hx_sq : ‖x‖ ^ 2 = ‖(x : H3) 0‖ ^ 2 + ‖(x : H3) 1‖ ^ 2 := by
        change ‖(x : H3)‖ ^ 2 = _
        rw [hf_norm_sq, (hV0_mem_iff x).mp x.2, norm_zero, zero_pow two_ne_zero, add_zero]
      have h0 : ⟪φ 0 ⟨0, by decide⟩, x⟫_ℂ = 2 * (x : H3) 0 := by
        change ⟪(2 : ℂ) • e 0, (x : H3)⟫_ℂ = _; rw [inner_smul_left, he_inner_vec, map_ofNat]
      have h1 : ⟪φ 0 ⟨1, by decide⟩, x⟫_ℂ = 3 * (x : H3) 1 := by
        change ⟪(3 : ℂ) • e 1, (x : H3)⟫_ℂ = _; rw [inner_smul_left, he_inner_vec, map_ofNat]
      have htsum : (∑' j : J 0, ‖⟪φ 0 j, x⟫_ℂ‖ ^ 2) =
          4 * ‖(x : H3) 0‖ ^ 2 + 9 * ‖(x : H3) 1‖ ^ 2 := by
        rw [tsum_fintype]; change (∑ j : Fin 2, ‖⟪φ 0 j, x⟫_ℂ‖ ^ 2) = _; rw [Fin.sum_univ_two]
        change ‖⟪φ 0 ⟨0, by decide⟩, x⟫_ℂ‖ ^ 2 + ‖⟪φ 0 ⟨1, by decide⟩, x⟫_ℂ‖ ^ 2 = _
        rw [h0, h1, norm_mul, norm_mul, mul_pow, mul_pow]; norm_num
      exact ⟨Summable.of_finite, by linarith [sq_nonneg ‖(x : H3) 1‖],
        by linarith [sq_nonneg ‖(x : H3) 0‖]⟩⟩
  have hφ1_fr4 : IsHilbertFrame ℂ (φ 1) 4 4 := isHilbertFrame_iff.mpr
    ⟨by norm_num, le_rfl, fun x ↦ by
      obtain ⟨hx0, hx1⟩ := (hV1_mem_iff x).mp x.2
      have hx_sq : ‖x‖ ^ 2 = ‖(x : H3) 2‖ ^ 2 := by
        change ‖(x : H3)‖ ^ 2 = _; rw [hf_norm_sq, hx0, hx1, norm_zero, zero_pow two_ne_zero]; ring
      have h0 : ⟪φ 1 ⟨0, by decide⟩, x⟫_ℂ = 2 * (x : H3) 2 := by
        change ⟪(2 : ℂ) • e 2, (x : H3)⟫_ℂ = _; rw [inner_smul_left, he_inner_vec, map_ofNat]
      have htsum : (∑' j : J 1, ‖⟪φ 1 j, x⟫_ℂ‖ ^ 2) = 4 * ‖x‖ ^ 2 := by
        rw [tsum_fintype]; change (∑ j : Fin 1, ‖⟪φ 1 j, x⟫_ℂ‖ ^ 2) = _; rw [Fin.sum_univ_one]
        change ‖⟪φ 1 ⟨0, by decide⟩, x⟫_ℂ‖ ^ 2 = _; rw [h0, norm_mul, mul_pow, hx_sq]; norm_num
      exact ⟨Summable.of_finite, htsum.ge, htsum.le⟩⟩
  have hSys : IsFusionFrameSystemWithBounds V v φ 4 9 :=
    isFusionFrameSystemWithBounds_iff.mpr ⟨hV_bounds.isFusionFrame, by norm_num, by norm_num,
      fun i ↦ by
        fin_cases i
        · exact hφ0_fr
        · exact IsHilbertFrame.mono hφ1_fr4 (by norm_num) le_rfl (by norm_num)⟩
  have hnot_pars : ∀ i, ¬ IsParsevalFrame ℂ (φ i) := fun i ↦ by
    fin_cases i
    · intro hp; let u0 : V 0 := ⟨e 0, he0_V0⟩
      have hp0 := ((isHilbertFrame_iff.mp (isParsevalFrame_iff.mp hp)).2.2 u0).2.2
      change (∑' j : J 0, ‖⟪φ 0 j, u0⟫_ℂ‖ ^ 2) ≤ 1 * ‖u0‖ ^ 2 at hp0
      have hu0 : ‖u0‖ ^ 2 = 1 := by change ‖e 0‖ ^ 2 = 1; rw [e.orthonormal.1 0, one_pow]
      have hsum0 : (∑' j : J 0, ‖⟪φ 0 j, u0⟫_ℂ‖ ^ 2) = 4 := by
        rw [tsum_fintype]; change (∑ j : Fin 2, ‖⟪φ 0 j, u0⟫_ℂ‖ ^ 2) = 4; rw [Fin.sum_univ_two]
        change ‖⟪(2 : ℂ) • e 0, e 0⟫_ℂ‖ ^ 2 + ‖⟪(3 : ℂ) • e 1, e 0⟫_ℂ‖ ^ 2 = 4
        rw [inner_smul_left, inner_smul_left, he_inner, he_inner]; norm_num
      linarith
    · intro hp; let u2 : V 1 := ⟨e 2, he2_V1⟩
      have hp1 := ((isHilbertFrame_iff.mp (isParsevalFrame_iff.mp hp)).2.2 u2).2.2
      change (∑' j : J 1, ‖⟪φ 1 j, u2⟫_ℂ‖ ^ 2) ≤ 1 * ‖u2‖ ^ 2 at hp1
      have hu2 : ‖u2‖ ^ 2 = 1 := by change ‖e 2‖ ^ 2 = 1; rw [e.orthonormal.1 2, one_pow]
      have hsum1 : (∑' j : J 1, ‖⟪φ 1 j, u2⟫_ℂ‖ ^ 2) = 4 := by
        rw [tsum_fintype]; change (∑ j : Fin 1, ‖⟪φ 1 j, u2⟫_ℂ‖ ^ 2) = 4; rw [Fin.sum_univ_one]
        change ‖⟪(2 : ℂ) • e 2, e 2⟫_ℂ‖ ^ 2 = 4; rw [inner_smul_left, he_inner]; norm_num
      linarith
  have hφ_rb : ∀ i, ∃ α β, IsRieszBasis ℂ (φ i) α β := fun i ↦ by
    have hsurj : Function.Surjective (frameSynthesisCLM ℂ (φ i)) := by
      rw [frameSynthesisCLM_def]
      exact (isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM.mp
        (isGFrame_scalarGFamily_iff.mpr (hSys.isFusionFrameSystem.exists_localFrame_bounds i))).2
    refine (isRieszBasis_iff_bijective_frameSynthesisCLM
      ⟨9, (hSys.localFrame i).isBesselFamily⟩).mpr ⟨fun c d hcd ↦ ?_, hsurj⟩
    have hsub : frameSynthesisCLM ℂ (φ i) (c - d) = 0 := by rw [map_sub, hcd, sub_self]
    have hsum := (hasSum_frameSynthesisCLM ⟨9, (hSys.localFrame i).isBesselFamily⟩ (c - d)).tsum_eq
    rw [hsub] at hsum; fin_cases i
    · rw [tsum_fintype] at hsum; change ∑ j : Fin 2, (c - d) j • φ 0 j = 0 at hsum
      rw [Fin.sum_univ_two] at hsum
      have hval := congrArg (fun u : V 0 ↦ (u : H3)) hsum
      change (c - d) ⟨0, by decide⟩ • ((2 : ℂ) • e 0) +
        (c - d) ⟨1, by decide⟩ • ((3 : ℂ) • e 1) = 0 at hval
      ext j; fin_cases j
      · exact sub_eq_zero.mp (by simpa [he_apply] using congrArg (fun w : H3 ↦ w 0) hval)
      · exact sub_eq_zero.mp (by simpa [he_apply] using congrArg (fun w : H3 ↦ w 1) hval)
    · rw [tsum_fintype] at hsum; change ∑ j : Fin 1, (c - d) j • φ 1 j = 0 at hsum
      rw [Fin.sum_univ_one] at hsum
      have hval := congrArg (fun u : V 1 ↦ (u : H3) 2) hsum
      change ((c - d) ⟨0, by decide⟩ • ((2 : ℂ) • e 2) : H3) 2 = 0 at hval
      ext j; fin_cases j; exact sub_eq_zero.mp (by simpa [he_apply] using hval)
  have hglob_rb : IsRieszBasis ℂ (globalFrame V v φ) 16 81 := by
    convert isRieszBasis_globalFrame_of_isFusionRieszBasisWithBounds hSys hV_rb hφ_rb <;> norm_num
  have hdual_eq : canonicalDualFrame ℂ (globalFrame V v φ) = distributedDualFamily V v φ :=
    canonicalDualFrame_globalFrame_eq_distributedDualFamily hSys.isFusionFrameSystem
      hV_rb.isFusionRieszBasis
  have hdim0 : Module.finrank ℂ (V 0) = 2 := by
    have hV0_eq : V 0 = Submodule.span ℂ (Set.range (e ∘ ![0, 1])) := by
      refine le_antisymm (sup_le ?_ ?_) (Submodule.span_le.mpr ?_)
      · exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨0, rfl⟩)
      · exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨1, rfl⟩)
      · rintro _ ⟨k, rfl⟩; fin_cases k
        · exact he0_V0
        · exact he1_V0
    rw [hV0_eq, finrank_span_eq_card (e.orthonormal.linearIndependent.comp ![0, 1]
      (by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢)), Fintype.card_fin]
  have hdim1 : Module.finrank ℂ (V 1) = 1 :=
    finrank_span_singleton (fun h0 ↦ by have h1 := e.orthonormal.1 2; simp [h0] at h1)
  exact ⟨V, inferInstance, v, J, φ, hdim0, hdim1, rfl, rfl, hnot_pars, hφ_rb, hSys, hV_rb,
    hnot_tight, hglob_rb, hdual_eq⟩

end WitnessFinThree

end Papers.arxiv_2303_15129

end
