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
public import Papers.arxiv_2303_15129.BlockDiagonal

/-!
# Operator Identities for Fusion Frame Systems

Formalization of Section 4.1 of Lukas Köhldorfer and Peter
Balazs, *On the relation of the frame-related operators of fusion frame systems*,
`arXiv:2303.15129v1` (`main_arxiv.tex`, lines 599–762), proved
under standard Lean axioms over any `RCLike` scalar field `𝕜` and index types `ι`, `J i`.

## Main declarations

* Disjoint-union `ℓ²` isometry: `sigmaL2Equiv` and its coordinate/single-vector API.
* Block diagonal local operators: `localSynthesisBlockCLM`, `localAnalysisBlockCLM`,
  `localFrameBlockCLM`, `localFrameInvBlockCLM`, `localDualAnalysisBlockCLM`,
  `localDualSynthesisBlockCLM`, `localFrameBlockCLE`, `localSynthesisBlockCLE`.
* Global & fusion operator factorizations, inverses, pseudoinverses, and commutation results:
  `frameSynthesisCLM_globalFrame`, `frameAnalysisCLM_globalFrame`, `frameOperatorCLM_globalFrame`,
  `ringInverse_frameOperatorCLM_globalFrame_of_isFusionRieszBasis`,
  `ringInverse_frameOperatorCLM_globalFrame_of_comm`, `comm_assumption_of_isFusionRieszBasis`,
  `comm_assumption_of_isTightFrame`, `moorePenrose_localSynthesisBlockCLM_eq_canonicalDual`,
  `fusionSynthesisCLM_eq_globalFrame`, `fusionAnalysisCLM_eq_globalFrame`,
  `fusionFrameCLM_eq_globalFrame`.

## Source correspondence

Cites `main_arxiv.tex` (Section 4.1 `\label{subsec4-2}`):
* Proposition 4.1 (`\label{lemmaisometry}`, lines 614–616): `sigmaL2Equiv` & coordinate lemmas.
* Lines 631–632: `norm_localSynthesis_le`, `isCompletelyBounded_localSynthesis`–
  `localFrameBlockCLE`.
* Proposition 4.2 (`\label{great}`, `\label{synthesis}`–`\label{frame}`, lines 635–660):
  `frameSynthesisCLM_globalFrame`, `frameAnalysisCLM_globalFrame`,
  `frameAnalysisCLM_globalFrame_eq`, `frameOperatorCLM_globalFrame`.
* Proposition 4.3 (`\label{dualglobal}`, lines 666–671):
  `ringInverse_frameOperatorCLM_globalFrame_of_isFusionRieszBasis`.
* Proposition 4.4 (`\label{dualglobal2}`, lines 682–703):
  `orthogonalProjectionOnto_comm_iff_starProjection_comm`,
  `ringInverse_frameOperatorCLM_globalFrame_of_comm`.
* Example 4.5 (lines 709–722): `comm_assumption_of_isFusionRieszBasis`,
  `frameOperatorCLM_globalFrame_of_isTightFrame`, `comm_assumption_of_isTightFrame`,
  `exists_fusionFrameSystem_comm_not_isFusionRieszBasis_euclideanFinTwo`.
* Lemma 4.6 (`\label{pseudolemma}`, lines 726–744):
  `surjective_localSynthesisBlockCLM`–`localSynthesisBlockCLE_symm_eq_canonicalDual`.
* Proposition 4.7 (`\label{fusionoperators}`, `\label{fusionsynthesis}`–`\label{fusionframe}`,
  lines 750–757): `fusionSynthesisCLM_eq_globalFrame`, `fusionAnalysisCLM_eq_globalFrame`,
  `fusionFrameCLM_eq_globalFrame`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace PaperLib.InnerProductSpace ContinuousLinearMap
open scoped ENNReal InnerProduct InnerProductSpace lp Topology

namespace Papers.arxiv_2303_15129

section SigmaL2Equiv
variable {ι 𝕜 : Type*} [RCLike 𝕜]

private lemma memℓp2_iff {κ : Type*} {E : κ → Type*} [∀ k, NormedAddCommGroup (E k)]
    (f : ∀ k, E k) : Memℓp f 2 ↔ Summable fun k ↦ ‖f k‖ ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using memℓp_gen_iff (p := 2) (by simp) (f := f)
private lemma lp2_norm_sq {κ : Type*} {E : κ → Type*} [∀ k, NormedAddCommGroup (E k)]
    (x : lp E 2) : ‖x‖ ^ 2 = ∑' k, ‖x k‖ ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum (by simp) x
private lemma memℓp_sigma_slice (J : ι → Type*) (c : lp (fun _ : Σ i, J i ↦ 𝕜) 2) (i : ι) :
    Memℓp (fun j : J i ↦ c ⟨i, j⟩) 2 :=
  (memℓp2_iff _).mpr (((summable_sigma_of_nonneg fun p : Σ i, J i ↦ sq_nonneg ‖c p‖).mp
    ((memℓp2_iff _).mp (lp.memℓp c))).1 i)
private lemma memℓp_sigma_outer (J : ι → Type*) (c : lp (fun _ : Σ i, J i ↦ 𝕜) 2) :
    Memℓp (fun i ↦ (⟨fun j ↦ c ⟨i, j⟩, memℓp_sigma_slice J c i⟩ : lp (fun _ : J i ↦ 𝕜) 2)) 2 :=
  (memℓp2_iff _).mpr <| (((summable_sigma_of_nonneg fun p : Σ i, J i ↦ sq_nonneg ‖c p‖).mp
    ((memℓp2_iff _).mp (lp.memℓp c))).2).congr fun i ↦
      (lp2_norm_sq (⟨fun j ↦ c ⟨i, j⟩, memℓp_sigma_slice J c i⟩ : lp (fun _ : J i ↦ 𝕜) 2)).symm
private lemma memℓp_sigma_uncurry (J : ι → Type*) (d : lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2) :
    Memℓp (fun p : Σ i, J i ↦ d p.1 p.2) 2 :=
  (memℓp2_iff _).mpr <| (summable_sigma_of_nonneg fun p : Σ i, J i ↦ sq_nonneg ‖d p.1 p.2‖).mpr
    ⟨fun i ↦ (memℓp2_iff _).mp (lp.memℓp (d i)),
      ((memℓp2_iff _).mp (lp.memℓp d)).congr fun i ↦ lp2_norm_sq (d i)⟩

/-- Canonical isometric isomorphism `ℓ²(Σ i, J i) ≃ₗᵢ[𝕜] (⊕ᵢ ℓ²(J i))_{ℓ²}` currying a
square-summable family over a disjoint union into a Hilbert direct sum of `ℓ²` spaces. -/
noncomputable def sigmaL2Equiv (J : ι → Type*) :
    lp (fun _ : Σ i, J i ↦ 𝕜) 2 ≃ₗᵢ[𝕜] lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2 where
  toFun c := ⟨fun i ↦ ⟨fun j ↦ c ⟨i, j⟩, memℓp_sigma_slice J c i⟩, memℓp_sigma_outer J c⟩
  invFun d := ⟨fun p ↦ d p.1 p.2, memℓp_sigma_uncurry J d⟩
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  left_inv _ := by ext ⟨i, j⟩; rfl
  right_inv _ := by ext i j; rfl
  norm_map' c := by
    set y : lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2 :=
      ⟨fun i ↦ ⟨fun j ↦ c ⟨i, j⟩, memℓp_sigma_slice J c i⟩, memℓp_sigma_outer J c⟩
    have hsq : ‖y‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [lp2_norm_sq y, lp2_norm_sq c]
      simp_rw [show ∀ i, ‖y i‖ ^ 2 = ∑' j : J i, ‖c ⟨i, j⟩‖ ^ 2 from fun i ↦ lp2_norm_sq (y i)]
      exact (((memℓp2_iff _).mp (lp.memℓp c)).tsum_sigma'
        fun i ↦ (memℓp2_iff _).mp (memℓp_sigma_slice J c i)).symm
    change ‖y‖ = ‖c‖; nlinarith [norm_nonneg y, norm_nonneg c]
/-- Evaluating `sigmaL2Equiv J c` at `(i, j)` yields `c ⟨i, j⟩`. -/
@[simp, grind =] theorem sigmaL2Equiv_apply_apply (J : ι → Type*)
    (c : lp (fun _ : Σ i, J i ↦ 𝕜) 2) (i : ι) (j : J i) :
    sigmaL2Equiv (𝕜 := 𝕜) J c i j = c ⟨i, j⟩ := by rfl
/-- Evaluating `(sigmaL2Equiv J).symm d` at `p : Σ i, J i` yields `d p.1 p.2`. -/
@[simp, grind =] theorem sigmaL2Equiv_symm_apply (J : ι → Type*)
    (d : lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2) (p : Σ i, J i) :
    (sigmaL2Equiv (𝕜 := 𝕜) J).symm d p = d p.1 p.2 := by rfl
/-- `sigmaL2Equiv` maps a single coordinate vector at `⟨i, j⟩` to the nested single vector. -/
theorem sigmaL2Equiv_single [DecidableEq ι] (J : ι → Type*) [∀ i, DecidableEq (J i)]
    (i : ι) (j : J i) (a : 𝕜) :
    sigmaL2Equiv (𝕜 := 𝕜) J (lp.single (E := fun _ : Σ k, J k ↦ 𝕜) 2 ⟨i, j⟩ a) =
      lp.single (E := fun k ↦ lp (fun _ : J k ↦ 𝕜) 2) 2 i
        (lp.single (E := fun _ : J i ↦ 𝕜) 2 j a) := by
  ext i' j'; rw [sigmaL2Equiv_apply_apply]
  rcases eq_or_ne i' i with rfl | hi'
  · rw [lp.single_apply_self]
    rcases eq_or_ne j' j with rfl | hj'
    · rw [lp.single_apply_self, lp.single_apply_self]
    · rw [lp.single_apply_ne (E := fun _ : Σ k, J k ↦ 𝕜) 2 ⟨i', j⟩ a
        (fun h ↦ hj' (eq_of_heq (Sigma.mk.inj h).2)),
        lp.single_apply_ne (E := fun _ : J i' ↦ 𝕜) 2 j a hj']
  · rw [lp.single_apply_ne (E := fun _ : Σ k, J k ↦ 𝕜) 2 ⟨i, j⟩ a (fun h ↦ hi' (Sigma.mk.inj h).1),
      lp.single_apply_ne (E := fun k ↦ lp (fun _ : J k ↦ 𝕜) 2) 2 i _ hi', lp.coeFn_zero,
      Pi.zero_apply]
/-- `(sigmaL2Equiv J).symm` maps a nested single vector at `i` and `j` to `lp.single 2 ⟨i, j⟩ a`. -/
theorem sigmaL2Equiv_symm_single_single [DecidableEq ι] (J : ι → Type*) [∀ i, DecidableEq (J i)]
    (i : ι) (j : J i) (a : 𝕜) :
    (sigmaL2Equiv (𝕜 := 𝕜) J).symm (lp.single (E := fun k ↦ lp (fun _ : J k ↦ 𝕜) 2) 2 i
      (lp.single (E := fun _ : J i ↦ 𝕜) 2 j a)) =
      lp.single (E := fun _ : Σ k, J k ↦ 𝕜) 2 ⟨i, j⟩ a := by
  rw [← sigmaL2Equiv_single (𝕜 := 𝕜) J i j a, LinearIsometryEquiv.symm_apply_apply]
end SigmaL2Equiv

section FusionFrameSystemIdentities
variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ}
variable {J : ι → Type*} {φ : ∀ i, J i → V i} {A B : ℝ}

private lemma frameOperatorCLM_eq_gFrameCLM_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {κ : Type*} (ψ : κ → E) :
    frameOperatorCLM 𝕜 ψ = gFrameCLM (scalarGFamily 𝕜 ψ) := by
  rw [frameOperatorCLM_def, frameSynthesisCLM_def, frameAnalysisCLM_def, gFrameCLM_def]

/-- In an `(A, B)`-bounded fusion frame system, each local synthesis operator has norm `≤ √B`. -/
theorem norm_localSynthesis_le (hS : IsFusionFrameSystemWithBounds V v φ A B) (i : ι) :
    ‖frameSynthesisCLM 𝕜 (φ i)‖ ≤ Real.sqrt B := by
  rw [frameSynthesisCLM_def]
  exact (isGFrameWithBounds_scalarGFamily_iff.mpr
    (hS.localFrame i)).isGBesselWithBound.opNorm_gSynthesisCLM_le
/-- Complete boundedness of the local synthesis operators in a fusion frame system. -/
theorem isCompletelyBounded_localSynthesis (h : IsFusionFrameSystem V v φ) :
    IsCompletelyBounded (fun i ↦ frameSynthesisCLM 𝕜 (φ i)) := by
  obtain ⟨_, B, hS⟩ := isFusionFrameSystem_iff.mp h
  exact (isCompletelyBounded_iff _).mpr
    ⟨Real.sqrt B, Real.sqrt_pos.mpr hS.upper_pos, norm_localSynthesis_le hS⟩
/-- Complete boundedness of the local analysis operators in a fusion frame system. -/
theorem isCompletelyBounded_localAnalysis (h : IsFusionFrameSystem V v φ) :
    IsCompletelyBounded (fun i ↦ frameAnalysisCLM 𝕜 (φ i)) := by
  obtain ⟨_, B, hS⟩ := isFusionFrameSystem_iff.mp h
  refine (isCompletelyBounded_iff _).mpr ⟨Real.sqrt B, Real.sqrt_pos.mpr hS.upper_pos, fun i ↦ ?_⟩
  rw [frameAnalysisCLM_def]
  exact (isGFrameWithBounds_scalarGFamily_iff.mpr
    (hS.localFrame i)).isGBesselWithBound.opNorm_gAnalysisCLM_le
/-- Complete boundedness of the local frame operators in a fusion frame system. -/
theorem isCompletelyBounded_localFrame (h : IsFusionFrameSystem V v φ) :
    IsCompletelyBounded (fun i ↦ frameOperatorCLM 𝕜 (φ i)) := by
  obtain ⟨_, B, hS⟩ := isFusionFrameSystem_iff.mp h
  refine (isCompletelyBounded_iff _).mpr ⟨B, hS.upper_pos, fun i ↦ ?_⟩
  rw [frameOperatorCLM_eq_gFrameCLM_aux]
  exact (isGFrameWithBounds_scalarGFamily_iff.mpr
    (hS.localFrame i)).isGBesselWithBound.opNorm_gFrameCLM_le
/-- Complete boundedness of the inverse local frame operators in a fusion frame system. -/
theorem isCompletelyBounded_localFrameInv (h : IsFusionFrameSystem V v φ) :
    IsCompletelyBounded (fun i ↦ Ring.inverse (frameOperatorCLM 𝕜 (φ i))) := by
  obtain ⟨A, _, hS⟩ := isFusionFrameSystem_iff.mp h
  refine (isCompletelyBounded_iff _).mpr ⟨A⁻¹, inv_pos.mpr hS.lower_pos, fun i ↦ ?_⟩
  rw [frameOperatorCLM_eq_gFrameCLM_aux]
  exact (isGFrameWithBounds_scalarGFamily_iff.mpr
    (hS.localFrame i)).opNorm_ringInverse_gFrameCLM_le
/-- Complete boundedness of the local dual analysis operators `C_{φ^{(i)}} ∘ S_{φ^{(i)}}⁻¹`. -/
theorem isCompletelyBounded_localDualAnalysis (h : IsFusionFrameSystem V v φ) :
    IsCompletelyBounded
      (fun i ↦ (frameAnalysisCLM 𝕜 (φ i)).comp (Ring.inverse (frameOperatorCLM 𝕜 (φ i)))) :=
  (isCompletelyBounded_localAnalysis h).comp (isCompletelyBounded_localFrameInv h)
/-- Complete boundedness of the local dual synthesis operators `S_{φ^{(i)}}⁻¹ ∘ D_{φ^{(i)}}`. -/
theorem isCompletelyBounded_localDualSynthesis (h : IsFusionFrameSystem V v φ) :
    IsCompletelyBounded
      (fun i ↦ (Ring.inverse (frameOperatorCLM 𝕜 (φ i))).comp (frameSynthesisCLM 𝕜 (φ i))) :=
  (isCompletelyBounded_localFrameInv h).comp (isCompletelyBounded_localSynthesis h)
/-- Complete boundedness of the local dual frame operators `C_{φ^{(i)}} S_{φ^{(i)}}⁻² D_{φ^{(i)}}`.
-/
theorem isCompletelyBounded_localDualFrame (h : IsFusionFrameSystem V v φ) :
    IsCompletelyBounded (fun i ↦ (frameAnalysisCLM 𝕜 (φ i)).comp
      ((Ring.inverse (frameOperatorCLM 𝕜 (φ i))).comp
        ((Ring.inverse (frameOperatorCLM 𝕜 (φ i))).comp (frameSynthesisCLM 𝕜 (φ i))))) :=
  (isCompletelyBounded_localAnalysis h).comp
    ((isCompletelyBounded_localFrameInv h).comp (isCompletelyBounded_localDualSynthesis h))
/-- Complete boundedness of the canonical dual local analysis operators `C_{φ̃^{(i)}}`. -/
theorem isCompletelyBounded_localCanonicalDualAnalysis (h : IsFusionFrameSystem V v φ) :
    IsCompletelyBounded (fun i ↦ frameAnalysisCLM 𝕜 (canonicalDualFrame 𝕜 (φ i))) :=
  (funext fun i ↦ (frameAnalysisCLM_canonicalDualFrame (h.exists_localFrame_bounds i)).symm) ▸
    isCompletelyBounded_localDualAnalysis h
/-- Complete boundedness of the canonical dual local synthesis operators `D_{φ̃^{(i)}}`. -/
theorem isCompletelyBounded_localCanonicalDualSynthesis (h : IsFusionFrameSystem V v φ) :
    IsCompletelyBounded (fun i ↦ frameSynthesisCLM 𝕜 (canonicalDualFrame 𝕜 (φ i))) :=
  (funext fun i ↦ (frameSynthesisCLM_canonicalDualFrame (h.exists_localFrame_bounds i)).symm) ▸
    isCompletelyBounded_localDualSynthesis h

/-- The block diagonal local synthesis operator `⊕ᵢ D_{φ^{(i)}}`. -/
noncomputable def localSynthesisBlockCLM (h : IsFusionFrameSystem V v φ) :
    lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2 →L[𝕜] lp (fun i ↦ V i) 2 :=
  blockDiagCLM (fun i ↦ frameSynthesisCLM 𝕜 (φ i)) (isCompletelyBounded_localSynthesis h)
/-- Definitional equation for `localSynthesisBlockCLM`. -/
theorem localSynthesisBlockCLM_def (h : IsFusionFrameSystem V v φ) :
    localSynthesisBlockCLM h = blockDiagCLM (fun i ↦ frameSynthesisCLM 𝕜 (φ i))
      (isCompletelyBounded_localSynthesis h) := by rfl
/-- Coordinate evaluation of `localSynthesisBlockCLM`. -/
@[simp, grind =] theorem localSynthesisBlockCLM_apply (h : IsFusionFrameSystem V v φ)
    (c : lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2) (i : ι) :
    localSynthesisBlockCLM h c i = frameSynthesisCLM 𝕜 (φ i) (c i) := by
  rw [localSynthesisBlockCLM_def, blockDiagCLM_apply]
/-- The block diagonal local analysis operator `⊕ᵢ C_{φ^{(i)}}`. -/
noncomputable def localAnalysisBlockCLM (h : IsFusionFrameSystem V v φ) :
    lp (fun i ↦ V i) 2 →L[𝕜] lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2 :=
  blockDiagCLM (fun i ↦ frameAnalysisCLM 𝕜 (φ i)) (isCompletelyBounded_localAnalysis h)
/-- Definitional equation for `localAnalysisBlockCLM`. -/
theorem localAnalysisBlockCLM_def (h : IsFusionFrameSystem V v φ) :
    localAnalysisBlockCLM h = blockDiagCLM (fun i ↦ frameAnalysisCLM 𝕜 (φ i))
      (isCompletelyBounded_localAnalysis h) := by rfl
/-- Coordinate evaluation of `localAnalysisBlockCLM`. -/
@[simp, grind =] theorem localAnalysisBlockCLM_apply (h : IsFusionFrameSystem V v φ)
    (g : lp (fun i ↦ V i) 2) (i : ι) :
    localAnalysisBlockCLM h g i = frameAnalysisCLM 𝕜 (φ i) (g i) := by
  rw [localAnalysisBlockCLM_def, blockDiagCLM_apply]
/-- The block diagonal local frame operator `⊕ᵢ S_{φ^{(i)}}`. -/
noncomputable def localFrameBlockCLM (h : IsFusionFrameSystem V v φ) :
    lp (fun i ↦ V i) 2 →L[𝕜] lp (fun i ↦ V i) 2 :=
  blockDiagCLM (fun i ↦ frameOperatorCLM 𝕜 (φ i)) (isCompletelyBounded_localFrame h)
/-- Definitional equation for `localFrameBlockCLM`. -/
theorem localFrameBlockCLM_def (h : IsFusionFrameSystem V v φ) :
    localFrameBlockCLM h =
      blockDiagCLM (fun i ↦ frameOperatorCLM 𝕜 (φ i)) (isCompletelyBounded_localFrame h) := by rfl
/-- Coordinate evaluation of `localFrameBlockCLM`. -/
@[simp, grind =] theorem localFrameBlockCLM_apply (h : IsFusionFrameSystem V v φ)
    (g : lp (fun i ↦ V i) 2) (i : ι) :
    localFrameBlockCLM h g i = frameOperatorCLM 𝕜 (φ i) (g i) := by
  rw [localFrameBlockCLM_def, blockDiagCLM_apply]
/-- The block diagonal inverse local frame operator `⊕ᵢ S_{φ^{(i)}}⁻¹`. -/
noncomputable def localFrameInvBlockCLM (h : IsFusionFrameSystem V v φ) :
    lp (fun i ↦ V i) 2 →L[𝕜] lp (fun i ↦ V i) 2 :=
  blockDiagCLM (fun i ↦ Ring.inverse (frameOperatorCLM 𝕜 (φ i)))
    (isCompletelyBounded_localFrameInv h)
/-- Definitional equation for `localFrameInvBlockCLM`. -/
theorem localFrameInvBlockCLM_def (h : IsFusionFrameSystem V v φ) :
    localFrameInvBlockCLM h = blockDiagCLM (fun i ↦ Ring.inverse (frameOperatorCLM 𝕜 (φ i)))
      (isCompletelyBounded_localFrameInv h) := by rfl
/-- Coordinate evaluation of `localFrameInvBlockCLM`. -/
@[simp, grind =] theorem localFrameInvBlockCLM_apply (h : IsFusionFrameSystem V v φ)
    (g : lp (fun i ↦ V i) 2) (i : ι) :
    localFrameInvBlockCLM h g i = Ring.inverse (frameOperatorCLM 𝕜 (φ i)) (g i) := by
  rw [localFrameInvBlockCLM_def, blockDiagCLM_apply]
/-- The block diagonal local dual analysis operator `⊕ᵢ (C_{φ^{(i)}} ∘ S_{φ^{(i)}}⁻¹)`. -/
noncomputable def localDualAnalysisBlockCLM (h : IsFusionFrameSystem V v φ) :
    lp (fun i ↦ V i) 2 →L[𝕜] lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2 :=
  blockDiagCLM (fun i ↦ (frameAnalysisCLM 𝕜 (φ i)).comp (Ring.inverse (frameOperatorCLM 𝕜 (φ i))))
    (isCompletelyBounded_localDualAnalysis h)
/-- Definitional equation for `localDualAnalysisBlockCLM`. -/
theorem localDualAnalysisBlockCLM_def (h : IsFusionFrameSystem V v φ) :
    localDualAnalysisBlockCLM h = blockDiagCLM
      (fun i ↦ (frameAnalysisCLM 𝕜 (φ i)).comp (Ring.inverse (frameOperatorCLM 𝕜 (φ i))))
      (isCompletelyBounded_localDualAnalysis h) := by rfl
/-- Coordinate evaluation of `localDualAnalysisBlockCLM`. -/
@[simp, grind =] theorem localDualAnalysisBlockCLM_apply (h : IsFusionFrameSystem V v φ)
    (g : lp (fun i ↦ V i) 2) (i : ι) :
    localDualAnalysisBlockCLM h g i =
      frameAnalysisCLM 𝕜 (φ i) (Ring.inverse (frameOperatorCLM 𝕜 (φ i)) (g i)) := by
  rw [localDualAnalysisBlockCLM_def, blockDiagCLM_apply, comp_apply]
/-- The block diagonal local dual synthesis operator `⊕ᵢ (S_{φ^{(i)}}⁻¹ ∘ D_{φ^{(i)}})`. -/
noncomputable def localDualSynthesisBlockCLM (h : IsFusionFrameSystem V v φ) :
    lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2 →L[𝕜] lp (fun i ↦ V i) 2 :=
  blockDiagCLM (fun i ↦ (Ring.inverse (frameOperatorCLM 𝕜 (φ i))).comp (frameSynthesisCLM 𝕜 (φ i)))
    (isCompletelyBounded_localDualSynthesis h)
/-- Definitional equation for `localDualSynthesisBlockCLM`. -/
theorem localDualSynthesisBlockCLM_def (h : IsFusionFrameSystem V v φ) :
    localDualSynthesisBlockCLM h = blockDiagCLM
      (fun i ↦ (Ring.inverse (frameOperatorCLM 𝕜 (φ i))).comp (frameSynthesisCLM 𝕜 (φ i)))
      (isCompletelyBounded_localDualSynthesis h) := by rfl
/-- Coordinate evaluation of `localDualSynthesisBlockCLM`. -/
@[simp, grind =] theorem localDualSynthesisBlockCLM_apply (h : IsFusionFrameSystem V v φ)
    (c : lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2) (i : ι) :
    localDualSynthesisBlockCLM h c i =
      Ring.inverse (frameOperatorCLM 𝕜 (φ i)) (frameSynthesisCLM 𝕜 (φ i) (c i)) := by
  rw [localDualSynthesisBlockCLM_def, blockDiagCLM_apply, comp_apply]

private lemma localDualAnalysisBlockCLM_eq_canonicalDual_aux (h : IsFusionFrameSystem V v φ) :
    localDualAnalysisBlockCLM h =
      blockDiagCLM (fun i ↦ frameAnalysisCLM 𝕜 (canonicalDualFrame 𝕜 (φ i)))
        (isCompletelyBounded_localCanonicalDualAnalysis h) := by
  rw [localDualAnalysisBlockCLM_def]
  exact blockDiagCLM_congr
    (funext fun i ↦ (frameAnalysisCLM_canonicalDualFrame (h.exists_localFrame_bounds i)).symm) _ _

/-- The adjoint of `localSynthesisBlockCLM h` is `localAnalysisBlockCLM h`. -/
@[simp] theorem adjoint_localSynthesisBlockCLM (h : IsFusionFrameSystem V v φ) :
    (localSynthesisBlockCLM h).adjoint = localAnalysisBlockCLM h := by
  rw [localSynthesisBlockCLM_def, adjoint_blockDiagCLM, localAnalysisBlockCLM_def]
  exact blockDiagCLM_congr (funext fun i ↦ adjoint_frameSynthesisCLM 𝕜 (φ i)) _ _
/-- The adjoint of `localAnalysisBlockCLM h` is `localSynthesisBlockCLM h`. -/
@[simp] theorem adjoint_localAnalysisBlockCLM (h : IsFusionFrameSystem V v φ) :
    (localAnalysisBlockCLM h).adjoint = localSynthesisBlockCLM h := by
  rw [← adjoint_localSynthesisBlockCLM h, adjoint_adjoint]
/-- The adjoint of `localFrameBlockCLM h` is `localFrameBlockCLM h`. -/
@[simp] theorem adjoint_localFrameBlockCLM (h : IsFusionFrameSystem V v φ) :
    (localFrameBlockCLM h).adjoint = localFrameBlockCLM h :=
  IsSelfAdjoint.adjoint_eq <| by
    rw [localFrameBlockCLM_def, isSelfAdjoint_blockDiagCLM_iff]
    exact fun i ↦ isSelfAdjoint_frameOperatorCLM 𝕜 (φ i)
/-- The adjoint of `localFrameInvBlockCLM h` is `localFrameInvBlockCLM h`. -/
@[simp] theorem adjoint_localFrameInvBlockCLM (h : IsFusionFrameSystem V v φ) :
    (localFrameInvBlockCLM h).adjoint = localFrameInvBlockCLM h :=
  IsSelfAdjoint.adjoint_eq <| by
    rw [localFrameInvBlockCLM_def, isSelfAdjoint_blockDiagCLM_iff]; intro i
    rw [frameOperatorCLM_eq_gFrameCLM_aux]; exact isSelfAdjoint_ringInverse_gFrameCLM _
/-- The adjoint of `localDualAnalysisBlockCLM h` is `localDualSynthesisBlockCLM h`. -/
@[simp] theorem adjoint_localDualAnalysisBlockCLM (h : IsFusionFrameSystem V v φ) :
    (localDualAnalysisBlockCLM h).adjoint = localDualSynthesisBlockCLM h := by
  rw [localDualAnalysisBlockCLM_def, adjoint_blockDiagCLM, localDualSynthesisBlockCLM_def]
  refine blockDiagCLM_congr (funext fun i ↦ ?_) _ _
  have hsa : IsSelfAdjoint (Ring.inverse (frameOperatorCLM 𝕜 (φ i))) := by
    rw [frameOperatorCLM_eq_gFrameCLM_aux]; exact isSelfAdjoint_ringInverse_gFrameCLM _
  rw [adjoint_comp, adjoint_frameAnalysisCLM, ← star_eq_adjoint, hsa.star_eq]
/-- The adjoint of `localDualSynthesisBlockCLM h` is `localDualAnalysisBlockCLM h`. -/
@[simp] theorem adjoint_localDualSynthesisBlockCLM (h : IsFusionFrameSystem V v φ) :
    (localDualSynthesisBlockCLM h).adjoint = localDualAnalysisBlockCLM h := by
  rw [← adjoint_localDualAnalysisBlockCLM h, adjoint_adjoint]
/-- Composition `(localSynthesisBlockCLM h).comp (localAnalysisBlockCLM h) = localFrameBlockCLM h`.
-/
@[simp] theorem localSynthesisBlockCLM_comp_localAnalysisBlockCLM (h : IsFusionFrameSystem V v φ) :
    (localSynthesisBlockCLM h).comp (localAnalysisBlockCLM h) = localFrameBlockCLM h := by
  rw [localSynthesisBlockCLM_def, localAnalysisBlockCLM_def, ← blockDiagCLM_comp,
    localFrameBlockCLM_def]
  exact blockDiagCLM_congr (funext fun i ↦ (frameOperatorCLM_def 𝕜 (φ i)).symm) _ _
/-- Right inverse `(localFrameBlockCLM h).comp (localFrameInvBlockCLM h) = 1`. -/
@[simp] theorem localFrameBlockCLM_comp_localFrameInvBlockCLM (h : IsFusionFrameSystem V v φ) :
    (localFrameBlockCLM h).comp (localFrameInvBlockCLM h) = 1 := by
  refine ContinuousLinearMap.ext fun g ↦ lp.ext (funext fun i ↦ ?_)
  rw [comp_apply, localFrameBlockCLM_apply, localFrameInvBlockCLM_apply, one_apply_eq_self,
    frameOperatorCLM_eq_gFrameCLM_aux]
  exact DFunLike.congr_fun
    (gFrameCLM_comp_ringInverse (isGFrame_scalarGFamily_iff.mpr (h.exists_localFrame_bounds i))) _
/-- Left inverse `(localFrameInvBlockCLM h).comp (localFrameBlockCLM h) = 1`. -/
@[simp] theorem localFrameInvBlockCLM_comp_localFrameBlockCLM (h : IsFusionFrameSystem V v φ) :
    (localFrameInvBlockCLM h).comp (localFrameBlockCLM h) = 1 := by
  refine ContinuousLinearMap.ext fun g ↦ lp.ext (funext fun i ↦ ?_)
  rw [comp_apply, localFrameInvBlockCLM_apply, localFrameBlockCLM_apply, one_apply_eq_self,
    frameOperatorCLM_eq_gFrameCLM_aux]
  exact DFunLike.congr_fun
    (ringInverse_comp_gFrameCLM (isGFrame_scalarGFamily_iff.mpr (h.exists_localFrame_bounds i))) _
/-- Right-inverse reconstruction `localSynthesisBlockCLM h ∘ localDualAnalysisBlockCLM h = 1`. -/
@[simp] theorem localSynthesisBlockCLM_comp_localDualAnalysisBlockCLM
    (h : IsFusionFrameSystem V v φ) :
    (localSynthesisBlockCLM h).comp (localDualAnalysisBlockCLM h) = 1 := by
  have heq : localDualAnalysisBlockCLM h =
      (localAnalysisBlockCLM h).comp (localFrameInvBlockCLM h) := by
    rw [localAnalysisBlockCLM_def, localFrameInvBlockCLM_def, ← blockDiagCLM_comp,
      localDualAnalysisBlockCLM_def]
  rw [heq, ← comp_assoc, localSynthesisBlockCLM_comp_localAnalysisBlockCLM,
    localFrameBlockCLM_comp_localFrameInvBlockCLM]
/-- Left-inverse reconstruction `localDualSynthesisBlockCLM h ∘ localAnalysisBlockCLM h = 1`. -/
@[simp] theorem localDualSynthesisBlockCLM_comp_localAnalysisBlockCLM
    (h : IsFusionFrameSystem V v φ) :
    (localDualSynthesisBlockCLM h).comp (localAnalysisBlockCLM h) = 1 := by
  have heq : localDualSynthesisBlockCLM h =
      (localFrameInvBlockCLM h).comp (localSynthesisBlockCLM h) := by
    rw [localFrameInvBlockCLM_def, localSynthesisBlockCLM_def, ← blockDiagCLM_comp,
      localDualSynthesisBlockCLM_def]
  rw [heq, comp_assoc, localSynthesisBlockCLM_comp_localAnalysisBlockCLM,
    localFrameInvBlockCLM_comp_localFrameBlockCLM]

/-- Continuous linear equivalence induced by `localFrameBlockCLM h` with inverse
`localFrameInvBlockCLM h`. -/
noncomputable def localFrameBlockCLE (h : IsFusionFrameSystem V v φ) :
    lp (fun i ↦ V i) 2 ≃L[𝕜] lp (fun i ↦ V i) 2 :=
  ContinuousLinearEquiv.equivOfInverse (localFrameBlockCLM h) (localFrameInvBlockCLM h)
    (fun g ↦ by rw [← comp_apply, localFrameInvBlockCLM_comp_localFrameBlockCLM, one_apply_eq_self])
    (fun g ↦ by rw [← comp_apply, localFrameBlockCLM_comp_localFrameInvBlockCLM, one_apply_eq_self])
/-- Definitional forward map of `localFrameBlockCLE`. -/
theorem localFrameBlockCLE_def (h : IsFusionFrameSystem V v φ) :
    (localFrameBlockCLE h).toContinuousLinearMap = localFrameBlockCLM h := by rfl
/-- Inverse continuous linear map of `localFrameBlockCLE h`. -/
@[simp] theorem localFrameBlockCLE_symm_toContinuousLinearMap (h : IsFusionFrameSystem V v φ) :
    (localFrameBlockCLE h).symm.toContinuousLinearMap = localFrameInvBlockCLM h := by rfl
/-- Pointwise evaluation of `localFrameBlockCLE h`. -/
@[simp] theorem localFrameBlockCLE_apply (h : IsFusionFrameSystem V v φ) (g : lp (fun i ↦ V i) 2) :
    localFrameBlockCLE h g = localFrameBlockCLM h g := by rfl
/-- Pointwise evaluation of `(localFrameBlockCLE h).symm`. -/
@[simp] theorem localFrameBlockCLE_symm_apply (h : IsFusionFrameSystem V v φ)
    (g : lp (fun i ↦ V i) 2) : (localFrameBlockCLE h).symm g = localFrameInvBlockCLM h g := by rfl

private lemma sigmaL2Equiv_comp_symm :
    (sigmaL2Equiv (𝕜 := 𝕜) J).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (sigmaL2Equiv (𝕜 := 𝕜) J).symm.toContinuousLinearEquiv.toContinuousLinearMap = 1 := by
  refine ContinuousLinearMap.ext fun d ↦ lp.ext (funext fun i ↦ lp.ext (funext fun j ↦ ?_)); simp
private lemma sigmaL2Equiv_symm_comp_self :
    (sigmaL2Equiv (𝕜 := 𝕜) J).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (sigmaL2Equiv (𝕜 := 𝕜) J).toContinuousLinearEquiv.toContinuousLinearMap = 1 := by
  refine ContinuousLinearMap.ext fun c ↦ lp.ext (funext fun p ↦ ?_); simp

/-- Analysis operator factorization `U ∘ C_{vφ} = (⊕ᵢ C_{φ^{(i)}}) ∘ C_V`. -/
theorem frameAnalysisCLM_globalFrame (h : IsFusionFrameSystem V v φ) :
    (sigmaL2Equiv (𝕜 := 𝕜) J).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (frameAnalysisCLM 𝕜 (globalFrame V v φ)) =
      (localAnalysisBlockCLM h).comp (fusionAnalysisCLM V v) := by
  refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun i ↦ lp.ext (funext fun j ↦ ?_))
  rw [comp_apply]
  change (sigmaL2Equiv (𝕜 := 𝕜) J (frameAnalysisCLM 𝕜 (globalFrame V v φ) f)) i j =
    (localAnalysisBlockCLM h (fusionAnalysisCLM V v f)) i j
  obtain ⟨_, B_g, hg⟩ := h.exists_isHilbertFrame_globalFrame
  obtain ⟨_, B_i, hφ⟩ := h.exists_localFrame_bounds i
  rw [sigmaL2Equiv_apply_apply, frameAnalysisCLM_apply ⟨B_g, hg.isBesselFamily⟩,
    inner_globalFrame_eq, localAnalysisBlockCLM_apply,
    frameAnalysisCLM_apply ⟨B_i, hφ.isBesselFamily⟩,
    fusionAnalysisCLM_apply h.isFusionFrame.isBesselFusionSequence, inner_smul_right]
/-- Isolated form of the global analysis operator factorization
`C_{vφ} = U⁻¹ ∘ (⊕ᵢ C_{φ^{(i)}}) ∘ C_V`. -/
theorem frameAnalysisCLM_globalFrame_eq (h : IsFusionFrameSystem V v φ) :
    frameAnalysisCLM 𝕜 (globalFrame V v φ) =
      (sigmaL2Equiv (𝕜 := 𝕜) J).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((localAnalysisBlockCLM h).comp (fusionAnalysisCLM V v)) := by
  have hcomp := congrArg (ContinuousLinearMap.comp
    (sigmaL2Equiv (𝕜 := 𝕜) J).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (frameAnalysisCLM_globalFrame h)
  rwa [← comp_assoc, sigmaL2Equiv_symm_comp_self, one_def, id_comp] at hcomp

/-- Complete boundedness of the coordinate Moore–Penrose pseudoinverses `(D_{φ^{(i)}})⁺`. -/
theorem isCompletelyBounded_localSynthesisMoorePenrose (h : IsFusionFrameSystem V v φ) :
    IsCompletelyBounded (fun i ↦ (frameSynthesisCLM 𝕜 (φ i)).moorePenrose
      (isClosed_range_frameSynthesisCLM (h.exists_localFrame_bounds i))) :=
  (funext fun i ↦ (moorePenrose_frameSynthesisCLM (h.exists_localFrame_bounds i) _).symm) ▸
    isCompletelyBounded_localDualAnalysis h
/-- Surjectivity of `localSynthesisBlockCLM h` in a fusion frame system. -/
theorem surjective_localSynthesisBlockCLM (h : IsFusionFrameSystem V v φ) :
    Function.Surjective (localSynthesisBlockCLM h) := by
  rw [localSynthesisBlockCLM_def]
  exact surjective_blockDiagCLM_of_surjective _ (isCompletelyBounded_localSynthesis h)
    (fun i ↦ by
      rw [frameSynthesisCLM_def]
      exact (isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM.mp
        (isGFrame_scalarGFamily_iff.mpr (h.exists_localFrame_bounds i))).2)
    (isCompletelyBounded_localSynthesisMoorePenrose h)
/-- Closedness of the range of `localSynthesisBlockCLM h`. -/
theorem isClosed_range_localSynthesisBlockCLM (h : IsFusionFrameSystem V v φ) :
    IsClosed (LinearMap.range (localSynthesisBlockCLM h).toLinearMap :
      Set (lp (fun i ↦ V i) 2)) := by
  rw [LinearMap.range_eq_top.mpr (surjective_localSynthesisBlockCLM h)]; exact isClosed_univ
/-- Agreement of `(localSynthesisBlockCLM h)⁺` with `⊕ᵢ (D_{φ^{(i)}})⁺`. -/
theorem moorePenrose_localSynthesisBlockCLM_eq_blockDiagCLM (h : IsFusionFrameSystem V v φ) :
    (localSynthesisBlockCLM h).moorePenrose (isClosed_range_localSynthesisBlockCLM h) =
      blockDiagCLM (fun i ↦ (frameSynthesisCLM 𝕜 (φ i)).moorePenrose
        (isClosed_range_frameSynthesisCLM (h.exists_localFrame_bounds i)))
        (isCompletelyBounded_localSynthesisMoorePenrose h) :=
  moorePenrose_blockDiagCLM (fun i ↦ frameSynthesisCLM 𝕜 (φ i))
    (isCompletelyBounded_localSynthesis h) (isClosed_range_localSynthesisBlockCLM h)
    (isCompletelyBounded_localSynthesisMoorePenrose h)
/-- Moore–Penrose pseudoinverse formula `(⊕ᵢ D_{φ^{(i)}})⁺ = localDualAnalysisBlockCLM h`. -/
theorem moorePenrose_localSynthesisBlockCLM (h : IsFusionFrameSystem V v φ) :
    (localSynthesisBlockCLM h).moorePenrose (isClosed_range_localSynthesisBlockCLM h) =
      localDualAnalysisBlockCLM h := by
  rw [moorePenrose_localSynthesisBlockCLM_eq_blockDiagCLM h, localDualAnalysisBlockCLM_def]
  exact blockDiagCLM_congr
    (funext fun i ↦ moorePenrose_frameSynthesisCLM (h.exists_localFrame_bounds i) _) _ _
/-- Agreement of `(localSynthesisBlockCLM h)⁺` with `⊕ᵢ C_{φ̃^{(i)}}`. -/
theorem moorePenrose_localSynthesisBlockCLM_eq_canonicalDual (h : IsFusionFrameSystem V v φ) :
    (localSynthesisBlockCLM h).moorePenrose (isClosed_range_localSynthesisBlockCLM h) =
      blockDiagCLM (fun i ↦ frameAnalysisCLM 𝕜 (canonicalDualFrame 𝕜 (φ i)))
        (isCompletelyBounded_localCanonicalDualAnalysis h) := by
  rw [moorePenrose_localSynthesisBlockCLM h, localDualAnalysisBlockCLM_eq_canonicalDual_aux h]
/-- Complete boundedness of the coordinate inverses `(frameSynthesisEquiv (hRiesz i)).symm`. -/
theorem isCompletelyBounded_localRieszSynthesisInv (h : IsFusionFrameSystem V v φ)
    (hRiesz : ∀ i, ∃ α β, IsRieszBasis 𝕜 (φ i) α β) :
    IsCompletelyBounded (fun i ↦ (frameSynthesisEquiv (hRiesz i)).symm.toContinuousLinearMap) :=
  (funext fun i ↦ (frameSynthesisEquiv_symm_toCLM (hRiesz i)).symm) ▸
    isCompletelyBounded_localDualAnalysis h
/-- Continuous linear equivalence induced by `localSynthesisBlockCLM h` when every local frame
`φ i` is a Riesz basis. -/
noncomputable def localSynthesisBlockCLE (h : IsFusionFrameSystem V v φ)
    (hRiesz : ∀ i, ∃ α β, IsRieszBasis 𝕜 (φ i) α β) :
    lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2 ≃L[𝕜] lp (fun i ↦ V i) 2 :=
  ContinuousLinearEquiv.equivOfInverse (localSynthesisBlockCLM h) (localDualAnalysisBlockCLM h)
    (fun c ↦ lp.ext (funext fun i ↦ by
      rw [localDualAnalysisBlockCLM_apply, localSynthesisBlockCLM_apply]
      have hsym : ((frameSynthesisEquiv (hRiesz i)).symm.toContinuousLinearMap)
          (frameSynthesisCLM 𝕜 (φ i) (c i)) = c i := by
        rw [ContinuousLinearEquiv.coe_coe, ← frameSynthesisEquiv_apply (hRiesz i),
          (frameSynthesisEquiv (hRiesz i)).symm_apply_apply]
      rwa [frameSynthesisEquiv_symm_toCLM (hRiesz i), comp_apply] at hsym))
    (fun g ↦ by
      rw [← comp_apply, localSynthesisBlockCLM_comp_localDualAnalysisBlockCLM h, one_apply_eq_self])
/-- Bijectivity of `localSynthesisBlockCLM h` when every local frame `φ i` is a Riesz basis. -/
theorem bijective_localSynthesisBlockCLM (h : IsFusionFrameSystem V v φ)
    (hRiesz : ∀ i, ∃ α β, IsRieszBasis 𝕜 (φ i) α β) :
    Function.Bijective (localSynthesisBlockCLM h) := (localSynthesisBlockCLE h hRiesz).bijective
/-- Pointwise evaluation of `localSynthesisBlockCLE h hRiesz`. -/
@[simp] theorem localSynthesisBlockCLE_apply (h : IsFusionFrameSystem V v φ)
    (hRiesz : ∀ i, ∃ α β, IsRieszBasis 𝕜 (φ i) α β)
    (c : lp (fun i ↦ lp (fun _ : J i ↦ 𝕜) 2) 2) :
    localSynthesisBlockCLE h hRiesz c = localSynthesisBlockCLM h c := by rfl
/-- Inverse continuous linear map of `localSynthesisBlockCLE h hRiesz`. -/
@[simp] theorem localSynthesisBlockCLE_symm_toContinuousLinearMap (h : IsFusionFrameSystem V v φ)
    (hRiesz : ∀ i, ∃ α β, IsRieszBasis 𝕜 (φ i) α β) :
    (localSynthesisBlockCLE h hRiesz).symm.toContinuousLinearMap =
      localDualAnalysisBlockCLM h := by rfl
/-- Pointwise evaluation of `(localSynthesisBlockCLE h hRiesz).symm`. -/
@[simp] theorem localSynthesisBlockCLE_symm_apply (h : IsFusionFrameSystem V v φ)
    (hRiesz : ∀ i, ∃ α β, IsRieszBasis 𝕜 (φ i) α β) (g : lp (fun i ↦ V i) 2) :
    (localSynthesisBlockCLE h hRiesz).symm g = localDualAnalysisBlockCLM h g := by rfl
/-- Agreement of `(localSynthesisBlockCLE h hRiesz).symm` with `⊕ᵢ D_{φ^{(i)}}⁻¹`. -/
theorem localSynthesisBlockCLE_symm_eq_blockDiagCLM (h : IsFusionFrameSystem V v φ)
    (hRiesz : ∀ i, ∃ α β, IsRieszBasis 𝕜 (φ i) α β) :
    (localSynthesisBlockCLE h hRiesz).symm.toContinuousLinearMap =
      blockDiagCLM (fun i ↦ (frameSynthesisEquiv (hRiesz i)).symm.toContinuousLinearMap)
        (isCompletelyBounded_localRieszSynthesisInv h hRiesz) := by
  rw [localSynthesisBlockCLE_symm_toContinuousLinearMap, localDualAnalysisBlockCLM_def]
  exact blockDiagCLM_congr (funext fun i ↦ (frameSynthesisEquiv_symm_toCLM (hRiesz i)).symm) _ _
/-- Agreement of `(localSynthesisBlockCLE h hRiesz).symm` with `⊕ᵢ C_{φ̃^{(i)}}`. -/
theorem localSynthesisBlockCLE_symm_eq_canonicalDual (h : IsFusionFrameSystem V v φ)
    (hRiesz : ∀ i, ∃ α β, IsRieszBasis 𝕜 (φ i) α β) :
    (localSynthesisBlockCLE h hRiesz).symm.toContinuousLinearMap =
      blockDiagCLM (fun i ↦ frameAnalysisCLM 𝕜 (canonicalDualFrame 𝕜 (φ i)))
        (isCompletelyBounded_localCanonicalDualAnalysis h) := by
  rw [localSynthesisBlockCLE_symm_toContinuousLinearMap,
    localDualAnalysisBlockCLM_eq_canonicalDual_aux h]
/-- Fusion analysis operator in terms of global analysis and local dual synthesis:
`C_V = (⊕ᵢ S_{φ^{(i)}}⁻¹ D_{φ^{(i)}}) ∘ U ∘ C_{vφ}`. -/
theorem fusionAnalysisCLM_eq_globalFrame (h : IsFusionFrameSystem V v φ) :
    fusionAnalysisCLM V v = (localDualSynthesisBlockCLM h).comp
      ((sigmaL2Equiv (𝕜 := 𝕜) J).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (frameAnalysisCLM 𝕜 (globalFrame V v φ))) := by
  rw [frameAnalysisCLM_globalFrame h, ← comp_assoc,
    localDualSynthesisBlockCLM_comp_localAnalysisBlockCLM h, one_def, id_comp]

section CompleteAmbient
variable [CompleteSpace H]

/-- Synthesis operator factorization `D_{vφ} = D_V ∘ (⊕ᵢ D_{φ^{(i)}}) ∘ U`. -/
theorem frameSynthesisCLM_globalFrame (h : IsFusionFrameSystem V v φ) :
    frameSynthesisCLM 𝕜 (globalFrame V v φ) =
      (fusionSynthesisCLM V v).comp ((localSynthesisBlockCLM h).comp
        (sigmaL2Equiv (𝕜 := 𝕜) J).toContinuousLinearEquiv.toContinuousLinearMap) := by
  have hadj := congrArg ContinuousLinearMap.adjoint (frameAnalysisCLM_globalFrame_eq h)
  rwa [adjoint_frameAnalysisCLM, adjoint_comp, adjoint_comp, adjoint_localAnalysisBlockCLM,
    adjoint_fusionAnalysisCLM, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.symm_symm, comp_assoc] at hadj
/-- Global frame operator factorization `S_{vφ} = D_V ∘ (⊕ᵢ S_{φ^{(i)}}) ∘ C_V`. -/
theorem frameOperatorCLM_globalFrame (h : IsFusionFrameSystem V v φ) :
    frameOperatorCLM 𝕜 (globalFrame V v φ) =
      (fusionSynthesisCLM V v).comp ((localFrameBlockCLM h).comp (fusionAnalysisCLM V v)) := by
  rw [frameOperatorCLM_def, frameSynthesisCLM_globalFrame h, frameAnalysisCLM_globalFrame_eq h,
    comp_assoc, comp_assoc,
    ← comp_assoc (sigmaL2Equiv (𝕜 := 𝕜) J).toContinuousLinearEquiv.toContinuousLinearMap,
    sigmaL2Equiv_comp_symm, one_def, id_comp, ← comp_assoc (localSynthesisBlockCLM h),
    localSynthesisBlockCLM_comp_localAnalysisBlockCLM]
/-- Fusion synthesis operator in terms of global synthesis and local dual analysis:
`D_V = D_{vφ} ∘ U⁻¹ ∘ ⊕ᵢ (C_{φ^{(i)}} S_{φ^{(i)}}⁻¹)`. -/
theorem fusionSynthesisCLM_eq_globalFrame (h : IsFusionFrameSystem V v φ) :
    fusionSynthesisCLM V v = (frameSynthesisCLM 𝕜 (globalFrame V v φ)).comp
      ((sigmaL2Equiv (𝕜 := 𝕜) J).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (localDualAnalysisBlockCLM h)) := by
  rw [frameSynthesisCLM_globalFrame h, comp_assoc, comp_assoc,
    ← comp_assoc (sigmaL2Equiv (𝕜 := 𝕜) J).toContinuousLinearEquiv.toContinuousLinearMap,
    sigmaL2Equiv_comp_symm, one_def, id_comp,
    localSynthesisBlockCLM_comp_localDualAnalysisBlockCLM h, one_def, comp_id]
/-- Fusion frame operator in terms of global synthesis/analysis and the local dual frame block:
`S_V = D_{vφ} ∘ U⁻¹ ∘ (⊕ᵢ C_{φ^{(i)}} S_{φ^{(i)}}⁻² D_{φ^{(i)}}) ∘ U ∘ C_{vφ}`. -/
theorem fusionFrameCLM_eq_globalFrame (h : IsFusionFrameSystem V v φ) :
    fusionFrameCLM V v = (frameSynthesisCLM 𝕜 (globalFrame V v φ)).comp
      ((sigmaL2Equiv (𝕜 := 𝕜) J).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((blockDiagCLM (fun i ↦ (frameAnalysisCLM 𝕜 (φ i)).comp
            ((Ring.inverse (frameOperatorCLM 𝕜 (φ i))).comp
              ((Ring.inverse (frameOperatorCLM 𝕜 (φ i))).comp (frameSynthesisCLM 𝕜 (φ i)))))
            (isCompletelyBounded_localDualFrame h)).comp
          ((sigmaL2Equiv (𝕜 := 𝕜) J).toContinuousLinearEquiv.toContinuousLinearMap.comp
            (frameAnalysisCLM 𝕜 (globalFrame V v φ))))) := by
  have hduals : (localDualAnalysisBlockCLM h).comp (localDualSynthesisBlockCLM h) =
      blockDiagCLM _ (isCompletelyBounded_localDualFrame h) := by
    rw [localDualAnalysisBlockCLM_def, localDualSynthesisBlockCLM_def, ← blockDiagCLM_comp]
    exact blockDiagCLM_congr (funext fun _ ↦ by simp only [comp_assoc]) _ _
  rw [fusionFrameCLM_def]
  conv_lhs => rw [fusionSynthesisCLM_eq_globalFrame h, fusionAnalysisCLM_eq_globalFrame h]
  simp only [comp_assoc]; rw [← comp_assoc (localDualAnalysisBlockCLM h), hduals]

private lemma ringInverse_globalFrame_eq_of_left_inv (h : IsFusionFrameSystem V v φ)
    {T : H →L[𝕜] H} (hT : T.comp (frameOperatorCLM 𝕜 (globalFrame V v φ)) = 1) :
    Ring.inverse (frameOperatorCLM 𝕜 (globalFrame V v φ)) = T := by
  have hS : IsUnit (frameOperatorCLM 𝕜 (globalFrame V v φ)) := by
    rw [frameOperatorCLM_eq_gFrameCLM_aux]
    exact isGFrame_iff_isUnit_gFrameCLM.mp
      (isGFrame_scalarGFamily_iff.mpr h.exists_isHilbertFrame_globalFrame)
  have hT' : T * frameOperatorCLM 𝕜 (globalFrame V v φ) = 1 := hT
  rw [← one_mul (Ring.inverse _), ← hT', mul_assoc, Ring.mul_inverse_cancel _ hS, mul_one]

/-- Inverse global frame operator formula when `(V, v)` is a fusion Riesz basis:
`S_{vφ}⁻¹ = C_V⁻¹ ∘ (⊕ᵢ S_{φ^{(i)}}⁻¹) ∘ D_V⁻¹`. -/
theorem ringInverse_frameOperatorCLM_globalFrame_of_isFusionRieszBasis
    (h : IsFusionFrameSystem V v φ) (hR : IsFusionRieszBasis V v) :
    Ring.inverse (frameOperatorCLM 𝕜 (globalFrame V v φ)) =
      (fusionAnalysisEquiv hR).symm.toContinuousLinearMap.comp
        ((localFrameInvBlockCLM h).comp (fusionSynthesisEquiv hR).symm.toContinuousLinearMap) := by
  refine ringInverse_globalFrame_eq_of_left_inv h ?_
  have hD : (fusionSynthesisEquiv hR).symm.toContinuousLinearMap.comp (fusionSynthesisCLM V v) =
      1 := ContinuousLinearMap.ext fun g ↦ by
    rw [comp_apply, one_apply_eq_self, ContinuousLinearEquiv.coe_coe,
      ← fusionSynthesisEquiv_apply hR g, (fusionSynthesisEquiv hR).symm_apply_apply]
  have hC : (fusionAnalysisEquiv hR).symm.toContinuousLinearMap.comp (fusionAnalysisCLM V v) =
      1 := ContinuousLinearMap.ext fun f ↦ by
    rw [comp_apply, one_apply_eq_self, ContinuousLinearEquiv.coe_coe,
      ← fusionAnalysisEquiv_apply hR f, (fusionAnalysisEquiv hR).symm_apply_apply]
  rw [frameOperatorCLM_globalFrame h, comp_assoc, comp_assoc,
    ← comp_assoc (fusionSynthesisEquiv hR).symm.toContinuousLinearMap (fusionSynthesisCLM V v),
    hD, one_def, id_comp, ← comp_assoc (localFrameInvBlockCLM h) (localFrameBlockCLM h),
    localFrameInvBlockCLM_comp_localFrameBlockCLM h, one_def, id_comp, hC]
/-- Equivalence between the local-projection commutation condition and its ambient-space
`starProjection` formulation. -/
theorem orthogonalProjectionOnto_comm_iff_starProjection_comm :
    (∀ i, (V i).orthogonalProjectionOnto.comp
        ((Ring.inverse (fusionFrameCLM V v)).comp (frameOperatorCLM 𝕜 (globalFrame V v φ))) =
      (frameOperatorCLM 𝕜 (φ i)).comp (V i).orthogonalProjectionOnto) ↔
    (∀ i, (V i).starProjection.comp
        ((Ring.inverse (fusionFrameCLM V v)).comp (frameOperatorCLM 𝕜 (globalFrame V v φ))) =
      (V i).subtypeL.comp ((frameOperatorCLM 𝕜 (φ i)).comp (V i).orthogonalProjectionOnto)) :=
  forall_congr' fun i ↦ ⟨fun hi ↦ ContinuousLinearMap.ext fun f ↦ by
    simpa only [comp_apply, Submodule.coe_orthogonalProjectionOnto_apply, Submodule.subtypeL_apply]
      using congrArg (fun x : V i ↦ (x : H)) (DFunLike.congr_fun hi f),
    fun hi ↦ ContinuousLinearMap.ext fun f ↦ Subtype.ext <| by
      simpa only [comp_apply, Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.subtypeL_apply] using DFunLike.congr_fun hi f⟩
/-- Inverse global frame operator formula under the commutation condition
`π_{V_i} S_V⁻¹ S_{vφ} = S_{φ^{(i)}} π_{V_i}`: `S_{vφ}⁻¹ = C_V⁺ ∘ (⊕ᵢ S_{φ^{(i)}}⁻¹) ∘ D_V⁺`. -/
theorem ringInverse_frameOperatorCLM_globalFrame_of_comm (h : IsFusionFrameSystem V v φ)
    (hass : ∀ i, (V i).orthogonalProjectionOnto.comp
        ((Ring.inverse (fusionFrameCLM V v)).comp (frameOperatorCLM 𝕜 (globalFrame V v φ))) =
      (frameOperatorCLM 𝕜 (φ i)).comp (V i).orthogonalProjectionOnto) :
    Ring.inverse (frameOperatorCLM 𝕜 (globalFrame V v φ)) =
      ((fusionAnalysisCLM V v).moorePenrose (isClosed_range_fusionAnalysisCLM h.isFusionFrame)).comp
        ((localFrameInvBlockCLM h).comp ((fusionSynthesisCLM V v).moorePenrose
          (isClosed_range_fusionSynthesisCLM h.isFusionFrame))) := by
  refine ringInverse_globalFrame_eq_of_left_inv h ?_
  have hmid : (localFrameInvBlockCLM h).comp (((fusionSynthesisCLM V v).moorePenrose
      (isClosed_range_fusionSynthesisCLM h.isFusionFrame)).comp
        (frameOperatorCLM 𝕜 (globalFrame V v φ))) = fusionAnalysisCLM V v := by
    rw [moorePenrose_fusionSynthesisCLM h.isFusionFrame]
    refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun i ↦ ?_)
    have hci := DFunLike.congr_fun (hass i) f; rw [comp_apply, comp_apply, comp_apply] at hci
    have hinv := DFunLike.congr_fun
      (ringInverse_comp_gFrameCLM (isGFrame_scalarGFamily_iff.mpr (h.exists_localFrame_bounds i)))
      ((V i).orthogonalProjectionOnto f)
    rw [← frameOperatorCLM_eq_gFrameCLM_aux, comp_apply, one_apply_eq_self] at hinv
    rw [comp_apply, localFrameInvBlockCLM_apply, comp_apply, comp_apply,
      fusionAnalysisCLM_apply h.isFusionFrame.isBesselFusionSequence,
      fusionAnalysisCLM_apply h.isFusionFrame.isBesselFusionSequence, hci, map_smul, hinv]
  rw [comp_assoc, comp_assoc, hmid, moorePenrose_fusionAnalysisCLM h.isFusionFrame, comp_assoc,
    ← fusionFrameCLM_def, ringInverse_comp_fusionFrameCLM h.isFusionFrame]
/-- If `(V, v)` is a fusion Riesz basis, then the commutation condition
`π_{V_i} S_V⁻¹ S_{vφ} = S_{φ^{(i)}} π_{V_i}` holds automatically via projection biorthogonality. -/
theorem comm_assumption_of_isFusionRieszBasis (h : IsFusionFrameSystem V v φ)
    (hR : IsFusionRieszBasis V v) (i : ι) :
    (V i).orthogonalProjectionOnto.comp
        ((Ring.inverse (fusionFrameCLM V v)).comp (frameOperatorCLM 𝕜 (globalFrame V v φ))) =
      (frameOperatorCLM 𝕜 (φ i)).comp (V i).orthogonalProjectionOnto := by
  classical
  have hbi := (isFusionRieszBasis_iff_starProjection_ringInverse h.isFusionFrame).mp hR
  ext1 f; apply Subtype.ext
  let u : ∀ j, V j := fun j ↦ frameOperatorCLM 𝕜 (φ j) ((V j).orthogonalProjectionOnto f)
  have hs0 := hasSum_fusionSynthesisCLM h.isFusionFrame.isBesselFusionSequence
    (localFrameBlockCLM h (fusionAnalysisCLM V v f))
  rw [show fusionSynthesisCLM V v (localFrameBlockCLM h (fusionAnalysisCLM V v f)) =
    frameOperatorCLM 𝕜 (globalFrame V v φ) f by
      rw [frameOperatorCLM_globalFrame h, comp_apply, comp_apply]] at hs0
  let L : H →L[𝕜] H :=
    ((v i ^ 2 : ℝ) : 𝕜) • ((V i).starProjection.comp (Ring.inverse (fusionFrameCLM V v)))
  have hsL := L.hasSum hs0
  have hterm : (fun j ↦ L ((v j : 𝕜) • ((localFrameBlockCLM h (fusionAnalysisCLM V v f) j : V j) :
      H))) = fun j ↦ if j = i then ((v i ^ 2 : ℝ) : 𝕜) • (u i : H) else 0 := funext fun j ↦ by
    have hgj : localFrameBlockCLM h (fusionAnalysisCLM V v f) j = (v j : 𝕜) • u j := by
      rw [localFrameBlockCLM_apply, fusionAnalysisCLM_apply h.isFusionFrame.isBesselFusionSequence,
        map_smul]
    have hproj : (V j).starProjection (u j : H) = (u j : H) :=
      Submodule.starProjection_eq_self_iff.mpr (u j).2
    have hbij := DFunLike.congr_fun (hbi i j) (u j : H)
    simp only [smul_apply, comp_apply, hproj] at hbij
    rw [hgj, Submodule.coe_smul_of_tower, smul_smul, ← RCLike.ofReal_mul, ← sq, map_smul]
    dsimp only [L]; rw [smul_apply, comp_apply, hbij]
    rcases eq_or_ne j i with rfl | hne <;> simp [*, Ne.symm]
  rw [hterm] at hsL
  have hproj_eq : (V i).starProjection
      (Ring.inverse (fusionFrameCLM V v) (frameOperatorCLM 𝕜 (globalFrame V v φ) f)) = (u i : H) :=
    smul_right_injective H (RCLike.ofReal_ne_zero.mpr (pow_ne_zero 2 (h.weight_pos i).ne'))
      (hsL.unique (hasSum_ite_eq i (((v i ^ 2 : ℝ) : 𝕜) • (u i : H))))
  simpa only [comp_apply, Submodule.coe_orthogonalProjectionOnto_apply, u] using hproj_eq
/-- If every local frame `φ i` is `A₀`-tight, then `S_{vφ} = (A₀ : 𝕜) • S_V`. -/
theorem frameOperatorCLM_globalFrame_of_isTightFrame (h : IsFusionFrameSystem V v φ)
    {A₀ : ℝ} (hTight : ∀ i, IsTightFrame 𝕜 (φ i) A₀) :
    frameOperatorCLM 𝕜 (globalFrame V v φ) = (A₀ : 𝕜) • fusionFrameCLM V v := by
  have hloc : localFrameBlockCLM h = (A₀ : 𝕜) • ContinuousLinearMap.id 𝕜 (lp (fun i ↦ V i) 2) :=
    ContinuousLinearMap.ext fun g ↦ lp.ext <| funext fun i ↦ by
      have hA₀ : 0 < A₀ := (isHilbertFrame_iff.mp (isTightFrame_iff.mp (hTight i))).1
      have hS : frameOperatorCLM 𝕜 (φ i) = (A₀ : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) := by
        rw [frameOperatorCLM_eq_gFrameCLM_aux]
        exact (isTightFrame_iff_frameCLM_eq_smul (h.exists_localFrame_bounds i) hA₀).mp (hTight i)
      rw [localFrameBlockCLM_apply, hS, smul_apply, id_apply, smul_apply, id_apply, lp.coeFn_smul,
        Pi.smul_apply]
  rw [frameOperatorCLM_globalFrame h, hloc, smul_comp, comp_smul, id_comp, ← fusionFrameCLM_def]
/-- If every local frame `φ i` is `A₀`-tight with a common constant `A₀`, then the commutation
condition `π_{V_i} S_V⁻¹ S_{vφ} = S_{φ^{(i)}} π_{V_i}` holds. -/
theorem comm_assumption_of_isTightFrame (h : IsFusionFrameSystem V v φ) {A₀ : ℝ}
    (hTight : ∀ i, IsTightFrame 𝕜 (φ i) A₀) (i : ι) :
    (V i).orthogonalProjectionOnto.comp
        ((Ring.inverse (fusionFrameCLM V v)).comp (frameOperatorCLM 𝕜 (globalFrame V v φ))) =
      (frameOperatorCLM 𝕜 (φ i)).comp (V i).orthogonalProjectionOnto := by
  have hA₀ : 0 < A₀ := (isHilbertFrame_iff.mp (isTightFrame_iff.mp (hTight i))).1
  have hS : frameOperatorCLM 𝕜 (φ i) = (A₀ : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) := by
    rw [frameOperatorCLM_eq_gFrameCLM_aux]
    exact (isTightFrame_iff_frameCLM_eq_smul (h.exists_localFrame_bounds i) hA₀).mp (hTight i)
  rw [frameOperatorCLM_globalFrame_of_isTightFrame h hTight, comp_smul,
    ringInverse_comp_fusionFrameCLM h.isFusionFrame, comp_smul, one_def, comp_id, hS, smul_comp,
    id_comp]
end CompleteAmbient
end FusionFrameSystemIdentities

/-- Concrete fusion frame system on `EuclideanSpace ℂ (Fin 2)` satisfying the projection
commutation condition `π_{V_i} S_V⁻¹ S_{vφ} = S_{φ^{(i)}} π_{V_i}` whose underlying fusion frame
is not a fusion Riesz basis. -/
theorem exists_fusionFrameSystem_comm_not_isFusionRieszBasis_euclideanFinTwo :
    ∃ (V : Fin 2 → Submodule ℂ (EuclideanSpace ℂ (Fin 2)))
      (_ : ∀ i, CompleteSpace (V i)) (v : Fin 2 → ℝ) (J : Fin 2 → Type)
      (φ : ∀ i, J i → V i) (_ : IsFusionFrameSystem V v φ), ¬ IsFusionRieszBasis V v ∧
      ∀ i, (V i).orthogonalProjectionOnto.comp
        ((Ring.inverse (fusionFrameCLM V v)).comp (frameOperatorCLM ℂ (globalFrame V v φ))) =
        (frameOperatorCLM ℂ (φ i)).comp (V i).orthogonalProjectionOnto := by
  let V : Fin 2 → Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := fun _ ↦ ⊤
  let v : Fin 2 → ℝ := fun _ ↦ 1
  let eTop : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearIsometryEquiv.ofTop (EuclideanSpace ℂ (Fin 2)) ⊤ rfl
  let b : Fin 2 → (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) :=
    fun j ↦ eTop.symm (EuclideanSpace.basisFun (Fin 2) ℂ j)
  let φ : ∀ i, (fun _ : Fin 2 ↦ Fin 2) i → V i := fun _ j ↦ b j
  have hV : IsFusionFrame V v := isFusionFrame_iff.mpr ⟨2, 2, isFusionFrameWithBounds_iff.mpr
    ⟨fun _ ↦ zero_lt_one, by norm_num, le_rfl, fun f ↦ by
      have hsum : (∑' i : Fin 2, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) = 2 * ‖f‖ ^ 2 := by
        rw [tsum_fintype, Fin.sum_univ_two]
        simp only [V, v, Submodule.starProjection_top, id_apply, one_pow, one_mul]; ring
      exact ⟨Summable.of_finite, hsum.ge, hsum.le⟩⟩⟩
  have hb_parseval : IsParsevalFrame ℂ b := by
    rw [isParsevalFrame_iff, ← isHilbertFrame_map_linearIsometryEquiv_iff (e := eTop),
      show (fun j ↦ eTop (b j)) = (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis from
        funext fun j ↦ by simp [b]]
    exact isParsevalFrame_iff.mp (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis.isParsevalFrame
  have hTight : ∀ i, IsTightFrame ℂ (φ i) 1 :=
    fun _ ↦ isTightFrame_iff.mpr (isParsevalFrame_iff.mp hb_parseval)
  have hSys : IsFusionFrameSystem V v φ := isFusionFrameSystem_iff.mpr
    ⟨1, 1, isFusionFrameSystemWithBounds_iff.mpr
      ⟨hV, zero_lt_one, le_rfl, fun i ↦ isTightFrame_iff.mp (hTight i)⟩⟩
  refine ⟨V, inferInstance, v, fun _ ↦ Fin 2, φ, hSys, fun hRB ↦ ?_,
    comm_assumption_of_isTightFrame hSys hTight⟩
  obtain ⟨_, _, hrb⟩ := isFusionRieszBasis_iff.mp hRB
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  have hle := hrb.lower_le Finset.univ
    (fun i : Fin 2 ↦ (if i = 0 then ⟨e₀, trivial⟩ else ⟨-e₀, trivial⟩ : V i))
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    v, RCLike.ofReal_one, one_smul, add_neg_cancel, norm_zero, zero_pow two_ne_zero, norm_neg,
    he₀_norm, one_pow] at hle
  linarith [hrb.lower_pos]

end Papers.arxiv_2303_15129
