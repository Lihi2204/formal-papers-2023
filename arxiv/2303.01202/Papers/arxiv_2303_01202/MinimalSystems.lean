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

public import Papers.arxiv_2303_01202.RieszBases
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Fusion Riesz Systems, Riesz Decompositions, and Exact Fusion Frames

Formalization of the second half of Section 4 (`Other notions in fusion frame theory`) of
*A Survey of Fusion Frames in Hilbert Spaces* (`arXiv:2303.01202v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

- Equality `S_{vφ} = S_V` for local Parseval frames
  (`global_frameCLM_eq_fusionFrameCLM_of_parseval`).
- Six-way equivalence for fusion frame systems with local Riesz bases (`fusion_riesz_system_tfae`)
  and canonical dual identity (`canonical_dual_of_fusionRieszSystem`).
- Commutation and tight fusion Riesz basis corollaries
  (`IsFusionRieszBasis.isOrthonormalFusionBasis_of_comm`,
  `IsFusionRieszBasis.isOrthonormalFusionBasis_of_isTightFusionFrame`).
- Exactness of fusion Riesz bases (`IsFusionRieszBasis.isExactFusionFrame`) and 3-dimensional
  counterexample to the converse
  (`exists_exactFusionFrame_not_isFusionRieszBasis_euclideanFinThree`).

## Source correspondence

Corresponds to `Main.tex:1066-1157` of `Main.tex`
(`arXiv:2303.01202v1`):
- Lemma `\ref{globalisfusion}` (`Main.tex:1068-1079`)
- Theorem `\ref{minimalchaR}` (`Main.tex:1083-1129`)
- Unnamed corollary (`Main.tex:1133-1142`)
- Proposition `\ref{exactfusion}` (`Main.tex:1146-1156`)

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2303_01202

section PrivateHelpers
variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma completeSpace_of_hasOrthogonalProjection_ms (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] : CompleteSpace ↥U := by
  have hcl : IsClosed (U : Set H) := by
    rw [← U.range_starProjection]
    exact U.isIdempotentElem_starProjection.isClosed_range
  exact hcl.completeSpace_coe

omit [CompleteSpace H] in
private lemma isClosed_subspaceDirectSumSubmodule_ms (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] :
    IsClosed ((subspaceDirectSumSubmodule V : Submodule 𝕜 (AmbientDirectSum H I)) :
      Set (AmbientDirectSum H I)) := by
  refine (isClosed_directSumSubmodule_iff V).mpr fun i ↦ ?_
  rw [← (V i).range_starProjection]
  exact (V i).isIdempotentElem_starProjection.isClosed_range

omit [CompleteSpace H] in
private lemma mem_orthogonal_subspaceDirectSumSubmodule_ms (V : I → Submodule 𝕜 H)
    (f : AmbientDirectSum H I) :
    f ∈ (subspaceDirectSumSubmodule V)ᗮ ↔ ∀ i, (f : I → H) i ∈ (V i)ᗮ := by
  change f ∈ (directSumSubmodule V)ᗮ ↔ _
  rw [orthogonal_directSumSubmodule V, mem_directSumSubmodule_iff]

omit [CompleteSpace H] in
private lemma orthogonal_subspaceDirectSum_le_ker_synthesis_ms
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {D : AmbientDirectSum H I →L[𝕜] H} (hD : IsFusionSynthesisOp V v D) :
    (subspaceDirectSumSubmodule V)ᗮ ≤ LinearMap.ker D.toLinearMap := by
  intro f hf
  rw [mem_orthogonal_subspaceDirectSumSubmodule_ms] at hf
  rw [LinearMap.mem_ker, coe_coe]
  have hs := isFusionSynthesisOp_iff.mp hD f
  have h0 : (fun i ↦ (v i : 𝕜) • (V i).starProjection ((f : I → H) i)) = fun _ ↦ (0 : H) :=
    funext fun i ↦ by rw [(V i).starProjection_apply_eq_zero_iff.mpr (hf i), smul_zero]
  rw [h0] at hs
  exact hs.unique hasSum_zero

end PrivateHelpers

/-! ### Parseval Frame Operator Equality (`Lemma \ref{globalisfusion}`) -/

section GlobalIsFusion

variable {𝕜 H I : Type*} {J : I → Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- If each `φ i` is a Parseval frame for `V i` and `0 < v_i`, then `(V, v)` is a fusion frame if
and only if `(v_i φ_{ij})` is a frame for `H`, and whenever `hf : IsHilbertFrame 𝕜 (v φ) A_g B_g`
holds, `S_{vφ} = S_V`. -/
theorem global_frameCLM_eq_fusionFrameCLM_of_parseval
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} (hv : ∀ i, 0 < v i)
    {φ : ∀ i, J i → ↥(V i)} (hφ : ∀ i, InnerProductSpace.IsParsevalFrame 𝕜 (φ i)) :
    (IsFusionFrame V v ↔
      ∃ A_g B_g, InnerProductSpace.IsHilbertFrame 𝕜
        (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) A_g B_g) ∧
    ∀ {A_g B_g : ℝ} (hf : InnerProductSpace.IsHilbertFrame 𝕜
        (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) A_g B_g),
      hf.isBesselFamily.frameCLM = fusionFrameCLM V v := by
  have h1 : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (φ i) 1 1 := fun i ↦
    InnerProductSpace.isParsevalFrame_iff.mp (hφ i)
  have hiff := isFusionFrame_iff_isHilbertFrame_weightedSigma hv zero_lt_one le_rfl h1
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  refine ⟨hiff, fun {A_g B_g} hf ↦ ?_⟩
  have hV : IsFusionFrame V v := hiff.mpr ⟨A_g, B_g, hf⟩
  have hSys : IsFusionFrameSystem V v φ := isFusionFrameSystem_iff.mpr
    ⟨hV, 1, 1, zero_lt_one, le_rfl, fun i ↦ ⟨1, 1, le_rfl, le_rfl, h1 i⟩⟩
  have hV_comp : ∀ i, CompleteSpace ↥(V i) := fun i ↦
    completeSpace_of_hasOrthogonalProjection_ms (V i)
  have hdual : ∀ i, InnerProductSpace.IsDualFramePair 𝕜 (φ i) (φ i) := fun i ↦ by
    refine InnerProductSpace.isDualFramePair_iff.mpr ⟨⟨1, 1, h1 i⟩, ⟨1, 1, h1 i⟩, fun y ↦ ?_⟩
    have ht : InnerProductSpace.IsTightFrame 𝕜 (φ i) 1 :=
      InnerProductSpace.isTightFrame_iff.mpr (h1 i)
    have hs := isVectorFrameOp_iff.mp (isVectorFrameOp_frameCLM (h1 i).isBesselFamily) y
    have hid := DFunLike.congr_fun ht.frameCLM_eq_smul_id y
    rw [RCLike.ofReal_one, one_smul, ContinuousLinearMap.id_apply] at hid
    rwa [hid] at hs
  obtain ⟨B₁, B₂, hvφ, hvφd, hEq, _⟩ := fusionFrameCLM_eq_synthesis_comp_analysis_of_dual
    hSys hdual ⟨1, fun i ↦ ⟨1, 1, le_rfl, h1 i⟩⟩
  have hframe_eq : hf.isBesselFamily.frameCLM = hvφd.synthesisCLM.comp hvφ.analysisCLM := by
    have hsyn : hvφd.synthesisCLM = hvφ.synthesisCLM :=
      (isVectorSynthesisOp_synthesisCLM hvφd).eq_synthesisCLM hvφ
    rw [hsyn, ← InnerProductSpace.IsBesselFamily.frameCLM_def]
    exact (isVectorFrameOp_frameCLM hf.isBesselFamily).unique (isVectorFrameOp_frameCLM hvφ)
  exact hframe_eq.trans hEq.symm

end GlobalIsFusion

/-! ### Characterization of Fusion Riesz Bases Among Fusion Frame Systems
(`Theorem \ref{minimalchaR}`, Commutation Corollary, and `Proposition \ref{exactfusion}`) -/

section MinimalChaRAndExact

variable {𝕜 H I : Type*} {J : I → Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma exists_norm_sum_le_of_hasSum {α E : Type*} [NormedAddCommGroup E]
    {g : α → E} {a : E} (ha : HasSum g a) : ∃ C : ℝ, ∀ t : Finset α, ‖∑ j ∈ t, g j‖ ≤ C := by
  classical
  obtain ⟨t₀, ht₀⟩ := Metric.tendsto_atTop.mp ha 1 zero_lt_one
  refine ⟨(∑ j ∈ t₀, ‖g j‖) + 2, fun t ↦ ?_⟩
  have h0 : dist (∑ j ∈ t₀, g j) a < 1 := ht₀ t₀ le_rfl
  have h1 : dist (∑ j ∈ t₀ ∪ (t \ t₀), g j) a < 1 := ht₀ _ Finset.subset_union_left
  have hsum_u : ∑ j ∈ t₀ ∪ (t \ t₀), g j = (∑ j ∈ t₀, g j) + ∑ j ∈ t \ t₀, g j :=
    Finset.sum_union Finset.disjoint_sdiff
  have htail : ‖∑ j ∈ t \ t₀, g j‖ ≤ 2 := by
    have hdiff : ∑ j ∈ t \ t₀, g j = (∑ j ∈ t₀ ∪ (t \ t₀), g j - a) - (∑ j ∈ t₀, g j - a) := by
      rw [hsum_u]; abel
    rw [hdiff]
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith
  have hdisj : Disjoint (t ∩ t₀) (t \ t₀) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : (t ∩ t₀) ∪ (t \ t₀) = t := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hsplit : ∑ j ∈ t, g j = (∑ j ∈ t ∩ t₀, g j) + ∑ j ∈ t \ t₀, g j := by
    rw [← Finset.sum_union hdisj, hunion]
  have hhead : ‖∑ j ∈ t ∩ t₀, g j‖ ≤ ∑ j ∈ t₀, ‖g j‖ :=
    (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ norm_nonneg _)
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hhead htail)

section WithSubspaceFamily
variable {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]

local instance instCompleteSpaceViR (i : I) : CompleteSpace ↥(V i) :=
  completeSpace_of_hasOrthogonalProjection_ms (V i)

/-- Six-way equivalence for fusion frame systems `(V, v, φ)` with `V_i ≠ ⊥` and local Riesz bases
`φ i`: minimality of `(V_i)`, being a Riesz decomposition, being a fusion Riesz basis,
`(v_i φ_{ij})` being a Riesz basis, `S_V⁻¹ V_i ⊥ V_k` (`i ≠ k`), and
`v_i^2 π_{V_k} S_V⁻¹ π_{V_i} = δ_{ik} π_{V_i}` are all equivalent. -/
theorem fusion_riesz_system_tfae
    (hne : ∀ i, V i ≠ ⊥)
    {v : I → ℝ} {φ : ∀ i, J i → ↥(V i)} (hSys : IsFusionFrameSystem V v φ)
    (hRB_loc : ∀ i, ∃ αᵢ βᵢ, InnerProductSpace.IsRieszBasis 𝕜 (φ i) αᵢ βᵢ) :
    List.TFAE
      [ IsMinimalSubspaceFamily V,
        IsRieszDecomposition V,
        IsFusionRieszBasis V v,
        ∃ α β, InnerProductSpace.IsRieszBasis 𝕜
          (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) α β,
        Pairwise (fun i k ↦ Submodule.IsOrtho
          ((V i).map ((fusionFrameEquiv hSys.isFusionFrame).symm : H →L[𝕜] H).toLinearMap)
          (V k)),
        (∀ i : I, ((v i : 𝕜) ^ 2) •
          ((V i).starProjection.comp
            (((fusionFrameEquiv hSys.isFusionFrame).symm : H →L[𝕜] H).comp
              (V i).starProjection)) = (V i).starProjection) ∧
        (∀ i k : I, i ≠ k → ((v i : 𝕜) ^ 2) •
          ((V k).starProjection.comp
            (((fusionFrameEquiv hSys.isFusionFrame).symm : H →L[𝕜] H).comp
              (V i).starProjection)) = 0) ] := by
  classical
  obtain ⟨hV, A, B, hA, hAB, hφ_ex⟩ := isFusionFrameSystem_iff.mp hSys
  obtain ⟨A_V, B_V, hVb⟩ := isFusionFrame_iff.mp hV
  have hv : ∀ i, 0 < v i := hVb.weight_pos
  choose Aᵢ Bᵢ hAᵢ hBᵢ hφ_fr using hφ_ex
  let Sinv : H →L[𝕜] H := ((fusionFrameEquiv hSys.isFusionFrame).symm : H →L[𝕜] H)
  tfae_have 1 → 6 := fun hmin ↦ by
    have hdiag_and_off : ∀ i : I, ∀ x : H,
        ((v i : 𝕜) ^ 2) • (V i).starProjection (Sinv ((V i).starProjection x)) =
          (V i).starProjection x ∧
        ∀ k : I, i ≠ k → (V k).starProjection (Sinv ((V i).starProjection x)) = 0 := by
      intro i x
      set u : H := (V i).starProjection x
      set y : H := Sinv u
      have hs := hSys.isFusionFrame.hasSum_starProjection_symm u
      change HasSum (fun m ↦ (v m ^ 2 : 𝕜) • (V m).starProjection y) u at hs
      have hsub := ({i} : Finset I).hasSum_iff_compl.mp hs
      rw [Finset.sum_singleton] at hsub
      set W_i := (⨆ m : {m : I // m ≠ i}, V m.1).topologicalClosure
      have hW_closed : IsClosed (W_i : Set H) := Submodule.isClosed_topologicalClosure _
      have hmem_W : u - (v i ^ 2 : 𝕜) • (V i).starProjection y ∈ W_i :=
        hW_closed.mem_of_tendsto hsub
          (Eventually.of_forall fun s ↦ Submodule.sum_mem W_i fun m _ ↦ by
            have hmi : m.1 ≠ i := Finset.notMem_singleton.mp m.2
            exact Submodule.smul_mem W_i _ (Submodule.le_topologicalClosure _
              (le_iSup (fun q : {m : I // m ≠ i} ↦ V q.1) ⟨m.1, hmi⟩
                ((V m.1).starProjection_apply_mem y))))
      have hmem_V : u - (v i ^ 2 : 𝕜) • (V i).starProjection y ∈ V i :=
        (V i).sub_mem ((V i).starProjection_apply_mem x)
          ((V i).smul_mem _ ((V i).starProjection_apply_mem y))
      have hbot : u - (v i ^ 2 : 𝕜) • (V i).starProjection y = 0 := by
        have hm : u - (v i ^ 2 : 𝕜) • (V i).starProjection y ∈ V i ⊓ W_i := ⟨hmem_V, hmem_W⟩
        rwa [isMinimalSubspaceFamily_iff.mp hmin i, Submodule.mem_bot] at hm
      have hdiag : ((v i : 𝕜) ^ 2) • (V i).starProjection y = u :=
        (sub_eq_zero.mp hbot).symm
      refine ⟨hdiag, fun k hik ↦ ?_⟩
      have hSy : fusionFrameCLM V v y = u := by
        change fusionFrameCLM V v ((fusionFrameEquiv hSys.isFusionFrame).symm u) = u
        rw [← coe_fusionFrameEquiv hSys.isFusionFrame]
        exact (fusionFrameEquiv hSys.isFusionFrame).apply_symm_apply u
      have hs_S := (isFusionFrameOp_iff.mp
        hSys.isFusionFrame.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM) y
      rw [hSy] at hs_S
      have hs_re := (RCLike.reCLM (K := 𝕜)).hasSum ((innerSL 𝕜 y).hasSum hs_S)
      have hterm : (fun m ↦ RCLike.reCLM ((innerSL 𝕜 y) (((v m : 𝕜) ^ 2) •
          (V m).starProjection y))) = fun m ↦ v m ^ 2 * ‖(V m).starProjection y‖ ^ 2 :=
        funext fun m ↦ by
          rw [RCLike.reCLM_apply, innerSL_apply_apply, inner_smul_right, ← RCLike.ofReal_pow,
            RCLike.re_ofReal_mul, inner_re_symm, (V m).re_inner_starProjection_eq_normSq y,
            ← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
      rw [hterm] at hs_re
      have hlim_re : RCLike.reCLM ((innerSL 𝕜 y) u) = v i ^ 2 * ‖(V i).starProjection y‖ ^ 2 := by
        rw [RCLike.reCLM_apply, innerSL_apply_apply, ← hdiag, inner_smul_right,
          ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, inner_re_symm,
          (V i).re_inner_starProjection_eq_normSq y, ← Submodule.norm_coe,
          Submodule.coe_orthogonalProjectionOnto_apply]
      rw [hlim_re] at hs_re
      have hpair := hs_re.summable.sum_le_tsum ({i, k} : Finset I) fun _ _ ↦
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Finset.sum_pair hik, hs_re.tsum_eq] at hpair
      have hk_le : v k ^ 2 * ‖(V k).starProjection y‖ ^ 2 ≤ 0 := by linarith
      have hk0 : ‖(V k).starProjection y‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hk_le (sq_pos_of_pos (hv k))
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hk0 (sq_nonneg _)))
    refine ⟨fun i ↦ ?_, fun i k hik ↦ ?_⟩
    · ext x
      exact (hdiag_and_off i x).1
    · ext x
      simp only [smul_apply, comp_apply, zero_apply]
      rw [(hdiag_and_off i x).2 k hik, smul_zero]
  tfae_have 6 → 5 := fun ⟨_, hoff⟩ i k hik ↦ by
    dsimp only
    rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ ⟨u, hu, rfl⟩ w hw
    have h0 := DFunLike.congr_fun (hoff i k hik) u
    simp only [smul_apply, comp_apply, zero_apply,
      (V i).starProjection_eq_self_iff.mpr hu] at h0
    have hvi0 : ((v i : 𝕜) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (hv i).ne')
    have hproj0 : (V k).starProjection (Sinv u) = 0 := (smul_eq_zero.mp h0).resolve_left hvi0
    have horth : Sinv u ∈ (V k)ᗮ := (V k).starProjection_apply_eq_zero_iff.mp hproj0
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal (V k) (Sinv u)).mp horth w hw)
  tfae_have 5 → 6 := fun hpw ↦ by
    have hoff : ∀ i k : I, i ≠ k → ∀ x : H,
        (V k).starProjection (Sinv ((V i).starProjection x)) = 0 := fun i k hik x ↦ by
      refine (V k).starProjection_apply_eq_zero_iff.mpr ?_
      rw [Submodule.mem_orthogonal]
      intro w hw
      have ho := Submodule.isOrtho_iff_inner_eq.mp (hpw hik)
      exact inner_eq_zero_symm.mp (ho _ ⟨(V i).starProjection x,
        (V i).starProjection_apply_mem x, rfl⟩ w hw)
    refine ⟨fun k ↦ ?_, fun i k hik ↦ ?_⟩
    · ext x
      have hs := ((V k).starProjection).hasSum (hSys.isFusionFrame.hasSum_symm_starProjection x)
      have hsingle := hasSum_single
        (f := fun i : I ↦ (V k).starProjection
          ((v i ^ 2 : 𝕜) • Sinv ((V i).starProjection x)))
        k fun i hik ↦ by
          rw [map_smul, hoff i k hik x, smul_zero]
      have huniq : (V k).starProjection ((v k ^ 2 : 𝕜) • Sinv ((V k).starProjection x)) =
          (V k).starProjection x := (hs.unique hsingle).symm
      rw [map_smul] at huniq
      simpa only [smul_apply, comp_apply] using huniq
    · ext x
      rw [smul_apply, comp_apply, comp_apply, zero_apply, hoff i k hik x, smul_zero]
  tfae_have 6 → 4 := fun ⟨hdiag, hoff⟩ ↦ by
    choose αᵢ βᵢ hRB_i using hRB_loc
    have hfr_glob : InnerProductSpace.IsHilbertFrame 𝕜
        (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) (A * A_V) (B * B_V) :=
      isHilbertFrame_weightedSigma_of_isFusionFrameWithBounds hVb hA hAB hφ_fr hAᵢ hBᵢ
    let ψ : (Σ i, J i) → H := fun q ↦
      Sinv ((v q.1 : 𝕜) • (((hφ_fr q.1).dualFamily q.2 : ↥(V q.1)) : H))
    have hbio : InnerProductSpace.IsBiorthogonal 𝕜
        (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) ψ := by
      rw [InnerProductSpace.isBiorthogonal_iff_ite]
      rintro ⟨i, j⟩ ⟨k, l⟩
      set dk : ↥(V k) := (hφ_fr k).dualFamily l
      have hdk : (V k).starProjection (dk : H) = (dk : H) :=
        (V k).starProjection_eq_self_iff.mpr dk.2
      have hφij : (V i).starProjection (φ i j : H) = (φ i j : H) :=
        (V i).starProjection_eq_self_iff.mpr (φ i j).2
      have hvk0 : (v k : 𝕜) ≠ 0 := by exact_mod_cast (hv k).ne'
      have hrewrite : ⟪(v i : 𝕜) • (φ i j : H), Sinv ((v k : 𝕜) • (dk : H))⟫_𝕜 =
          ((v i : 𝕜) * (v k : 𝕜)⁻¹) *
            ⟪(φ i j : H),
              ((v k : 𝕜) ^ 2) • (V i).starProjection
                (Sinv ((V k).starProjection (dk : H)))⟫_𝕜 := by
        have hproj_sym : ⟪(φ i j : H), Sinv (dk : H)⟫_𝕜 =
            ⟪(φ i j : H), (V i).starProjection (Sinv (dk : H))⟫_𝕜 := by
          calc ⟪(φ i j : H), Sinv (dk : H)⟫_𝕜
              = ⟪(V i).starProjection (φ i j : H), Sinv (dk : H)⟫_𝕜 := by rw [hφij]
            _ = ⟪(φ i j : H), (V i).starProjection (Sinv (dk : H))⟫_𝕜 :=
                (V i).starProjection_isSymmetric _ _
        rw [hdk, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, hproj_sym,
          inner_smul_right]
        field_simp [hvk0]
      dsimp only [ψ]
      rw [hrewrite]
      by_cases hik : i = k
      · subst hik
        have hd := DFunLike.congr_fun (hdiag i) (dk : H)
        simp only [smul_apply, comp_apply] at hd
        rw [hd, (V i).starProjection_eq_self_iff.mpr dk.2, mul_inv_cancel₀ hvk0, one_mul,
          ← Submodule.coe_inner]
        have hdual_eq : (hφ_fr i).dualFamily = (hRB_i i).isHilbertFrame.dualFamily := by
          funext m
          rw [(hφ_fr i).dualFamily_apply, (hRB_i i).isHilbertFrame.dualFamily_apply]
          have hfeq : (hφ_fr i).frameEquiv = (hRB_i i).isHilbertFrame.frameEquiv := by
            apply ContinuousLinearEquiv.coe_injective
            rw [(hφ_fr i).coe_frameEquiv, (hRB_i i).isHilbertFrame.coe_frameEquiv]
            exact (isVectorFrameOp_frameCLM (hφ_fr i).isBesselFamily).unique
              (isVectorFrameOp_frameCLM (hRB_i i).isHilbertFrame.isBesselFamily)
          rw [hfeq]
        have hbio_loc := InnerProductSpace.isBiorthogonal_iff_ite.mp
          (hRB_i i).isBiorthogonal_dualFamily j l
        dsimp only [dk]
        rw [hdual_eq, hbio_loc]
        by_cases hjl : j = l
        · subst hjl; simp
        · have hne : (⟨i, j⟩ : Σ m, J m) ≠ ⟨i, l⟩ := fun h ↦ hjl (eq_of_heq (Sigma.mk.inj h).2)
          simp only [hjl, hne, ↓reduceIte]
      · have hki : k ≠ i := Ne.symm hik
        have ho := DFunLike.congr_fun (hoff k i hki) (dk : H)
        simp only [smul_apply, comp_apply, zero_apply] at ho
        have hne_sig : (⟨i, j⟩ : Σ m, J m) ≠ ⟨k, l⟩ := fun h ↦ hik (congrArg Sigma.fst h)
        rw [ho, inner_zero_right, mul_zero]
        simp only [hne_sig, ↓reduceIte]
    have h41 : (∃ ψ', InnerProductSpace.IsBiorthogonal 𝕜
        (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) ψ') ↔
        ∃ α β, InnerProductSpace.IsRieszBasis 𝕜
          (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) α β :=
      (rieszBasis_of_frame_tfae_five hfr_glob).out 4 1
    exact h41.mp ⟨ψ, hbio⟩
  tfae_have 4 → 1 := fun ⟨α, β, hRB_glob⟩ ↦ by
    have hmin_v := (InnerProductSpace.isRieszBasis_iff_isHilbertFrame_and_isMinimalFamily.mp
      hRB_glob).2
    have hmin_φ : InnerProductSpace.IsMinimalFamily 𝕜
        (fun p : Σ i, J i ↦ (φ p.1 p.2 : H)) :=
      (isMinimalFamily_smul_iff (fun p : Σ i, J i ↦ (φ p.1 p.2 : H))
        (fun p ↦ by exact_mod_cast (hv p.1).ne')).mp hmin_v
    exact isMinimalSubspaceFamily_of_isMinimalFamily hRB_loc hmin_φ
  tfae_have 6 → 3 := fun ⟨hdiag, hoff⟩ ↦ by
    refine isFusionRieszBasis_iff.mpr ⟨A_V, B_V,
      (isFusionRieszBasisWithBounds_iff_isFusionFrameWithBounds_and_ker hne).mpr ⟨hVb, ?_⟩⟩
    refine le_antisymm ?_
      (orthogonal_subspaceDirectSum_le_ker_synthesis_ms
        hSys.isFusionFrame.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM)
    intro f hf
    rw [LinearMap.mem_ker, coe_coe] at hf
    rw [mem_orthogonal_subspaceDirectSumSubmodule_ms]
    intro k
    have hs := isFusionSynthesisOp_iff.mp
      hSys.isFusionFrame.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM f
    rw [hf] at hs
    have hs_proj := ((V k).starProjection.comp Sinv).hasSum hs
    rw [map_zero] at hs_proj
    have hsingle := hasSum_single
      (f := fun i : I ↦ ((V k).starProjection.comp Sinv)
        ((v i : 𝕜) • (V i).starProjection ((f : I → H) i)))
      k fun i hik ↦ by
        simp only [comp_apply, map_smul]
        have ho := DFunLike.congr_fun (hoff i k hik) ((f : I → H) i)
        simp only [smul_apply, comp_apply, zero_apply] at ho
        have hvi0 : ((v i : 𝕜) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (hv i).ne')
        rw [(smul_eq_zero.mp ho).resolve_left hvi0, smul_zero]
    have h0 := hs_proj.unique hsingle
    simp only [comp_apply, map_smul] at h0
    have hd := DFunLike.congr_fun (hdiag k) ((f : I → H) k)
    simp only [smul_apply, comp_apply] at hd
    have hvk0 : (v k : 𝕜) ≠ 0 := by exact_mod_cast (hv k).ne'
    have hproj0 : (V k).starProjection ((f : I → H) k) = 0 := by
      have hsq :
          ((v k : 𝕜) ^ 2) •
              (V k).starProjection (Sinv ((V k).starProjection ((f : I → H) k))) =
          (v k : 𝕜) • ((v k : 𝕜) •
            (V k).starProjection (Sinv ((V k).starProjection ((f : I → H) k)))) := by
        rw [smul_smul, sq]
      rw [hd] at hsq
      rw [hsq, ← h0, smul_zero]
    exact (V k).starProjection_apply_eq_zero_iff.mp hproj0
  tfae_have 3 → 2 := fun hRB ↦ by
    obtain ⟨α, β, hRBb⟩ := isFusionRieszBasis_iff.mp hRB
    have hw_inv : IsSemiNormalizedWeights (fun i ↦ (v i)⁻¹) (Real.sqrt β)⁻¹ (Real.sqrt α)⁻¹ := by
      obtain ⟨h1, h2, h3⟩ := isSemiNormalizedWeights_iff.mp hRBb.isSemiNormalizedWeights
      exact isSemiNormalizedWeights_iff.mpr ⟨inv_pos.mpr (h1.trans_le h2), inv_anti₀ h1 h2,
        fun i ↦ ⟨inv_anti₀ (h1.trans_le (h3 i).1) (h3 i).2, inv_anti₀ h1 (h3 i).1⟩⟩
    have hRB_one : IsFusionRieszBasisWithBounds V (fun _ ↦ 1)
        ((Real.sqrt β)⁻¹ ^ 2 * α) ((Real.sqrt α)⁻¹ ^ 2 * β) := by
      have hmul := hRBb.mul_semiNormalized hw_inv
      have hfun : (fun i ↦ v i * (v i)⁻¹) = fun _ : I ↦ (1 : ℝ) := funext fun i ↦
        mul_inv_cancel₀ (hv i).ne'
      rwa [hfun] at hmul
    obtain ⟨hFF1, hker1⟩ := hRB_one.isFusionFrameWithBounds_and_ker
    have hKV_cl := isClosed_subspaceDirectSumSubmodule_ms V
    have : CompleteSpace ↥(subspaceDirectSumSubmodule V) := hKV_cl.completeSpace_coe
    let D₁ : ↥(subspaceDirectSumSubmodule V) →L[𝕜] H :=
      (fusionSynthesisCLM V (fun _ ↦ 1)).comp (subspaceDirectSumSubmodule V).subtypeL
    have hD₁_inj : Function.Injective D₁ := by
      intro f₁ f₂ heq
      have hsub : ((f₁ - f₂ : ↥(subspaceDirectSumSubmodule V)) : AmbientDirectSum H I) ∈
          LinearMap.ker (fusionSynthesisCLM V (fun _ ↦ 1)).toLinearMap := by
        rw [LinearMap.mem_ker, coe_coe]
        change D₁ (f₁ - f₂) = 0
        rw [map_sub, heq, sub_self]
      rw [hker1] at hsub
      have hbot : ((f₁ - f₂ : ↥(subspaceDirectSumSubmodule V)) : AmbientDirectSum H I) ∈
          subspaceDirectSumSubmodule V ⊓ (subspaceDirectSumSubmodule V)ᗮ :=
        ⟨(f₁ - f₂).2, hsub⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
      exact sub_eq_zero.mp (Subtype.ext hbot)
    have hD₁_surj : Function.Surjective D₁ := by
      have h12 : IsFusionFrame V (fun _ ↦ 1) ↔
          ∃ D₀ : AmbientDirectSum H I →L[𝕜] H,
            IsFusionSynthesisOp V (fun _ ↦ 1) D₀ ∧ Function.Surjective D₀ :=
        (isFusionFrame_tfae (V := V) (v := fun _ ↦ 1) (fun _ ↦ zero_lt_one)).out 1 2
      obtain ⟨D₀, hD₀, hsurj₀⟩ := h12.mp hFF1.isFusionFrame
      have hDeq : D₀ = fusionSynthesisCLM V (fun _ ↦ 1) :=
        hFF1.isFusionFrame.isBesselFusionSeq.eq_fusionSynthesisCLM hD₀
      subst hDeq
      intro y
      obtain ⟨g, rfl⟩ := hsurj₀ y
      set KV := subspaceDirectSumSubmodule V
      refine ⟨KV.orthogonalProjectionOnto g, ?_⟩
      have hperp : g - KV.starProjection g ∈ KVᗮ := KV.sub_starProjection_mem_orthogonal g
      have h0 : fusionSynthesisCLM V (fun _ ↦ 1) (g - KV.starProjection g) = 0 :=
        LinearMap.mem_ker.mp (hker1.symm ▸ hperp)
      change fusionSynthesisCLM V (fun _ ↦ 1) (KV.starProjection g) =
        fusionSynthesisCLM V (fun _ ↦ 1) g
      calc fusionSynthesisCLM V (fun _ ↦ 1) (KV.starProjection g)
          = fusionSynthesisCLM V (fun _ ↦ 1) (KV.starProjection g) +
              fusionSynthesisCLM V (fun _ ↦ 1) (g - KV.starProjection g) := by rw [h0, add_zero]
        _ = fusionSynthesisCLM V (fun _ ↦ 1) g := by rw [← map_add]; congr 1; abel
    have hD₁_hasSum : ∀ u : ↥(subspaceDirectSumSubmodule V),
        HasSum (fun i ↦ ((u : AmbientDirectSum H I) : I → H) i) (D₁ u) := fun u ↦ by
      have hs := isFusionSynthesisOp_iff.mp
        hFF1.isFusionFrame.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM u.1
      refine hs.congr_fun fun i ↦ ?_
      rw [RCLike.ofReal_one, one_smul, (V i).starProjection_eq_self_iff.mpr (u.2 i)]
    rw [isRieszDecomposition_iff]
    intro f
    obtain ⟨u₀, rfl⟩ := hD₁_surj f
    refine ⟨fun i ↦ ⟨((u₀ : AmbientDirectSum H I) : I → H) i, u₀.2 i⟩, hD₁_hasSum u₀,
      fun u' hu' ↦ ?_⟩
    obtain ⟨C, hC⟩ := exists_norm_sum_le_of_hasSum hu'
    have hα1 := (isFusionRieszBasisWithBounds_iff.mp hRB_one).1
    have hfin1 := (isFusionRieszBasisWithBounds_iff.mp hRB_one).2.2.2.2.2
    have hmaxC : 0 ≤ max C 0 := le_max_right _ _
    have hsum_u' : Summable (fun i ↦ ‖(u' i : H)‖ ^ 2) := by
      refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := (max C 0) ^ 2 /
        ((Real.sqrt β)⁻¹ ^ 2 * α)) fun s ↦ ?_
      have hb := (hfin1 s u').1
      simp only [RCLike.ofReal_one, one_smul] at hb
      have hnorm_s : ‖∑ i ∈ s, (u' i : H)‖ ^ 2 ≤ (max C 0) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((hC s).trans (le_max_left _ _)) 2
      rw [le_div_iff₀ hα1, mul_comm]
      exact hb.trans hnorm_s
    let u'_lp : AmbientDirectSum H I := InnerProductSpace.lpOfSummableNormSq hsum_u'
    have hu'_apply : ∀ i : I, (u'_lp : I → H) i = (u' i : H) := fun i ↦
      congrFun (InnerProductSpace.coe_lpOfSummableNormSq hsum_u') i
    have hu'_mem : u'_lp ∈ subspaceDirectSumSubmodule V := fun i ↦ by
      change (u'_lp : I → H) i ∈ V i
      rw [hu'_apply i]
      exact (u' i).2
    let u'_sub : ↥(subspaceDirectSumSubmodule V) := ⟨u'_lp, hu'_mem⟩
    have hD₁_eq : D₁ u'_sub = D₁ u₀ :=
      ((hD₁_hasSum u'_sub).congr_fun fun i ↦ (hu'_apply i).symm).unique hu'
    have hsub_eq : u'_sub = u₀ := hD₁_inj hD₁_eq
    funext i
    apply Subtype.ext
    change (u' i : H) = ((u₀ : AmbientDirectSum H I) : I → H) i
    rw [← hu'_apply i]
    exact congrArg (fun z : ↥(subspaceDirectSumSubmodule V) ↦
      ((z : AmbientDirectSum H I) : I → H) i) hsub_eq
  tfae_have 2 → 3 := fun hRD ↦ by
    refine isFusionRieszBasis_iff.mpr ⟨A_V, B_V,
      (isFusionRieszBasisWithBounds_iff_isFusionFrameWithBounds_and_ker hne).mpr ⟨hVb, ?_⟩⟩
    have hKV_cl := isClosed_subspaceDirectSumSubmodule_ms V
    have : CompleteSpace ↥(subspaceDirectSumSubmodule V) := hKV_cl.completeSpace_coe
    refine le_antisymm ?_
      (orthogonal_subspaceDirectSum_le_ker_synthesis_ms
        hSys.isFusionFrame.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM)
    intro g hg
    rw [LinearMap.mem_ker, coe_coe] at hg
    set KV := subspaceDirectSumSubmodule V
    have hperp : g - KV.starProjection g ∈ KVᗮ := KV.sub_starProjection_mem_orthogonal g
    have hD_perp : fusionSynthesisCLM V v (g - KV.starProjection g) = 0 :=
      orthogonal_subspaceDirectSum_le_ker_synthesis_ms
        hSys.isFusionFrame.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM hperp
    have hD_p : fusionSynthesisCLM V v (KV.starProjection g) = 0 := by
      have h1 : fusionSynthesisCLM V v g =
          fusionSynthesisCLM V v (KV.starProjection g) +
            fusionSynthesisCLM V v (g - KV.starProjection g) := by
        rw [← map_add]; congr 1; abel
      rw [hg, hD_perp, add_zero] at h1
      exact h1.symm
    let p : AmbientDirectSum H I := KV.starProjection g
    have hp_mem : p ∈ KV := KV.starProjection_apply_mem g
    have hp_sum : HasSum (fun i ↦ (v i : 𝕜) • (p : I → H) i) 0 := by
      have hs := isFusionSynthesisOp_iff.mp
        hSys.isFusionFrame.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM p
      rw [hD_p] at hs
      refine hs.congr_fun fun i ↦ ?_
      rw [(V i).starProjection_eq_self_iff.mpr (hp_mem i)]
    obtain ⟨u₀, _, huniq⟩ := isRieszDecomposition_iff.mp hRD 0
    have hu1 : (fun i : I ↦ (⟨(v i : 𝕜) • (p : I → H) i,
        (V i).smul_mem _ (hp_mem i)⟩ : ↥(V i))) = u₀ := huniq _ hp_sum
    have hu2 : (fun i : I ↦ (0 : ↥(V i))) = u₀ := huniq _ hasSum_zero
    have heq0 := hu1.trans hu2.symm
    have hp0 : p = 0 := by
      ext i
      have hi : (v i : 𝕜) • (p : I → H) i = 0 :=
        congrArg Subtype.val (congrFun heq0 i)
      exact (smul_eq_zero.mp hi).resolve_left (by exact_mod_cast (hv i).ne')
    simpa only [p, hp0, sub_zero] using hperp
  tfae_have 3 → 6 := fun hRB ↦ by
    suffices hmin : IsMinimalSubspaceFamily V from tfae_1_to_6 hmin
    obtain ⟨α, β, hRBb⟩ := isFusionRieszBasis_iff.mp hRB
    obtain ⟨hFF, hker⟩ := hRBb.isFusionFrameWithBounds_and_ker
    have hKV_cl := isClosed_subspaceDirectSumSubmodule_ms V
    have : CompleteSpace ↥(subspaceDirectSumSubmodule V) := hKV_cl.completeSpace_coe
    let D₁ : ↥(subspaceDirectSumSubmodule V) →L[𝕜] H :=
      (fusionSynthesisCLM V v).comp (subspaceDirectSumSubmodule V).subtypeL
    have hD₁_inj : Function.Injective D₁ := by
      intro f₁ f₂ heq
      have hsub : ((f₁ - f₂ : ↥(subspaceDirectSumSubmodule V)) : AmbientDirectSum H I) ∈
          LinearMap.ker (fusionSynthesisCLM V v).toLinearMap := by
        rw [LinearMap.mem_ker, coe_coe]
        change D₁ (f₁ - f₂) = 0
        rw [map_sub, heq, sub_self]
      rw [hker] at hsub
      have hbot : ((f₁ - f₂ : ↥(subspaceDirectSumSubmodule V)) : AmbientDirectSum H I) ∈
          subspaceDirectSumSubmodule V ⊓ (subspaceDirectSumSubmodule V)ᗮ := ⟨(f₁ - f₂).2, hsub⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
      exact sub_eq_zero.mp (Subtype.ext hbot)
    have hD₁_surj : Function.Surjective D₁ := by
      have h12 : IsFusionFrame V v ↔
          ∃ D₀ : AmbientDirectSum H I →L[𝕜] H,
            IsFusionSynthesisOp V v D₀ ∧ Function.Surjective D₀ :=
        (isFusionFrame_tfae (V := V) (v := v) hv).out 1 2
      obtain ⟨D₀, hD₀, hsurj₀⟩ := h12.mp hFF.isFusionFrame
      have hDeq : D₀ = fusionSynthesisCLM V v :=
        hFF.isFusionFrame.isBesselFusionSeq.eq_fusionSynthesisCLM hD₀
      subst hDeq
      intro y
      obtain ⟨g, rfl⟩ := hsurj₀ y
      set KV := subspaceDirectSumSubmodule V
      refine ⟨KV.orthogonalProjectionOnto g, ?_⟩
      have hperp : g - KV.starProjection g ∈ KVᗮ := KV.sub_starProjection_mem_orthogonal g
      have h0 : fusionSynthesisCLM V v (g - KV.starProjection g) = 0 :=
        LinearMap.mem_ker.mp (hker.symm ▸ hperp)
      change fusionSynthesisCLM V v (KV.starProjection g) = fusionSynthesisCLM V v g
      calc fusionSynthesisCLM V v (KV.starProjection g)
          = fusionSynthesisCLM V v (KV.starProjection g) +
              fusionSynthesisCLM V v (g - KV.starProjection g) := by rw [h0, add_zero]
        _ = fusionSynthesisCLM V v g := by rw [← map_add]; congr 1; abel
    let eD := ContinuousLinearEquiv.ofBijective D₁
      (LinearMap.ker_eq_bot.mpr hD₁_inj) (LinearMap.range_eq_top.mpr hD₁_surj)
    have hsingle_D₁ : ∀ (m : I) (u : H), u ∈ V m →
        ∃ z : ↥(subspaceDirectSumSubmodule V), D₁ z = u ∧
          ∀ k : I, ((z : AmbientDirectSum H I) : I → H) k =
            if k = m then ((v m : 𝕜)⁻¹ • u) else 0 := fun m u hu ↦ by
      let z₀ : AmbientDirectSum H I :=
        coordAdjointCLM 𝕜 (fun _ : I ↦ H) m ((v m : 𝕜)⁻¹ • u)
      have hz₀ : z₀ ∈ subspaceDirectSumSubmodule V := fun k ↦ by
        by_cases hkm : k = m
        · subst hkm; rw [coordAdjointCLM_apply_self]; exact (V k).smul_mem _ hu
        · rw [coordAdjointCLM_apply_ne _ _ _ _ hkm]; exact (V k).zero_mem
      refine ⟨⟨z₀, hz₀⟩, ?_, fun k ↦ ?_⟩
      · have hs := isFusionSynthesisOp_iff.mp
          hFF.isFusionFrame.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM z₀
        have hvm0 : (v m : 𝕜) ≠ 0 := by exact_mod_cast (hv m).ne'
        have hs0 := hasSum_single
          (f := fun j : I ↦ (v j : 𝕜) • (V j).starProjection ((z₀ : I → H) j))
          m fun j hjm ↦ by
            rw [coordAdjointCLM_apply_ne _ _ _ _ hjm, map_zero, smul_zero]
        rw [coordAdjointCLM_apply_self, map_smul, (V m).starProjection_eq_self_iff.mpr hu,
          smul_smul, mul_inv_cancel₀ hvm0, one_smul] at hs0
        exact hs.unique hs0
      · by_cases hkm : k = m
        · subst hkm; simp [z₀]
        · simp [z₀, hkm]
    rw [isMinimalSubspaceFamily_iff]
    intro k
    rw [eq_bot_iff]
    rintro x ⟨hxV, hxW⟩
    rw [Submodule.mem_bot]
    let evalK : H →L[𝕜] H := (coordCLM 𝕜 (fun _ : I ↦ H) k).comp
      ((subspaceDirectSumSubmodule V).subtypeL.comp
        (eD.symm : H →L[𝕜] ↥(subspaceDirectSumSubmodule V)))
    have hker_evalK : (⨆ i : {i : I // i ≠ k}, V i.1).topologicalClosure ≤
        LinearMap.ker evalK.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun ⟨i, hik⟩ u hu ↦ ?_)
        evalK.isClosed_ker
      obtain ⟨z, hDz, hzk⟩ := hsingle_D₁ i u hu
      have hez : eD.symm u = z := by
        apply eD.injective
        rw [eD.apply_symm_apply]
        exact hDz.symm
      rw [LinearMap.mem_ker, coe_coe]
      dsimp only [evalK]
      rw [comp_apply, comp_apply, ContinuousLinearEquiv.coe_coe, hez,
        Submodule.subtypeL_apply, coordCLM_apply]
      change ((z : AmbientDirectSum H I) : I → H) k = 0
      simp only [hzk k, hik.symm, ↓reduceIte]
    have hx_ker := hker_evalK hxW
    rw [LinearMap.mem_ker, coe_coe] at hx_ker
    obtain ⟨zx, hDzx, hzxk⟩ := hsingle_D₁ k x hxV
    have hezx : eD.symm x = zx := by
      apply eD.injective
      rw [eD.apply_symm_apply]
      exact hDzx.symm
    dsimp only [evalK] at hx_ker
    rw [comp_apply, comp_apply, ContinuousLinearEquiv.coe_coe, hezx,
      Submodule.subtypeL_apply, coordCLM_apply] at hx_ker
    change ((zx : AmbientDirectSum H I) : I → H) k = 0 at hx_ker
    simp only [hzxk k, ↓reduceIte] at hx_ker
    exact (smul_eq_zero.mp hx_ker).resolve_left (inv_ne_zero (by exact_mod_cast (hv k).ne'))
  tfae_finish

/-- When `(V, v, φ)` satisfies the equivalent fusion Riesz conditions,
`(S_V⁻¹ (v_i S_{φ^{(i)}}⁻¹ φ_{ij}))` coincides with the canonical dual frame `hf_glob.dualFamily`
of `(v_i φ_{ij})`. -/
theorem canonical_dual_of_fusionRieszSystem
    (hne : ∀ i, V i ≠ ⊥)
    {v : I → ℝ} {φ : ∀ i, J i → ↥(V i)} (hSys : IsFusionFrameSystem V v φ)
    (hRB : IsFusionRieszBasis V v)
    {Aᵢ Bᵢ : I → ℝ} (hφ : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (φ i) (Aᵢ i) (Bᵢ i))
    {A_g B_g : ℝ}
    (hf_glob : InnerProductSpace.IsHilbertFrame 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) A_g B_g)
    (hRB_loc : ∀ i, ∃ αᵢ βᵢ, InnerProductSpace.IsRieszBasis 𝕜 (φ i) αᵢ βᵢ) :
    hf_glob.dualFamily = fun p : Σ i, J i ↦
      (fusionFrameEquiv hSys.isFusionFrame).symm
        ((v p.1 : 𝕜) • (((hφ p.1).dualFamily p.2 : ↥(V p.1)) : H)) := by
  obtain ⟨_, A, B, hA, hAB, hφ_ex⟩ := isFusionFrameSystem_iff.mp hSys
  choose Aᵢ' Bᵢ' hAᵢ' hBᵢ' hφ' using hφ_ex
  have h34 : IsFusionRieszBasis V v ↔
      ∃ α β, InnerProductSpace.IsRieszBasis 𝕜
        (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)) α β :=
    (fusion_riesz_system_tfae hne hSys hRB_loc).out 3 4
  obtain ⟨α_g, β_g, hRB_glob⟩ := h34.mp hRB
  have hpair := global_dual_frame_of_canonical_local_duals hSys.isFusionFrame hA hAB hφ' hAᵢ' hBᵢ'
  have hdual_loc : ∀ i, (hφ' i).dualFamily = (hφ i).dualFamily := fun i ↦ by
    funext j
    rw [(hφ' i).dualFamily_apply, (hφ i).dualFamily_apply]
    have hfeq : (hφ' i).frameEquiv = (hφ i).frameEquiv := by
      apply ContinuousLinearEquiv.coe_injective
      rw [(hφ' i).coe_frameEquiv, (hφ i).coe_frameEquiv]
      exact (isVectorFrameOp_frameCLM (hφ' i).isBesselFamily).unique
        (isVectorFrameOp_frameCLM (hφ i).isBesselFamily)
    rw [hfeq]
  have heq_rb := hRB_glob.eq_dualFamily_of_hasSum_inner hpair.hasSum
  have hdual_glob : hRB_glob.isHilbertFrame.dualFamily = hf_glob.dualFamily := by
    funext p
    rw [hRB_glob.isHilbertFrame.dualFamily_apply, hf_glob.dualFamily_apply]
    have hfeq : hRB_glob.isHilbertFrame.frameEquiv = hf_glob.frameEquiv := by
      apply ContinuousLinearEquiv.coe_injective
      rw [hRB_glob.isHilbertFrame.coe_frameEquiv, hf_glob.coe_frameEquiv]
      exact (isVectorFrameOp_frameCLM hRB_glob.isHilbertFrame.isBesselFamily).unique
        (isVectorFrameOp_frameCLM hf_glob.isBesselFamily)
    rw [hfeq]
  funext p
  rw [← hdual_glob, ← heq_rb]
  dsimp only
  rw [hdual_loc p.1]

/-- If `(V, v)` is a fusion Riesz basis and `S_V` commutes with `π_{V_i}` for every `i ∈ I`, then
`(V_i)_{i ∈ I}` is an orthonormal fusion basis. -/
theorem IsFusionRieszBasis.isOrthonormalFusionBasis_of_comm
    {v : I → ℝ}
    (hRB : IsFusionRieszBasis V v)
    (hcomm : ∀ i : I, Commute (fusionFrameCLM V v) (V i).starProjection) :
    IsOrthonormalFusionBasis V := by
  obtain ⟨α, β, hRBb⟩ := isFusionRieszBasis_iff.mp hRB
  have hne := (isFusionRieszBasisWithBounds_iff.mp hRBb).2.2.1
  choose J_loc b_loc _ using fun i ↦ exists_hilbertBasis 𝕜 ↥(V i)
  let φ_loc : ∀ i : I, ↥(J_loc i) → ↥(V i) := fun i ↦ b_loc i
  have hSys : IsFusionFrameSystem V v φ_loc := isFusionFrameSystem_iff.mpr
    ⟨hRB.isFusionFrame, 1, 1, zero_lt_one, le_rfl,
      fun i ↦ ⟨1, 1, le_rfl, le_rfl,
        InnerProductSpace.isParsevalFrame_iff.mp (b_loc i).isParsevalFrame⟩⟩
  have hRB_loc : ∀ i, ∃ αᵢ βᵢ, InnerProductSpace.IsRieszBasis 𝕜 (φ_loc i) αᵢ βᵢ :=
    fun i ↦ ⟨1, 1, (b_loc i).isRieszBasis⟩
  have h35 : IsFusionRieszBasis V v ↔
      Pairwise (fun i k ↦ Submodule.IsOrtho
        ((V i).map ((fusionFrameEquiv hSys.isFusionFrame).symm : H →L[𝕜] H).toLinearMap) (V k)) :=
    (fusion_riesz_system_tfae hne hSys hRB_loc).out 3 5
  have h36 : IsFusionRieszBasis V v ↔
      (∀ i : I, ((v i : 𝕜) ^ 2) •
        ((V i).starProjection.comp
          (((fusionFrameEquiv hSys.isFusionFrame).symm : H →L[𝕜] H).comp
            (V i).starProjection)) = (V i).starProjection) ∧
      (∀ i k : I, i ≠ k → ((v i : 𝕜) ^ 2) •
        ((V k).starProjection.comp
          (((fusionFrameEquiv hSys.isFusionFrame).symm : H →L[𝕜] H).comp
            (V i).starProjection)) = 0) :=
    (fusion_riesz_system_tfae hne hSys hRB_loc).out 3 6
  have h5 := h35.mp hRB
  obtain ⟨hdiag, _⟩ := h36.mp hRB
  set eS := fusionFrameEquiv hSys.isFusionFrame
  have hcomm_inv : ∀ i : I, ∀ x : H,
      eS.symm ((V i).starProjection x) = (V i).starProjection (eS.symm x) := fun i x ↦ by
    apply eS.injective
    rw [eS.apply_symm_apply, fusionFrameEquiv_apply]
    have hc := DFunLike.congr_fun (hcomm i) (eS.symm x)
    change fusionFrameCLM V v ((V i).starProjection (eS.symm x)) =
      (V i).starProjection (fusionFrameCLM V v (eS.symm x)) at hc
    rw [hc, ← coe_fusionFrameEquiv hSys.isFusionFrame, ContinuousLinearEquiv.coe_coe,
      eS.apply_symm_apply]
  refine isOrthonormalFusionBasis_iff.mpr ⟨fun i k hik ↦ ?_, fun f ↦ ?_⟩
  · change Submodule.IsOrtho (V i) (V k)
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu w hw
    have hu_map : u ∈ (V i).map (eS.symm : H →L[𝕜] H).toLinearMap := by
      refine ⟨eS u, ?_, eS.symm_apply_apply u⟩
      rw [fusionFrameEquiv_apply, ← (V i).starProjection_eq_self_iff.mpr hu]
      have hc := DFunLike.congr_fun (hcomm i) u
      change fusionFrameCLM V v ((V i).starProjection u) =
        (V i).starProjection (fusionFrameCLM V v u) at hc
      rw [hc]
      exact (V i).starProjection_apply_mem _
    exact Submodule.isOrtho_iff_inner_eq.mp (h5 hik) u hu_map w hw
  · have hs := hSys.isFusionFrame.hasSum_symm_starProjection f
    refine hs.congr_fun fun i ↦ ?_
    have hd := DFunLike.congr_fun (hdiag i) f
    simp only [smul_apply, comp_apply, ContinuousLinearEquiv.coe_coe] at hd
    rw [← hcomm_inv i ((V i).starProjection f), Submodule.starProjection_eq_self_iff.mpr
      ((V i).starProjection_apply_mem f)] at hd
    exact hd.symm

/-- Every tight fusion Riesz basis is an orthonormal fusion basis. -/
theorem IsFusionRieszBasis.isOrthonormalFusionBasis_of_isTightFusionFrame
    {v : I → ℝ}
    (hRB : IsFusionRieszBasis V v) (hT : IsTightFusionFrame V v) :
    IsOrthonormalFusionBasis V := by
  obtain ⟨A, hA⟩ := isTightFusionFrame_iff.mp hT
  have hVb := hA.isFusionFrameWithBounds
  have hS : fusionFrameCLM V v = (A : 𝕜) • (1 : H →L[𝕜] H) :=
    ((isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul_one hVb.lower_pos
      hVb.weight_pos).mp hA).2
  refine hRB.isOrthonormalFusionBasis_of_comm fun i ↦ ?_
  rw [hS, Commute, SemiconjBy]
  ext x
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    smul_apply, one_apply_eq_self, smul_apply, one_apply_eq_self, map_smul]

/-- Every fusion Riesz basis is an exact fusion frame. -/
theorem IsFusionRieszBasis.isExactFusionFrame
    {v : I → ℝ}
    (hRB : IsFusionRieszBasis V v) : IsExactFusionFrame V v := by
  obtain ⟨α, β, hRBb⟩ := isFusionRieszBasis_iff.mp hRB
  have hne := (isFusionRieszBasisWithBounds_iff.mp hRBb).2.2.1
  choose J_loc b_loc _ using fun i ↦ exists_hilbertBasis 𝕜 ↥(V i)
  let φ_loc : ∀ i : I, ↥(J_loc i) → ↥(V i) := fun i ↦ b_loc i
  have hSys : IsFusionFrameSystem V v φ_loc := isFusionFrameSystem_iff.mpr
    ⟨hRB.isFusionFrame, 1, 1, zero_lt_one, le_rfl,
      fun i ↦ ⟨1, 1, le_rfl, le_rfl,
        InnerProductSpace.isParsevalFrame_iff.mp (b_loc i).isParsevalFrame⟩⟩
  have hRB_loc : ∀ i, ∃ αᵢ βᵢ, InnerProductSpace.IsRieszBasis 𝕜 (φ_loc i) αᵢ βᵢ :=
    fun i ↦ ⟨1, 1, (b_loc i).isRieszBasis⟩
  have h31 : IsFusionRieszBasis V v ↔ IsMinimalSubspaceFamily V :=
    (fusion_riesz_system_tfae hne hSys hRB_loc).out 3 1
  have hmin := h31.mp hRB
  refine isExactFusionFrame_iff.mpr ⟨hRB.isFusionFrame, fun k hFFk ↦ ?_⟩
  have htop := hFFk.closure_iSup_eq_top
  have hbot := isMinimalSubspaceFamily_iff.mp hmin k
  rw [htop, inf_top_eq] at hbot
  exact hne k hbot

end WithSubspaceFamily

/-- Counterexample in `EuclideanSpace ℝ (Fin 3)`: the two 2-dimensional coordinate planes
`E_0 = span{e_0, e_1}` and `E_1 = span{e_1, e_2}` with unit weights form an exact fusion frame
that is not a fusion Riesz basis. -/
theorem exists_exactFusionFrame_not_isFusionRieszBasis_euclideanFinThree :
    ∃ (E : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (w : Fin 2 → ℝ),
      IsExactFusionFrame E w ∧ ¬ IsFusionRieszBasis E w := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let E₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
  let E₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (EuclideanSpace.proj (0 : Fin 3)).toLinearMap
  let E : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ![E₀, E₁]
  let w : Fin 2 → ℝ := fun _ ↦ 1
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
    fun x ↦ by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
  have hproj₀ : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖E₀.starProjection x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
    let p : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x 0, x 1, 0]
    have hp_mem : p ∈ E₀ := by simp [E₀, p]
    have hp_eq : E₀.starProjection x = p := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem fun y hy ↦ ?_
      change y 2 = 0 at hy
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [p, hy]
    rw [hp_eq, hnorm_sq p]
    simp [p]
  have hproj₁ : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖E₁.starProjection x‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := fun x ↦ by
    let p : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, x 1, x 2]
    have hp_mem : p ∈ E₁ := by simp [E₁, p]
    have hp_eq : E₁.starProjection x = p := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem fun y hy ↦ ?_
      change y 0 = 0 at hy
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [p, hy]
    rw [hp_eq, hnorm_sq p]
    simp [p]
  have hFF : IsFusionFrameWithBounds E w 1 2 := by
    rw [isFusionFrameWithBounds_iff, InnerProductSpace.isGFrameWithBounds_iff]
    refine ⟨fun _ ↦ zero_lt_one, zero_lt_one, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩
    · rw [tsum_fintype, Fin.sum_univ_two]
      simp only [E, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        FusionFrame.fusionGFamily_apply, RCLike.ofReal_one, one_smul]
      rw [hproj₀ x, hproj₁ x, hnorm_sq x]
      nlinarith [sq_nonneg (x 1)]
    · rw [tsum_fintype, Fin.sum_univ_two]
      simp only [E, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        FusionFrame.fusionGFamily_apply, RCLike.ofReal_one, one_smul]
      rw [hproj₀ x, hproj₁ x, hnorm_sq x]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  have hexact : IsExactFusionFrame E w := by
    refine isExactFusionFrame_iff.mpr ⟨hFF.isFusionFrame, fun k ↦ ?_⟩
    fin_cases k
    · change ¬ IsFusionFrame (fun i : {i : Fin 2 // i ≠ 0} ↦ E i.1) (fun i ↦ w i.1)
      intro hFFk
      obtain ⟨A', B', hAB'⟩ := isFusionFrame_iff.mp hFFk
      have hA' : 0 < A' := hAB'.lower_pos
      let u : EuclideanSpace ℝ (Fin 3) := b 0
      have hu_norm : ‖u‖ ^ 2 = 1 := by simp [u, b]
      have hlow := hAB'.isGFrameWithBounds.lower_le u
      have hts : (∑' i : {i : Fin 2 // i ≠ 0},
          ‖FusionFrame.fusionGFamily (fun j : {i : Fin 2 // i ≠ 0} ↦ E j.1)
            (fun j ↦ w j.1) i u‖ ^ 2) = 0 := by
        rw [tsum_fintype]
        refine Finset.sum_eq_zero fun ⟨i, hi⟩ _ ↦ ?_
        fin_cases i
        · exact (hi rfl).elim
        · change ‖(RCLike.ofReal (w 1) : ℝ) • E₁.starProjection u‖ ^ 2 = 0
          simp only [w, RCLike.ofReal_one, one_smul]
          rw [hproj₁ u]
          simp [u, b]
      rw [hts, hu_norm, mul_one] at hlow
      linarith
    · change ¬ IsFusionFrame (fun i : {i : Fin 2 // i ≠ 1} ↦ E i.1) (fun i ↦ w i.1)
      intro hFFk
      obtain ⟨A', B', hAB'⟩ := isFusionFrame_iff.mp hFFk
      have hA' : 0 < A' := hAB'.lower_pos
      let u : EuclideanSpace ℝ (Fin 3) := b 2
      have hu_norm : ‖u‖ ^ 2 = 1 := by simp [u, b]
      have hlow := hAB'.isGFrameWithBounds.lower_le u
      have hts : (∑' i : {i : Fin 2 // i ≠ 1},
          ‖FusionFrame.fusionGFamily (fun j : {i : Fin 2 // i ≠ 1} ↦ E j.1)
            (fun j ↦ w j.1) i u‖ ^ 2) = 0 := by
        rw [tsum_fintype]
        refine Finset.sum_eq_zero fun ⟨i, hi⟩ _ ↦ ?_
        fin_cases i
        · change ‖(RCLike.ofReal (w 0) : ℝ) • E₀.starProjection u‖ ^ 2 = 0
          simp only [w, RCLike.ofReal_one, one_smul]
          rw [hproj₀ u]
          simp [u, b]
        · exact (hi rfl).elim
      rw [hts, hu_norm, mul_one] at hlow
      linarith
  have hnotRB : ¬ IsFusionRieszBasis E w := fun hRB ↦ by
    obtain ⟨α, β, hRBb⟩ := isFusionRieszBasis_iff.mp hRB
    have hα : 0 < α := (isFusionRieszBasisWithBounds_iff.mp hRBb).1
    have hfin := (isFusionRieszBasisWithBounds_iff.mp hRBb).2.2.2.2.2
    let v1 : EuclideanSpace ℝ (Fin 3) := b 1
    have hv1_E0 : v1 ∈ E₀ := by simp [E₀, v1, b]
    have hv1_E1 : v1 ∈ E₁ := by simp [E₁, v1, b]
    let f : ∀ i : Fin 2, ↥(E i) :=
      Fin.cases (motive := fun i ↦ ↥(E i)) ⟨v1, hv1_E0⟩
        (fun j ↦ Fin.cases ⟨-v1, E₁.neg_mem hv1_E1⟩ (fun k ↦ k.elim0) j)
    have hb_ineq := (hfin Finset.univ f).1
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hb_ineq
    have hf0_val : (f 0 : EuclideanSpace ℝ (Fin 3)) = v1 := rfl
    have hf1_val : (f 1 : EuclideanSpace ℝ (Fin 3)) = -v1 := rfl
    have hf0_norm : ‖f 0‖ ^ 2 = 1 := by
      rw [← Submodule.norm_coe, hf0_val]
      simp [v1, b]
    have hf1_norm : ‖f 1‖ ^ 2 = 1 := by
      rw [← Submodule.norm_coe, hf1_val, norm_neg]
      simp [v1, b]
    rw [hf0_norm, hf1_norm, hf0_val, hf1_val] at hb_ineq
    simp only [w, RCLike.ofReal_one, one_smul, add_neg_cancel, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hb_ineq
    linarith
  exact ⟨E, w, hexact, hnotRB⟩

end MinimalChaRAndExact

end Papers.arxiv_2303_01202

