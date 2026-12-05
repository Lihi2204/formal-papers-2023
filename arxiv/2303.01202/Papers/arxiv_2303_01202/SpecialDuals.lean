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

public import Papers.arxiv_2303_01202.CanonicalDuals

/-!
# Particular Choices of Q: Identity-Dual and Găvruța Alternate-Dual Fusion Frames

Formalization of Subsection 6.9 (`Particular choices of Q`: `Q = ⨁_{i ∈ I} I_H` and
`Q = ⨁_{i ∈ I} S_V⁻¹`) of *A Survey of Fusion Frames in Hilbert Spaces* (`arXiv:2303.01202v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on general Hilbert
spaces over `RCLike 𝕜`.

## Main declarations

- Identity-duality (`Q = 1`, `D_W ∘ C_V = 1`):
  - Rank-1 fusion frame expansion, sufficient unit-angle condition, Riesz basis product-norm
    characterization `D_W ∘ C_V = 1 ↔ ∀ i, ‖φ i‖ * ‖ψ i‖ = 1`, and the `ℝ²` Riesz basis
    counterexample `φ = ![(1, 2), (1, -1)]` (`hasSum_synthesis_comp_analysis_rankOne`,
    `synthesis_comp_analysis_rankOne_eq_one_of_unit_inner`,
    `synthesis_comp_analysis_rankOne_rieszBasis_iff`,
    `example_rieszBasis_rankOne_synthesis_comp_analysis_ne_one`).
  - Characterization for fusion Riesz bases
    (`synthesis_comp_analysis_eq_one_iff_of_isFusionRieszBasis`).
  - Operator-matrix characterization for general fusion frames, `ℓ²`-operator-norm corollary, and
    subspace inclusion corollary (`isBesselFusionSeq_and_synthesis_comp_analysis_eq_one_iff`,
    `isBesselFusionSeq_and_synthesis_comp_analysis_eq_one_of_summable_norm_sq`,
    `subspace_le_sup_of_synthesis_comp_analysis_eq_one`).
  - Three-way orthonormal-basis global-dual equivalence (`identityDual_orthonormalBasis_tfae`).
- Găvruța alternate-duality (`Q = ⨁_{i ∈ I} S_V⁻¹`):
  - Canonical projection absorption `S_V⁻¹ ∘ π_{V_i} = π_{S_V⁻¹ V_i} ∘ S_V⁻¹ ∘ π_{V_i}` and
    Găvruța canonical reconstruction formula (`symm_comp_starProjection_eq_canonicalDual_comp`,
    `hasSum_gavruta_canonical_reconstruction`).
  - Equivalence between Găvruța's series definition of alternate duals and block-diagonal
    `⨁ S_V⁻¹`-duality (`gavrutaDiagCLM`, `IsAlternateDualFusionFrame`,
    `isAlternateDualFusionFrame_iff_isBlockDiagDual`,
    `isAlternateDualFusionFrame_canonicalDualSubspaces`).
  - Explicit `ℝ³` asymmetry witness (`example_alternateDual_not_symm`) where `W` is an alternate
    dual of `V` while `D_V ∘ (⨁ S_W⁻¹) ∘ C_W = (1 / 4 : ℝ) • 1 ≠ 1`.

## Source correspondence

Corresponds to `Main.tex:2302-2591` (Subsection 6.9) of `Main.tex`
(`arXiv:2303.01202v1`).
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2303_01202

/-! ### Subsection 6.9.1: Case `Q = 1` (`D_W ∘ C_V = 1`) -/

section IdentityChoiceRankOne

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

omit [CompleteSpace H] in
private lemma starProjection_span_singleton_eq {u : H} (x : H) :
    (𝕜 ∙ u).starProjection x = ((‖u‖ ^ 2)⁻¹ : 𝕜) • ⟪u, x⟫_𝕜 • u := by
  by_cases hu : u = 0
  · subst hu
    have hp0 : (𝕜 ∙ (0 : H)).starProjection x = 0 := (Submodule.mem_bot 𝕜).mp
      (by simpa only [Submodule.span_zero_singleton] using (𝕜 ∙ (0 : H)).starProjection_apply_mem x)
    rw [hp0]; simp
  · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hmem : ((‖u‖ ^ 2)⁻¹ : 𝕜) • ⟪u, x⟫_𝕜 • u ∈ (𝕜 ∙ u) :=
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
    intro w hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    rw [inner_sub_left, inner_smul_right, inner_smul_right, smul_smul, inner_smul_left,
      inner_self_eq_norm_sq_to_K]
    have hnu : (‖u‖ : 𝕜) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hn.ne')
    have h1 : starRingEnd 𝕜 (((‖u‖ ^ 2)⁻¹ : 𝕜) * ⟪u, x⟫_𝕜) * (‖u‖ : 𝕜) ^ 2 =
        ⟪x, u⟫_𝕜 := by
      rw [map_mul, RCLike.conj_inv, ← RCLike.ofReal_pow, RCLike.conj_ofReal, RCLike.ofReal_pow,
        inner_conj_symm x u, mul_comm _ ⟪x, u⟫_𝕜, mul_assoc, inv_mul_cancel₀ hnu, mul_one]
    rw [h1, sub_self]

/-- Rank-1 fusion frame expansion of `D_W (C_V f)` for nonzero vector families `φ, ψ : I → H`
defining `V_i = 𝕜 ∙ φ_i, v_i = ‖φ_i‖` and `W_i = 𝕜 ∙ ψ_i, w_i = ‖ψ_i‖`. -/
theorem hasSum_synthesis_comp_analysis_rankOne
    {φ ψ : I → H} (hφ0 : ∀ i, φ i ≠ 0) (hψ0 : ∀ i, ψ i ≠ 0)
    [∀ i, (𝕜 ∙ φ i).HasOrthogonalProjection] [∀ i, (𝕜 ∙ ψ i).HasOrthogonalProjection]
    (hV : IsBesselFusionSeq (fun i ↦ 𝕜 ∙ φ i) (fun i ↦ ‖φ i‖))
    (hW : IsBesselFusionSeq (fun i ↦ 𝕜 ∙ ψ i) (fun i ↦ ‖ψ i‖)) (f : H) :
    HasSum (fun i ↦
      (⟪φ i, f⟫_𝕜 * ⟪(‖ψ i‖⁻¹ : 𝕜) • ψ i, (‖φ i‖⁻¹ : 𝕜) • φ i⟫_𝕜) • ψ i)
      (fusionSynthesisCLM (fun i ↦ 𝕜 ∙ ψ i) (fun i ↦ ‖ψ i‖)
        (fusionAnalysisCLM (fun i ↦ 𝕜 ∙ φ i) (fun i ↦ ‖φ i‖) f)) := by
  have hs := isFusionSynthesisOp_iff.mp hW.isFusionSynthesisOp_fusionSynthesisCLM
    (fusionAnalysisCLM (fun i ↦ 𝕜 ∙ φ i) (fun i ↦ ‖φ i‖) f)
  refine hs.congr_fun fun i ↦ ?_
  have hCV := isFusionAnalysisOp_iff.mp hV.isFusionAnalysisOp_fusionAnalysisCLM f i
  have hnφ : (‖φ i‖ : 𝕜) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr (hφ0 i)).ne'
  have hnψ : (‖ψ i‖ : 𝕜) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr (hψ0 i)).ne'
  rw [hCV, starProjection_span_singleton_eq f, map_smul, map_smul, map_smul,
    starProjection_span_singleton_eq (φ i), inner_smul_left, inner_smul_right, RCLike.conj_inv,
    RCLike.conj_ofReal]
  simp only [smul_smul]
  congr 1
  field_simp [hnφ, hnψ]

/-- If `(φ, ψ)` is a dual frame pair of nonzero vectors satisfying
`⟪(‖ψ i‖⁻¹ : 𝕜) • ψ i, (‖φ i‖⁻¹ : 𝕜) • φ i⟫_𝕜 = 1` for every `i : I`, then their associated rank-1
fusion frames satisfy `D_W ∘ C_V = 1`. -/
theorem synthesis_comp_analysis_rankOne_eq_one_of_unit_inner
    {φ ψ : I → H} (hpair : InnerProductSpace.IsDualFramePair 𝕜 φ ψ)
    (hφ0 : ∀ i, φ i ≠ 0) (hψ0 : ∀ i, ψ i ≠ 0)
    [∀ i, (𝕜 ∙ φ i).HasOrthogonalProjection] [∀ i, (𝕜 ∙ ψ i).HasOrthogonalProjection]
    (hV : IsBesselFusionSeq (fun i ↦ 𝕜 ∙ φ i) (fun i ↦ ‖φ i‖))
    (hW : IsBesselFusionSeq (fun i ↦ 𝕜 ∙ ψ i) (fun i ↦ ‖ψ i‖))
    (hunit : ∀ i, ⟪(‖ψ i‖⁻¹ : 𝕜) • ψ i, (‖φ i‖⁻¹ : 𝕜) • φ i⟫_𝕜 = 1) :
    (fusionSynthesisCLM (fun i ↦ 𝕜 ∙ ψ i) (fun i ↦ ‖ψ i‖)).comp
      (fusionAnalysisCLM (fun i ↦ 𝕜 ∙ φ i) (fun i ↦ ‖φ i‖)) = 1 := by
  ext f
  rw [comp_apply, one_apply_eq_self]
  have hs1 := hasSum_synthesis_comp_analysis_rankOne hφ0 hψ0 hV hW f
  simp only [hunit, mul_one] at hs1
  exact hs1.unique (hpair.hasSum f)

/-- For a Riesz basis `φ` of `H` with canonical dual Riesz basis `ψ = hR.isHilbertFrame.dualFamily`,
the associated rank-1 fusion frames satisfy `D_W ∘ C_V = 1` if and only if
`∀ i, ‖φ i‖ * ‖ψ i‖ = 1`. -/
theorem synthesis_comp_analysis_rankOne_rieszBasis_iff
    {φ : I → H} {A B : ℝ} (hR : InnerProductSpace.IsRieszBasis 𝕜 φ A B)
    [∀ i, (𝕜 ∙ φ i).HasOrthogonalProjection]
    [∀ i, (𝕜 ∙ hR.isHilbertFrame.dualFamily i).HasOrthogonalProjection]
    (hV : IsBesselFusionSeq (fun i ↦ 𝕜 ∙ φ i) (fun i ↦ ‖φ i‖))
    (hW : IsBesselFusionSeq (fun i ↦ 𝕜 ∙ hR.isHilbertFrame.dualFamily i)
      (fun i ↦ ‖hR.isHilbertFrame.dualFamily i‖)) :
    let ψ := hR.isHilbertFrame.dualFamily
    (fusionSynthesisCLM (fun i ↦ 𝕜 ∙ ψ i) (fun i ↦ ‖ψ i‖)).comp
      (fusionAnalysisCLM (fun i ↦ 𝕜 ∙ φ i) (fun i ↦ ‖φ i‖)) = 1 ↔
      ∀ i : I, ‖φ i‖ * ‖ψ i‖ = 1 := by
  classical
  let hf := hR.isHilbertFrame
  let ψ := hf.dualFamily
  have hbiorth : ∀ i j : I, ⟪ψ i, φ j⟫_𝕜 = if i = j then 1 else 0 := fun i j ↦ by
    have hb : ⟪φ j, ψ i⟫_𝕜 = if j = i then 1 else 0 :=
      InnerProductSpace.isBiorthogonal_iff_ite.mp hR.isBiorthogonal_dualFamily j i
    rw [← inner_conj_symm, hb]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hφ0 : ∀ i, φ i ≠ 0 := fun i h0 ↦ by
    have h1 := hbiorth i i
    simp only [↓reduceIte, h0, inner_zero_right] at h1
    exact zero_ne_one h1
  have hψ0 : ∀ i, ψ i ≠ 0 := fun i h0 ↦ by
    have h1 := hbiorth i i
    simp only [↓reduceIte, h0, inner_zero_left] at h1
    exact zero_ne_one h1
  have hinner_unit : ∀ i,
      ⟪(‖ψ i‖⁻¹ : 𝕜) • ψ i, (‖φ i‖⁻¹ : 𝕜) • φ i⟫_𝕜 = ((‖φ i‖ * ‖ψ i‖)⁻¹ : ℝ) := fun i ↦ by
    rw [inner_smul_left, inner_smul_right, hbiorth i i]
    simp only [↓reduceIte, mul_one, RCLike.conj_inv, RCLike.conj_ofReal]
    push_cast
    ring
  refine ⟨fun hDC i ↦ ?_, fun hprod ↦ ?_⟩
  · have happ := DFunLike.congr_fun hDC (ψ i)
    rw [comp_apply, one_apply_eq_self] at happ
    have hs1 := hasSum_synthesis_comp_analysis_rankOne hφ0 hψ0 hV hW (ψ i)
    rw [happ] at hs1
    have hsingle : HasSum (fun j : I ↦
        (⟪φ j, ψ i⟫_𝕜 * ⟪(‖ψ j‖⁻¹ : 𝕜) • ψ j, (‖φ j‖⁻¹ : 𝕜) • φ j⟫_𝕜) • ψ j)
        ((((‖φ i‖ * ‖ψ i‖)⁻¹ : ℝ) : 𝕜) • ψ i) := by
      refine (hasSum_ite_eq i ((((‖φ i‖ * ‖ψ i‖)⁻¹ : ℝ) : 𝕜) • ψ i)).congr_fun fun j ↦ ?_
      by_cases hij : j = i
      · subst hij
        have h1 : ⟪φ j, ψ j⟫_𝕜 = 1 := by
          rw [← inner_conj_symm, hbiorth j j]; simp
        simp only [↓reduceIte, h1, one_mul, hinner_unit j]
      · have hij' : i ≠ j := Ne.symm hij
        have h0 : ⟪φ j, ψ i⟫_𝕜 = 0 := by
          rw [← inner_conj_symm, hbiorth i j]; simp [hij']
        simp only [hij, ↓reduceIte, h0, zero_mul, zero_smul]
    have heq : (((‖φ i‖ * ‖ψ i‖)⁻¹ : ℝ) : 𝕜) • ψ i = (1 : 𝕜) • ψ i := by
      rw [one_smul]
      exact hsingle.unique hs1
    have hscalar : (((‖φ i‖ * ‖ψ i‖)⁻¹ : ℝ) : 𝕜) = 1 :=
      smul_left_injective 𝕜 (hψ0 i) heq
    have hreal : (‖φ i‖ * ‖ψ i‖)⁻¹ = 1 := by exact_mod_cast hscalar
    exact inv_eq_one.mp hreal
  · refine synthesis_comp_analysis_rankOne_eq_one_of_unit_inner hf.isDualFramePair_dualFamily
      hφ0 hψ0 hV hW fun i ↦ ?_
    rw [hinner_unit i, hprod i, inv_one, RCLike.ofReal_one]

end IdentityChoiceRankOne

private abbrev Euc2R_sd := EuclideanSpace ℝ (Fin 2)

/-- Explicit `ℝ²` Riesz basis `φ = ![(1, 2), (1, -1)]` whose canonical dual `ψ = S_φ⁻¹ φ` satisfies
`‖φ 0‖ = √5`, `‖ψ 0‖ = √2 / 3` (`‖φ 0‖ * ‖ψ 0‖ ≠ 1`), so the associated rank-1 fusion frames satisfy
`D_W ∘ C_V ≠ 1` even though `(φ, ψ)` is a dual frame pair. -/
theorem example_rieszBasis_rankOne_synthesis_comp_analysis_ne_one :
    let H := EuclideanSpace ℝ (Fin 2)
    ∃ (φ : Fin 2 → H) (A B : ℝ) (hR : InnerProductSpace.IsRieszBasis ℝ φ A B)
      (_ : ∀ i, (ℝ ∙ φ i).HasOrthogonalProjection)
      (_ : ∀ i, (ℝ ∙ hR.isHilbertFrame.dualFamily i).HasOrthogonalProjection),
      ‖φ 0‖ = Real.sqrt 5 ∧
      ‖hR.isHilbertFrame.dualFamily 0‖ = Real.sqrt 2 / 3 ∧
      (fusionSynthesisCLM (fun i ↦ ℝ ∙ hR.isHilbertFrame.dualFamily i)
          (fun i ↦ ‖hR.isHilbertFrame.dualFamily i‖)).comp
        (fusionAnalysisCLM (fun i ↦ ℝ ∙ φ i) (fun i ↦ ‖φ i‖)) ≠ 1 := by
  dsimp only
  let e : Fin 2 → Euc2R_sd := fun k ↦ EuclideanSpace.single k 1
  let φ : Fin 2 → Euc2R_sd
    | 0 => e 0 + (2 : ℝ) • e 1
    | 1 => e 0 - e 1
  have hnorm0 : ‖φ 0‖ = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (norm_nonneg (φ 0)), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    congr 1; simp [φ, e]; norm_num
  have hnorm1 : ‖φ 1‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (φ 1)), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    congr 1; simp [φ, e]; norm_num
  have hR : InnerProductSpace.IsRieszBasis ℝ φ 1 8 := by
    have hfr : InnerProductSpace.IsHilbertFrame ℝ φ 1 8 := by
      rw [InnerProductSpace.isHilbertFrame_iff]
      refine ⟨zero_lt_one, by norm_num, fun x ↦ ⟨hasSum_fintype _ |>.summable, ?_, ?_⟩⟩
      · rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [PiLp.inner_apply, Fin.sum_univ_two, φ, e]
        nlinarith [sq_nonneg (x 0 + 3 * x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
      · rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [PiLp.inner_apply, Fin.sum_univ_two, φ, e]
        nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    refine InnerProductSpace.isRieszBasis_iff_isHilbertFrame_and_isMinimalFamily.mpr
      ⟨hfr, InnerProductSpace.isMinimalFamily_iff.mpr fun k hmem ↦ ?_⟩
    fin_cases k
    · change φ 0 ∈ (Submodule.span ℝ (φ '' {j : Fin 2 | j ≠ 0})).topologicalClosure at hmem
      have hsub : φ '' {j : Fin 2 | j ≠ 0} = {φ 1} := by ext v; simp [eq_comm]
      rw [hsub] at hmem
      have hcl : IsClosed ((ℝ ∙ φ 1 : Submodule ℝ Euc2R_sd) : Set Euc2R_sd) :=
        Submodule.isClosed_of_finiteDimensional _
      rw [hcl.submodule_topologicalClosure_eq, Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have h3 : (0 : ℝ) = 3 := calc
        (0 : ℝ) = (c • φ 1) 0 + (c • φ 1) 1 := by simp [φ, e]
        _ = (φ 0) 0 + (φ 0) 1 := by rw [hc]
        _ = 3 := by simp [φ, e]; norm_num
      norm_num at h3
    · change φ 1 ∈ (Submodule.span ℝ (φ '' {j : Fin 2 | j ≠ 1})).topologicalClosure at hmem
      have hsub : φ '' {j : Fin 2 | j ≠ 1} = {φ 0} := by ext v; simp [eq_comm]
      rw [hsub] at hmem
      have hcl : IsClosed ((ℝ ∙ φ 0 : Submodule ℝ Euc2R_sd) : Set Euc2R_sd) :=
        Submodule.isClosed_of_finiteDimensional _
      rw [hcl.submodule_topologicalClosure_eq, Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have h3 : (0 : ℝ) = -3 := calc
        (0 : ℝ) = (c • φ 0) 1 - 2 * (c • φ 0) 0 := by simp [φ, e]; ring
        _ = (φ 1) 1 - 2 * (φ 1) 0 := by rw [hc]
        _ = -3 := by simp [φ, e]; norm_num
      norm_num at h3
  let hf := hR.isHilbertFrame
  let ψ := hf.dualFamily
  have hS : ∀ x : Euc2R_sd, hf.isBesselFamily.frameCLM x =
      (2 * x 0 + x 1) • e 0 + (x 0 + 5 * x 1) • e 1 := fun x ↦ by
    have hs := isVectorFrameOp_iff.mp (isVectorFrameOp_frameCLM hf.isBesselFamily) x
    have hts := hs.tsum_eq.symm
    rw [tsum_fintype, Fin.sum_univ_two] at hts
    rw [hts]
    ext k
    fin_cases k <;>
      · simp [PiLp.inner_apply, Fin.sum_univ_two, φ, e]
        ring
  have hψ0_eq : ψ 0 = (1 / 3 : ℝ) • e 0 + (1 / 3 : ℝ) • e 1 := by
    apply hf.frameEquiv.injective
    have h1 : hf.frameEquiv (ψ 0) = φ 0 := by
      dsimp only [ψ]; rw [hf.dualFamily_apply]; exact hf.frameEquiv.apply_symm_apply (φ 0)
    have h2 : hf.frameEquiv ((1 / 3 : ℝ) • e 0 + (1 / 3 : ℝ) • e 1) =
        hf.isBesselFamily.frameCLM ((1 / 3 : ℝ) • e 0 + (1 / 3 : ℝ) • e 1) := by
      rw [← hf.coe_frameEquiv]; rfl
    rw [h1, h2, hS]
    ext k; fin_cases k <;> simp [φ, e] <;> norm_num
  have hψ1_ne : ψ 1 ≠ 0 := fun h0 ↦ by
    have h1 : hf.frameEquiv (ψ 1) = φ 1 := by
      dsimp only [ψ]; rw [hf.dualFamily_apply]; exact hf.frameEquiv.apply_symm_apply (φ 1)
    rw [h0, map_zero] at h1
    have hc := congr_arg (fun v : Euc2R_sd ↦ v 0) h1
    simp [φ, e] at hc
  have hnorm_ψ0 : ‖ψ 0‖ = Real.sqrt 2 / 3 := by
    rw [← Real.sqrt_sq (norm_nonneg (ψ 0)), hψ0_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    have hval : (((1 / 3 : ℝ) • e 0 + (1 / 3 : ℝ) • e 1) 0) ^ 2 +
        (((1 / 3 : ℝ) • e 0 + (1 / 3 : ℝ) • e 1) 1) ^ 2 = 2 / 9 := by
      simp [e]; norm_num
    rw [hval, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have hprojV : ∀ i, (ℝ ∙ φ i).HasOrthogonalProjection := fun i ↦ by
    have : CompleteSpace ↥(ℝ ∙ φ i) := FiniteDimensional.completeSpace ℝ _
    infer_instance
  have hprojW : ∀ i, (ℝ ∙ ψ i).HasOrthogonalProjection := fun i ↦ by
    have : CompleteSpace ↥(ℝ ∙ ψ i) := FiniteDimensional.completeSpace ℝ _
    infer_instance
  have hbess_span : ∀ (χ : Fin 2 → Euc2R_sd) (_ : ∀ i, 0 < ‖χ i‖)
      [∀ i, (ℝ ∙ χ i).HasOrthogonalProjection],
      IsBesselFusionSeq (fun i ↦ ℝ ∙ χ i) (fun i ↦ ‖χ i‖) := fun χ hχ _ ↦ by
    let B : ℝ := ‖χ 0‖ ^ 2 + ‖χ 1‖ ^ 2 + 1
    refine isBesselFusionSeq_iff.mpr ⟨B, isBesselFusionSeqWithBound_iff.mpr
      ⟨by positivity, hχ, InnerProductSpace.isGBesselWithBound_iff.mpr
        ⟨by positivity, fun f ↦ ⟨hasSum_fintype _ |>.summable, ?_⟩⟩⟩⟩
    rw [tsum_fintype, Fin.sum_univ_two]
    have hle : ∀ i, ‖FusionFrame.fusionGFamily (fun j ↦ ℝ ∙ χ j) (fun j ↦ ‖χ j‖) i f‖ ^ 2 ≤
        ‖χ i‖ ^ 2 * ‖f‖ ^ 2 := fun i ↦ by
      rw [FusionFrame.fusionGFamily_apply, norm_smul, RCLike.norm_ofReal, abs_norm, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_starProjection_le_self _ f) 2) (sq_nonneg _)
    nlinarith [hle 0, hle 1, sq_nonneg ‖f‖]
  have hV := hbess_span φ fun i ↦ by
    fin_cases i
    · rw [hnorm0]; positivity
    · rw [hnorm1]; positivity
  have hW := hbess_span ψ fun i ↦ by
    fin_cases i
    · change 0 < ‖ψ 0‖; rw [hnorm_ψ0]; positivity
    · exact norm_pos_iff.mpr hψ1_ne
  refine ⟨φ, 1, 8, hR, hprojV, hprojW, hnorm0, hnorm_ψ0, fun hDC ↦ ?_⟩
  have hprod := (synthesis_comp_analysis_rankOne_rieszBasis_iff hR hV hW).mp hDC 0
  change ‖φ 0‖ * ‖ψ 0‖ = 1 at hprod
  rw [hnorm0, hnorm_ψ0] at hprod
  have hsq : (Real.sqrt 5 * (Real.sqrt 2 / 3)) ^ 2 = 1 ^ 2 := congr_arg (· ^ 2) hprod
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

section IdentityChoiceTheorems

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Characterization of `D_W ∘ C_V = 1` when `(V, v)` is a fusion Riesz basis and `(W, w)` is a
Bessel fusion sequence (in particular, any fusion frame): `D_W ∘ C_V = 1` if and only if
`(w i : 𝕜) • (π_{W_i} ∘ π_{V_i}) = (v i : 𝕜) • (S_V⁻¹ ∘ π_{V_i})` for every `i : I`. -/
theorem synthesis_comp_analysis_eq_one_iff_of_isFusionRieszBasis
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (hRB : IsFusionRieszBasis V v) (hW : IsBesselFusionSeq W w) :
    (fusionSynthesisCLM W w).comp (fusionAnalysisCLM V v) = 1 ↔
      ∀ i : I, (w i : 𝕜) • ((W i).starProjection.comp (V i).starProjection) =
        (v i : 𝕜) • (((fusionFrameEquiv hRB.isFusionFrame).symm : H →L[𝕜] H).comp
          (V i).starProjection) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hV := hRB.isFusionFrame
  refine ⟨fun hDC i ↦ ?_, fun hcond ↦ ?_⟩
  · have hKV_closed : IsClosed ((subspaceDirectSumSubmodule V :
        Submodule 𝕜 (AmbientDirectSum H I)) : Set (AmbientDirectSum H I)) := by
      refine (isClosed_directSumSubmodule_iff V).mpr fun j ↦ ?_
      rw [← (V j).range_starProjection]
      exact (V j).isIdempotentElem_starProjection.isClosed_range
    have : CompleteSpace ↥(subspaceDirectSumSubmodule V) := hKV_closed.completeSpace_coe
    have : CompleteSpace ↥(subspaceDirectSumSubmodule V)ᗮ :=
      (Submodule.isClosed_orthogonal _).completeSpace_coe
    have : (subspaceDirectSumSubmodule V).HasOrthogonalProjection := inferInstance
    have : (subspaceDirectSumSubmodule V)ᗮ.HasOrthogonalProjection := inferInstance
    obtain ⟨L, hDW_eq⟩ := (leftInverse_fusionAnalysisCLM_iff hV (fusionSynthesisCLM W w)).mp hDC
    rw [one_sub_analysis_symm_synthesis_of_isFusionRieszBasis hRB] at hDW_eq
    ext x
    let g : AmbientDirectSum H I := coordAdjointCLM 𝕜 (fun _ : I ↦ H) i ((V i).starProjection x)
    have hg_mem : g ∈ subspaceDirectSumSubmodule V := fun j ↦ by
      by_cases hji : j = i
      · subst hji; rw [coordAdjointCLM_apply_self]; exact (V j).starProjection_apply_mem x
      · rw [coordAdjointCLM_apply_ne 𝕜 (fun _ : I ↦ H) i _ hji]; exact (V j).zero_mem
    have hg_perp : (subspaceDirectSumSubmodule V)ᗮ.starProjection g = 0 := by
      refine (subspaceDirectSumSubmodule V)ᗮ.starProjection_apply_eq_zero_iff.mpr ?_
      rw [Submodule.orthogonal_orthogonal]
      exact hg_mem
    have h1 := DFunLike.congr_fun hDW_eq g
    simp only [add_apply, comp_apply, hg_perp, map_zero, add_zero] at h1
    have hDW := DFunLike.congr_fun (fusionSynthesisCLM_comp_coordAdjointCLM hW i)
      ((V i).starProjection x)
    have hDV := DFunLike.congr_fun (fusionSynthesisCLM_comp_coordAdjointCLM hV.isBesselFusionSeq i)
      ((V i).starProjection x)
    rw [comp_apply, smul_apply] at hDW hDV
    rw [hDW, hDV, map_smul,
      (V i).starProjection_eq_self_iff.mpr ((V i).starProjection_apply_mem x)] at h1
    simpa only [smul_apply, comp_apply] using h1
  · ext f
    rw [comp_apply, one_apply_eq_self]
    have hsW := isFusionSynthesisOp_iff.mp hW.isFusionSynthesisOp_fusionSynthesisCLM
      (fusionAnalysisCLM V v f)
    have hsS := ((fusionFrameEquiv hV).symm : H →L[𝕜] H).hasSum
      (isFusionFrameOp_iff.mp hV.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM f)
    have hSinvS : ((fusionFrameEquiv hV).symm : H →L[𝕜] H) (fusionFrameCLM V v f) = f := by
      rw [← fusionFrameEquiv_apply hV f]
      exact (fusionFrameEquiv hV).symm_apply_apply f
    rw [hSinvS] at hsS
    refine hsW.unique (hsS.congr_fun fun i ↦ ?_)
    have hCV := isFusionAnalysisOp_iff.mp hV.isBesselFusionSeq.isFusionAnalysisOp_fusionAnalysisCLM
      f i
    have hci := DFunLike.congr_fun (hcond i) f
    simp only [smul_apply, comp_apply] at hci
    rw [hCV, map_smul, smul_comm (w i : 𝕜) (v i : 𝕜), hci, map_smul, smul_smul, sq]

omit [CompleteSpace H] in
/-- Unconditional series representation of `(L ∘ C_V) x = ∑' k, L_k (v_k • π_{V_k} x)` for any
bounded operator `L : AmbientDirectSum H I →L[𝕜] H` and Bessel fusion sequence `(V, v)`. -/
theorem hasSum_comp_fusionAnalysisCLM
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsBesselFusionSeq V v) (L : AmbientDirectSum H I →L[𝕜] H) (x : H) :
    HasSum (fun k : I ↦ (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) k))
      ((v k : 𝕜) • (V k).starProjection x))
      ((L.comp (fusionAnalysisCLM V v)) x) := by
  have hs := L.hasSum (hasSum_coordAdjointCLM (𝕜 := 𝕜) (V := fun _ : I ↦ H)
    (fusionAnalysisCLM V v x))
  refine hs.congr_fun fun k ↦ ?_
  rw [comp_apply, isFusionAnalysisOp_iff.mp hV.isFusionAnalysisOp_fusionAnalysisCLM x k]

/-- Operator-matrix characterization of all Bessel fusion sequences `(W, w)` satisfying
`D_W ∘ C_V = 1` for an arbitrary fusion frame `(V, v)`: assuming `0 < w_i` for all `i : I`,
`IsBesselFusionSeq W w ∧ D_W ∘ C_V = 1` holds if and only if there exists a bounded operator
`L : AmbientDirectSum H I →L[𝕜] H` (with row entries `L_i = L ∘ C_{H, i}^*`) such that
`w_i • π_{W_i} = v_i • (S_V⁻¹ ∘ π_{V_i}) + L_i - (L ∘ C_V) ∘ (v_i • (S_V⁻¹ ∘ π_{V_i}))`
for all `i : I`. -/
theorem isBesselFusionSeq_and_synthesis_comp_analysis_eq_one_iff
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (hV : IsFusionFrame V v) (hw : ∀ i, 0 < w i) :
    (IsBesselFusionSeq W w ∧ (fusionSynthesisCLM W w).comp (fusionAnalysisCLM V v) = 1) ↔
      ∃ L : AmbientDirectSum H I →L[𝕜] H,
        ∀ i : I, (w i : 𝕜) • (W i).starProjection =
          (v i : 𝕜) • (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (V i).starProjection) +
            L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i) -
            (L.comp (fusionAnalysisCLM V v)).comp
              ((v i : 𝕜) • (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp
                (V i).starProjection)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  set Sinv : H →L[𝕜] H := ((fusionFrameEquiv hV).symm : H →L[𝕜] H)
  refine ⟨fun ⟨hW, hDC⟩ ↦ ?_, fun ⟨L, hrow⟩ ↦ ?_⟩
  · obtain ⟨L, hM⟩ := (leftInverse_fusionAnalysisCLM_iff hV (fusionSynthesisCLM W w)).mp hDC
    refine ⟨L, fun i ↦ ?_⟩
    ext x
    have h1 := DFunLike.congr_fun hM (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i x)
    have hDW := DFunLike.congr_fun (fusionSynthesisCLM_comp_coordAdjointCLM hW i) x
    have hDV := DFunLike.congr_fun (fusionSynthesisCLM_comp_coordAdjointCLM hV.isBesselFusionSeq i)
      x
    rw [comp_apply] at hDW hDV
    simp only [add_apply, sub_apply, comp_apply, one_apply_eq_self, hDW, hDV, map_sub,
      smul_apply, map_smul] at h1 ⊢
    rw [h1]
    abel
  · let M : AmbientDirectSum H I →L[𝕜] H :=
      Sinv.comp (fusionSynthesisCLM V v) +
        L.comp (1 - (fusionAnalysisCLM V v).comp (Sinv.comp (fusionSynthesisCLM V v)))
    have hMC : M.comp (fusionAnalysisCLM V v) = 1 :=
      (leftInverse_fusionAnalysisCLM_iff hV M).mpr ⟨L, rfl⟩
    have hM_coord : ∀ (i : I) (x : H),
        M (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i x) = (w i : 𝕜) • (W i).starProjection x :=
      fun i x ↦ by
        have hDV := DFunLike.congr_fun
          (fusionSynthesisCLM_comp_coordAdjointCLM hV.isBesselFusionSeq i) x
        rw [comp_apply] at hDV
        have hri := DFunLike.congr_fun (hrow i) x
        simp only [M, add_apply, sub_apply, comp_apply, one_apply_eq_self, hDV, map_sub,
          smul_apply, map_smul] at hri ⊢
        rw [hri]
        abel
    have hMadj : ∀ (g : H) (i : I),
        (M.adjoint g : I → H) i = (w i : 𝕜) • (W i).starProjection g := fun g i ↦ by
      classical
      refine ext_inner_left 𝕜 fun x ↦ ?_
      calc ⟪x, (M.adjoint g : I → H) i⟫_𝕜
          = ⟪coordAdjointCLM 𝕜 (fun _ : I ↦ H) i x, M.adjoint g⟫_𝕜 := by
            rw [coordAdjointCLM_eq_single, lp.inner_single_left]
        _ = ⟪M (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i x), g⟫_𝕜 := M.adjoint_inner_right _ g
        _ = ⟪(w i : 𝕜) • (W i).starProjection x, g⟫_𝕜 := by rw [hM_coord i x]
        _ = ⟪x, (w i : 𝕜) • (W i).starProjection g⟫_𝕜 := by
            have hsym : ⟪(W i).starProjection x, g⟫_𝕜 = ⟪x, (W i).starProjection g⟫_𝕜 :=
              (W i).starProjection_isSymmetric x g
            rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, hsym]
    have hWbess : IsBesselFusionSeq W w := by
      let B : ℝ := max (‖M‖ ^ 2) 1
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine isBesselFusionSeq_iff.mpr ⟨B, isBesselFusionSeqWithBound_iff.mpr
        ⟨hB_pos, hw, InnerProductSpace.isGBesselWithBound_iff.mpr ⟨hB_pos.le, fun g ↦ ?_⟩⟩⟩
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hsum_adj : Summable (fun i : I ↦ ‖(M.adjoint g : I → H) i‖ ^ 2) := by
        have hs := (memℓp_gen_iff (p := 2) (by rw [h2]; positivity)).mp (M.adjoint g).2
        simpa only [h2, Real.rpow_two] using hs
      have hn_adj : ‖M.adjoint g‖ ^ 2 = ∑' i : I, ‖(M.adjoint g : I → H) i‖ ^ 2 := by
        have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (M.adjoint g)
        rw [h2] at hn; simpa only [Real.rpow_two] using hn
      have hfun : (fun i : I ↦ ‖FusionFrame.fusionGFamily W w i g‖ ^ 2) =
          fun i : I ↦ ‖(M.adjoint g : I → H) i‖ ^ 2 := funext fun i ↦ by
        rw [FusionFrame.fusionGFamily_apply, hMadj g i]
      rw [hfun]
      refine ⟨hsum_adj, ?_⟩
      rw [← hn_adj]
      calc ‖M.adjoint g‖ ^ 2 ≤ (‖M.adjoint‖ * ‖g‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (M.adjoint.le_opNorm g) 2
        _ = ‖M‖ ^ 2 * ‖g‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, mul_pow]
        _ ≤ B * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have hM_eq_DW : M = fusionSynthesisCLM W w := by
      refine hWbess.eq_fusionSynthesisCLM (isFusionSynthesisOp_iff.mpr fun f ↦ ?_)
      have hs := M.hasSum (hasSum_coordAdjointCLM (𝕜 := 𝕜) (V := fun _ : I ↦ H) f)
      exact hs.congr_fun fun i ↦ (hM_coord i ((f : I → H) i)).symm
    rw [← hM_eq_DW]
    exact ⟨hWbess, hMC⟩

/-- Bounded row-matrix operator `[... L_i ...] : AmbientDirectSum H I →L[𝕜] H` constructed from any
family `L_fam : I → (H →L[𝕜] H)` with square-summable operator norms
`Summable (fun i ↦ ‖L_fam i‖ ^ 2)`. -/
def rowCLMOfSummableNormSq
    (L_fam : I → (H →L[𝕜] H)) (hsum : Summable (fun i : I ↦ ‖L_fam i‖ ^ 2)) :
    AmbientDirectSum H I →L[𝕜] H := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  let u : lp (fun _ : I ↦ ℝ) 2 :=
    ⟨fun i ↦ ‖L_fam i‖, by
      change Memℓp (fun i ↦ ‖L_fam i‖) 2
      rw [memℓp_gen_iff (by rw [h2]; positivity)]
      simpa only [h2, Real.rpow_two, norm_norm] using hsum⟩
  have hsumm_apply : ∀ f : AmbientDirectSum H I, Summable (fun i : I ↦ L_fam i ((f : I → H) i)) :=
    fun f ↦ by
      let vf : lp (fun _ : I ↦ ℝ) 2 :=
        ⟨fun i ↦ ‖(f : I → H) i‖, by
          have hf := (memℓp_gen_iff (p := 2) (by rw [h2]; positivity)).mp f.2
          change Memℓp (fun i ↦ ‖(f : I → H) i‖) 2
          rw [memℓp_gen_iff (by rw [h2]; positivity)]
          simpa only [h2, Real.rpow_two, norm_norm] using hf⟩
      have hprod' : Summable (fun i : I ↦ ‖L_fam i‖ * ‖(f : I → H) i‖) :=
        (lp.summable_inner (𝕜 := ℝ) u vf).congr fun i ↦ by
          change ⟪‖L_fam i‖, ‖(f : I → H) i‖⟫_ℝ = ‖L_fam i‖ * ‖(f : I → H) i‖
          rw [RCLike.inner_apply, conj_trivial, mul_comm]
      exact Summable.of_norm_bounded hprod' fun i ↦ (L_fam i).le_opNorm ((f : I → H) i)
  let Tlin : AmbientDirectSum H I →ₗ[𝕜] H :=
    { toFun := fun f ↦ ∑' i : I, L_fam i ((f : I → H) i)
      map_add' := fun f g ↦ by
        have hfg : (fun i : I ↦ L_fam i (((f + g : AmbientDirectSum H I) : I → H) i)) =
            fun i : I ↦ L_fam i ((f : I → H) i) + L_fam i ((g : I → H) i) := funext fun i ↦ by
          rw [lp.coeFn_add, Pi.add_apply, map_add]
        rw [hfg, (hsumm_apply f).tsum_add (hsumm_apply g)]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply]
        have hcf : (fun i : I ↦ L_fam i (((c • f : AmbientDirectSum H I) : I → H) i)) =
            fun i : I ↦ c • L_fam i ((f : I → H) i) := funext fun i ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, map_smul]
        rw [hcf, (hsumm_apply f).tsum_const_smul c] }
  refine Tlin.mkContinuous ‖u‖ fun f ↦ ?_
  let vf : lp (fun _ : I ↦ ℝ) 2 :=
    ⟨fun i ↦ ‖(f : I → H) i‖, by
      have hf := (memℓp_gen_iff (p := 2) (by rw [h2]; positivity)).mp f.2
      change Memℓp (fun i ↦ ‖(f : I → H) i‖) 2
      rw [memℓp_gen_iff (by rw [h2]; positivity)]
      simpa only [h2, Real.rpow_two, norm_norm] using hf⟩
  have hvf_norm : ‖vf‖ = ‖f‖ := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) vf
    have h2' := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) f
    rw [h2] at h1 h2'
    simp only [Real.rpow_two] at h1 h2'
    have heq : ‖vf‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [h1, h2']
      refine tsum_congr fun i ↦ ?_
      change ‖‖(f : I → H) i‖‖ ^ 2 = ‖(f : I → H) i‖ ^ 2
      rw [norm_norm]
    nlinarith [norm_nonneg vf, norm_nonneg f]
  have hprod' : Summable (fun i : I ↦ ‖L_fam i‖ * ‖(f : I → H) i‖) :=
    (lp.summable_inner (𝕜 := ℝ) u vf).congr fun i ↦ by
      change ⟪‖L_fam i‖, ‖(f : I → H) i‖⟫_ℝ = ‖L_fam i‖ * ‖(f : I → H) i‖
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
  calc ‖Tlin f‖ ≤ ∑' i : I, ‖L_fam i‖ * ‖(f : I → H) i‖ :=
        le_of_tendsto_of_tendsto (hsumm_apply f).hasSum.norm hprod'.hasSum
          (Eventually.of_forall fun s ↦
            (norm_sum_le s _).trans (Finset.sum_le_sum fun i _ ↦ (L_fam i).le_opNorm _))
    _ = ⟪u, vf⟫_ℝ := by
        rw [lp.inner_eq_tsum]
        refine tsum_congr fun i ↦ ?_
        change ‖L_fam i‖ * ‖(f : I → H) i‖ = ⟪‖L_fam i‖, ‖(f : I → H) i‖⟫_ℝ
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
    _ ≤ ‖u‖ * ‖vf‖ := real_inner_le_norm u vf
    _ = ‖u‖ * ‖f‖ := by rw [hvf_norm]

/-- Coordinate action of `rowCLMOfSummableNormSq`:
`(rowCLMOfSummableNormSq L_fam hsum) ∘ C_{H, i}^* = L_fam i`. -/
theorem rowCLMOfSummableNormSq_comp_coordAdjointCLM
    (L_fam : I → (H →L[𝕜] H)) (hsum : Summable (fun i : I ↦ ‖L_fam i‖ ^ 2)) (i : I) :
    (rowCLMOfSummableNormSq L_fam hsum).comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i) = L_fam i := by
  ext x
  rw [comp_apply, rowCLMOfSummableNormSq]
  change (∑' j : I, L_fam j ((coordAdjointCLM 𝕜 (fun _ : I ↦ H) i x : I → H) j)) = L_fam i x
  rw [tsum_eq_single i]
  · rw [coordAdjointCLM_apply_self]
  · intro j hji
    rw [coordAdjointCLM_apply_ne 𝕜 (fun _ : I ↦ H) i x hji, map_zero]

/-- Sufficient `ℓ²`-norm condition for `D_W ∘ C_V = 1`: if `(V, v)` is a fusion frame,
`L_fam : I → (H →L[𝕜] H)` satisfies `Summable (fun i ↦ ‖L_fam i‖ ^ 2)`, `0 < w_i`, and
`w_i • π_{W_i} = v_i • (S_V⁻¹ ∘ π_{V_i}) + L_fam i - T_L ∘ (v_i • (S_V⁻¹ ∘ π_{V_i}))` where
`T_L x = ∑' k, L_fam k (v_k • π_{V_k} x)`, then `(W, w)` is a Bessel fusion sequence satisfying
`D_W ∘ C_V = 1`. -/
theorem isBesselFusionSeq_and_synthesis_comp_analysis_eq_one_of_summable_norm_sq
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (hV : IsFusionFrame V v) (hw : ∀ i, 0 < w i)
    (L_fam : I → (H →L[𝕜] H)) (hsum : Summable (fun i : I ↦ ‖L_fam i‖ ^ 2))
    (hrow : ∀ i : I, (w i : 𝕜) • (W i).starProjection =
      (v i : 𝕜) • (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (V i).starProjection) +
        L_fam i -
        ((rowCLMOfSummableNormSq L_fam hsum).comp (fusionAnalysisCLM V v)).comp
          ((v i : 𝕜) • (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (V i).starProjection))) :
    IsBesselFusionSeq W w ∧ (fusionSynthesisCLM W w).comp (fusionAnalysisCLM V v) = 1 := by
  refine (isBesselFusionSeq_and_synthesis_comp_analysis_eq_one_iff hV hw).mpr
    ⟨rowCLMOfSummableNormSq L_fam hsum, fun i ↦ ?_⟩
  rw [rowCLMOfSummableNormSq_comp_coordAdjointCLM L_fam hsum i, hrow i]

/-- Subspace inclusion consequence of `D_W ∘ C_V = 1`: if `(V, v)` is a fusion frame and `(W, w)`
is a Bessel fusion sequence with `D_W ∘ C_V = 1`, then there exists a bounded operator
`L : AmbientDirectSum H I →L[𝕜] H` (with `L_i = L ∘ C_{H, i}^*`) such that
`W_i ≤ S_V⁻¹(V_i) ⊔ range(L_i) ⊔ (L ∘ C_V)(S_V⁻¹(V_i))` for all `i : I`. -/
theorem subspace_le_sup_of_synthesis_comp_analysis_eq_one
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (hV : IsFusionFrame V v) (hW : IsBesselFusionSeq W w)
    (hDC : (fusionSynthesisCLM W w).comp (fusionAnalysisCLM V v) = 1) :
    ∃ L : AmbientDirectSum H I →L[𝕜] H, ∀ i : I,
      W i ≤ canonicalDualSubspaces hV i ⊔
        LinearMap.range (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).toLinearMap ⊔
        Submodule.map (L.comp (fusionAnalysisCLM V v)).toLinearMap
          (canonicalDualSubspaces hV i) := by
  obtain ⟨_, hBW⟩ := isBesselFusionSeq_iff.mp hW
  have hw : ∀ i, 0 < w i := (isBesselFusionSeqWithBound_iff.mp hBW).2.1
  obtain ⟨L, hrow⟩ :=
    (isBesselFusionSeq_and_synthesis_comp_analysis_eq_one_iff hV hw).mp ⟨hW, hDC⟩
  refine ⟨L, fun i y hy ↦ ?_⟩
  let x : H := (((w i)⁻¹ : ℝ) : 𝕜) • y
  have hwi : (w i : 𝕜) ≠ 0 := by exact_mod_cast (hw i).ne'
  have hy_eq : (w i : 𝕜) • (W i).starProjection x = y := by
    dsimp only [x]
    rw [map_smul, (W i).starProjection_eq_self_iff.mpr hy, smul_smul, RCLike.ofReal_inv,
      mul_inv_cancel₀ hwi, one_smul]
  have hri := DFunLike.congr_fun (hrow i) x
  simp only [smul_apply, hy_eq, sub_apply, add_apply, comp_apply] at hri
  rw [hri, sub_eq_add_neg]
  have h1 : (v i : 𝕜) • ((fusionFrameEquiv hV).symm : H →L[𝕜] H) ((V i).starProjection x) ∈
      canonicalDualSubspaces hV i := by
    rw [← map_smul]
    exact ⟨(v i : 𝕜) • (V i).starProjection x,
      Submodule.smul_mem (V i) _ ((V i).starProjection_apply_mem x), rfl⟩
  have h2 : L (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i x) ∈
      LinearMap.range (L.comp (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i)).toLinearMap := ⟨x, rfl⟩
  have h3 : -((L.comp (fusionAnalysisCLM V v))
      ((v i : 𝕜) • ((fusionFrameEquiv hV).symm : H →L[𝕜] H) ((V i).starProjection x))) ∈
      Submodule.map (L.comp (fusionAnalysisCLM V v)).toLinearMap
        (canonicalDualSubspaces hV i) :=
    Submodule.neg_mem _ ⟨_, h1, rfl⟩
  exact Submodule.add_mem_sup (Submodule.add_mem_sup h1 h2) h3

/-- Three-way characterization of `D_W ∘ C_V = 1` for fusion frames `(V, v)` and `(W, w)` in terms
of arbitrary local orthonormal bases `e : ∀ i, HilbertBasis (J i) 𝕜 ↥(V i)`:
(1) `(fusionSynthesisCLM W w).comp (fusionAnalysisCLM V v) = 1`;
(2) the global family `(w_i • π_{W_i} e_{ij})` is a dual frame of `(v_i • e_{ij})`;
(3) there exists a Bessel sequence `h : (Σ i, J i) → H` such that for all `p : Σ i, J i`,
`HasSum (fun q ↦ ⟪(v q.1 : 𝕜) • (e q.1 q.2 : H), S_V⁻¹ ((v p.1 : 𝕜) • (e p.1 p.2 : H))⟫_𝕜 • h q)`
equals
`S_V⁻¹ ((v p.1 : 𝕜) • (e p.1 p.2 : H)) + h p - (w p.1 : 𝕜) • (W p.1).starProjection (e p.1 p.2)`
(i.e. `w_i π_{W_i} e_{ij} = S_V⁻¹ (v_i e_{ij}) + h_{ij} - D_h (C_{ve} (S_V⁻¹ (v_i e_{ij})))`). -/
theorem identityDual_orthonormalBasis_tfae {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    (hV : IsFusionFrame V v) (hW : IsFusionFrame W w)
    (e : ∀ i, HilbertBasis (J i) 𝕜 ↥(V i)) :
    let ve : (Σ i, J i) → H := fun p ↦ (v p.1 : 𝕜) • (e p.1 p.2 : H)
    let wπe : (Σ i, J i) → H := fun p ↦ (w p.1 : 𝕜) • (W p.1).starProjection (e p.1 p.2 : H)
    let Sinv : H →L[𝕜] H := ((fusionFrameEquiv hV).symm : H →L[𝕜] H)
    List.TFAE
      [ (fusionSynthesisCLM W w).comp (fusionAnalysisCLM V v) = 1,
        InnerProductSpace.IsDualFramePair 𝕜 ve wπe,
        ∃ (h : (Σ i, J i) → H) (Bh : ℝ) (hh : InnerProductSpace.IsBesselFamily 𝕜 h Bh),
          ∀ p : Σ i, J i,
            HasSum (fun q : Σ i, J i ↦ ⟪ve q, Sinv (ve p)⟫_𝕜 • h q)
              (Sinv (ve p) + h p - wπe p) ∧
            wπe p = Sinv (ve p) + h p -
              hh.synthesisCLM
                ((isHilbertFrame_weightedSigma_of_isFusionFrameWithBounds
                  (Classical.choose_spec (Classical.choose_spec (isFusionFrame_iff.mp hV)))
                  zero_lt_one le_rfl
                  (fun i ↦ InnerProductSpace.isParsevalFrame_iff.mp (e i).isParsevalFrame)
                  (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)).isBesselFamily.analysisCLM
                  (Sinv (ve p))) ] := by
  dsimp only
  have hV_comp : ∀ i, CompleteSpace ↥(V i) := fun i ↦ by
    have hcl : IsClosed (V i : Set H) := by
      rw [← (V i).range_starProjection]
      exact (V i).isIdempotentElem_starProjection.isClosed_range
    exact hcl.completeSpace_coe
  let ve : (Σ i, J i) → H := fun p ↦ (v p.1 : 𝕜) • (e p.1 p.2 : H)
  let wπe : (Σ i, J i) → H := fun p ↦ (w p.1 : 𝕜) • (W p.1).starProjection (e p.1 p.2 : H)
  let Sinv : H →L[𝕜] H := ((fusionFrameEquiv hV).symm : H →L[𝕜] H)
  let A_V := Classical.choose (isFusionFrame_iff.mp hV)
  let B_V := Classical.choose (Classical.choose_spec (isFusionFrame_iff.mp hV))
  have hVb : IsFusionFrameWithBounds V v A_V B_V :=
    Classical.choose_spec (Classical.choose_spec (isFusionFrame_iff.mp hV))
  have he_fr : ∀ i, InnerProductSpace.IsHilbertFrame 𝕜 (e i) 1 1 := fun i ↦
    InnerProductSpace.isParsevalFrame_iff.mp (e i).isParsevalFrame
  have hve_fr : InnerProductSpace.IsHilbertFrame 𝕜 ve (1 * A_V) (1 * B_V) :=
    isHilbertFrame_weightedSigma_of_isFusionFrameWithBounds hVb zero_lt_one le_rfl he_fr
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  obtain ⟨_, B_W, hWb⟩ := isFusionFrame_iff.mp hW
  have hwπe_bess : InnerProductSpace.IsBesselFamily 𝕜 wπe B_W := by
    rw [InnerProductSpace.isBesselFamily_iff]
    refine ⟨hWb.upper_pos.le, fun g ↦ ?_⟩
    have hfib : ∀ i : I, Summable (fun j : J i ↦ ‖⟪wπe ⟨i, j⟩, g⟫_𝕜‖ ^ 2) ∧
        (∑' j : J i, ‖⟪wπe ⟨i, j⟩, g⟫_𝕜‖ ^ 2) ≤ ‖FusionFrame.fusionGFamily W w i g‖ ^ 2 :=
      fun i ↦ by
        set u : ↥(V i) := (V i).orthogonalProjectionOnto ((w i : 𝕜) • (W i).starProjection g)
        obtain ⟨hs, _, hhi⟩ := (InnerProductSpace.isHilbertFrame_iff.mp (he_fr i)).2.2 u
        have hterm : (fun j : J i ↦ ‖⟪wπe ⟨i, j⟩, g⟫_𝕜‖ ^ 2) =
            fun j : J i ↦ ‖⟪e i j, u⟫_𝕜‖ ^ 2 := funext fun j ↦ by
          dsimp only [wπe, u]
          have hsym : ⟪(W i).starProjection (e i j : H), g⟫_𝕜 =
              ⟪(e i j : H), (W i).starProjection g⟫_𝕜 :=
            (W i).starProjection_isSymmetric (e i j : H) g
          rw [(V i).inner_orthogonalProjectionOnto_eq_of_mem_left (e i j),
            inner_smul_left, RCLike.conj_ofReal, hsym, ← inner_smul_right]
        rw [hterm]
        refine ⟨hs, ?_⟩
        have hu_le : ‖u‖ ^ 2 ≤ ‖FusionFrame.fusionGFamily W w i g‖ ^ 2 := by
          rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply,
            FusionFrame.fusionGFamily_apply]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_starProjection_le_self (V i) _) 2
        linarith
    have hW_sum := hWb.isGFrameWithBounds.summable g
    have hout : Summable (fun i : I ↦ ∑' j : J i, ‖⟪wπe ⟨i, j⟩, g⟫_𝕜‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun i ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
        (fun i ↦ (hfib i).2) hW_sum
    have hsig : Summable (fun p : Σ i, J i ↦ ‖⟪wπe p, g⟫_𝕜‖ ^ 2) :=
      (summable_sigma_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨fun i ↦ (hfib i).1, hout⟩
    refine ⟨hsig, ?_⟩
    rw [hsig.tsum_sigma' fun i ↦ (hfib i).1]
    exact (hout.tsum_le_tsum (fun i ↦ (hfib i).2) hW_sum).trans
      (hWb.isGFrameWithBounds.le_upper g)
  have hDC_eq : ∀ f : H,
      hwπe_bess.synthesisCLM (hve_fr.isBesselFamily.analysisCLM f) =
        fusionSynthesisCLM W w (fusionAnalysisCLM V v f) := fun f ↦ by
    have hs_glob := hwπe_bess.hasSum_synthesisCLM (hve_fr.isBesselFamily.analysisCLM f)
    simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs_glob
    have hfib : ∀ i : I,
        HasSum (fun j : J i ↦ ⟪ve ⟨i, j⟩, f⟫_𝕜 • wπe ⟨i, j⟩)
          ((w i : 𝕜) • (W i).starProjection ((fusionAnalysisCLM V v f : I → H) i)) := fun i ↦ by
      have hCV := isFusionAnalysisOp_iff.mp
        hV.isBesselFusionSeq.isFusionAnalysisOp_fusionAnalysisCLM f i
      rw [hCV]
      let T : ↥(V i) →L[𝕜] H :=
        ((w i : 𝕜) • (W i).starProjection).comp ((v i : 𝕜) • (V i).subtypeL)
      have hrep := (e i).hasSum_repr ((V i).orthogonalProjectionOnto f)
      have hT := T.hasSum hrep
      have hTu : T ((V i).orthogonalProjectionOnto f) =
          (w i : 𝕜) • (W i).starProjection ((v i : 𝕜) • (V i).starProjection f) := by
        dsimp only [T]
        rw [comp_apply, smul_apply, smul_apply, Submodule.subtypeL_apply,
          Submodule.coe_orthogonalProjectionOnto_apply]
      rw [hTu] at hT
      refine hT.congr_fun fun j ↦ ?_
      dsimp only [T, ve, wπe]
      rw [comp_apply, smul_apply, smul_apply, map_smul, Submodule.subtypeL_apply,
        Submodule.coe_smul, map_smul, (e i).repr_apply_apply,
        (V i).inner_orthogonalProjectionOnto_eq_of_mem_left (e i j) f,
        inner_smul_left, RCLike.conj_ofReal]
      simp only [smul_smul]
      congr 1; ring
    have hs_fus := isFusionSynthesisOp_iff.mp
      hW.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM (fusionAnalysisCLM V v f)
    exact (hs_glob.sigma hfib).unique hs_fus
  have hS_eq : hve_fr.isBesselFamily.frameCLM = fusionFrameCLM V v :=
    (global_frameCLM_eq_fusionFrameCLM_of_parseval (isFusionFrameWithBounds_iff.mp hVb).1
      (fun i ↦ (e i).isParsevalFrame)).2 hve_fr
  have hdual_eq : ∀ p : Σ i, J i, hve_fr.dualFamily p = Sinv (ve p) := fun p ↦ by
    rw [hve_fr.dualFamily_apply]
    apply (fusionFrameEquiv hV).injective
    have h1 : fusionFrameEquiv hV (Sinv (ve p)) = ve p :=
      (fusionFrameEquiv hV).apply_symm_apply (ve p)
    have h2 : fusionFrameEquiv hV (hve_fr.frameEquiv.symm (ve p)) =
        hve_fr.frameEquiv (hve_fr.frameEquiv.symm (ve p)) := by
      rw [fusionFrameEquiv_apply, ← hS_eq, ← hve_fr.coe_frameEquiv]; rfl
    rw [h1, h2, hve_fr.frameEquiv.apply_symm_apply (ve p)]
  let P₃ : Prop :=
    ∃ (h : (Σ i, J i) → H) (Bh : ℝ) (hh : InnerProductSpace.IsBesselFamily 𝕜 h Bh),
      ∀ p : Σ i, J i,
        HasSum (fun q : Σ i, J i ↦ ⟪ve q, Sinv (ve p)⟫_𝕜 • h q)
          (Sinv (ve p) + h p - wπe p) ∧
        wπe p = Sinv (ve p) + h p -
          hh.synthesisCLM
            ((isHilbertFrame_weightedSigma_of_isFusionFrameWithBounds
              (Classical.choose_spec (Classical.choose_spec (isFusionFrame_iff.mp hV)))
              zero_lt_one le_rfl
              (fun i ↦ InnerProductSpace.isParsevalFrame_iff.mp (e i).isParsevalFrame)
              (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)).isBesselFamily.analysisCLM
              (Sinv (ve p)))
  have h12 : (fusionSynthesisCLM W w).comp (fusionAnalysisCLM V v) = 1 →
      InnerProductSpace.IsDualFramePair 𝕜 ve wπe := fun hDC ↦ by
    have hrec : ∀ g : H, HasSum (fun p : Σ i, J i ↦ ⟪ve p, g⟫_𝕜 • wπe p) g := fun g ↦ by
      have hs := hwπe_bess.hasSum_synthesisCLM (hve_fr.isBesselFamily.analysisCLM g)
      simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs
      have hg_eq : hwπe_bess.synthesisCLM (hve_fr.isBesselFamily.analysisCLM g) = g := by
        rw [hDC_eq g]
        simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hDC g
      rwa [hg_eq] at hs
    have hwπe_fr : ∃ A' B', InnerProductSpace.IsHilbertFrame 𝕜 wπe A' B' := by
      have hBg_pos : 0 < 1 * B_V := mul_pos zero_lt_one hVb.upper_pos
      let B' : ℝ := max B_W (1 * B_V)⁻¹
      have hb' : InnerProductSpace.IsBesselFamily 𝕜 wπe B' := hwπe_bess.mono (le_max_left _ _)
      refine ⟨(1 * B_V)⁻¹, B', InnerProductSpace.isHilbertFrame_iff.mpr
        ⟨inv_pos.mpr hBg_pos, le_max_right _ _, fun g ↦ ⟨hb'.summable g, ?_, hb'.tsum_le g⟩⟩⟩
      have hs_syn := hb'.hasSum_synthesisCLM (hve_fr.isBesselFamily.analysisCLM g)
      simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs_syn
      have hsyn_g : hb'.synthesisCLM (hve_fr.isBesselFamily.analysisCLM g) = g :=
        hs_syn.unique (hrec g)
      have hin : ⟪g, g⟫_𝕜 = ⟪hve_fr.isBesselFamily.analysisCLM g, hb'.analysisCLM g⟫_𝕜 := calc
        ⟪g, g⟫_𝕜 = ⟪hb'.synthesisCLM (hve_fr.isBesselFamily.analysisCLM g), g⟫_𝕜 :=
          congr_arg (⟪·, g⟫_𝕜) hsyn_g.symm
        _ = ⟪hve_fr.isBesselFamily.analysisCLM g, hb'.synthesisCLM.adjoint g⟫_𝕜 :=
          (ContinuousLinearMap.adjoint_inner_right hb'.synthesisCLM _ g).symm
        _ = ⟪hve_fr.isBesselFamily.analysisCLM g, hb'.analysisCLM g⟫_𝕜 := by
          rw [hb'.adjoint_synthesisCLM]
      have hcs : ‖g‖ ^ 2 ≤ ‖hve_fr.isBesselFamily.analysisCLM g‖ * ‖hb'.analysisCLM g‖ := by
        have h1 := norm_inner_le_norm (𝕜 := 𝕜)
          (hve_fr.isBesselFamily.analysisCLM g) (hb'.analysisCLM g)
        rwa [← hin, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
      have hana_ve : ‖hve_fr.isBesselFamily.analysisCLM g‖ ≤ Real.sqrt (1 * B_V) * ‖g‖ :=
        (hve_fr.isBesselFamily.analysisCLM.le_opNorm g).trans
          (mul_le_mul_of_nonneg_right hve_fr.isBesselFamily.norm_analysisCLM_le (norm_nonneg g))
      have hana_sq : ‖hb'.analysisCLM g‖ ^ 2 = ∑' p, ‖⟪wπe p, g⟫_𝕜‖ ^ 2 := by
        have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (hb'.analysisCLM g)
        rw [h2] at hn
        simpa only [Real.rpow_two, InnerProductSpace.IsBesselFamily.analysisCLM_apply] using hn
      by_cases hg0 : g = 0
      · simp [hg0]
      · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
        have hstep : ‖g‖ * ‖g‖ ≤ (Real.sqrt (1 * B_V) * ‖hb'.analysisCLM g‖) * ‖g‖ := by
          calc ‖g‖ * ‖g‖ = ‖g‖ ^ 2 := (sq ‖g‖).symm
            _ ≤ ‖hve_fr.isBesselFamily.analysisCLM g‖ * ‖hb'.analysisCLM g‖ := hcs
            _ ≤ (Real.sqrt (1 * B_V) * ‖g‖) * ‖hb'.analysisCLM g‖ :=
                mul_le_mul_of_nonneg_right hana_ve (norm_nonneg _)
            _ = (Real.sqrt (1 * B_V) * ‖hb'.analysisCLM g‖) * ‖g‖ := by ring
        have hg_le : ‖g‖ ≤ Real.sqrt (1 * B_V) * ‖hb'.analysisCLM g‖ :=
          le_of_mul_le_mul_right hstep hg_pos
        have hg_sq : ‖g‖ ^ 2 ≤ (1 * B_V) * ‖hb'.analysisCLM g‖ ^ 2 := by
          calc ‖g‖ ^ 2 ≤ (Real.sqrt (1 * B_V) * ‖hb'.analysisCLM g‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hg_le 2
            _ = (1 * B_V) * ‖hb'.analysisCLM g‖ ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hBg_pos.le]
        rw [← hana_sq]
        calc (1 * B_V)⁻¹ * ‖g‖ ^ 2 ≤ (1 * B_V)⁻¹ * ((1 * B_V) * ‖hb'.analysisCLM g‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hg_sq (inv_nonneg.mpr hBg_pos.le)
          _ = ‖hb'.analysisCLM g‖ ^ 2 := inv_mul_cancel_left₀ hBg_pos.ne' _
    exact InnerProductSpace.isDualFramePair_iff.mpr ⟨⟨_, _, hve_fr⟩, hwπe_fr, hrec⟩
  have h21 : InnerProductSpace.IsDualFramePair 𝕜 ve wπe →
      (fusionSynthesisCLM W w).comp (fusionAnalysisCLM V v) = 1 := fun hpair ↦ by
    ext f
    rw [comp_apply, one_apply_eq_self, ← hDC_eq f]
    have hs := hwπe_bess.hasSum_synthesisCLM (hve_fr.isBesselFamily.analysisCLM f)
    simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs
    exact hs.unique (hpair.hasSum f)
  have h23 : InnerProductSpace.IsDualFramePair 𝕜 ve wπe → P₃ := fun hpair ↦ by
    obtain ⟨h, Bh, hh, hsyn_eq⟩ := (dualframechar_synthesisCLM_iff hve_fr wπe).mp hpair
    refine ⟨h, Bh, hh, fun p ↦ ?_⟩
    have hp_eq := hsyn_eq p
    rw [hdual_eq p] at hp_eq
    have hs := hh.hasSum_synthesisCLM (hve_fr.isBesselFamily.analysisCLM (Sinv (ve p)))
    simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at hs
    have hdiff : Sinv (ve p) + h p - wπe p =
        hh.synthesisCLM (hve_fr.isBesselFamily.analysisCLM (Sinv (ve p))) := by
      rw [hp_eq]; abel
    exact ⟨hdiff.symm ▸ hs, hp_eq⟩
  have h32 : P₃ → InnerProductSpace.IsDualFramePair 𝕜 ve wπe := fun ⟨h, Bh, hh, hall⟩ ↦ by
    refine (dualframechar_iff hve_fr wπe).mpr ⟨h, Bh, hh, fun p ↦ ?_⟩
    rw [hdual_eq p]
    exact (hall p).1
  refine List.tfae_of_forall (b := InnerProductSpace.IsDualFramePair 𝕜 ve wπe) fun a ha ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨h12, h21⟩
  · exact Iff.rfl
  · exact ⟨h32, h23⟩

end IdentityChoiceTheorems

/-! ### Subsection 6.9.2: Case `Q = ⨁_{i ∈ I} S_V⁻¹` (Găvruța Alternate Duals) -/

section GavrutaAlternateDuals

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Projection absorption on the left for canonical dual subspaces:
`S_V⁻¹ ∘ π_{V_i} = π_{S_V⁻¹ V_i} ∘ S_V⁻¹ ∘ π_{V_i}` for every `i : I`. -/
theorem symm_comp_starProjection_eq_canonicalDual_comp
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (i : I) :
    (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (V i).starProjection) =
      (canonicalDualSubspaces hV i).starProjection.comp
        (((fusionFrameEquiv hV).symm : H →L[𝕜] H).comp (V i).starProjection) := by
  ext f
  simp only [comp_apply]
  have hmem : ((fusionFrameEquiv hV).symm : H →L[𝕜] H) ((V i).starProjection f) ∈
      canonicalDualSubspaces hV i :=
    ⟨(V i).starProjection f, (V i).starProjection_apply_mem f, rfl⟩
  exact ((canonicalDualSubspaces hV i).starProjection_eq_self_iff.mpr hmem).symm

/-- Găvruța's canonical dual fusion frame reconstruction formula:
`f = ∑' i, v_i ^ 2 • π_{S_V⁻¹ V_i} (S_V⁻¹ (π_{V_i} f))` unconditionally for all `f : H`. -/
theorem hasSum_gavruta_canonical_reconstruction
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (f : H) :
    HasSum (fun i ↦ ((v i : 𝕜) ^ 2) •
      (canonicalDualSubspaces hV i).starProjection
        (((fusionFrameEquiv hV).symm : H →L[𝕜] H) ((V i).starProjection f))) f := by
  have hs := ((fusionFrameEquiv hV).symm : H →L[𝕜] H).hasSum
    (isFusionFrameOp_iff.mp hV.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM f)
  have hSinvS : ((fusionFrameEquiv hV).symm : H →L[𝕜] H) (fusionFrameCLM V v f) = f := by
    rw [← fusionFrameEquiv_apply hV f]
    exact (fusionFrameEquiv hV).symm_apply_apply f
  rw [hSinvS] at hs
  refine hs.congr_fun fun i ↦ ?_
  have habs := DFunLike.congr_fun (symm_comp_starProjection_eq_canonicalDual_comp hV i) f
  simp only [comp_apply] at habs
  rw [map_smul, ← habs]

/-- Constant block-diagonal operator `⨁_{i ∈ I} S_V⁻¹` on `AmbientDirectSum H I`. -/
@[expose]
def gavrutaDiagCLM
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I :=
  blockDiagCLM (fun _ : I ↦ ((fusionFrameEquiv hV).symm : H →L[𝕜] H))
    ⟨‖((fusionFrameEquiv hV).symm : H →L[𝕜] H)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

/-- Coordinate evaluation of `gavrutaDiagCLM`. -/
@[simp]
theorem gavrutaDiagCLM_apply
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (f : AmbientDirectSum H I) (i : I) :
    (gavrutaDiagCLM hV f : I → H) i =
      ((fusionFrameEquiv hV).symm : H →L[𝕜] H) ((f : I → H) i) :=
  blockDiagCLM_apply (V := fun _ : I ↦ H) _ _ f i

/-- Găvruța's alternate dual fusion frame predicate: `(W, w)` is a Bessel fusion sequence such that
`f = ∑' i, (v_i * w_i) • π_{W_i} (S_V⁻¹ (π_{V_i} f))` unconditionally for every `f : H`. -/
@[expose]
def IsAlternateDualFusionFrame
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v)
    (W : I → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection] (w : I → ℝ) : Prop :=
  IsBesselFusionSeq W w ∧
    ∀ f : H, HasSum (fun i ↦ ((v i * w i : ℝ) : 𝕜) •
      (W i).starProjection (((fusionFrameEquiv hV).symm : H →L[𝕜] H) ((V i).starProjection f))) f

/-- Equivalence between Găvruța's alternate dual fusion frame definition and block-diagonal
`gavrutaDiagCLM hV`-duality (`Q = ⨁_{i ∈ I} S_V⁻¹`). -/
theorem isAlternateDualFusionFrame_iff_isBlockDiagDual
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v)
    (W : I → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection] (w : I → ℝ) :
    IsAlternateDualFusionFrame hV W w ↔
      IsBlockDiagDualFusionFrame V v W w (gavrutaDiagCLM hV) := by
  refine ⟨fun ⟨hWbess, hsum⟩ ↦ ?_, fun hbd ↦ ?_⟩
  · have hDC : (fusionSynthesisCLM W w).comp
        ((gavrutaDiagCLM hV).comp (fusionAnalysisCLM V v)) = 1 := by
      ext f
      rw [comp_apply, comp_apply, one_apply_eq_self]
      have hs1 := isFusionSynthesisOp_iff.mp hWbess.isFusionSynthesisOp_fusionSynthesisCLM
        (gavrutaDiagCLM hV (fusionAnalysisCLM V v f))
      refine hs1.unique ((hsum f).congr_fun fun i ↦ ?_)
      have hCV := isFusionAnalysisOp_iff.mp
        hV.isBesselFusionSeq.isFusionAnalysisOp_fusionAnalysisCLM f i
      rw [gavrutaDiagCLM_apply, hCV, map_smul, map_smul, smul_smul, ← RCLike.ofReal_mul,
        mul_comm (w i) (v i)]
    obtain ⟨_, _, hQdual, _⟩ :=
      isQDualFusionFrame_of_bessel_comp_eq_one hV.isBesselFusionSeq hWbess hDC
    exact isBlockDiagDualFusionFrame_iff.mpr
      ⟨isBlockDiagOp_blockDiagCLM _ _, hQdual⟩
  · have hWf := (isQDualFusionFrame_iff.mp (isBlockDiagDualFusionFrame_iff.mp hbd).2).2.1
    refine ⟨hWf.isBesselFusionSeq, ?_⟩
    exact (isBlockDiagDualFusionFrame_blockDiagCLM_iff hV hWf
      (fun _ ↦ ((fusionFrameEquiv hV).symm : H →L[𝕜] H))
      ⟨‖((fusionFrameEquiv hV).symm : H →L[𝕜] H)‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩).mp hbd

/-- The canonical dual family `(S_V⁻¹ V_i, v_i)` is always an alternate dual fusion frame of
`(V, v)`. -/
theorem isAlternateDualFusionFrame_canonicalDualSubspaces
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    IsAlternateDualFusionFrame hV (canonicalDualSubspaces hV) v := by
  refine ⟨(isFusionFrame_canonicalDualSubspaces hV).isBesselFusionSeq, fun f ↦ ?_⟩
  refine (hasSum_gavruta_canonical_reconstruction hV f).congr_fun fun i ↦ ?_
  rw [RCLike.ofReal_mul, sq]

end GavrutaAlternateDuals

private abbrev Euc3R_sd := EuclideanSpace ℝ (Fin 3)

/-- Asymmetry of Găvruța alternate duals in `ℝ³`: there exist `6`-subspace fusion frames `(V, 1)`
and `(W, 2)` for `EuclideanSpace ℝ (Fin 3)` with `S_V = (2 : ℝ) • 1` and `S_W = (8 : ℝ) • 1` such
that `D_W ∘ (⨁ S_V⁻¹) ∘ C_V = 1` (so `(W, 2)` is an alternate dual of `(V, 1)`), whereas
`D_V ∘ (⨁ S_W⁻¹) ∘ C_W = (1 / 4 : ℝ) • 1 ≠ 1` (so `(V, 1)` is NOT an alternate dual of `(W, 2)`). -/
theorem example_alternateDual_not_symm :
    let H := EuclideanSpace ℝ (Fin 3)
    ∃ (V W : Fin 6 → Submodule ℝ H)
      (_ : ∀ i, (V i).HasOrthogonalProjection)
      (_ : ∀ i, (W i).HasOrthogonalProjection)
      (hV : IsFusionFrame V (fun _ ↦ 1))
      (hW : IsFusionFrame W (fun _ ↦ 2)),
      fusionFrameCLM V (fun _ ↦ 1) = (2 : ℝ) • (1 : H →L[ℝ] H) ∧
      fusionFrameCLM W (fun _ ↦ 2) = (8 : ℝ) • (1 : H →L[ℝ] H) ∧
      (fusionSynthesisCLM W (fun _ ↦ 2)).comp
        ((gavrutaDiagCLM hV).comp (fusionAnalysisCLM V (fun _ ↦ 1))) = 1 ∧
      (fusionSynthesisCLM V (fun _ ↦ 1)).comp
        ((gavrutaDiagCLM hW).comp (fusionAnalysisCLM W (fun _ ↦ 2))) =
          (1 / 4 : ℝ) • (1 : H →L[ℝ] H) ∧
      IsAlternateDualFusionFrame hV W (fun _ ↦ 2) ∧
      ¬ IsAlternateDualFusionFrame hW V (fun _ ↦ 1) := by
  dsimp only
  let e : Fin 3 → Euc3R_sd := fun k ↦ EuclideanSpace.single k 1
  let idxV : Fin 6 → Fin 3 := ![0, 1, 2, 1, 0, 2]
  let idxW : Fin 6 → Fin 3 := ![0, 1, 2, 2, 1, 0]
  let V : Fin 6 → Submodule ℝ Euc3R_sd := fun i ↦ ℝ ∙ e (idxV i)
  let W : Fin 6 → Submodule ℝ Euc3R_sd := fun i ↦ ℝ ∙ e (idxW i)
  have hVc : ∀ i, CompleteSpace ↥(V i) := fun i ↦ FiniteDimensional.completeSpace ℝ _
  have hWc : ∀ i, CompleteSpace ↥(W i) := fun i ↦ FiniteDimensional.completeSpace ℝ _
  have hVp : ∀ i, (V i).HasOrthogonalProjection := fun _ ↦ inferInstance
  have hWp : ∀ i, (W i).HasOrthogonalProjection := fun _ ↦ inferInstance
  have hnorm_e : ∀ k : Fin 3, ‖e k‖ = 1 := fun k ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (e k)), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases k <;> simp [e]
  have hproj_e : ∀ (k : Fin 3) (x : Euc3R_sd), (ℝ ∙ e k).starProjection x = x k • e k :=
    fun k x ↦ by
      rw [starProjection_span_singleton_eq, hnorm_e k]
      simp only [RCLike.ofReal_one, one_pow, inv_one, one_smul]
      congr 1
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases k <;> simp [e]
  have hnorm_gf : ∀ (idx : Fin 6 → Fin 3) (c : ℝ) (i : Fin 6) (x : Euc3R_sd),
      ‖FusionFrame.fusionGFamily (fun j ↦ ℝ ∙ e (idx j)) (fun _ ↦ c) i x‖ ^ 2 =
        c ^ 2 * x (idx i) ^ 2 := fun idx c i x ↦ by
    rw [FusionFrame.fusionGFamily_apply, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs,
      hproj_e, norm_smul, hnorm_e, mul_one, Real.norm_eq_abs, sq_abs]
  have hVb : IsFusionFrameWithBounds V (fun _ ↦ 1) 2 2 := by
    rw [isFusionFrameWithBounds_iff, InnerProductSpace.isGFrameWithBounds_iff]
    refine ⟨fun _ ↦ zero_lt_one, by norm_num, le_rfl, fun x ↦ ?_⟩
    have hsum_eq : (∑' i : Fin 6, ‖FusionFrame.fusionGFamily V (fun _ ↦ 1) i x‖ ^ 2) =
        2 * ‖x‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_six]
      simp only [V, hnorm_gf, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      rw [show idxV 0 = 0 from rfl, show idxV 1 = 1 from rfl, show idxV 2 = 2 from rfl,
        show idxV 3 = 1 from rfl, show idxV 4 = 0 from rfl, show idxV 5 = 2 from rfl]
      ring
    exact ⟨hasSum_fintype _ |>.summable, hsum_eq.ge, hsum_eq.le⟩
  have hWb : IsFusionFrameWithBounds W (fun _ ↦ 2) 8 8 := by
    rw [isFusionFrameWithBounds_iff, InnerProductSpace.isGFrameWithBounds_iff]
    refine ⟨fun _ ↦ by norm_num, by norm_num, le_rfl, fun x ↦ ?_⟩
    have hsum_eq : (∑' i : Fin 6, ‖FusionFrame.fusionGFamily W (fun _ ↦ 2) i x‖ ^ 2) =
        8 * ‖x‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_six]
      simp only [W, hnorm_gf, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      rw [show idxW 0 = 0 from rfl, show idxW 1 = 1 from rfl, show idxW 2 = 2 from rfl,
        show idxW 3 = 2 from rfl, show idxW 4 = 1 from rfl, show idxW 5 = 0 from rfl]
      ring
    exact ⟨hasSum_fintype _ |>.summable, hsum_eq.ge, hsum_eq.le⟩
  let hV : IsFusionFrame V (fun _ ↦ 1) := hVb.isFusionFrame
  let hW : IsFusionFrame W (fun _ ↦ 2) := hWb.isFusionFrame
  have hSV : fusionFrameCLM V (fun _ ↦ 1) = (2 : ℝ) • (1 : Euc3R_sd →L[ℝ] Euc3R_sd) := by
    ext x k
    have hs :=
      (isFusionFrameOp_iff.mp hV.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM x).tsum_eq.symm
    rw [tsum_fintype, Fin.sum_univ_six] at hs
    rw [hs]
    simp only [V, idxV, hproj_e, smul_apply, one_apply_eq_self]
    fin_cases k <;> simp [e] <;> ring
  have hSW : fusionFrameCLM W (fun _ ↦ 2) = (8 : ℝ) • (1 : Euc3R_sd →L[ℝ] Euc3R_sd) := by
    ext x k
    have hs :=
      (isFusionFrameOp_iff.mp hW.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM x).tsum_eq.symm
    rw [tsum_fintype, Fin.sum_univ_six] at hs
    rw [hs]
    simp only [W, idxW, hproj_e, smul_apply, one_apply_eq_self, smul_smul]
    fin_cases k <;> simp [e] <;> ring
  have hSV_inv : ∀ y : Euc3R_sd,
      ((fusionFrameEquiv hV).symm : Euc3R_sd →L[ℝ] Euc3R_sd) y = (1 / 2 : ℝ) • y :=
    fun y ↦ by
      apply (fusionFrameEquiv hV).injective
      change fusionFrameEquiv hV ((fusionFrameEquiv hV).symm y) =
        fusionFrameEquiv hV ((1 / 2 : ℝ) • y)
      rw [(fusionFrameEquiv hV).apply_symm_apply, fusionFrameEquiv_apply, hSV, smul_apply,
        one_apply_eq_self, smul_smul]
      norm_num
  have hSW_inv : ∀ y : Euc3R_sd,
      ((fusionFrameEquiv hW).symm : Euc3R_sd →L[ℝ] Euc3R_sd) y = (1 / 8 : ℝ) • y :=
    fun y ↦ by
      apply (fusionFrameEquiv hW).injective
      change fusionFrameEquiv hW ((fusionFrameEquiv hW).symm y) =
        fusionFrameEquiv hW ((1 / 8 : ℝ) • y)
      rw [(fusionFrameEquiv hW).apply_symm_apply, fusionFrameEquiv_apply, hSW, smul_apply,
        one_apply_eq_self, smul_smul]
      norm_num
  have hcomp_WV : (fusionSynthesisCLM W (fun _ ↦ 2)).comp
      ((gavrutaDiagCLM hV).comp (fusionAnalysisCLM V (fun _ ↦ 1))) = 1 := by
    ext x k
    rw [comp_apply, comp_apply, one_apply_eq_self]
    have hs := (isFusionSynthesisOp_iff.mp
      hW.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM
      (gavrutaDiagCLM hV (fusionAnalysisCLM V (fun _ ↦ 1) x))).tsum_eq.symm
    rw [tsum_fintype, Fin.sum_univ_six] at hs
    have hCV := isFusionAnalysisOp_iff.mp
      hV.isBesselFusionSeq.isFusionAnalysisOp_fusionAnalysisCLM x
    rw [hs]
    simp only [gavrutaDiagCLM_apply, hCV, hSV_inv, V, W, idxV, idxW, hproj_e,
      RCLike.ofReal_one, RCLike.ofReal_ofNat, smul_smul]
    fin_cases k <;> simp [e]
  have hcomp_VW : (fusionSynthesisCLM V (fun _ ↦ 1)).comp
      ((gavrutaDiagCLM hW).comp (fusionAnalysisCLM W (fun _ ↦ 2))) =
        (1 / 4 : ℝ) • (1 : Euc3R_sd →L[ℝ] Euc3R_sd) := by
    ext x k
    rw [comp_apply, comp_apply, smul_apply, one_apply_eq_self]
    have hs := (isFusionSynthesisOp_iff.mp
      hV.isBesselFusionSeq.isFusionSynthesisOp_fusionSynthesisCLM
      (gavrutaDiagCLM hW (fusionAnalysisCLM W (fun _ ↦ 2) x))).tsum_eq.symm
    rw [tsum_fintype, Fin.sum_univ_six] at hs
    have hCW := isFusionAnalysisOp_iff.mp
      hW.isBesselFusionSeq.isFusionAnalysisOp_fusionAnalysisCLM x
    rw [hs]
    simp only [gavrutaDiagCLM_apply, hCW, hSW_inv, V, W, idxV, idxW, hproj_e,
      RCLike.ofReal_one, RCLike.ofReal_ofNat, smul_smul]
    fin_cases k <;> simp [e] <;> ring
  have halt_WV : IsAlternateDualFusionFrame hV W (fun _ ↦ 2) :=
    (isAlternateDualFusionFrame_iff_isBlockDiagDual hV W (fun _ ↦ 2)).mpr
      (isBlockDiagDualFusionFrame_iff.mpr
        ⟨isBlockDiagOp_blockDiagCLM _ _, isQDualFusionFrame_iff.mpr ⟨hV, hW, hcomp_WV⟩⟩)
  have hnot_alt_VW : ¬ IsAlternateDualFusionFrame hW V (fun _ ↦ 1) := fun halt ↦ by
    have hbd := (isAlternateDualFusionFrame_iff_isBlockDiagDual hW V (fun _ ↦ 1)).mp halt
    have h1 := (isQDualFusionFrame_iff.mp (isBlockDiagDualFusionFrame_iff.mp hbd).2).2.2
    rw [hcomp_VW] at h1
    have hc := congr_arg (fun v : Euc3R_sd ↦ v 0) (DFunLike.congr_fun h1 (e 0))
    simp [e] at hc
  exact ⟨V, W, hVp, hWp, hV, hW, hSV, hSW, hcomp_WV, hcomp_VW, halt_WV, hnot_alt_VW⟩

end Papers.arxiv_2303_01202

