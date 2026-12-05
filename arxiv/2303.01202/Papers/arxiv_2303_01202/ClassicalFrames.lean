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

public import Papers.arxiv_2303_01202.Preliminaries

/-!
# Classical Frame Theory: Riesz Bases, Operator Images, and Dual Frames

Formalization of the remaining classical frame-theoretic theorems in Section 2 (`Preliminaries`)
of *A Survey of Fusion Frames in Hilbert Spaces* (`arXiv:2303.01202v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Minimal, exact, biorthogonal, and unique-dual characterizations of Riesz bases among frames
  (`rieszBasis_of_frame_tfae_five`, `rieszBasis_of_frame_tfae`).
- Canonical Hilbert basis of `ℓ²(I)` (`lpBasis`) and operator-image characterizations of Bessel
  sequences, frames, and Riesz bases (`exists_isBesselFamily_iff_exists_lp_op`,
  `exists_isHilbertFrame_iff_exists_surjective_lp_op`,
  `exists_isRieszBasis_iff_exists_bijective_lp_op`,
  `exists_isBesselFamily_iff_exists_op_hilbertBasis`,
  `exists_isHilbertFrame_iff_exists_surjective_op_hilbertBasis`,
  `exists_isRieszBasis_iff_exists_bijective_op_hilbertBasis`, `sequences_char_bessel`,
  `sequences_char_frame`, `sequences_char_rieszBasis`,
  `nonempty_hilbertBasis_of_separable_not_finiteDimensional`, `sequences_char_bessel_separable`,
  `sequences_char_frame_separable`, `sequences_char_rieszBasis_separable`).
- Preservation of Bessel sequences, frames, and Riesz bases under bounded, surjective, and
  bijective operators (`isBesselFamily_comp_clm`, `exists_isBesselFamily_comp_clm`,
  `exists_isHilbertFrame_comp_clm_of_surjective`, `exists_isRieszBasis_comp_clm_of_bijective`).
- Characterization of all dual frames via Bessel perturbations (`dualframechar_iff`,
  `dualframechar_synthesisCLM_iff`).

## Source correspondence

Corresponds to the second half of Section 2 (`Preliminaries`, `Main.tex:256-308`) of
`Main.tex` (`arXiv:2303.01202v1`):
- Theorem `\ref{rieszbasischar}` (`rieszBasis_of_frame_tfae_five`, `rieszBasis_of_frame_tfae`)
- Theorem `\ref{sequenceschar}` (`sequences_char_bessel`, `sequences_char_frame`,
  `sequences_char_rieszBasis`, and their general `ℓ²(I)` and separable infinite-dimensional forms)
- Corollary `\ref{sequenceschar2}` (`isBesselFamily_comp_clm`, `exists_isBesselFamily_comp_clm`,
  `exists_isHilbertFrame_comp_clm_of_surjective`, `exists_isRieszBasis_comp_clm_of_bijective`)
- Theorem `\ref{dualframechar}` and Eq. `\eqref{dual2}` (`dualframechar_iff`,
  `dualframechar_synthesisCLM_iff`)

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2303_01202

/-! ### Riesz Basis Equivalences for Frames and Operator-Image Characterizations -/

section Characterizations

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma isHilbertFrame_erase_of_mem_closure_span {φ : I → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 φ A B) (k : I)
    (hmem : φ k ∈ (Submodule.span 𝕜 (φ '' {j : I | j ≠ k})).topologicalClosure) :
    ∃ A' B' : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 (fun i : {i : I // i ≠ k} ↦ φ i.1) A' B' := by
  classical
  have hA : 0 < A := (InnerProductSpace.isHilbertFrame_iff.mp hf).1
  have hAB : A ≤ B := (InnerProductSpace.isHilbertFrame_iff.mp hf).2.1
  let φ' : {i : I // i ≠ k} → H := fun i ↦ φ i.1
  have hB' : InnerProductSpace.IsBesselFamily 𝕜 φ' B := by
    refine InnerProductSpace.isBesselFamily_iff.mpr ⟨hA.le.trans hAB, fun x ↦ ?_⟩
    have hsum : Summable (fun i : {i : I // i ≠ k} ↦ ‖⟪φ' i, x⟫_𝕜‖ ^ 2) :=
      (hf.isBesselFamily.summable x).comp_injective Subtype.val_injective
    have hle : (∑' i : {i : I // i ≠ k}, ‖⟪φ' i, x⟫_𝕜‖ ^ 2) ≤
        ∑' i : I, ‖⟪φ i, x⟫_𝕜‖ ^ 2 :=
      hsum.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ ↦ sq_nonneg _)
        (fun _ ↦ le_rfl) (hf.isBesselFamily.summable x)
    exact ⟨hsum, hle.trans (hf.isBesselFamily.tsum_le x)⟩
  let c₀ : lp (fun _ : I ↦ 𝕜) 2 :=
    hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM (φ k)
  have hc₀_norm : ‖c₀‖ ≤ 1 := by
    have hsyn : hf.isBesselFamily.synthesisCLM (lp.single 2 k (1 : 𝕜)) = φ k := by
      rw [hf.isBesselFamily.synthesisCLM_single k (1 : 𝕜), one_smul]
    have hle := hf.norm_dualFamily_analysisCLM_le hsyn
    have h1 : ‖lp.single (E := fun _ : I ↦ 𝕜) 2 k (1 : 𝕜)‖ = 1 := by
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      simp
    exact h1 ▸ hle
  have hc₀_k_ne : c₀ k ≠ 1 := by
    intro hk1
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have htsum_le : ∑' i : I, ‖c₀ i‖ ^ 2 ≤ 1 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c₀
      rw [h2] at hn
      simp only [Real.rpow_two] at hn
      rw [← hn]
      exact (pow_le_pow_left₀ (norm_nonneg c₀) hc₀_norm 2).trans (by norm_num)
    have hsum_c₀ : Summable (fun i : I ↦ ‖c₀ i‖ ^ 2) :=
      InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp (lp.memℓp c₀)
    have hother : ∀ j : I, j ≠ k → c₀ j = 0 := fun j hjk ↦ by
      have hpair : ‖c₀ k‖ ^ 2 + ‖c₀ j‖ ^ 2 ≤ ∑' i : I, ‖c₀ i‖ ^ 2 := by
        simpa [Finset.sum_pair hjk.symm] using
          hsum_c₀.sum_le_tsum ({k, j} : Finset I) (fun _ _ ↦ sq_nonneg _)
      have hk_sq : ‖c₀ k‖ ^ 2 = 1 := by rw [hk1, norm_one, one_pow]
      have hj_sq : ‖c₀ j‖ ^ 2 ≤ 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hj_sq (sq_nonneg _)))
    let K : Submodule 𝕜 H := (innerSL 𝕜 (hf.dualFamily k)).ker
    have hK_closed : IsClosed (K : Set H) := (innerSL 𝕜 (hf.dualFamily k)).isClosed_ker
    have hsub : φ '' {j : I | j ≠ k} ⊆ (K : Set H) := by
      rintro _ ⟨j, hj, rfl⟩
      change ⟪hf.dualFamily k, φ j⟫_𝕜 = 0
      have h0 : ⟪hf.dualFamily j, φ k⟫_𝕜 = 0 := by
        simpa [c₀, InnerProductSpace.IsBesselFamily.analysisCLM_apply] using hother j hj
      have hsym : ⟪hf.dualFamily k, φ j⟫_𝕜 = starRingEnd 𝕜 ⟪hf.dualFamily j, φ k⟫_𝕜 := by
        rw [hf.dualFamily_apply, hf.dualFamily_apply]
        calc ⟪(hf.frameEquiv.symm : H →L[𝕜] H) (φ k), φ j⟫_𝕜
            = ⟪φ k, (hf.frameEquiv.symm : H →L[𝕜] H) (φ j)⟫_𝕜 :=
              (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
                hf.isSelfAdjoint_frameEquiv_symm) (φ k) (φ j)
          _ = starRingEnd 𝕜 ⟪(hf.frameEquiv.symm : H →L[𝕜] H) (φ j), φ k⟫_𝕜 := by
              rw [inner_conj_symm]
      rw [hsym, h0, map_zero]
    have hmemK : φ k ∈ K :=
      closure_minimal (Submodule.span_le.mpr hsub) hK_closed hmem
    have hzero : ⟪hf.dualFamily k, φ k⟫_𝕜 = 0 := hmemK
    have hone : ⟪hf.dualFamily k, φ k⟫_𝕜 = 1 := by
      simpa [c₀, InnerProductSpace.IsBesselFamily.analysisCLM_apply] using hk1
    exact one_ne_zero (hone.symm.trans hzero)
  have hsum_phi : HasSum (fun i : I ↦ c₀ i • φ i) (φ k) := by
    simpa [c₀, InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
      hf.hasSum_dualFamily_inner (φ k)
  have hsum_sub : HasSum (fun j : {j : I // j ≠ k} ↦ c₀ j.1 • φ' j) (φ k - c₀ k • φ k) := by
    have hc := ({k} : Finset I).hasSum_iff_compl.mp hsum_phi
    let heqv : {j : I // j ∉ ({k} : Finset I)} ≃ {j : I // j ≠ k} :=
      Equiv.subtypeEquivRight fun _ ↦ Finset.notMem_singleton
    have hc' := (heqv.symm.hasSum_iff).mpr hc
    rw [Finset.sum_singleton] at hc'
    exact hc'.congr_fun fun j ↦ by simp [φ', heqv]
  let d : {j : I // j ≠ k} → 𝕜 := fun j ↦ (1 - c₀ k)⁻¹ * c₀ j.1
  have h1c : 1 - c₀ k ≠ 0 := sub_ne_zero.mpr hc₀_k_ne.symm
  have hsum_d : HasSum (fun j : {j : I // j ≠ k} ↦ d j • φ' j) (φ k) := by
    have hsm := hsum_sub.const_smul (1 - c₀ k)⁻¹
    have heq1 : (1 - c₀ k)⁻¹ • (φ k - c₀ k • φ k) = φ k := by
      have hsub1 : φ k - c₀ k • φ k = (1 - c₀ k) • φ k := by rw [sub_smul, one_smul]
      rw [hsub1, smul_smul, inv_mul_cancel₀ h1c, one_smul]
    rw [heq1] at hsm
    refine hsm.congr_fun fun j ↦ ?_
    simp [d, smul_smul]
  have hd_sum : Summable (fun j : {j : I // j ≠ k} ↦ ‖d j‖ ^ 2) := by
    have hc₀_sum : Summable (fun j : {j : I // j ≠ k} ↦ ‖c₀ j.1‖ ^ 2) :=
      (InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp (lp.memℓp c₀)).comp_injective
        Subtype.val_injective
    have hfun : (fun j : {j : I // j ≠ k} ↦ ‖d j‖ ^ 2) =
        fun j ↦ ‖(1 - c₀ k)⁻¹‖ ^ 2 * ‖c₀ j.1‖ ^ 2 := funext fun j ↦ by
      simp [d, norm_mul, mul_pow]
    rw [hfun]
    exact hc₀_sum.mul_left _
  let d_lp := InnerProductSpace.lpOfSummableNormSq hd_sum
  let M : ℝ := ‖d_lp‖ ^ 2
  have hM_nonneg : 0 ≤ M := sq_nonneg _
  have hM1_pos : 0 < M + 1 := by linarith
  have hA' : 0 < A / (M + 1) := div_pos hA hM1_pos
  have hAB' : A / (M + 1) ≤ B := (div_le_self hA.le (by linarith)).trans hAB
  refine ⟨A / (M + 1), B, InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA', hAB', fun x ↦ ?_⟩⟩
  have hinner_d : ⟪φ k, x⟫_𝕜 = ⟪d_lp, hB'.analysisCLM x⟫_𝕜 := by
    have hcont : Continuous (fun y : H ↦ ⟪y, x⟫_𝕜) := continuous_id.inner continuous_const
    have hsum1 : HasSum (fun j : {j : I // j ≠ k} ↦ ⟪d j • φ' j, x⟫_𝕜) ⟪φ k, x⟫_𝕜 := by
      have ht := hcont.continuousAt.tendsto.comp hsum_d
      change Tendsto (fun s : Finset {j : I // j ≠ k} ↦ ⟪∑ j ∈ s, d j • φ' j, x⟫_𝕜)
        atTop (𝓝 ⟪φ k, x⟫_𝕜) at ht
      simp_rw [sum_inner] at ht
      exact ht
    have hsum2 : HasSum (fun j : {j : I // j ≠ k} ↦ ⟪d_lp j, hB'.analysisCLM x j⟫_𝕜)
        ⟪d_lp, hB'.analysisCLM x⟫_𝕜 :=
      lp.hasSum_inner d_lp (hB'.analysisCLM x)
    have hfun : (fun j : {j : I // j ≠ k} ↦ ⟪d j • φ' j, x⟫_𝕜) =
        fun j ↦ ⟪d_lp j, hB'.analysisCLM x j⟫_𝕜 := funext fun j ↦ by
      simp only [d_lp, InnerProductSpace.lpOfSummableNormSq_apply, inner_smul_left,
        hB'.analysisCLM_apply, RCLike.inner_apply]
      exact mul_comm _ _
    rw [hfun] at hsum1
    exact hsum1.unique hsum2
  have hcs : ‖⟪φ k, x⟫_𝕜‖ ^ 2 ≤ M * ∑' j : {j : I // j ≠ k}, ‖⟪φ' j, x⟫_𝕜‖ ^ 2 := by
    rw [hinner_d, ← hB'.norm_analysisCLM_apply_sq x]
    calc ‖⟪d_lp, hB'.analysisCLM x⟫_𝕜‖ ^ 2
        ≤ (‖d_lp‖ * ‖hB'.analysisCLM x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = M * ‖hB'.analysisCLM x‖ ^ 2 := by rw [mul_pow]
  have hsplit_norm : ∑' i : I, ‖⟪φ i, x⟫_𝕜‖ ^ 2 =
      ‖⟪φ k, x⟫_𝕜‖ ^ 2 + ∑' j : {j : I // j ≠ k}, ‖⟪φ' j, x⟫_𝕜‖ ^ 2 := by
    have hs := (hf.isBesselFamily.summable x).sum_add_tsum_compl (s := ({k} : Finset I))
    let heqv : (↑(({k} : Finset I) : Set I)ᶜ : Type _) ≃ {j : I // j ≠ k} :=
      Equiv.subtypeEquivRight fun j ↦ by simp
    have hts : (∑' j : ↑(({k} : Finset I) : Set I)ᶜ, ‖⟪φ j.1, x⟫_𝕜‖ ^ 2) =
        ∑' j : {j : I // j ≠ k}, ‖⟪φ' j, x⟫_𝕜‖ ^ 2 := by
      rw [← heqv.tsum_eq (fun j : {j : I // j ≠ k} ↦ ‖⟪φ' j, x⟫_𝕜‖ ^ 2)]
      refine tsum_congr fun j ↦ ?_
      simp [heqv, φ']
    rw [Finset.sum_singleton, hts] at hs
    exact hs.symm
  have hlow_orig := (InnerProductSpace.isHilbertFrame_iff.mp hf).2.2 x |>.2.1
  have hlow' : A / (M + 1) * ‖x‖ ^ 2 ≤ ∑' j : {j : I // j ≠ k}, ‖⟪φ' j, x⟫_𝕜‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM1_pos]
    nlinarith
  exact ⟨hB'.summable x, hlow', hB'.tsum_le x⟩

private lemma isDualFramePair_of_bessel_perturbation {φ h ψ : I → H} {A B Bh : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 φ A B)
    (hh : InnerProductSpace.IsBesselFamily 𝕜 h Bh)
    (hsum : ∀ i : I, HasSum (fun k ↦ ⟪φ k, hf.dualFamily i⟫_𝕜 • h k)
      (hf.dualFamily i + h i - ψ i)) :
    InnerProductSpace.IsDualFramePair 𝕜 φ ψ := by
  let M : H →L[𝕜] H := hh.synthesisCLM.comp hf.isBesselFamily.analysisCLM
  have hψ_eq : ∀ i : I, ψ i = hf.dualFamily i + h i - M (hf.dualFamily i) := fun i ↦ by
    have hs := hh.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM (hf.dualFamily i))
    have hM : M (hf.dualFamily i) = hf.dualFamily i + h i - ψ i := by
      have hs' : HasSum (fun k ↦ ⟪φ k, hf.dualFamily i⟫_𝕜 • h k) (M (hf.dualFamily i)) := by
        simpa [M, InnerProductSpace.IsBesselFamily.analysisCLM_apply] using hs
      exact hs'.unique (hsum i)
    rw [hM]
    abel
  let Cψ : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2 :=
    hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM + hh.analysisCLM -
      hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM.comp M.adjoint
  have hCψ : IsVectorAnalysisOp 𝕜 ψ Cψ := by
    rw [isVectorAnalysisOp_iff]
    intro x i
    simp only [Cψ, sub_apply, add_apply, comp_apply, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply,
      Pi.add_apply, InnerProductSpace.IsBesselFamily.analysisCLM_apply,
      ContinuousLinearMap.adjoint_inner_right, hψ_eq i, inner_sub_left, inner_add_left]
  have hψB := isBesselFamily_of_isVectorAnalysisOp hCψ
  have hrec : ∀ f : H, HasSum (fun i ↦ ⟪φ i, f⟫_𝕜 • ψ i) f := fun f ↦ by
    have h1 := hf.hasSum_inner_dualFamily f
    have h2 : HasSum (fun i ↦ ⟪φ i, f⟫_𝕜 • h i) (M f) := by
      simpa [M, InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
        hh.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM f)
    have h3 : HasSum (fun i ↦ ⟪φ i, f⟫_𝕜 • M (hf.dualFamily i)) (M f) := by
      have hm := h1.mapL M
      refine hm.congr_fun fun i ↦ ?_
      simp [map_smul]
    have hcomb := (h1.add h2).sub h3
    rw [add_sub_cancel_right] at hcomb
    exact hcomb.congr_fun fun i ↦ by simp [hψ_eq i, smul_add, smul_sub]
  have hcomp_eq : hψB.synthesisCLM.comp hf.isBesselFamily.analysisCLM = 1 := by
    ext1 f
    have hs := hψB.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM f)
    have hs' : HasSum (fun i ↦ ⟪φ i, f⟫_𝕜 • ψ i)
        (hψB.synthesisCLM (hf.isBesselFamily.analysisCLM f)) := by
      simpa [InnerProductSpace.IsBesselFamily.analysisCLM_apply] using hs
    exact hs'.unique (hrec f)
  have hcomp_adj : hf.isBesselFamily.synthesisCLM.comp hψB.analysisCLM = 1 := by
    have hadj := congrArg ContinuousLinearMap.adjoint hcomp_eq
    rw [ContinuousLinearMap.adjoint_comp, InnerProductSpace.IsBesselFamily.adjoint_synthesisCLM,
      ← InnerProductSpace.IsBesselFamily.synthesisCLM_def, ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_id] at hadj
    exact hadj
  have hA : 0 < A := (InnerProductSpace.isHilbertFrame_iff.mp hf).1
  have hB : 0 < B := hA.trans_le (InnerProductSpace.isHilbertFrame_iff.mp hf).2.1
  have hlow : ∀ f : H, B⁻¹ * ‖f‖ ^ 2 ≤ ∑' i, ‖⟪ψ i, f⟫_𝕜‖ ^ 2 := fun f ↦ by
    have hf_eq : hf.isBesselFamily.synthesisCLM (hψB.analysisCLM f) = f :=
      DFunLike.congr_fun hcomp_adj f
    have hnorm : ‖f‖ ≤ √B * ‖hψB.analysisCLM f‖ := by
      calc ‖f‖ = ‖hf.isBesselFamily.synthesisCLM (hψB.analysisCLM f)‖ := by rw [hf_eq]
        _ ≤ ‖hf.isBesselFamily.synthesisCLM‖ * ‖hψB.analysisCLM f‖ :=
          hf.isBesselFamily.synthesisCLM.le_opNorm _
        _ ≤ √B * ‖hψB.analysisCLM f‖ :=
          mul_le_mul_of_nonneg_right hf.isBesselFamily.norm_synthesisCLM_le (norm_nonneg _)
    have hsq : ‖f‖ ^ 2 ≤ B * ‖hψB.analysisCLM f‖ ^ 2 := by
      calc ‖f‖ ^ 2 ≤ (√B * ‖hψB.analysisCLM f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = B * ‖hψB.analysisCLM f‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB.le]
    rw [hψB.norm_analysisCLM_apply_sq] at hsq
    exact (inv_mul_le_iff₀ hB).mpr hsq
  have hframeψ : InnerProductSpace.IsHilbertFrame 𝕜 ψ B⁻¹ (max B⁻¹ (‖Cψ‖ ^ 2)) := by
    refine InnerProductSpace.isHilbertFrame_iff.mpr
      ⟨inv_pos.mpr hB, le_max_left _ _, fun f ↦ ?_⟩
    exact ⟨hψB.summable f, hlow f, (hψB.tsum_le f).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
  exact InnerProductSpace.isDualFramePair_iff.mpr ⟨⟨A, B, hf⟩, ⟨_, _, hframeψ⟩, hrec⟩

/-- Five-way equivalence for a frame `φ` (without requiring `Nontrivial H`). -/
theorem rieszBasis_of_frame_tfae_five {φ : I → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 φ A B) :
    List.TFAE
      [∃ α β : ℝ, InnerProductSpace.IsRieszBasis 𝕜 φ α β,
       InnerProductSpace.IsMinimalFamily 𝕜 φ,
       IsExactFrame 𝕜 φ,
       ∃ ψ : I → H, InnerProductSpace.IsBiorthogonal 𝕜 φ ψ,
       InnerProductSpace.IsBiorthogonal 𝕜 φ hf.dualFamily] := by
  tfae_have 1 → 2 := fun ⟨_, _, hb⟩ ↦
    (InnerProductSpace.isRieszBasis_iff_isHilbertFrame_and_isMinimalFamily.mp hb).2
  tfae_have 2 → 1 := fun hm ↦ ⟨A, B, hf.isRieszBasis_of_isMinimalFamily hm⟩
  tfae_have 2 → 3 := fun hm ↦ by
    refine isExactFrame_iff.mpr ⟨⟨A, B, hf⟩, fun k ⟨A', B', hfk⟩ ↦ ?_⟩
    have hdense := hfk.dense_span_range
    have htop : (Submodule.span 𝕜 (φ '' {j : I | j ≠ k})).topologicalClosure = ⊤ := by
      have hrng : Set.range (fun i : {i : I // i ≠ k} ↦ φ i.1) = φ '' {j : I | j ≠ k} := by
        ext x; simp
      rw [← hrng]
      exact Submodule.dense_iff_topologicalClosure_eq_top.mp hdense
    exact InnerProductSpace.isMinimalFamily_iff.mp hm k (htop ▸ Submodule.mem_top)
  tfae_have 3 → 2 := fun hex ↦ InnerProductSpace.isMinimalFamily_iff.mpr fun k hk ↦
    (isExactFrame_iff.mp hex).2 k (isHilbertFrame_erase_of_mem_closure_span hf k hk)
  tfae_have 2 → 4 := fun hm ↦ InnerProductSpace.isMinimalFamily_iff_exists_isBiorthogonal.mp hm
  tfae_have 4 → 2 := fun ⟨ψ, hψ⟩ ↦
    InnerProductSpace.isMinimalFamily_iff_exists_isBiorthogonal.mpr ⟨ψ, hψ⟩
  tfae_have 1 → 5 := fun ⟨_, _, hb⟩ ↦ by
    have hbio := hb.isBiorthogonal_dualFamily
    have hdual_eq : hb.isHilbertFrame.dualFamily = hf.dualFamily := by
      funext i
      rw [hb.isHilbertFrame.dualFamily_apply, hf.dualFamily_apply]
      have hfeq : hb.isHilbertFrame.frameEquiv = hf.frameEquiv := by
        apply ContinuousLinearEquiv.coe_injective
        rw [hb.isHilbertFrame.coe_frameEquiv, hf.coe_frameEquiv]
        exact (isVectorFrameOp_frameCLM hb.isHilbertFrame.isBesselFamily).unique
          (isVectorFrameOp_frameCLM hf.isBesselFamily)
      rw [hfeq]
    exact hdual_eq ▸ hbio
  tfae_have 5 → 4 := fun hbio ↦ ⟨hf.dualFamily, hbio⟩
  tfae_finish

/-- **Riesz Basis Equivalences for Frames**: on a nontrivial Hilbert space `H`, for any frame
`φ : I → H`, being a Riesz basis, minimal, exact, having a biorthogonal sequence, being
biorthogonal to `hf.dualFamily`, and having `hf.dualFamily` as unique dual frame are all
equivalent. -/
theorem rieszBasis_of_frame_tfae [Nontrivial H] {φ : I → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 φ A B) :
    List.TFAE
      [∃ α β : ℝ, InnerProductSpace.IsRieszBasis 𝕜 φ α β,
       InnerProductSpace.IsMinimalFamily 𝕜 φ,
       IsExactFrame 𝕜 φ,
       ∃ ψ : I → H, InnerProductSpace.IsBiorthogonal 𝕜 φ ψ,
       InnerProductSpace.IsBiorthogonal 𝕜 φ hf.dualFamily,
       ∀ ψ : I → H,
         ((∃ A' B' : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 ψ A' B') ∧
           InnerProductSpace.IsDualFramePair 𝕜 φ ψ) → ψ = hf.dualFamily] := by
  classical
  tfae_have 1 ↔ 2 := (rieszBasis_of_frame_tfae_five hf).out 1 2
  tfae_have 1 ↔ 3 := (rieszBasis_of_frame_tfae_five hf).out 1 3
  tfae_have 1 ↔ 4 := (rieszBasis_of_frame_tfae_five hf).out 1 4
  tfae_have 1 ↔ 5 := (rieszBasis_of_frame_tfae_five hf).out 1 5
  tfae_have 1 → 6 := fun ⟨_, _, hb⟩ ψ ⟨_, hpair⟩ ↦ by
    have heq := hb.eq_dualFamily_of_hasSum_inner hpair.hasSum
    have hdual_eq : hb.isHilbertFrame.dualFamily = hf.dualFamily := by
      funext i
      rw [hb.isHilbertFrame.dualFamily_apply, hf.dualFamily_apply]
      have hfeq : hb.isHilbertFrame.frameEquiv = hf.frameEquiv := by
        apply ContinuousLinearEquiv.coe_injective
        rw [hb.isHilbertFrame.coe_frameEquiv, hf.coe_frameEquiv]
        exact (isVectorFrameOp_frameCLM hb.isHilbertFrame.isBesselFamily).unique
          (isVectorFrameOp_frameCLM hf.isBesselFamily)
      rw [hfeq]
    exact heq.trans hdual_eq
  tfae_have 6 → 5 := fun huniq ↦ by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
    rw [InnerProductSpace.isBiorthogonal_iff_ite]
    intro j i
    let h : I → H := fun m ↦ if m = j then x₀ else 0
    have hh : InnerProductSpace.IsBesselFamily 𝕜 h (‖x₀‖ ^ 2) := by
      refine InnerProductSpace.isBesselFamily_iff.mpr ⟨sq_nonneg _, fun x ↦ ?_⟩
      have hfun : (fun m : I ↦ ‖⟪h m, x⟫_𝕜‖ ^ 2) =
          fun m : I ↦ if m = j then ‖⟪x₀, x⟫_𝕜‖ ^ 2 else 0 := funext fun m ↦ by
        simp only [h]
        split_ifs <;> simp
      rw [hfun]
      refine ⟨summable_of_ne_finset_zero (s := {j}) fun m hm ↦ by simp at hm; simp [hm], ?_⟩
      rw [tsum_ite_eq]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x₀ x) 2).trans_eq (mul_pow _ _ 2)
    let ψ : I → H := fun m ↦ hf.dualFamily m + h m - ⟪φ j, hf.dualFamily m⟫_𝕜 • x₀
    have hsum_m : ∀ m : I, HasSum (fun k ↦ ⟪φ k, hf.dualFamily m⟫_𝕜 • h k)
        (hf.dualFamily m + h m - ψ m) := fun m ↦ by
      have hterm : (fun k : I ↦ ⟪φ k, hf.dualFamily m⟫_𝕜 • h k) =
          fun k : I ↦ if k = j then ⟪φ j, hf.dualFamily m⟫_𝕜 • x₀ else 0 := funext fun k ↦ by
        simp only [h]
        split_ifs with hkj
        · subst hkj; rfl
        · simp
      rw [hterm, show hf.dualFamily m + h m - ψ m = ⟪φ j, hf.dualFamily m⟫_𝕜 • x₀ by
        simp [ψ]]
      exact hasSum_ite_eq j _
    have hpair := isDualFramePair_of_bessel_perturbation hf hh hsum_m
    have hψ_eq : ψ = hf.dualFamily := huniq ψ ⟨hpair.exists_isHilbertFrame_right, hpair⟩
    have hdiff := congrFun hψ_eq i
    simp only [ψ, h] at hdiff
    by_cases hij : j = i
    · subst hij
      simp only [↓reduceIte] at hdiff
      have hsub0 : (1 - ⟪φ j, hf.dualFamily j⟫_𝕜) • x₀ = 0 := by
        rw [sub_smul, one_smul]
        calc x₀ - ⟪φ j, hf.dualFamily j⟫_𝕜 • x₀
            = (hf.dualFamily j + x₀ - ⟪φ j, hf.dualFamily j⟫_𝕜 • x₀) - hf.dualFamily j := by abel
          _ = hf.dualFamily j - hf.dualFamily j := by rw [hdiff]
          _ = 0 := sub_self _
      rcases smul_eq_zero.mp hsub0 with hc | hx0
      · simp [sub_eq_zero.mp hc]
      · exact (hx₀ hx0).elim
    · have hij' : i ≠ j := Ne.symm hij
      simp only [hij', ↓reduceIte, add_zero] at hdiff
      have hsm0 : ⟪φ j, hf.dualFamily i⟫_𝕜 • x₀ = 0 := by
        calc ⟪φ j, hf.dualFamily i⟫_𝕜 • x₀
            = hf.dualFamily i - (hf.dualFamily i - ⟪φ j, hf.dualFamily i⟫_𝕜 • x₀) := by abel
          _ = hf.dualFamily i - hf.dualFamily i := by rw [hdiff]
          _ = 0 := sub_self _
      rcases smul_eq_zero.mp hsm0 with hc | hx0
      · simp only [hij, ↓reduceIte]
        exact hc
      · exact (hx₀ hx0).elim
  tfae_finish

end Characterizations

section LpBasis

/-- Canonical Hilbert basis `(lp.single 2 i 1)_{i ∈ I}` of `ℓ²(I, 𝕜)`. -/
def lpBasis (𝕜 I : Type*) [RCLike 𝕜] :
    HilbertBasis I 𝕜 (lp (fun _ : I ↦ 𝕜) 2) :=
  default

/-- Definitional equation for `lpBasis`. -/
theorem lpBasis_def (𝕜 I : Type*) [RCLike 𝕜] :
    lpBasis 𝕜 I = default := by rfl

/-- Evaluation of `lpBasis` at `i : I`. -/
@[simp]
theorem lpBasis_apply (𝕜 : Type*) [RCLike 𝕜] {I : Type*} [DecidableEq I] (i : I) :
    lpBasis 𝕜 I i = lp.single 2 i (1 : 𝕜) := by
  have hr : (lpBasis 𝕜 I).repr = LinearIsometryEquiv.refl 𝕜 _ := by
    rw [lpBasis_def]; rfl
  rw [← (lpBasis 𝕜 I).repr_symm_single i, hr]
  rfl

end LpBasis

section Characterizations

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma isVectorSynthesisOp_comp_lpBasis {φ : I → H}
    (U : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H) (hφ : ∀ i : I, φ i = U (lpBasis 𝕜 I i)) :
    IsVectorSynthesisOp 𝕜 φ U := by
  rw [isVectorSynthesisOp_iff]
  intro c
  have hrep : (lpBasis 𝕜 I).repr.symm c = c := by
    rw [lpBasis_def]; rfl
  have hs := (lpBasis 𝕜 I).hasSum_repr_symm c
  rw [hrep] at hs
  have hU := hs.mapL U
  refine hU.congr_fun fun i ↦ ?_
  simp [hφ i, map_smul]

/-- **General `ℓ²` Operator Characterization of Bessel Sequences**: for all `H, I`, `φ` is a
Bessel sequence iff `φ i = U (lpBasis 𝕜 I i)` for some `U : ℓ²(I) →L[𝕜] H`. -/
theorem exists_isBesselFamily_iff_exists_lp_op (φ : I → H) :
    (∃ B : ℝ, InnerProductSpace.IsBesselFamily 𝕜 φ B) ↔
      ∃ U : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H, ∀ i : I, φ i = U (lpBasis 𝕜 I i) := by
  classical
  refine ⟨fun ⟨_, hv⟩ ↦ ⟨hv.synthesisCLM, fun i ↦ ?_⟩, fun ⟨U, hU⟩ ↦ ?_⟩
  · rw [lpBasis_apply, hv.synthesisCLM_single, one_smul]
  · exact (exists_isBesselFamily_iff_exists_isVectorSynthesisOp φ).mpr
      ⟨U, isVectorSynthesisOp_comp_lpBasis U hU⟩

/-- **General `ℓ²` Operator Characterization of Frames**: for all `H, I`, `φ` is a frame iff
`φ i = U (lpBasis 𝕜 I i)` for some surjective `U : ℓ²(I) →L[𝕜] H`. -/
theorem exists_isHilbertFrame_iff_exists_surjective_lp_op (φ : I → H) :
    (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 φ A B) ↔
      ∃ U : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H,
        Function.Surjective U ∧ ∀ i : I, φ i = U (lpBasis 𝕜 I i) := by
  classical
  refine ⟨fun hf ↦ ?_, fun ⟨U, hsurj, hU⟩ ↦ ?_⟩
  · obtain ⟨D, hD, hsurj⟩ := (exists_isHilbertFrame_iff_exists_surjective_synthesisOp φ).mp hf
    have hv := isBesselFamily_of_isVectorSynthesisOp hD
    refine ⟨D, hsurj, fun i ↦ ?_⟩
    rw [hD.eq_synthesisCLM hv, lpBasis_apply, hv.synthesisCLM_single, one_smul]
  · exact (exists_isHilbertFrame_iff_exists_surjective_synthesisOp φ).mpr
      ⟨U, isVectorSynthesisOp_comp_lpBasis U hU, hsurj⟩

/-- **General `ℓ²` Operator Characterization of Riesz Bases**: for all `H, I`, `φ` is a Riesz
basis iff `φ i = U (lpBasis 𝕜 I i)` for some bijective `U : ℓ²(I) →L[𝕜] H`. -/
theorem exists_isRieszBasis_iff_exists_bijective_lp_op (φ : I → H) :
    (∃ A B : ℝ, InnerProductSpace.IsRieszBasis 𝕜 φ A B) ↔
      ∃ U : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H,
        Function.Bijective U ∧ ∀ i : I, φ i = U (lpBasis 𝕜 I i) := by
  classical
  refine ⟨fun hb ↦ ?_, fun ⟨U, hbij, hU⟩ ↦ ?_⟩
  · obtain ⟨D, hD, hbij⟩ := (exists_isRieszBasis_iff_exists_bijective_synthesisOp φ).mp hb
    have hv := isBesselFamily_of_isVectorSynthesisOp hD
    refine ⟨D, hbij, fun i ↦ ?_⟩
    rw [hD.eq_synthesisCLM hv, lpBasis_apply, hv.synthesisCLM_single, one_smul]
  · exact (exists_isRieszBasis_iff_exists_bijective_synthesisOp φ).mpr
      ⟨U, isVectorSynthesisOp_comp_lpBasis U hU, hbij⟩

omit [CompleteSpace H] in
private lemma hilbertBasis_comp_lp_equiv (e : HilbertBasis I 𝕜 H) :
    e.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      e.repr.toLinearIsometry.toContinuousLinearMap = 1 ∧
      ∀ i : I, e.repr.symm (lpBasis 𝕜 I i) = e i := by
  classical
  refine ⟨by ext x; simp, fun i ↦ ?_⟩
  rw [lpBasis_apply, e.repr_symm_single]

/-- **Orthonormal Basis Operator Characterization (Bessel, fixed basis)**: given a Hilbert
basis `e : HilbertBasis I 𝕜 H`, `φ` is a Bessel sequence iff `φ i = U (e i)` for some
`U : H →L[𝕜] H`. -/
theorem exists_isBesselFamily_iff_exists_op_hilbertBasis (e : HilbertBasis I 𝕜 H) (φ : I → H) :
    (∃ B : ℝ, InnerProductSpace.IsBesselFamily 𝕜 φ B) ↔
      ∃ U : H →L[𝕜] H, ∀ i : I, φ i = U (e i) := by
  rw [exists_isBesselFamily_iff_exists_lp_op]
  refine ⟨fun ⟨U₀, hU₀⟩ ↦ ⟨U₀.comp e.repr.toLinearIsometry.toContinuousLinearMap, fun i ↦ ?_⟩,
    fun ⟨U, hU⟩ ↦ ⟨U.comp e.repr.symm.toLinearIsometry.toContinuousLinearMap, fun i ↦ ?_⟩⟩
  · rw [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, ← (hilbertBasis_comp_lp_equiv e).2 i,
      LinearIsometryEquiv.apply_symm_apply]
    exact hU₀ i
  · rw [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, (hilbertBasis_comp_lp_equiv e).2 i]
    exact hU i

/-- **Orthonormal Basis Operator Characterization (Frame, fixed basis)**: given a Hilbert
basis `e : HilbertBasis I 𝕜 H`, `φ` is a frame iff `φ i = U (e i)` for some surjective
`U : H →L[𝕜] H`. -/
theorem exists_isHilbertFrame_iff_exists_surjective_op_hilbertBasis (e : HilbertBasis I 𝕜 H)
    (φ : I → H) :
    (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 φ A B) ↔
      ∃ U : H →L[𝕜] H, Function.Surjective U ∧ ∀ i : I, φ i = U (e i) := by
  rw [exists_isHilbertFrame_iff_exists_surjective_lp_op]
  refine ⟨fun ⟨U₀, hsurj, hU₀⟩ ↦ ⟨U₀.comp e.repr.toLinearIsometry.toContinuousLinearMap,
      hsurj.comp e.repr.surjective, fun i ↦ ?_⟩,
    fun ⟨U, hsurj, hU⟩ ↦ ⟨U.comp e.repr.symm.toLinearIsometry.toContinuousLinearMap,
      hsurj.comp e.repr.symm.surjective, fun i ↦ ?_⟩⟩
  · rw [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, ← (hilbertBasis_comp_lp_equiv e).2 i,
      LinearIsometryEquiv.apply_symm_apply]
    exact hU₀ i
  · rw [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, (hilbertBasis_comp_lp_equiv e).2 i]
    exact hU i

/-- **Orthonormal Basis Operator Characterization (Riesz basis, fixed basis)**: given a Hilbert
basis `e : HilbertBasis I 𝕜 H`, `φ` is a Riesz basis iff `φ i = U (e i)` for some bijective
`U : H →L[𝕜] H`. -/
theorem exists_isRieszBasis_iff_exists_bijective_op_hilbertBasis (e : HilbertBasis I 𝕜 H)
    (φ : I → H) :
    (∃ A B : ℝ, InnerProductSpace.IsRieszBasis 𝕜 φ A B) ↔
      ∃ U : H →L[𝕜] H, Function.Bijective U ∧ ∀ i : I, φ i = U (e i) := by
  rw [exists_isRieszBasis_iff_exists_bijective_lp_op]
  refine ⟨fun ⟨U₀, hbij, hU₀⟩ ↦ ⟨U₀.comp e.repr.toLinearIsometry.toContinuousLinearMap,
      hbij.comp e.repr.bijective, fun i ↦ ?_⟩,
    fun ⟨U, hbij, hU⟩ ↦ ⟨U.comp e.repr.symm.toLinearIsometry.toContinuousLinearMap,
      hbij.comp e.repr.symm.bijective, fun i ↦ ?_⟩⟩
  · rw [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, ← (hilbertBasis_comp_lp_equiv e).2 i,
      LinearIsometryEquiv.apply_symm_apply]
    exact hU₀ i
  · rw [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, (hilbertBasis_comp_lp_equiv e).2 i]
    exact hU i

/-- **Characterization of Bessel Sequences** (`sequenceschar`, part 1): under
`[Nonempty (HilbertBasis I 𝕜 H)]`, `φ` is a Bessel sequence iff it is of the form `(U (e i))`
for some bounded operator `U : H →L[𝕜] H` and orthonormal basis `e : HilbertBasis I 𝕜 H`. -/
theorem sequences_char_bessel [Nonempty (HilbertBasis I 𝕜 H)] (φ : I → H) :
    (∃ B : ℝ, InnerProductSpace.IsBesselFamily 𝕜 φ B) ↔
      ∃ (U : H →L[𝕜] H) (e : HilbertBasis I 𝕜 H), ∀ i : I, φ i = U (e i) := by
  obtain ⟨e₀⟩ := ‹Nonempty (HilbertBasis I 𝕜 H)›
  refine ⟨fun hb ↦ ?_, fun ⟨U, e, hU⟩ ↦
    (exists_isBesselFamily_iff_exists_op_hilbertBasis e φ).mpr ⟨U, hU⟩⟩
  obtain ⟨U, hU⟩ := (exists_isBesselFamily_iff_exists_op_hilbertBasis e₀ φ).mp hb
  exact ⟨U, e₀, hU⟩

/-- **Characterization of Frames** (`sequenceschar`, part 2): under
`[Nonempty (HilbertBasis I 𝕜 H)]`, `φ` is a frame iff it is of the form `(U (e i))` for some
bounded surjective operator `U : H →L[𝕜] H` and orthonormal basis `e : HilbertBasis I 𝕜 H`. -/
theorem sequences_char_frame [Nonempty (HilbertBasis I 𝕜 H)] (φ : I → H) :
    (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 φ A B) ↔
      ∃ (U : H →L[𝕜] H) (e : HilbertBasis I 𝕜 H),
        Function.Surjective U ∧ ∀ i : I, φ i = U (e i) := by
  obtain ⟨e₀⟩ := ‹Nonempty (HilbertBasis I 𝕜 H)›
  refine ⟨fun hf ↦ ?_, fun ⟨U, e, hsurj, hU⟩ ↦
    (exists_isHilbertFrame_iff_exists_surjective_op_hilbertBasis e φ).mpr ⟨U, hsurj, hU⟩⟩
  obtain ⟨U, hsurj, hU⟩ :=
    (exists_isHilbertFrame_iff_exists_surjective_op_hilbertBasis e₀ φ).mp hf
  exact ⟨U, e₀, hsurj, hU⟩

/-- **Characterization of Riesz Bases** (`sequenceschar`, part 3): under
`[Nonempty (HilbertBasis I 𝕜 H)]`, `φ` is a Riesz basis iff it is of the form `(U (e i))` for
some bounded bijective operator `U : H →L[𝕜] H` and orthonormal basis `e : HilbertBasis I 𝕜 H`. -/
theorem sequences_char_rieszBasis [Nonempty (HilbertBasis I 𝕜 H)] (φ : I → H) :
    (∃ A B : ℝ, InnerProductSpace.IsRieszBasis 𝕜 φ A B) ↔
      ∃ (U : H →L[𝕜] H) (e : HilbertBasis I 𝕜 H),
        Function.Bijective U ∧ ∀ i : I, φ i = U (e i) := by
  obtain ⟨e₀⟩ := ‹Nonempty (HilbertBasis I 𝕜 H)›
  refine ⟨fun hb ↦ ?_, fun ⟨U, e, hbij, hU⟩ ↦
    (exists_isRieszBasis_iff_exists_bijective_op_hilbertBasis e φ).mpr ⟨U, hbij, hU⟩⟩
  obtain ⟨U, hbij, hU⟩ :=
    (exists_isRieszBasis_iff_exists_bijective_op_hilbertBasis e₀ φ).mp hb
  exact ⟨U, e₀, hbij, hU⟩

/-- Every separable infinite-dimensional Hilbert space (`¬ FiniteDimensional 𝕜 H`) admits a
Hilbert basis indexed by any countably infinite index type `I`. -/
theorem nonempty_hilbertBasis_of_separable_not_finiteDimensional
    (hH : ¬ FiniteDimensional 𝕜 H) [SeparableSpace H] [Countable I] [Infinite I] :
    Nonempty (HilbertBasis I 𝕜 H) := by
  obtain ⟨w, bw, hbw⟩ := exists_hilbertBasis 𝕜 H
  have hdisc : DiscreteTopology w := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
    have hball : ({x} : Set w) = Metric.ball x 1 := by
      ext y
      simp only [Set.mem_singleton_iff, Metric.mem_ball]
      refine ⟨fun h ↦ by subst h; simp, fun hdist ↦ ?_⟩
      by_contra hyx
      have horth : Orthonormal 𝕜 bw := bw.orthonormal
      have hsq : dist y x ^ 2 = 2 := by
        have hy_eq : (y : H) = bw y := (congr_fun hbw y).symm
        have hx_eq : (x : H) = bw x := (congr_fun hbw x).symm
        rw [Subtype.dist_eq, dist_eq_norm, hy_eq, hx_eq]
        have h0 : ⟪bw y, bw x⟫_𝕜 = 0 := horth.2 hyx
        rw [norm_sub_sq (𝕜 := 𝕜) (bw y) (bw x), horth.1 y, horth.1 x, h0]
        norm_num
      have hlt : dist y x ^ 2 < 1 := by
        calc dist y x ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hdist dist_nonneg two_ne_zero
          _ = 1 := one_pow 2
      linarith
    rw [hball]
    exact Metric.isOpen_ball
  have hw_count : Countable w := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hw_inf : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hfd_span : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range bw)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range bw)
    have hcl : IsClosed (Submodule.span 𝕜 (Set.range bw) : Set H) :=
      Submodule.isClosed_of_finiteDimensional _
    have htop : Submodule.span 𝕜 (Set.range bw) = ⊤ := by
      have htc : (Submodule.span 𝕜 (Set.range bw)).topologicalClosure =
          Submodule.span 𝕜 (Set.range bw) :=
        SetLike.ext' hcl.closure_eq
      rw [← htc]
      exact bw.dense_span
    have hfd_H : FiniteDimensional 𝕜 H := by
      have hfd_top : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 H) := htop ▸ hfd_span
      exact Module.Finite.equiv Submodule.topEquiv
    exact hH hfd_H
  obtain ⟨fI, hfI⟩ := Countable.exists_injective_nat I
  obtain ⟨fw, hfw⟩ := Countable.exists_injective_nat w
  let gI : ℕ ↪ I := Infinite.natEmbedding I
  let gw : ℕ ↪ w := Infinite.natEmbedding w
  obtain ⟨σ, hσ_bij⟩ := Function.Embedding.schroeder_bernstein
    (gw.injective.comp hfI) (gI.injective.comp hfw)
  let e : I ≃ w := Equiv.ofBijective σ hσ_bij
  have hdense : ⊤ ≤ (Submodule.span 𝕜 (Set.range (bw ∘ e))).topologicalClosure := by
    rw [e.surjective.range_comp]
    exact bw.dense_span.ge
  have horth_e : Orthonormal 𝕜 (bw ∘ e) :=
    ⟨fun i ↦ bw.orthonormal.1 (e i), fun _ _ hij ↦ bw.orthonormal.2 (e.injective.ne hij)⟩
  exact ⟨HilbertBasis.mk horth_e hdense⟩

/-- Separable infinite-dimensional specialization of `sequences_char_bessel`. -/
theorem sequences_char_bessel_separable (hH : ¬ FiniteDimensional 𝕜 H) [SeparableSpace H]
    [Countable I] [Infinite I] (φ : I → H) :
    (∃ B : ℝ, InnerProductSpace.IsBesselFamily 𝕜 φ B) ↔
      ∃ (U : H →L[𝕜] H) (e : HilbertBasis I 𝕜 H), ∀ i : I, φ i = U (e i) :=
  have := nonempty_hilbertBasis_of_separable_not_finiteDimensional (I := I) hH
  sequences_char_bessel φ

/-- Separable infinite-dimensional specialization of `sequences_char_frame`. -/
theorem sequences_char_frame_separable (hH : ¬ FiniteDimensional 𝕜 H) [SeparableSpace H]
    [Countable I] [Infinite I] (φ : I → H) :
    (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 φ A B) ↔
      ∃ (U : H →L[𝕜] H) (e : HilbertBasis I 𝕜 H),
        Function.Surjective U ∧ ∀ i : I, φ i = U (e i) :=
  have := nonempty_hilbertBasis_of_separable_not_finiteDimensional (I := I) hH
  sequences_char_frame φ

/-- Separable infinite-dimensional specialization of `sequences_char_rieszBasis`. -/
theorem sequences_char_rieszBasis_separable (hH : ¬ FiniteDimensional 𝕜 H) [SeparableSpace H]
    [Countable I] [Infinite I] (φ : I → H) :
    (∃ A B : ℝ, InnerProductSpace.IsRieszBasis 𝕜 φ A B) ↔
      ∃ (U : H →L[𝕜] H) (e : HilbertBasis I 𝕜 H),
        Function.Bijective U ∧ ∀ i : I, φ i = U (e i) :=
  have := nonempty_hilbertBasis_of_separable_not_finiteDimensional (I := I) hH
  sequences_char_rieszBasis φ

/-- **Image of a Bessel Sequence under a Bounded Operator** (`sequenceschar2`, part 1): if `φ`
is `B`-Bessel and `U : H →L[𝕜] H`, then `fun i ↦ U (φ i)` is `(B * ‖U‖ ^ 2)`-Bessel. -/
theorem isBesselFamily_comp_clm {φ : I → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily 𝕜 φ B) (U : H →L[𝕜] H) :
    InnerProductSpace.IsBesselFamily 𝕜 (fun i ↦ U (φ i)) (B * ‖U‖ ^ 2) := by
  refine InnerProductSpace.isBesselFamily_iff.mpr
    ⟨mul_nonneg hv.nonneg (sq_nonneg _), fun x ↦ ?_⟩
  have hfun : (fun i ↦ ‖⟪U (φ i), x⟫_𝕜‖ ^ 2) = fun i ↦ ‖⟪φ i, U.adjoint x⟫_𝕜‖ ^ 2 :=
    funext fun i ↦ by rw [U.adjoint_inner_right]
  rw [hfun]
  refine ⟨hv.summable (U.adjoint x), ?_⟩
  calc (∑' i, ‖⟪φ i, U.adjoint x⟫_𝕜‖ ^ 2)
      ≤ B * ‖U.adjoint x‖ ^ 2 := hv.tsum_le (U.adjoint x)
    _ ≤ B * (‖U.adjoint‖ * ‖x‖) ^ 2 := by
        gcongr
        · exact hv.nonneg
        · exact U.adjoint.le_opNorm x
    _ = B * ‖U‖ ^ 2 * ‖x‖ ^ 2 := by
        rw [LinearIsometryEquiv.norm_map, mul_pow, mul_assoc]

/-- Bounded operators preserve the Bessel property (`sequenceschar2`, part 1, existential). -/
theorem exists_isBesselFamily_comp_clm {φ : I → H}
    (h : ∃ B : ℝ, InnerProductSpace.IsBesselFamily 𝕜 φ B) (U : H →L[𝕜] H) :
    ∃ B' : ℝ, InnerProductSpace.IsBesselFamily 𝕜 (fun i ↦ U (φ i)) B' :=
  let ⟨B, hv⟩ := h
  ⟨B * ‖U‖ ^ 2, isBesselFamily_comp_clm hv U⟩

/-- **Image of a Frame under a Bounded Surjective Operator** (`sequenceschar2`, part 2): bounded
surjective operators preserve frames. -/
theorem exists_isHilbertFrame_comp_clm_of_surjective {φ : I → H}
    (hf : ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 φ A B) {U : H →L[𝕜] H}
    (hsurj : Function.Surjective U) :
    ∃ A' B' : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 (fun i ↦ U (φ i)) A' B' := by
  obtain ⟨D, hD, hD_surj⟩ := (exists_isHilbertFrame_iff_exists_surjective_synthesisOp φ).mp hf
  refine (exists_isHilbertFrame_iff_exists_surjective_synthesisOp (fun i ↦ U (φ i))).mpr
    ⟨U.comp D, ?_, hsurj.comp hD_surj⟩
  rw [isVectorSynthesisOp_iff] at hD ⊢
  intro c
  have hs := (hD c).mapL U
  refine hs.congr_fun fun i ↦ ?_
  simp [map_smul]

/-- **Image of a Riesz Basis under a Bounded Bijective Operator** (`sequenceschar2`, part 3):
bounded bijective operators preserve Riesz bases. -/
theorem exists_isRieszBasis_comp_clm_of_bijective {φ : I → H}
    (hb : ∃ A B : ℝ, InnerProductSpace.IsRieszBasis 𝕜 φ A B) {U : H →L[𝕜] H}
    (hbij : Function.Bijective U) :
    ∃ A' B' : ℝ, InnerProductSpace.IsRieszBasis 𝕜 (fun i ↦ U (φ i)) A' B' := by
  obtain ⟨A, B, hR⟩ := hb
  have hR' := hR.map_continuousLinearEquiv (boundedInverseEquiv U hbij)
  simp only [boundedInverseEquiv_apply] at hR'
  exact ⟨_, _, hR'⟩

end Characterizations

/-! ### Characterization of All Dual Frames -/

section DualFrameCharacterization

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Characterization of Dual Frames** (`dualframechar`, `HasSum` form): for any Hilbert frame
`φ` (`hf : IsHilbertFrame 𝕜 φ A B`), `ψ : I → H` forms a dual frame pair with `φ` iff there
exists a Bessel family `h : I → H` such that
`HasSum (fun k ↦ ⟪φ k, hf.dualFamily i⟫_𝕜 • h k) (hf.dualFamily i + h i - ψ i)` for all `i`. -/
theorem dualframechar_iff {φ : I → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 φ A B) (ψ : I → H) :
    InnerProductSpace.IsDualFramePair 𝕜 φ ψ ↔
      ∃ (h : I → H) (Bh : ℝ), InnerProductSpace.IsBesselFamily 𝕜 h Bh ∧
        ∀ i : I, HasSum (fun k ↦ ⟪φ k, hf.dualFamily i⟫_𝕜 • h k)
          (hf.dualFamily i + h i - ψ i) := by
  refine ⟨fun hpair ↦ ?_, fun ⟨h, _, hh, hsum⟩ ↦
    isDualFramePair_of_bessel_perturbation hf hh hsum⟩
  obtain ⟨_, B', hψ⟩ := hpair.exists_isHilbertFrame_right
  refine ⟨ψ, B', hψ.isBesselFamily, fun i ↦ ?_⟩
  simpa only [add_sub_cancel_right] using hpair.hasSum (hf.dualFamily i)

/-- **Characterization of Dual Frames** (`dualframechar`, explicit `synthesisCLM` form): for any
Hilbert frame `φ` (`hf : IsHilbertFrame 𝕜 φ A B`), `ψ : I → H` forms a dual frame pair with `φ`
iff there exists a Bessel family `hh : IsBesselFamily 𝕜 h Bh` satisfying
`ψ i = hf.dualFamily i + h i - hh.synthesisCLM (hf.isBesselFamily.analysisCLM (hf.dualFamily i))`
for all `i`. -/
theorem dualframechar_synthesisCLM_iff {φ : I → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 φ A B) (ψ : I → H) :
    InnerProductSpace.IsDualFramePair 𝕜 φ ψ ↔
      ∃ (h : I → H) (Bh : ℝ) (hh : InnerProductSpace.IsBesselFamily 𝕜 h Bh),
        ∀ i : I, ψ i = hf.dualFamily i + h i -
          hh.synthesisCLM (hf.isBesselFamily.analysisCLM (hf.dualFamily i)) := by
  rw [dualframechar_iff hf]
  refine ⟨fun ⟨h, Bh, hh, hsum⟩ ↦ ⟨h, Bh, hh, fun i ↦ ?_⟩,
    fun ⟨h, Bh, hh, heq⟩ ↦ ⟨h, Bh, hh, fun i ↦ ?_⟩⟩
  · have hs : HasSum (fun k ↦ ⟪φ k, hf.dualFamily i⟫_𝕜 • h k)
        (hh.synthesisCLM (hf.isBesselFamily.analysisCLM (hf.dualFamily i))) := by
      simpa [InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
        hh.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM (hf.dualFamily i))
    have hdiff := hs.unique (hsum i)
    rw [hdiff]
    abel
  · have hs : HasSum (fun k ↦ ⟪φ k, hf.dualFamily i⟫_𝕜 • h k)
        (hh.synthesisCLM (hf.isBesselFamily.analysisCLM (hf.dualFamily i))) := by
      simpa [InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
        hh.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM (hf.dualFamily i))
    have hdiff : hf.dualFamily i + h i - ψ i =
        hh.synthesisCLM (hf.isBesselFamily.analysisCLM (hf.dualFamily i)) := by
      rw [heq i]; abel
    rwa [hdiff]

end DualFrameCharacterization

end Papers.arxiv_2303_01202
