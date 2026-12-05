module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, Peter Å emrl, "Nonexpansive
   and noncontractive mappings on the set of quantum pure states", arXiv:2305.05123,
   https://arxiv.org/abs/2305.05123, DOI: https://doi.org/10.1017/prm.2023.133. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05123.Defs
public import Papers.arxiv_2305_05123.MetricAndFiniteDim
public import Papers.arxiv_2305_05123.FiniteDimDiagonal
public import Papers.arxiv_2305_05123.PropThreeThree

/-!
# Main Results: Characterization of Nonexpansive and Noncontractive Pure-State Maps

Formalization of the main theorems of Section 1 and Section 3 of Michiya Mori and Peter Šemrl,
*"Nonexpansive and noncontractive mappings on the set of quantum pure states"*
(`arXiv:2305.05123v1`), proved under standard Lean axioms. All declarations from
`Papers.arxiv_2305_05123.PropThreeThree` (including Proposition 3.3 `\label{Phicor}`) are
re-exported.

## Main declarations

- `Papers.arxiv_2305_05123.theorem_diagAbsMap_of_cosp_to_cosp` (Theorem 1.5 `\label{Phiinfin}`),
  `Papers.arxiv_2305_05123.theorem_diagAbsMap_of_cosp_in_range_of_finiteDimensional`,
  `Papers.arxiv_2305_05123.theorem_entryAbsMap_of_cosp_in_range` (`main.tex:180`).
- `Papers.arxiv_2305_05123.isWignerSymmetry_of_surjective_nonexpansive`
  (Theorem 1.4 `\label{plasticity}`).
- `Papers.arxiv_2305_05123.isWignerSymmetry_of_surjective_noncontractive`
  (Theorem 1.3 `\label{plasticity3}`).
- `Papers.arxiv_2305_05123.nonvacuity_mainResults_euclideanSpace_three`,
  `Papers.arxiv_2305_05123.nonvacuity_mainResults_lp_nat_two` (joint non-vacuity checks).

## Source correspondence

- `main.tex` (`arXiv:2305.05123v1`): Theorem 1.5
  (`\label{Phiinfin}`, `\eqref{mmnk}`, lines 161–180, 704–706), Theorem 1.4
  (`\label{plasticity}`, lines 126–133, 708–751), and Theorem 1.3 (`\label{plasticity3}`,
  lines 115–121, 759–761).

## Formalization Notes

None.
-/

public section

open scoped ComplexConjugate InnerProductSpace ENNReal
open ContinuousLinearMap InnerProductSpace

namespace Papers.arxiv_2305_05123

/-! ### Pure-State Ray and Conjugation Helpers -/

section PureStateRayHelpers

private lemma unitaryConjPureState_trans {H K L : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (U : H ≃ₗᵢ[ℂ] K) (V : K ≃ₗᵢ[ℂ] L) (P : PureState H) :
    unitaryConjPureState V (unitaryConjPureState U P) =
      unitaryConjPureState (U.trans V) P := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  simp

private lemma unitaryConjPureState_symm_self {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : H ≃ₗᵢ[ℂ] K) (P : PureState H) :
    unitaryConjPureState U.symm (unitaryConjPureState U P) = P := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  simp

private lemma unitaryConjPureState_self_symm {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : H ≃ₗᵢ[ℂ] K) (P : PureState K) :
    unitaryConjPureState U (unitaryConjPureState U.symm P) = P := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  simp

private lemma isOrthogonal_pureStateRay_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v w : H} (hv : v ≠ 0) (hw : w ≠ 0) :
    IsOrthogonal (pureStateRay v hv) (pureStateRay w hw) ↔ ⟪v, w⟫_ℂ = 0 := by
  have hnv : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hnw : ‖((‖w‖⁻¹ : ℝ) : ℂ) • w‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  rw [pureStateRay_eq_pureStateVec _ _ hnv, pureStateRay_eq_pureStateVec _ _ hnw,
    isOrthogonal_iff, pureStateVec_mul_eq_zero_iff hnv hnw, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, mul_eq_zero, mul_eq_zero]
  have h1 : ((‖v‖ : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
  have h2 : ((‖w‖ : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
  simp [h1, h2]

private lemma unitaryConjPureState_pureStateRay {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : H ≃ₗᵢ[ℂ] K) {v : H} (hv : v ≠ 0) :
    unitaryConjPureState U (pureStateRay v hv) =
      pureStateRay (U v) (fun h ↦ hv (U.injective (h.trans (map_zero U).symm))) := by
  have hnv : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hnu : ‖((‖U v‖⁻¹ : ℝ) : ℂ) • U v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h ↦ hv (U.injective (h.trans (map_zero U).symm)))]
  rw [pureStateRay_eq_pureStateVec _ _ hnv, unitaryConjPureState_pureStateVec,
    pureStateRay_eq_pureStateVec _ _ hnu]
  refine Subtype.ext ?_
  simp [U.norm_map]

private lemma subspacePureStateEmbed_pureStateRay {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Submodule ℂ H) [CompleteSpace K]
    {v : K} (hv : v ≠ 0) :
    subspacePureStateEmbed K (pureStateRay v hv) =
      pureStateRay (v : H) (fun h ↦ hv (Subtype.ext h)) := by
  have hnv : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hnv' : ‖((‖(v : H)‖⁻¹ : ℝ) : ℂ) • (v : H)‖ = 1 := hnv
  rw [pureStateRay_eq_pureStateVec _ _ hnv, subspacePureStateEmbed_pureStateVec,
    pureStateRay_eq_pureStateVec _ _ hnv']
  rfl

private lemma diagAbsVec_finset {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (s : Finset ι) (c : ι → ℂ) :
    diagAbsVec b (∑ j ∈ s, c j • b j) = ∑ j ∈ s, (‖c j‖ : ℂ) • b j := by
  classical
  have hrepr : ∀ (d : ι → ℂ) (i : ι),
      b.repr (∑ j ∈ s, d j • b j) i = if i ∈ s then d i else 0 := fun d i ↦ by
    rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
    split_ifs with hi
    · rw [Finset.sum_eq_single i]
      · simp [b.repr_self, lp.single_apply]
      · intro j _ hji
        simp [b.repr_self, lp.single_apply, hji.symm]
      · intro hi_mem; exact (hi_mem hi).elim
    · exact Finset.sum_eq_zero fun j hj ↦ by
        have hji : i ≠ j := fun h ↦ hi (h ▸ hj)
        simp [b.repr_self, lp.single_apply, hji]
  apply b.repr.injective
  ext i
  rw [diagAbsVec_repr, hrepr, hrepr]
  split_ifs <;> simp

end PureStateRayHelpers

/-! ### Theorem 1.5 (`\label{Phiinfin}`, `\eqref{mmnk}`) and Finite-Dimensional Consequence -/

section TheoremOneFive

local instance instCompleteSpaceClosedSpanMain {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Q : ι → PureState H) :
    CompleteSpace (closedSpanPureState Q) :=
  completeSpace_closedSpanPureState Q

/-- If `3 ≤ Module.rank ℂ H`, `b : HilbertBasis ι ℂ H` is a Hilbert basis, and
`φ : PureState H → PureState H` is a nonexpansive map taking some COSP `Q` to a COSP `φ ∘ Q`, then
either `φ` is a Wigner symmetry or there exist unitary operators `U, V : H ≃ₗᵢ[ℂ] H` such that
`φ P = unitaryConjPureState V (diagAbsMap b (unitaryConjPureState U P))` for all `P : PureState H`.
-/
theorem theorem_diagAbsMap_of_cosp_to_cosp {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hrank : 3 ≤ Module.rank ℂ H)
    (b : HilbertBasis ι ℂ H) {φ : PureState H → PureState H} (hφ : IsNonexpansive φ)
    {κ : Type*} (Q : κ → PureState H) (hQ : IsCOSP Q) (hφQ : IsCOSP (φ ∘ Q)) :
    IsWignerSymmetry φ ∨
      ∃ (U V : H ≃ₗᵢ[ℂ] H), ∀ P : PureState H,
        φ P = unitaryConjPureState V (diagAbsMap b (unitaryConjPureState U P)) := by
  rcases prop_nonexpansive_cosp_image hrank hφ ((isCOSP_iff Q).mp hQ).1 hφQ with
      ⟨_, hwig⟩ | ⟨b_e, U₀, V₀, _, _, hrep⟩
  · exact Or.inl hwig
  · have hK : closedSpanPureState Q = ⊤ := closedSpanPureState_eq_top_of_isCOSP hQ
    let eK := equivOfEqTop hK
    obtain ⟨σ⟩ := nonempty_equiv_of_hilbertBasis b_e b
    let W : H ≃ₗᵢ[ℂ] H := unitaryBasisEquiv b_e b σ
    refine Or.inr ⟨(eK.symm.trans U₀).trans W, W.symm.trans V₀, fun P ↦ ?_⟩
    have hP := hrep (unitaryConjPureState eK.symm P)
    rw [subspacePureStateEmbed_unitaryConj_equivOfEqTop hK P] at hP
    rw [hP]
    have hdiag : diagAbsMap b_e (unitaryConjPureState U₀ (unitaryConjPureState eK.symm P)) =
        unitaryConjPureState W.symm
          (diagAbsMap b (unitaryConjPureState ((eK.symm.trans U₀).trans W) P)) := by
      have hcomm := diagAbsMap_unitaryConj_basisEquiv b_e b σ
        (unitaryConjPureState U₀ (unitaryConjPureState eK.symm P))
      have hW_in : unitaryConjPureState W
          (unitaryConjPureState U₀ (unitaryConjPureState eK.symm P)) =
          unitaryConjPureState ((eK.symm.trans U₀).trans W) P := by
        rw [unitaryConjPureState_trans, unitaryConjPureState_trans]
        exact congrArg (fun E ↦ unitaryConjPureState E P) (LinearIsometryEquiv.ext fun _ ↦ rfl)
      rw [hW_in] at hcomm
      have hsym := congrArg (unitaryConjPureState W.symm) hcomm
      rwa [unitaryConjPureState_symm_self] at hsym
    rw [hdiag, unitaryConjPureState_trans]

/-- Finite-dimensional range-contains-COSP variant: on a finite-dimensional complex inner
product space `H` with `3 ≤ Module.finrank ℂ H`, if `b : HilbertBasis ι ℂ H` and
`φ : PureState H → PureState H` is nonexpansive with a COSP in `Set.range φ`, then either `φ` is
a Wigner symmetry or `φ` is unitarily conjugate to `diagAbsMap b`. -/
theorem theorem_diagAbsMap_of_cosp_in_range_of_finiteDimensional {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (hrank : 3 ≤ Module.finrank ℂ H) (b : HilbertBasis ι ℂ H)
    {φ : PureState H → PureState H} (hφ : IsNonexpansive φ)
    {κ : Type*} (P : κ → PureState H) (hP : IsCOSP P) (hP_sub : Set.range P ⊆ Set.range φ) :
    IsWignerSymmetry φ ∨
      ∃ (U V : H ≃ₗᵢ[ℂ] H), ∀ Q : PureState H,
        φ Q = unitaryConjPureState V (diagAbsMap b (unitaryConjPureState U Q)) := by
  obtain ⟨Q, hQ_osp, hcomp⟩ := exists_isOSP_isCOSP_comp_of_isCOSP hφ hP hP_sub
  have hQ_cosp : IsCOSP Q :=
    isCOSP_of_isOSP_of_isCOSP_comp_of_finiteDimensional hQ_osp (hcomp.symm ▸ hP)
  have hrank' : 3 ≤ Module.rank ℂ H := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hrank
  exact theorem_diagAbsMap_of_cosp_to_cosp hrank' b hφ Q hQ_cosp (hcomp.symm ▸ hP)

/-- On `PureState (EuclideanSpace ℂ (Fin n))` with `3 ≤ n`, every nonexpansive map `φ` whose
image contains a COSP is either a Wigner symmetry or unitarily conjugate to `entryAbsMap n`. -/
theorem theorem_entryAbsMap_of_cosp_in_range {n : ℕ} (hn : 3 ≤ n)
    {φ : PureState (EuclideanSpace ℂ (Fin n)) → PureState (EuclideanSpace ℂ (Fin n))}
    (hφ : IsNonexpansive φ) {κ : Type*} (P : κ → PureState (EuclideanSpace ℂ (Fin n)))
    (hP : IsCOSP P) (hP_sub : Set.range P ⊆ Set.range φ) :
    IsWignerSymmetry φ ∨
      ∃ (U V : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)),
        ∀ Q : PureState (EuclideanSpace ℂ (Fin n)),
          φ Q = unitaryConjPureState V (entryAbsMap n (unitaryConjPureState U Q)) := by
  have hrank : 3 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    simpa using hn
  have hres := theorem_diagAbsMap_of_cosp_in_range_of_finiteDimensional hrank
    (EuclideanSpace.basisFun (Fin n) ℂ).toHilbertBasis hφ P hP hP_sub
  simpa only [← entryAbsMap_def] using hres

end TheoremOneFive

/-! ### Cube Roots, Barycentric Neighborhoods, and Non-Surjectivity of `diagAbsMap` -/

section TheoremOneFourHelpers

private noncomputable def cubeRoot₁ : ℂ := 1
private noncomputable def cubeRoot₂ : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
private noncomputable def cubeRoot₃ : ℂ := ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩

private lemma norm_cubeRoot₁ : ‖cubeRoot₁‖ = 1 := by simp [cubeRoot₁]

private lemma norm_cubeRoot₂ : ‖cubeRoot₂‖ = 1 := by
  have hsq : ‖cubeRoot₂‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [cubeRoot₂]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg cubeRoot₂]

private lemma norm_cubeRoot₃ : ‖cubeRoot₃‖ = 1 := by
  have hsq : ‖cubeRoot₃‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [cubeRoot₃]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg cubeRoot₃]

private def det2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private def triArea (w₁ w₂ w₃ : ℂ) : ℝ := det2 w₁ w₂ + det2 w₂ w₃ + det2 w₃ w₁

private def baryNum₁ (w₂ w₃ z : ℂ) : ℝ := det2 (w₂ - z) (w₃ - z)

private lemma baryNum_sum (w₁ w₂ w₃ z : ℂ) :
    baryNum₁ w₂ w₃ z + baryNum₁ w₃ w₁ z + baryNum₁ w₁ w₂ z = triArea w₁ w₂ w₃ := by
  simp only [baryNum₁, triArea, det2, Complex.sub_re, Complex.sub_im]
  ring

private lemma baryNum_linear (w₁ w₂ w₃ z : ℂ) :
    (baryNum₁ w₂ w₃ z : ℂ) * w₁ + (baryNum₁ w₃ w₁ z : ℂ) * w₂ +
      (baryNum₁ w₁ w₂ z : ℂ) * w₃ = (triArea w₁ w₂ w₃ : ℂ) * z := by
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, baryNum₁, triArea, det2, Complex.sub_re,
      Complex.sub_im] <;> ring

private lemma continuous_det2 : Continuous (fun p : ℂ × ℂ ↦ det2 p.1 p.2) :=
  ((Complex.continuous_re.comp continuous_fst).mul
    (Complex.continuous_im.comp continuous_snd)).sub
    ((Complex.continuous_im.comp continuous_fst).mul
      (Complex.continuous_re.comp continuous_snd))

private lemma barycentric_open_nbhd :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w₁ w₂ w₃ z : ℂ),
      ‖w₁ - cubeRoot₁‖ < δ → ‖w₂ - cubeRoot₂‖ < δ → ‖w₃ - cubeRoot₃‖ < δ → ‖z‖ < δ →
      ∃ a₁ a₂ a₃ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ a₁ + a₂ + a₃ = 1 ∧
        (a₁ : ℂ) * w₁ + (a₂ : ℂ) * w₂ + (a₃ : ℂ) * w₃ = z := by
  let p₀ : (ℂ × ℂ) × (ℂ × ℂ) := ((cubeRoot₁, cubeRoot₂), (cubeRoot₃, 0))
  let f₀ : (ℂ × ℂ) × (ℂ × ℂ) → ℝ := fun p ↦ triArea p.1.1 p.1.2 p.2.1
  let f₁ : (ℂ × ℂ) × (ℂ × ℂ) → ℝ := fun p ↦ baryNum₁ p.1.2 p.2.1 p.2.2
  let f₂ : (ℂ × ℂ) × (ℂ × ℂ) → ℝ := fun p ↦ baryNum₁ p.2.1 p.1.1 p.2.2
  let f₃ : (ℂ × ℂ) × (ℂ × ℂ) → ℝ := fun p ↦ baryNum₁ p.1.1 p.1.2 p.2.2
  have hc₀ : Continuous f₀ :=
    ((continuous_det2.comp (continuous_fst.fst.prodMk continuous_fst.snd)).add
      (continuous_det2.comp (continuous_fst.snd.prodMk continuous_snd.fst))).add
      (continuous_det2.comp (continuous_snd.fst.prodMk continuous_fst.fst))
  have hc₁ : Continuous f₁ :=
    continuous_det2.comp
      ((continuous_fst.snd.sub continuous_snd.snd).prodMk
        (continuous_snd.fst.sub continuous_snd.snd))
  have hc₂ : Continuous f₂ :=
    continuous_det2.comp
      ((continuous_snd.fst.sub continuous_snd.snd).prodMk
        (continuous_fst.fst.sub continuous_snd.snd))
  have hc₃ : Continuous f₃ :=
    continuous_det2.comp
      ((continuous_fst.fst.sub continuous_snd.snd).prodMk
        (continuous_fst.snd.sub continuous_snd.snd))
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpos₀ : 0 < f₀ p₀ := by
    change det2 cubeRoot₁ cubeRoot₂ + det2 cubeRoot₂ cubeRoot₃ + det2 cubeRoot₃ cubeRoot₁ > 0
    simp only [det2, cubeRoot₁, cubeRoot₂, cubeRoot₃, Complex.one_re, Complex.one_im]
    linarith
  have hpos₁ : 0 < f₁ p₀ := by
    change det2 (cubeRoot₂ - 0) (cubeRoot₃ - 0) > 0
    simp only [sub_zero, det2, cubeRoot₂, cubeRoot₃]
    linarith
  have hpos₂ : 0 < f₂ p₀ := by
    change det2 (cubeRoot₃ - 0) (cubeRoot₁ - 0) > 0
    simp only [sub_zero, det2, cubeRoot₃, cubeRoot₁, Complex.one_re, Complex.one_im]
    linarith
  have hpos₃ : 0 < f₃ p₀ := by
    change det2 (cubeRoot₁ - 0) (cubeRoot₂ - 0) > 0
    simp only [sub_zero, det2, cubeRoot₁, cubeRoot₂, Complex.one_re, Complex.one_im]
    linarith
  have hmem : {p | 0 < f₀ p ∧ 0 < f₁ p ∧ 0 < f₂ p ∧ 0 < f₃ p} ∈ nhds p₀ := by
    have hm₀ : {p | 0 < f₀ p} ∈ nhds p₀ :=
      hc₀.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos₀)
    have hm₁ : {p | 0 < f₁ p} ∈ nhds p₀ :=
      hc₁.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos₁)
    have hm₂ : {p | 0 < f₂ p} ∈ nhds p₀ :=
      hc₂.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos₂)
    have hm₃ : {p | 0 < f₃ p} ∈ nhds p₀ :=
      hc₃.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos₃)
    exact Filter.inter_mem hm₀ (Filter.inter_mem hm₁ (Filter.inter_mem hm₂ hm₃))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨δ, hδ, fun w₁ w₂ w₃ z h₁ h₂ h₃ hz ↦ ?_⟩
  have hdist : dist ((w₁, w₂), (w₃, z)) p₀ < δ := by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    exact max_lt
      (max_lt (by simpa [p₀, dist_eq_norm] using h₁) (by simpa [p₀, dist_eq_norm] using h₂))
      (max_lt (by simpa [p₀, dist_eq_norm] using h₃) (by simpa [p₀, dist_eq_norm] using hz))
  obtain ⟨hΔ, hn₁, hn₂, hn₃⟩ := hball hdist
  change 0 < triArea w₁ w₂ w₃ at hΔ
  change 0 < baryNum₁ w₂ w₃ z at hn₁
  change 0 < baryNum₁ w₃ w₁ z at hn₂
  change 0 < baryNum₁ w₁ w₂ z at hn₃
  refine ⟨baryNum₁ w₂ w₃ z / triArea w₁ w₂ w₃, baryNum₁ w₃ w₁ z / triArea w₁ w₂ w₃,
    baryNum₁ w₁ w₂ z / triArea w₁ w₂ w₃, div_pos hn₁ hΔ, div_pos hn₂ hΔ, div_pos hn₃ hΔ, ?_, ?_⟩
  · have hs := baryNum_sum w₁ w₂ w₃ z
    field_simp [hΔ.ne']
    exact hs
  · have hlin := baryNum_linear w₁ w₂ w₃ z
    have hΔc : (triArea w₁ w₂ w₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    push_cast
    calc ((baryNum₁ w₂ w₃ z : ℂ) / (triArea w₁ w₂ w₃ : ℂ)) * w₁ +
          ((baryNum₁ w₃ w₁ z : ℂ) / (triArea w₁ w₂ w₃ : ℂ)) * w₂ +
          ((baryNum₁ w₁ w₂ z : ℂ) / (triArea w₁ w₂ w₃ : ℂ)) * w₃
        = ((baryNum₁ w₂ w₃ z : ℂ) * w₁ + (baryNum₁ w₃ w₁ z : ℂ) * w₂ +
            (baryNum₁ w₁ w₂ z : ℂ) * w₃) / (triArea w₁ w₂ w₃ : ℂ) := by ring
      _ = ((triArea w₁ w₂ w₃ : ℂ) * z) / (triArea w₁ w₂ w₃ : ℂ) := by rw [hlin]
      _ = z := mul_div_cancel_left₀ z hΔc

private lemma non_surjective_of_diagAbs_on_subspace {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hrank : 3 ≤ Module.rank ℂ H)
    {φ : PureState H → PureState H} (hφ : IsNonexpansive φ) (hsurj : Function.Surjective φ)
    (K : Submodule ℂ H) [CompleteSpace K] (b_e : HilbertBasis ι ℂ H)
    (U : K ≃ₗᵢ[ℂ] H) (V : H ≃ₗᵢ[ℂ] H)
    (hrep : ∀ P : PureState K, φ (subspacePureStateEmbed K P) =
      unitaryConjPureState V (diagAbsMap b_e (unitaryConjPureState U P))) :
    False := by
  classical
  let ψ : PureState H → PureState H := unitaryConjPureState V.symm ∘ φ
  have hψ_ne : IsNonexpansive ψ :=
    (Isometry.isNonexpansive (isometry_unitaryConjPureState V.symm)).comp hφ
  have hψ_surj : Function.Surjective ψ :=
    ((isWignerSymmetry_unitaryConjPureState V.symm).bijective.surjective).comp hsurj
  have hψ_rep : ∀ P : PureState K,
      ψ (subspacePureStateEmbed K P) = diagAbsMap b_e (unitaryConjPureState U P) := fun P ↦ by
    change unitaryConjPureState V.symm (φ (subspacePureStateEmbed K P)) = _
    rw [hrep P, unitaryConjPureState_symm_self]
  obtain ⟨α₁, α₂, α₃, h12, h13, h23⟩ := three_distinct_of_hilbertBasis hrank b_e
  obtain ⟨δ, hδ, hbary⟩ := barycentric_open_nbhd
  let x₀_raw : H := cubeRoot₁ • b_e α₁ + cubeRoot₂ • b_e α₂ + cubeRoot₃ • b_e α₃
  have hx₀_raw_norm : ‖x₀_raw‖ = Real.sqrt 3 := by
    have horth12 : ⟪cubeRoot₁ • b_e α₁, cubeRoot₂ • b_e α₂⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, b_e.orthonormal.2 h12, mul_zero, mul_zero]
    have horth123 : ⟪cubeRoot₁ • b_e α₁ + cubeRoot₂ • b_e α₂, cubeRoot₃ • b_e α₃⟫_ℂ = 0 := by
      rw [inner_add_left, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        b_e.orthonormal.2 h13, b_e.orthonormal.2 h23]
      simp
    have hsq : ‖x₀_raw‖ ^ 2 = 3 := by
      dsimp only [x₀_raw]
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth123,
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth12,
        norm_smul, norm_smul, norm_smul, norm_cubeRoot₁, norm_cubeRoot₂, norm_cubeRoot₃,
        b_e.orthonormal.1 α₁, b_e.orthonormal.1 α₂, b_e.orthonormal.1 α₃]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg x₀_raw), hsq]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let x₀ : H := ((1 / Real.sqrt 3 : ℝ) : ℂ) • x₀_raw
  have hx₀_norm : ‖x₀‖ = 1 := by
    dsimp only [x₀]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hx₀_raw_norm,
      one_div, inv_mul_cancel₀ hsqrt3_pos.ne']
  let P₀ : PureState H := pureStateVec x₀ hx₀_norm
  let η : ℝ := min (1 / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_delta : 2 * η ≤ δ := by have := min_le_right (1 / 2 : ℝ) (δ / 2); linarith
  let f : ι → H := fun i ↦ (U.symm (b_e i) : H)
  have hf_norm : ∀ i : ι, ‖f i‖ = 1 := fun i ↦ by
    change ‖U.symm (b_e i)‖ = 1
    rw [U.symm.norm_map, b_e.orthonormal.1 i]
  have hball_orth : ∀ {R : PureState H} {r : H} (hr : ‖r‖ = 1),
      R = pureStateVec r hr → dist (ψ R) P₀ < η → ∀ γ : ι, ⟪f γ, r⟫_ℂ = 0 := by
    intro R r hr hRr hdist
    rcases exists_pureStateVec (ψ R) with ⟨y₀, hy₀, hy₀_eq⟩
    have hy₀_dist : Real.sqrt (1 - ‖⟪x₀, y₀⟫_ℂ‖ ^ 2) < η := by
      simpa [P₀, hy₀_eq, dist_pureStateVec, norm_inner_symm] using hdist
    have hsq_lt : 1 - ‖⟪x₀, y₀⟫_ℂ‖ ^ 2 < η ^ 2 := by
      have h1 : 0 ≤ 1 - ‖⟪x₀, y₀⟫_ℂ‖ ^ 2 := by
        have hcs := norm_inner_le_norm (𝕜 := ℂ) x₀ y₀
        rw [hx₀_norm, hy₀, mul_one] at hcs
        nlinarith [norm_nonneg ⟪x₀, y₀⟫_ℂ]
      calc 1 - ‖⟪x₀, y₀⟫_ℂ‖ ^ 2 = (Real.sqrt (1 - ‖⟪x₀, y₀⟫_ℂ‖ ^ 2)) ^ 2 :=
            (Real.sq_sqrt h1).symm
        _ < η ^ 2 := pow_lt_pow_left₀ hy₀_dist (Real.sqrt_nonneg _) (by norm_num)
    have hα_gt : 3 / 4 < ‖⟪x₀, y₀⟫_ℂ‖ ^ 2 := by nlinarith
    have hα_ne : ⟪x₀, y₀⟫_ℂ ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow (by norm_num)] at hα_gt
      norm_num at hα_gt
    let w : H := ((Real.sqrt 3 : ℂ) / ⟪x₀, y₀⟫_ℂ) • y₀
    have hw_ne : w ≠ 0 := by
      refine smul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt3_pos.ne') hα_ne) ?_
      intro h0; rw [h0, norm_zero] at hy₀; exact zero_ne_one hy₀
    have hP'_ray : ψ R = pureStateRay w hw_ne := by
      rw [hy₀_eq, ← pureStateRay_of_norm_eq_one hy₀]
      exact (pureStateRay_smul
        (div_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt3_pos.ne') hα_ne) _).symm
    have hw_sub_norm : ‖w - x₀_raw‖ < δ := by
      have hx₀_raw_eq : x₀_raw = (Real.sqrt 3 : ℂ) • x₀ := by
        dsimp only [x₀]
        rw [smul_smul, ← Complex.ofReal_mul, one_div, mul_inv_cancel₀ hsqrt3_pos.ne',
          Complex.ofReal_one, one_smul]
      have hinner_xw : ⟪x₀_raw, w⟫_ℂ = 3 := by
        rw [hx₀_raw_eq]
        dsimp only [w]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        calc (Real.sqrt 3 : ℂ) * (((Real.sqrt 3 : ℂ) / ⟪x₀, y₀⟫_ℂ) * ⟪x₀, y₀⟫_ℂ)
            = (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) := by rw [div_mul_cancel₀ _ hα_ne]
          _ = (((Real.sqrt 3) * Real.sqrt 3 : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
          _ = 3 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
      have hnorm_w_sq : ‖w‖ ^ 2 = 3 / ‖⟪x₀, y₀⟫_ℂ‖ ^ 2 := by
        dsimp only [w]
        rw [norm_smul, hy₀, mul_one, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hsqrt3_pos.le, div_pow, Real.sq_sqrt (by norm_num)]
      have hsq_diff : ‖w - x₀_raw‖ ^ 2 = 3 * (1 - ‖⟪x₀, y₀⟫_ℂ‖ ^ 2) / ‖⟪x₀, y₀⟫_ℂ‖ ^ 2 := by
        have hre : (⟪w, x₀_raw⟫_ℂ).re = 3 := by
          rw [← inner_conj_symm w x₀_raw, hinner_xw]
          norm_num
        rw [norm_sub_sq (𝕜 := ℂ) w x₀_raw, hnorm_w_sq, hx₀_raw_norm, Real.sq_sqrt (by norm_num),
          RCLike.re_to_complex, hre]
        field_simp
        ring
      have hdiff_lt : ‖w - x₀_raw‖ ^ 2 < (2 * η) ^ 2 := by
        rw [hsq_diff]
        have hnum : 3 * (1 - ‖⟪x₀, y₀⟫_ℂ‖ ^ 2) < 3 * η ^ 2 := by linarith
        have hden : 3 / 4 < ‖⟪x₀, y₀⟫_ℂ‖ ^ 2 := hα_gt
        calc 3 * (1 - ‖⟪x₀, y₀⟫_ℂ‖ ^ 2) / ‖⟪x₀, y₀⟫_ℂ‖ ^ 2
            < (3 * η ^ 2) / (3 / 4) := by
              rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
              nlinarith
          _ = (2 * η) ^ 2 := by ring
      have h2η_lt : ‖w - x₀_raw‖ < 2 * η := by
        nlinarith [norm_nonneg (w - x₀_raw), hη_pos]
      exact h2η_lt.trans_le hη_delta
    have hbe_self : ∀ i : ι, ⟪b_e i, b_e i⟫_ℂ = 1 := fun i ↦ by
      rw [inner_self_eq_norm_sq_to_K, b_e.orthonormal.1 i, RCLike.ofReal_one, one_pow]
    let c'₁ : ℂ := ⟪b_e α₁, w⟫_ℂ
    let c'₂ : ℂ := ⟪b_e α₂, w⟫_ℂ
    let c'₃ : ℂ := ⟪b_e α₃, w⟫_ℂ
    let v : H := w - (c'₁ • b_e α₁ + c'₂ • b_e α₂ + c'₃ • b_e α₃)
    have hc₁_eq : ⟪b_e α₁, x₀_raw⟫_ℂ = cubeRoot₁ := by
      simp only [x₀_raw, inner_add_right, inner_smul_right, hbe_self,
        b_e.orthonormal.2 h12, b_e.orthonormal.2 h13, mul_one, mul_zero, add_zero]
    have hc₂_eq : ⟪b_e α₂, x₀_raw⟫_ℂ = cubeRoot₂ := by
      simp only [x₀_raw, inner_add_right, inner_smul_right, hbe_self,
        b_e.orthonormal.2 h12.symm, b_e.orthonormal.2 h23, mul_one, mul_zero, add_zero, zero_add]
    have hc₃_eq : ⟪b_e α₃, x₀_raw⟫_ℂ = cubeRoot₃ := by
      simp only [x₀_raw, inner_add_right, inner_smul_right, hbe_self,
        b_e.orthonormal.2 h13.symm, b_e.orthonormal.2 h23.symm, mul_one, mul_zero, zero_add]
    have hc'₁ : ‖c'₁ - cubeRoot₁‖ < δ := by
      have heq : c'₁ - cubeRoot₁ = ⟪b_e α₁, w - x₀_raw⟫_ℂ := by
        rw [inner_sub_right, hc₁_eq]
      rw [heq]
      exact (norm_inner_le_norm (𝕜 := ℂ) (b_e α₁) (w - x₀_raw)).trans_lt
        (by simpa [b_e.orthonormal.1 α₁] using hw_sub_norm)
    have hc'₂ : ‖c'₂ - cubeRoot₂‖ < δ := by
      have heq : c'₂ - cubeRoot₂ = ⟪b_e α₂, w - x₀_raw⟫_ℂ := by
        rw [inner_sub_right, hc₂_eq]
      rw [heq]
      exact (norm_inner_le_norm (𝕜 := ℂ) (b_e α₂) (w - x₀_raw)).trans_lt
        (by simpa [b_e.orthonormal.1 α₂] using hw_sub_norm)
    have hc'₃ : ‖c'₃ - cubeRoot₃‖ < δ := by
      have heq : c'₃ - cubeRoot₃ = ⟪b_e α₃, w - x₀_raw⟫_ℂ := by
        rw [inner_sub_right, hc₃_eq]
      rw [heq]
      exact (norm_inner_le_norm (𝕜 := ℂ) (b_e α₃) (w - x₀_raw)).trans_lt
        (by simpa [b_e.orthonormal.1 α₃] using hw_sub_norm)
    have hv₁ : ⟪b_e α₁, v⟫_ℂ = 0 := by
      simp only [v, c'₁, inner_sub_right, inner_add_right, inner_smul_right, hbe_self,
        b_e.orthonormal.2 h12, b_e.orthonormal.2 h13, mul_one, mul_zero, add_zero, sub_self]
    have hv₂ : ⟪b_e α₂, v⟫_ℂ = 0 := by
      simp only [v, c'₂, inner_sub_right, inner_add_right, inner_smul_right, hbe_self,
        b_e.orthonormal.2 h12.symm, b_e.orthonormal.2 h23, mul_one, mul_zero, add_zero, zero_add,
        sub_self]
    have hv₃ : ⟪b_e α₃, v⟫_ℂ = 0 := by
      simp only [v, c'₃, inner_sub_right, inner_add_right, inner_smul_right, hbe_self,
        b_e.orthonormal.2 h13.symm, b_e.orthonormal.2 h23.symm, mul_one, mul_zero, zero_add,
        sub_self]
    have hv_norm : ‖v‖ < δ := by
      let d : H := (c'₁ - cubeRoot₁) • b_e α₁ + (c'₂ - cubeRoot₂) • b_e α₂ +
        (c'₃ - cubeRoot₃) • b_e α₃
      have hd_eq : w - x₀_raw = d + v := by
        dsimp only [d, v, x₀_raw]
        simp only [sub_smul]
        abel
      have hdv : ⟪d, v⟫_ℂ = 0 := by
        dsimp only [d]
        rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
          hv₁, hv₂, hv₃]
        simp
      have hsq : ‖w - x₀_raw‖ ^ 2 = ‖d‖ ^ 2 + ‖v‖ ^ 2 := by
        rw [hd_eq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hdv, ← sq, ← sq]
      have hle : ‖v‖ ≤ ‖w - x₀_raw‖ := by
        nlinarith [sq_nonneg ‖d‖, norm_nonneg v, norm_nonneg (w - x₀_raw)]
      exact hle.trans_lt hw_sub_norm
    obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, _, ha_zero⟩ :=
      hbary c'₁ c'₂ c'₃ 0 hc'₁ hc'₂ hc'₃ (by simpa using hδ)
    let e₃_pos : H := (a₁ : ℂ) • b_e α₁ + (a₂ : ℂ) • b_e α₂ + (a₃ : ℂ) • b_e α₃
    have he₃_ne : e₃_pos ≠ 0 := by
      intro h0
      have h1 : ⟪b_e α₁, e₃_pos⟫_ℂ = 0 := by rw [h0, inner_zero_right]
      have h2 : ⟪b_e α₁, e₃_pos⟫_ℂ = (a₁ : ℂ) := by
        simp only [e₃_pos, inner_add_right, inner_smul_right, hbe_self,
          b_e.orthonormal.2 h12, b_e.orthonormal.2 h13, mul_one, mul_zero, add_zero]
      rw [h2] at h1
      exact ha₁.ne' (Complex.ofReal_eq_zero.mp h1)
    have hE₃_orth : IsOrthogonal (pureStateRay e₃_pos he₃_ne) (pureStateRay w hw_ne) := by
      rw [isOrthogonal_pureStateRay_iff, inner_eq_zero_symm]
      have hw_eq : w = c'₁ • b_e α₁ + c'₂ • b_e α₂ + c'₃ • b_e α₃ + v := by
        dsimp only [v]; abel
      rw [hw_eq]
      have hv_e : ⟪v, e₃_pos⟫_ℂ = 0 := by
        dsimp only [e₃_pos]
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
          inner_eq_zero_symm.mp hv₁, inner_eq_zero_symm.mp hv₂, inner_eq_zero_symm.mp hv₃]
        simp
      have hmain : ⟪c'₁ • b_e α₁ + c'₂ • b_e α₂ + c'₃ • b_e α₃, e₃_pos⟫_ℂ =
          conj ((a₁ : ℂ) * c'₁ + (a₂ : ℂ) * c'₂ + (a₃ : ℂ) * c'₃) := by
        simp only [e₃_pos, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          hbe_self, b_e.orthonormal.2 h12, b_e.orthonormal.2 h13, b_e.orthonormal.2 h23,
          b_e.orthonormal.2 h12.symm, b_e.orthonormal.2 h13.symm, b_e.orthonormal.2 h23.symm,
          mul_one, mul_zero, add_zero, zero_add, map_add, map_mul, Complex.conj_ofReal]
      rw [inner_add_left, hv_e, add_zero, hmain, ha_zero, map_zero]
    have hF₃_orth : ∀ (θ₁ θ₂ θ₃ : ℝ), (θ₁ = 1 ∨ θ₁ = -1) → (θ₂ = 1 ∨ θ₂ = -1) →
        (θ₃ = 1 ∨ θ₃ = -1) →
        ((θ₁ * a₁ : ℝ) : ℂ) * ⟪r, f α₁⟫_ℂ + ((θ₂ * a₂ : ℝ) : ℂ) * ⟪r, f α₂⟫_ℂ +
          ((θ₃ * a₃ : ℝ) : ℂ) * ⟪r, f α₃⟫_ℂ = 0 := fun θ₁ θ₂ θ₃ hθ₁ hθ₂ hθ₃ ↦ by
      let bK : K := ((θ₁ * a₁ : ℝ) : ℂ) • U.symm (b_e α₁) +
        ((θ₂ * a₂ : ℝ) : ℂ) • U.symm (b_e α₂) + ((θ₃ * a₃ : ℝ) : ℂ) • U.symm (b_e α₃)
      have hbK_U : U bK = ((θ₁ * a₁ : ℝ) : ℂ) • b_e α₁ + ((θ₂ * a₂ : ℝ) : ℂ) • b_e α₂ +
          ((θ₃ * a₃ : ℝ) : ℂ) • b_e α₃ := by
        simp [bK]
      have hθ₁_ne : θ₁ ≠ 0 := by rcases hθ₁ with rfl | rfl <;> norm_num
      have hbK_ne : bK ≠ 0 := fun h0 ↦ by
        have h1 : ⟪b_e α₁, U bK⟫_ℂ = 0 := by rw [h0, map_zero, inner_zero_right]
        have h2 : ⟪b_e α₁, U bK⟫_ℂ = ((θ₁ * a₁ : ℝ) : ℂ) := by
          rw [hbK_U]
          simp only [inner_add_right, inner_smul_right, hbe_self, b_e.orthonormal.2 h12,
            b_e.orthonormal.2 h13, mul_one, mul_zero, add_zero]
        rw [h2] at h1
        exact mul_ne_zero hθ₁_ne ha₁.ne' (Complex.ofReal_eq_zero.mp h1)
      let F : PureState H := subspacePureStateEmbed K (pureStateRay bK hbK_ne)
      have hψF : ψ F = pureStateRay e₃_pos he₃_ne := by
        dsimp only [F]
        rw [hψ_rep, unitaryConjPureState_pureStateRay, diagAbsMap_pureStateRay]
        refine Subtype.ext ?_
        have hdiag_eq : diagAbsVec b_e (U bK) = e₃_pos := by
          let s3 : Finset ι := {α₁, α₂, α₃}
          let coeff : ι → ℂ := fun i ↦ if i = α₁ then ((θ₁ * a₁ : ℝ) : ℂ)
            else if i = α₂ then ((θ₂ * a₂ : ℝ) : ℂ) else ((θ₃ * a₃ : ℝ) : ℂ)
          have hsum_in : U bK = ∑ j ∈ s3, coeff j • b_e j := by
            rw [hbK_U]
            dsimp only [s3]
            rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
              Finset.sum_singleton]
            simp [coeff, h12.symm, h13.symm, h23.symm, add_assoc]
          have hsum_out : e₃_pos = ∑ j ∈ s3, (‖coeff j‖ : ℂ) • b_e j := by
            dsimp only [s3, e₃_pos]
            rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
              Finset.sum_singleton]
            have hn1 : ‖coeff α₁‖ = a₁ := by
              simp only [coeff, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              rcases hθ₁ with rfl | rfl <;> simp [abs_of_pos ha₁]
            have hn2 : ‖coeff α₂‖ = a₂ := by
              simp only [coeff, h12.symm, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              rcases hθ₂ with rfl | rfl <;> simp [abs_of_pos ha₂]
            have hn3 : ‖coeff α₃‖ = a₃ := by
              simp only [coeff, h13.symm, h23.symm, ↓reduceIte, Complex.norm_real,
                Real.norm_eq_abs, abs_mul]
              rcases hθ₃ with rfl | rfl <;> simp [abs_of_pos ha₃]
            rw [hn1, hn2, hn3, add_assoc]
          rw [hsum_in, diagAbsVec_finset, ← hsum_out]
        simp [hdiag_eq]
      have hdist1 : ‖(ψ F : H →L[ℂ] H) - (ψ R : H →L[ℂ] H)‖ = 1 :=
        (isOrthogonal_iff_norm_sub_eq_one _ _).mp (by rwa [hψF, hP'_ray])
      have hle := (isNonexpansive_pureState_iff ψ).mp hψ_ne F R
      rw [hdist1] at hle
      have hFR : IsOrthogonal F R :=
        (isOrthogonal_iff_norm_sub_eq_one _ _).mpr (le_antisymm (F.2.norm_sub_le_one R.2) hle)
      dsimp only [F] at hFR
      rw [subspacePureStateEmbed_pureStateRay, hRr, ← pureStateRay_of_norm_eq_one hr,
        isOrthogonal_pureStateRay_iff, inner_eq_zero_symm] at hFR
      simpa only [bK, Submodule.coe_add, Submodule.coe_smul, inner_add_right, inner_smul_right,
        f] using hFR
    have hα₁_zero : ⟪r, f α₁⟫_ℂ = 0 := by
      have hp := hF₃_orth 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      have hm := hF₃_orth (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      have hsub := congrArg₂ (· - ·) hp hm
      simp only [sub_self, one_mul, neg_mul, Complex.ofReal_neg] at hsub
      have hmul : (2 : ℂ) * (a₁ : ℂ) * ⟪r, f α₁⟫_ℂ = 0 := by linear_combination hsub
      exact (mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha₁.ne'))
    have hα₂_zero : ⟪r, f α₂⟫_ℂ = 0 := by
      have hp := hF₃_orth 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      have hm := hF₃_orth 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
      have hsub := congrArg₂ (· - ·) hp hm
      simp only [sub_self, one_mul, neg_mul, Complex.ofReal_neg] at hsub
      have hmul : (2 : ℂ) * (a₂ : ℂ) * ⟪r, f α₂⟫_ℂ = 0 := by linear_combination hsub
      exact (mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha₂.ne'))
    have hα₃_zero : ⟪r, f α₃⟫_ℂ = 0 := by
      have hp := hF₃_orth 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      have hm := hF₃_orth 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      have hsub := congrArg₂ (· - ·) hp hm
      simp only [sub_self, one_mul, neg_mul, Complex.ofReal_neg] at hsub
      have hmul : (2 : ℂ) * (a₃ : ℂ) * ⟪r, f α₃⟫_ℂ = 0 := by linear_combination hsub
      exact (mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha₃.ne'))
    have hr_orth : ∀ γ : ι, ⟪r, f γ⟫_ℂ = 0 := fun γ ↦ by
      by_cases hγ1 : γ = α₁
      · subst hγ1; exact hα₁_zero
      by_cases hγ2 : γ = α₂
      · subst hγ2; exact hα₂_zero
      by_cases hγ3 : γ = α₃
      · subst hγ3; exact hα₃_zero
      let zγ : ℂ := -((1 / 2 : ℝ) : ℂ) * ⟪b_e γ, v⟫_ℂ
      have hzγ_norm : ‖zγ‖ < δ := by
        have hle1 : ‖⟪b_e γ, v⟫_ℂ‖ ≤ ‖v‖ := by
          simpa [b_e.orthonormal.1 γ] using norm_inner_le_norm (𝕜 := ℂ) (b_e γ) v
        have hnorm_z : ‖zγ‖ = (1 / 2 : ℝ) * ‖⟪b_e γ, v⟫_ℂ‖ := by
          dsimp only [zγ]
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        linarith
      obtain ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, _, hb_eq⟩ :=
        hbary c'₁ c'₂ c'₃ zγ hc'₁ hc'₂ hc'₃ hzγ_norm
      let e₄_pos : H := (b₁ : ℂ) • b_e α₁ + (b₂ : ℂ) • b_e α₂ + (b₃ : ℂ) • b_e α₃ +
        ((1 / 2 : ℝ) : ℂ) • b_e γ
      have he₄_ne : e₄_pos ≠ 0 := fun h0 ↦ by
        have h1 : ⟪b_e α₁, e₄_pos⟫_ℂ = 0 := by rw [h0, inner_zero_right]
        have h2 : ⟪b_e α₁, e₄_pos⟫_ℂ = (b₁ : ℂ) := by
          simp only [e₄_pos, inner_add_right, inner_smul_right, hbe_self, b_e.orthonormal.2 h12,
            b_e.orthonormal.2 h13, b_e.orthonormal.2 (Ne.symm hγ1), mul_one, mul_zero, add_zero]
        rw [h2] at h1
        exact hb₁.ne' (Complex.ofReal_eq_zero.mp h1)
      have hE₄_orth : IsOrthogonal (pureStateRay e₄_pos he₄_ne) (pureStateRay w hw_ne) := by
        rw [isOrthogonal_pureStateRay_iff, inner_eq_zero_symm]
        have hw_eq : w = c'₁ • b_e α₁ + c'₂ • b_e α₂ + c'₃ • b_e α₃ + v := by
          dsimp only [v]; abel
        rw [hw_eq]
        have hv_e : ⟪v, e₄_pos⟫_ℂ = ((1 / 2 : ℝ) : ℂ) * ⟪v, b_e γ⟫_ℂ := by
          dsimp only [e₄_pos]
          rw [inner_add_right, inner_add_right, inner_add_right, inner_smul_right,
            inner_smul_right, inner_smul_right, inner_smul_right,
            inner_eq_zero_symm.mp hv₁, inner_eq_zero_symm.mp hv₂, inner_eq_zero_symm.mp hv₃]
          simp
        have hmain : ⟪c'₁ • b_e α₁ + c'₂ • b_e α₂ + c'₃ • b_e α₃, e₄_pos⟫_ℂ =
            conj ((b₁ : ℂ) * c'₁ + (b₂ : ℂ) * c'₂ + (b₃ : ℂ) * c'₃) := by
          simp only [e₄_pos, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            hbe_self, b_e.orthonormal.2 h12, b_e.orthonormal.2 h13, b_e.orthonormal.2 h23,
            b_e.orthonormal.2 h12.symm, b_e.orthonormal.2 h13.symm, b_e.orthonormal.2 h23.symm,
            b_e.orthonormal.2 (Ne.symm hγ1), b_e.orthonormal.2 (Ne.symm hγ2),
            b_e.orthonormal.2 (Ne.symm hγ3),
            mul_one, mul_zero, add_zero, zero_add, map_add, map_mul, Complex.conj_ofReal]
        rw [inner_add_left, hmain, hv_e, hb_eq]
        dsimp only [zγ]
        rw [map_mul, map_neg, Complex.conj_ofReal, ← inner_conj_symm v (b_e γ)]
        ring
      let bK₄ : K := (b₁ : ℂ) • U.symm (b_e α₁) + (b₂ : ℂ) • U.symm (b_e α₂) +
        (b₃ : ℂ) • U.symm (b_e α₃) + ((1 / 2 : ℝ) : ℂ) • U.symm (b_e γ)
      have hbK₄_U : U bK₄ = e₄_pos := by
        simp only [bK₄, e₄_pos, map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]
      have hbK₄_ne : bK₄ ≠ 0 := fun h0 ↦
        he₄_ne (by rw [← hbK₄_U, h0, map_zero])
      let F₄ : PureState H := subspacePureStateEmbed K (pureStateRay bK₄ hbK₄_ne)
      have hψF₄ : ψ F₄ = pureStateRay e₄_pos he₄_ne := by
        dsimp only [F₄]
        rw [hψ_rep, unitaryConjPureState_pureStateRay, diagAbsMap_pureStateRay]
        refine Subtype.ext ?_
        have hdiag_eq : diagAbsVec b_e (U bK₄) = e₄_pos := by
          rw [hbK₄_U]
          let s4 : Finset ι := {α₁, α₂, α₃, γ}
          let coeff : ι → ℂ := fun i ↦ if i = α₁ then (b₁ : ℂ)
            else if i = α₂ then (b₂ : ℂ) else if i = α₃ then (b₃ : ℂ) else ((1 / 2 : ℝ) : ℂ)
          have hs4 : e₄_pos = ∑ j ∈ s4, coeff j • b_e j := by
            dsimp only [s4, e₄_pos]
            rw [Finset.sum_insert (by simp [h12, h13, Ne.symm hγ1]),
              Finset.sum_insert (by simp [h23, Ne.symm hγ2]),
              Finset.sum_insert (by simp [Ne.symm hγ3]), Finset.sum_singleton]
            simp [coeff, h12.symm, h13.symm, h23.symm, hγ1, hγ2, hγ3, add_assoc]
          have hnorms : ∀ j ∈ s4, (‖coeff j‖ : ℂ) = coeff j := fun j hj ↦ by
            dsimp only [s4] at hj
            rcases Finset.mem_insert.mp hj with rfl | hj
            · simp [coeff, hb₁.le]
            · rcases Finset.mem_insert.mp hj with rfl | hj
              · simp [coeff, h12.symm, hb₂.le]
              · rcases Finset.mem_insert.mp hj with rfl | hj
                · simp [coeff, h13.symm, h23.symm, hb₃.le]
                · rw [Finset.mem_singleton] at hj; subst hj
                  simp [coeff, hγ1, hγ2, hγ3]
          rw [hs4, diagAbsVec_finset]
          exact Finset.sum_congr rfl fun j hj ↦ by rw [hnorms j hj]
        simp [hdiag_eq]
      have hdist1 : ‖(ψ F₄ : H →L[ℂ] H) - (ψ R : H →L[ℂ] H)‖ = 1 :=
        (isOrthogonal_iff_norm_sub_eq_one _ _).mp (by rwa [hψF₄, hP'_ray])
      have hle := (isNonexpansive_pureState_iff ψ).mp hψ_ne F₄ R
      rw [hdist1] at hle
      have hFR : IsOrthogonal F₄ R :=
        (isOrthogonal_iff_norm_sub_eq_one _ _).mpr (le_antisymm (F₄.2.norm_sub_le_one R.2) hle)
      dsimp only [F₄] at hFR
      rw [subspacePureStateEmbed_pureStateRay, hRr, ← pureStateRay_of_norm_eq_one hr,
        isOrthogonal_pureStateRay_iff, inner_eq_zero_symm] at hFR
      have hexp : ((b₁ : ℂ) * ⟪r, f α₁⟫_ℂ + (b₂ : ℂ) * ⟪r, f α₂⟫_ℂ +
          (b₃ : ℂ) * ⟪r, f α₃⟫_ℂ + ((1 / 2 : ℝ) : ℂ) * ⟪r, f γ⟫_ℂ) = 0 := by
        simpa only [bK₄, Submodule.coe_add, Submodule.coe_smul, inner_add_right, inner_smul_right,
          f] using hFR
      rw [hα₁_zero, hα₂_zero, hα₃_zero] at hexp
      simp only [mul_zero, add_zero, zero_add, mul_eq_zero, Complex.ofReal_eq_zero] at hexp
      exact hexp.resolve_left (by norm_num)
    exact fun γ ↦ inner_eq_zero_symm.mp (hr_orth γ)
  obtain ⟨R₀, hR₀⟩ := hψ_surj P₀
  rcases exists_pureStateVec R₀ with ⟨r₀, hr₀, hr₀_eq⟩
  have hr₀_orth : ⟪f α₁, r₀⟫_ℂ = 0 :=
    hball_orth hr₀ hr₀_eq (by simp [hR₀, hη_pos]) α₁
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by dsimp [t]; positivity
  let rk : ℕ → H := fun k ↦ r₀ + (t k : ℂ) • f α₁
  have hrk_sq : ∀ k : ℕ, ‖rk k‖ ^ 2 = 1 + (t k) ^ 2 := fun k ↦ by
    have horth : ⟪r₀, (t k : ℂ) • f α₁⟫_ℂ = 0 := by
      rw [inner_smul_right, inner_eq_zero_symm.mp hr₀_orth, mul_zero]
    dsimp only [rk]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq, hr₀,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (ht_pos k).le, hf_norm α₁, mul_one,
      one_pow]
  have hrk_ne : ∀ k : ℕ, rk k ≠ 0 := fun k h0 ↦ by
    have hsq := hrk_sq k
    rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
    nlinarith [sq_nonneg (t k)]
  let uk : ℕ → H := fun k ↦ ((‖rk k‖⁻¹ : ℝ) : ℂ) • rk k
  have huk_norm : ∀ k : ℕ, ‖uk k‖ = 1 := fun k ↦ by
    dsimp only [uk]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hrk_ne k))]
  have ht_tend : Filter.Tendsto (fun k : ℕ ↦ (t k : ℂ)) Filter.atTop (nhds 0) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat).congr fun k ↦ by simp [t]
  have hrk_tend : Filter.Tendsto rk Filter.atTop (nhds r₀) := by
    simpa [rk] using tendsto_const_nhds.add (ht_tend.smul (tendsto_const_nhds (x := f α₁)))
  have huk_tend : Filter.Tendsto uk Filter.atTop (nhds r₀) := by
    have hnorm_tend : Filter.Tendsto (fun k : ℕ ↦ ‖rk k‖) Filter.atTop (nhds 1) := by
      have hn : Filter.Tendsto (fun y : H ↦ ‖y‖) (nhds r₀) (nhds ‖r₀‖) :=
        continuous_norm.continuousAt.tendsto
      rw [hr₀] at hn
      exact hn.comp hrk_tend
    have hinv_tend := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hnorm_tend.inv₀ one_ne_zero)
    rw [inv_one, Complex.ofReal_one] at hinv_tend
    simpa [uk] using hinv_tend.smul hrk_tend
  have hRk_tend : Filter.Tendsto (fun k : ℕ ↦ pureStateVec (uk k) (huk_norm k)) Filter.atTop
      (nhds R₀) := by
    rw [hr₀_eq, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ dist_pureStateVec_le_two_norm_sub (huk_norm k) hr₀) ?_
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_iff_norm_sub_tendsto_zero.mp huk_tend)
  have hψRk_tend : Filter.Tendsto (fun k : ℕ ↦ ψ (pureStateVec (uk k) (huk_norm k)))
      Filter.atTop (nhds P₀) := by
    rw [← hR₀]
    exact hψ_ne.continuous.continuousAt.tendsto.comp hRk_tend
  obtain ⟨k, hk⟩ := (hψRk_tend.eventually (Metric.ball_mem_nhds P₀ hη_pos)).exists
  have huk_orth := hball_orth (huk_norm k) rfl (by simpa [Metric.mem_ball] using hk) α₁
  have hrk_orth : ⟪f α₁, rk k⟫_ℂ = 0 := by
    have hsc : (((‖rk k‖⁻¹ : ℝ) : ℂ) * ⟪f α₁, rk k⟫_ℂ) = 0 := by
      simpa only [uk, inner_smul_right] using huk_orth
    exact (mul_eq_zero.mp hsc).resolve_left
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hrk_ne k))))
  have hrk_val : ⟪f α₁, rk k⟫_ℂ = (t k : ℂ) := by
    dsimp only [rk]
    rw [inner_add_right, inner_smul_right, hr₀_orth, zero_add,
      inner_self_eq_norm_sq_to_K, hf_norm α₁, RCLike.ofReal_one, one_pow, mul_one]
  rw [hrk_val] at hrk_orth
  exact (ht_pos k).ne' (Complex.ofReal_eq_zero.mp hrk_orth)

end TheoremOneFourHelpers

/-! ### Theorems 1.4 and 1.3 -/

section MainTheorems

local instance instCompleteSpaceClosedSpanMainTheorems {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Q : ι → PureState H) :
    CompleteSpace (closedSpanPureState Q) :=
  completeSpace_closedSpanPureState Q

/-- Every surjective nonexpansive self-map of `PureState H` on a complex Hilbert space `H` is a
Wigner symmetry. -/
theorem isWignerSymmetry_of_surjective_nonexpansive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {φ : PureState H → PureState H}
    (hsurj : Function.Surjective φ) (hφ : IsNonexpansive φ) : IsWignerSymmetry φ := by
  by_cases hfin : FiniteDimensional ℂ H
  · exact isWignerSymmetry_of_surjective_nonexpansive_of_finiteDimensional hsurj hφ
  · have haleph0 : Cardinal.aleph0 ≤ Module.rank ℂ H :=
      not_lt.mp (mt Module.rank_lt_aleph0_iff.mp hfin)
    have hrank : 3 ≤ Module.rank ℂ H := (Cardinal.natCast_le_aleph0 (n := 3)).trans haleph0
    obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
    let Pb : ι → PureState H := fun i ↦ pureStateVec (b i) (b.orthonormal.1 i)
    have hPb_cosp : IsCOSP Pb := isCOSP_hilbertBasis b
    obtain ⟨Q, hQ_osp, hcomp⟩ :=
      exists_isOSP_isCOSP_comp_of_isCOSP hφ hPb_cosp (fun y _ ↦ hsurj y)
    rcases prop_nonexpansive_cosp_image hrank hφ hQ_osp (hcomp.symm ▸ hPb_cosp) with
        ⟨_, hwig⟩ | ⟨b_e, U, V, _, _, hrep⟩
    · exact hwig
    · exact (non_surjective_of_diagAbs_on_subspace hrank hφ hsurj
        (closedSpanPureState Q) b_e U V hrep).elim

/-- Every surjective noncontractive self-map of `PureState H` on a complex Hilbert space `H` is a
Wigner symmetry. -/
theorem isWignerSymmetry_of_surjective_noncontractive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {φ : PureState H → PureState H}
    (hsurj : Function.Surjective φ) (hφ : IsNoncontractive φ) : IsWignerSymmetry φ := by
  let ψ : PureState H → PureState H := Function.surjInv hsurj
  have hright : Function.RightInverse ψ φ := Function.rightInverse_surjInv hsurj
  have hleft : Function.RightInverse φ ψ := fun P ↦ hφ.injective (hright (φ P))
  have hψ_ne : IsNonexpansive ψ := (isNonexpansive_iff ψ).mpr fun P Q ↦ by
    have hnc := (isNoncontractive_iff φ).mp hφ (ψ P) (ψ Q)
    rwa [hright P, hright Q] at hnc
  exact isWignerSymmetry_symm (isWignerSymmetry_of_surjective_nonexpansive hleft.surjective hψ_ne)
    hleft

end MainTheorems

/-! ### Joint Non-Vacuity Checks -/

section JointNonVacuity

/-- Joint non-vacuity witness on `EuclideanSpace ℂ (Fin 3)` verifying completeness, finite
dimensionality, `3 ≤ Module.finrank ℂ _`, nonexpansiveness of `entryAbsMap 3`, COSP containment
in its range, and surjectivity/nonexpansiveness/noncontractiveness of `id` simultaneously. -/
theorem nonvacuity_mainResults_euclideanSpace_three :
    CompleteSpace (EuclideanSpace ℂ (Fin 3)) ∧
      FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 3)) ∧
      3 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) ∧
      IsNonexpansive (entryAbsMap 3) ∧
      IsCOSP (stdProj 3) ∧
      Set.range (stdProj 3) ⊆ Set.range (entryAbsMap 3) ∧
      Function.Surjective (id : PureState (EuclideanSpace ℂ (Fin 3)) →
        PureState (EuclideanSpace ℂ (Fin 3))) ∧
      IsNonexpansive (id : PureState (EuclideanSpace ℂ (Fin 3)) →
        PureState (EuclideanSpace ℂ (Fin 3))) ∧
      IsNoncontractive (id : PureState (EuclideanSpace ℂ (Fin 3)) →
        PureState (EuclideanSpace ℂ (Fin 3))) := by
  refine ⟨inferInstance, inferInstance, by simp, isNonexpansive_entryAbsMap 3,
    isCOSP_stdProj 3, ?_, Function.surjective_id,
    Isometry.isNonexpansive isometry_id, Isometry.isNoncontractive isometry_id⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨stdProj 3 i, entryAbsMap_stdProj i⟩

/-- Joint non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2` verifying completeness, infinite
dimensionality, `3 ≤ Module.rank ℂ _`, COSP-preserving `diagAbsMap b`, and
surjectivity/nonexpansiveness/noncontractiveness of `id` simultaneously. -/
theorem nonvacuity_mainResults_lp_nat_two :
    CompleteSpace (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      3 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ∃ (b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
        (Q : ℕ → PureState (lp (fun _ : ℕ ↦ ℂ) 2)),
        IsNonexpansive (diagAbsMap b) ∧ IsCOSP Q ∧ IsCOSP (diagAbsMap b ∘ Q) ∧
        Function.Surjective (id : PureState (lp (fun _ : ℕ ↦ ℂ) 2) →
          PureState (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
        IsNonexpansive (id : PureState (lp (fun _ : ℕ ↦ ℂ) 2) →
          PureState (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
        IsNoncontractive (id : PureState (lp (fun _ : ℕ ↦ ℂ) 2) →
          PureState (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hrank_aleph0 : Cardinal.aleph0 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    simpa using b.orthonormal.linearIndependent.cardinal_le_rank
  have hnotfin : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦
    (Module.rank_lt_aleph0 (R := ℂ) (M := lp (fun _ : ℕ ↦ ℂ) 2)).not_ge hrank_aleph0
  have h3 : 3 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    (Cardinal.natCast_le_aleph0 (n := 3)).trans hrank_aleph0
  let Q : ℕ → PureState (lp (fun _ : ℕ ↦ ℂ) 2) :=
    fun i ↦ pureStateVec (b i) (b.orthonormal.1 i)
  have hQ_cosp : IsCOSP Q := isCOSP_hilbertBasis b
  have hcomp_eq : diagAbsMap b ∘ Q = Q := funext fun i ↦ diagAbsMap_hilbertBasis b i
  exact ⟨inferInstance, hnotfin, h3, b, Q, isNonexpansive_diagAbsMap b, hQ_cosp,
    hcomp_eq.symm ▸ hQ_cosp, Function.surjective_id,
    Isometry.isNonexpansive isometry_id, Isometry.isNoncontractive isometry_id⟩

end JointNonVacuity

end Papers.arxiv_2305_05123
