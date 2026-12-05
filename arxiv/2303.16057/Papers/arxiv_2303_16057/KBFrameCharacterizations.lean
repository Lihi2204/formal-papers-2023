module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaimae Mezzat, Samir Kabbaj, Abdelkarim
   Bourouihia, "$K$-$b$-frames for Hilbert spaces and the $b$-adjoint operator",
   arXiv:2303.16057, https://arxiv.org/abs/2303.16057. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16057.KBFrames

/-!
# Range-Inclusion, $b$-Completeness, and Synthesis Characterizations of $K$-$b$-Frames

This module formalizes Section 2.2 (`main.tex` lines 607–663) of Chaimae Mezzat, Samir Kabbaj, and
Abdelkarim Bourouihia, *"$K$-$b$-frames for Hilbert spaces and the $b$-adjoint operator"*
(`arXiv:2303.16057`), under standard Lean axioms.

It establishes the Douglas range-inclusion characterization of $K$-$b$-frames
(`isKBFrame_iff_range_le_bSynthesisCLM`, `isKBFrame_iff_isBBessel_and_range_le`), the subspace
implication (`isKBFrameOn_range_of_range_le_bSynthesisCLM`), $b$-completeness on `K.range`
(`IsKBFrameOnWithBounds.isBCompleteOn_range`), the synthesis Riesz-bound characterizations
(`isKBFrame_of_isBCompleteOn_and_synthesis_bounds`,
`isBFrame_iff_isBComplete_and_synthesis_bounds_of_injective`,
`isKBFrameOnWithBounds_iff_of_isBOrthonormal`), and explicit counterexamples on
`EuclideanSpace ℝ (Fin 2)`, `ℂ`, and `lp (fun _ : ℕ ↦ ℂ) 2`.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate lp

namespace Papers.arxiv_2303_16057

/-! ### Douglas range-inclusion characterization -/

section RangeInclusionCharacterization

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

/-- **Douglas Range-Inclusion Characterization of $K$-$b$-Frames.** A family `x : ι → B` is a
$K$-$b$-frame for `Z` if and only if `IsBBessel b x` and `K.range ≤ (bSynthesisCLM b x).range`. -/
theorem isKBFrame_iff_range_le_bSynthesisCLM {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} :
    IsKBFrame b K x ↔ IsBBessel b x ∧ K.range ≤ (bSynthesisCLM b x).range := by
  constructor
  · intro hx
    obtain ⟨A, B₀, hAB⟩ := isKBFrame_iff.mp hx
    have hBess : IsBBessel b x := hAB.isBBesselWithBound.isBBessel
    refine ⟨hBess, (K.range_le_iff_exists_adjoint_norm_le (bSynthesisCLM b x)).mpr ?_⟩
    refine ⟨Real.sqrt A⁻¹, Real.sqrt_nonneg _, fun z ↦ ?_⟩
    rw [adjoint_bSynthesisCLM, ← Real.sqrt_sq (norm_nonneg (K.adjoint z)),
      ← Real.sqrt_sq (norm_nonneg (bAnalysisCLM b x z)),
      ← Real.sqrt_mul (inv_nonneg.mpr hAB.lower_pos.le)]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_bAnalysisCLM_apply_sq hBess]
    exact (le_inv_mul_iff₀ hAB.lower_pos).mpr (hAB.lower_le z)
  · rintro ⟨hBess, hrange⟩
    obtain ⟨B₁, hB₁⟩ := isBBessel_iff.mp hBess
    obtain ⟨c₀, -, hmaj⟩ := (K.range_le_iff_exists_adjoint_norm_le (bSynthesisCLM b x)).mp hrange
    let c : ℝ := max c₀ 1
    have hc_ge_one : 1 ≤ c := le_max_right _ _
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge_one
    let A : ℝ := (c ^ 2)⁻¹
    let B₀ : ℝ := max B₁ 1
    have hA_pos : 0 < A := inv_pos.mpr (sq_pos_of_pos hc_pos)
    have hAB₀ : A ≤ B₀ :=
      (inv_le_one_of_one_le₀ (one_le_pow₀ hc_ge_one)).trans (le_max_right _ _)
    refine isKBFrame_iff.mpr ⟨A, B₀, isKBFrameWithBounds_iff.mpr ⟨hA_pos, hAB₀, fun z ↦ ?_⟩⟩
    refine ⟨hB₁.summable z, ?_, (hB₁.tsum_le z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖z‖))⟩
    have hnorm : ‖K.adjoint z‖ ≤ c * ‖bAnalysisCLM b x z‖ := by
      calc ‖K.adjoint z‖ ≤ c₀ * ‖(bSynthesisCLM b x).adjoint z‖ := hmaj z
        _ = c₀ * ‖bAnalysisCLM b x z‖ := by rw [adjoint_bSynthesisCLM]
        _ ≤ c * ‖bAnalysisCLM b x z‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hsq : ‖K.adjoint z‖ ^ 2 ≤ c ^ 2 * ∑' i, ‖bDual b z (x i)‖ ^ 2 := by
      calc ‖K.adjoint z‖ ^ 2 ≤ (c * ‖bAnalysisCLM b x z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = c ^ 2 * ‖bAnalysisCLM b x z‖ ^ 2 := mul_pow _ _ 2
        _ = c ^ 2 * ∑' i, ‖bDual b z (x i)‖ ^ 2 := by rw [norm_bAnalysisCLM_apply_sq hBess]
    exact (inv_mul_le_iff₀ (sq_pos_of_pos hc_pos)).mpr hsq

/-- Series-operator form of the $K$-$b$-frame range-inclusion characterization: `IsKBFrame b K x`
holds if and only if there exists a bounded synthesis operator `T` summing `∑ i, b (c i) (x i)`
whose range contains `K.range`. -/
theorem isKBFrame_iff_isBBessel_and_range_le {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} :
    IsKBFrame b K x ↔
      ∃ T : lp (fun _ : ι ↦ H) 2 →L[𝕜] Z,
        (∀ c : lp (fun _ : ι ↦ H) 2, HasSum (fun i ↦ b (c i) (x i)) (T c)) ∧
          K.range ≤ T.range := by
  rw [isKBFrame_iff_range_le_bSynthesisCLM]
  constructor
  · rintro ⟨hBess, hrange⟩
    exact ⟨bSynthesisCLM b x, hasSum_bSynthesisCLM hBess, hrange⟩
  · rintro ⟨T, hT, hrange⟩
    have hTeq : T = bSynthesisCLM b x := (eq_bSynthesisCLM_and_adjoint_apply hT).1
    have hBess : IsBBesselWithBound b x (‖T‖ ^ 2) := (eq_bSynthesisCLM_and_adjoint_apply hT).2.2
    exact ⟨hBess.isBBessel, hTeq ▸ hrange⟩

/-- Any $b$-Bessel family whose synthesis range contains `K.range` also forms a subspace-restricted
$K$-$b$-frame on `K.range`. -/
theorem isKBFrameOn_range_of_range_le_bSynthesisCLM {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} (hBess : IsBBessel b x) (hrange : K.range ≤ (bSynthesisCLM b x).range) :
    IsKBFrameOn b K K.range x := by
  obtain ⟨_, _, hAB⟩ :=
    isKBFrame_iff.mp (isKBFrame_iff_range_le_bSynthesisCLM.mpr ⟨hBess, hrange⟩)
  exact (hAB.isKBFrameOnWithBounds K.range).isKBFrameOn

end RangeInclusionCharacterization

private def finTwoProj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then z 0 else 0)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

@[simp] private lemma finTwoProj0_apply (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (finTwoProj0 z).ofLp i = if i = 0 then z.ofLp 0 else 0 := rfl

@[simp] private lemma ofLp_euclideanSingle (i j : Fin 2) (r : ℝ) :
    (EuclideanSpace.single i r).ofLp j = Pi.single (M := fun _ : Fin 2 ↦ ℝ) i r j := rfl

@[simp] private lemma ofLp_euclideanAdd (u v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (u + v).ofLp i = u.ofLp i + v.ofLp i := rfl

@[simp] private lemma ofLp_euclideanSmul (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (c • u).ofLp i = c * u.ofLp i := rfl

private lemma finTwo_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

private lemma finTwoProj0_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    ‖finTwoProj0 z‖ ^ 2 = z.ofLp 0 ^ 2 := by
  rw [finTwo_norm_sq, finTwoProj0_apply, finTwoProj0_apply]; simp

private lemma isSelfAdjoint_finTwoProj0 : IsSelfAdjoint finTwoProj0 :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun z w ↦ by
    simp only [coe_coe, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, finTwoProj0_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one]; ring

private lemma bDual_lsmul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (z v : E) :
    bDual (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) z v = ⟪v, z⟫_ℝ := by
  refine (eq_bDual_iff_forall_inner_eq.mpr fun h ↦ ?_).symm
  simp only [ContinuousLinearMap.lsmul_apply, inner_smul_left, RCLike.conj_to_real]
  change ⟪v, z⟫_ℝ * h = h * ⟪v, z⟫_ℝ; ring

private lemma bDual_lsmul_single (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    bDual (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      z (EuclideanSpace.single i 1) = z.ofLp i := by
  rw [bDual_lsmul_real, EuclideanSpace.inner_single_left]; simp

private lemma hasSum_nat_two {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (f : ℕ → E) (hf : ∀ n, n ≠ 0 → n ≠ 1 → f n = 0) :
    HasSum f (f 0 + f 1) := by
  let g : ℕ → E := fun n ↦ (if n = 0 then f 0 else 0) + (if n = 1 then f 1 else 0)
  have hg : g = f := by
    funext n; by_cases hn0 : n = 0
    · subst hn0; simp [g]
    · by_cases hn1 : n = 1
      · subst hn1; simp [g]
      · simp [g, hn0, hn1, hf n hn0 hn1]
  have hs : HasSum g (f 0 + f 1) := (hasSum_ite_eq 0 (f 0)).add (hasSum_ite_eq 1 (f 1))
  rwa [hg] at hs

/-- Explicit counterexample on `EuclideanSpace ℝ (Fin 2)` showing that a $b$-Bessel family
satisfying `IsKBFrameOnWithBounds b K K.range x 1 1` with `K.range` closed need not satisfy
`K.range ≤ (bSynthesisCLM b x).range` (nor global `IsKBFrame b K x`). -/
theorem exists_isKBFrameOn_range_not_range_le_bSynthesisCLM :
    ∃ (b : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsClosed (K.range : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsBBesselWithBound b x 2 ∧
        IsKBFrameOnWithBounds b K K.range x 1 1 ∧
        ¬ K.range ≤ (bSynthesisCLM b x).range ∧
        ¬ IsKBFrame b K x := by
  let Z₀ := EuclideanSpace ℝ (Fin 2)
  let b : ℝ →L[ℝ] Z₀ →L[ℝ] Z₀ := ContinuousLinearMap.lsmul ℝ ℝ
  let e₀ : Z₀ := EuclideanSpace.single 0 1
  let e₁ : Z₀ := EuclideanSpace.single 1 1
  let x : ℕ → Z₀ := fun n ↦ if n = 0 then e₀ + e₁ else 0
  have hK : IsClosed (finTwoProj0.range : Set Z₀) := Submodule.isClosed_of_finiteDimensional _
  have hsum_z : ∀ z : Z₀, HasSum (fun n ↦ ‖bDual b z (x n)‖ ^ 2) ((z.ofLp 0 + z.ofLp 1) ^ 2) :=
    fun z ↦ by
      have hf : ‖bDual b z (x 0)‖ ^ 2 = (z.ofLp 0 + z.ofLp 1) ^ 2 := by
        rw [show x 0 = e₀ + e₁ from rfl, bDual_add_right, bDual_lsmul_single,
          bDual_lsmul_single, Real.norm_eq_abs, sq_abs]
      exact hf ▸ hasSum_single 0 fun n hn ↦ by simp [x, hn]
  have hBess : IsBBesselWithBound b x 2 := by
    rw [isBBesselWithBound_iff]
    refine ⟨by norm_num, fun z ↦ ⟨(hsum_z z).summable, ?_⟩⟩
    rw [(hsum_z z).tsum_eq, finTwo_norm_sq]; nlinarith [sq_nonneg (z.ofLp 0 - z.ofLp 1)]
  have hframeOn : IsKBFrameOnWithBounds b finTwoProj0 finTwoProj0.range x 1 1 := by
    rw [isKBFrameOnWithBounds_iff]
    refine ⟨zero_lt_one, le_rfl, fun z hz ↦ ⟨(hsum_z z).summable, ?_, ?_⟩⟩
    · rcases hz with ⟨w, rfl⟩
      change 1 * ‖finTwoProj0.adjoint (finTwoProj0 w)‖ ^ 2 ≤
        ∑' i, ‖bDual b (finTwoProj0 w) (x i)‖ ^ 2
      rw [(hsum_z (finTwoProj0 w)).tsum_eq, one_mul, isSelfAdjoint_finTwoProj0.adjoint_eq,
        finTwoProj0_norm_sq]; simp
    · rcases hz with ⟨w, rfl⟩
      change (∑' i, ‖bDual b (finTwoProj0 w) (x i)‖ ^ 2) ≤ 1 * ‖finTwoProj0 w‖ ^ 2
      rw [(hsum_z (finTwoProj0 w)).tsum_eq, one_mul, finTwo_norm_sq]; simp
  have hnot_range : ¬ finTwoProj0.range ≤ (bSynthesisCLM b x).range := fun hle ↦ by
    have he₀ : e₀ ∈ finTwoProj0.range := ⟨e₀, by ext i; fin_cases i <;> simp [e₀]⟩
    obtain ⟨c, hc⟩ := hle he₀
    have hs1 := hasSum_bSynthesisCLM hBess.isBBessel c
    have hs2 : HasSum (fun n ↦ b (c n) (x n)) (c 0 • (e₀ + e₁)) :=
      hasSum_single 0 fun n hn ↦ by simp [x, hn]
    have hTc : c 0 • (e₀ + e₁) = e₀ := hs2.unique (hc ▸ hs1)
    have hc0 := congrArg (fun v : Z₀ ↦ v.ofLp 0) hTc
    have hc1 := congrArg (fun v : Z₀ ↦ v.ofLp 1) hTc
    rw [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_add, Pi.add_apply] at hc0 hc1
    simp [e₀, e₁] at hc0 hc1; linarith
  exact ⟨b, finTwoProj0, x, hK, hBess, hframeOn, hnot_range,
    fun hkb ↦ hnot_range (isKBFrame_iff_range_le_bSynthesisCLM.mp hkb).2⟩

/-! ### $b$-completeness and synthesis-norm characterizations -/

section CompletenessAndSynthesisBounds

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

private lemma norm_le_opNorm_moorePenrose_mul_norm_adjoint {K : Z →L[𝕜] Z}
    (hK : IsClosed (K.range : Set Z)) {z : Z} (hz : z ∈ K.range) :
    ‖z‖ ≤ ‖K.moorePenrose hK‖ * ‖K.adjoint z‖ := by
  have hsym := (K.isMoorePenroseInverse_moorePenrose hK).isSymmetric_comp
  have hz_eq : (K.moorePenrose hK).adjoint (K.adjoint z) = z := ext_inner_left 𝕜 fun w ↦ by
    rw [adjoint_inner_right, adjoint_inner_right]
    simpa only [LinearMap.comp_apply, coe_coe, K.apply_moorePenrose_of_mem_range hK hz] using
      hsym w z
  calc ‖z‖ = ‖(K.moorePenrose hK).adjoint (K.adjoint z)‖ := by rw [hz_eq]
    _ ≤ ‖(K.moorePenrose hK).adjoint‖ * ‖K.adjoint z‖ := (K.moorePenrose hK).adjoint.le_opNorm _
    _ = ‖K.moorePenrose hK‖ * ‖K.adjoint z‖ := by rw [opNorm_adjoint_eq]

/-- Every subspace `(A, B₀)`-$K$-$b$-frame on `K.range` is $b$-complete on `K.range` whenever
`K` has closed range. -/
theorem IsKBFrameOnWithBounds.isBCompleteOn_range {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameOnWithBounds b K K.range x A B₀)
    (hK : IsClosed (K.range : Set Z)) :
    IsBCompleteOn b K.range x := by
  obtain ⟨hA_pos, -, hbounds⟩ := isKBFrameOnWithBounds_iff.mp hx
  refine isBCompleteOn_iff.mpr fun z hz hzero ↦ ?_
  have hlow := (hbounds hz).2.1
  simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero] at hlow
  have hKadj0 : K.adjoint z = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hlow hA_pos) (sq_nonneg _)))
  have hinner : ⟪z, z⟫_𝕜 = 0 := by
    calc ⟪z, z⟫_𝕜 = ⟪K (K.moorePenrose hK z), z⟫_𝕜 := by
          rw [K.apply_moorePenrose_of_mem_range hK hz]
      _ = ⟪K.moorePenrose hK z, K.adjoint z⟫_𝕜 :=
          (K.adjoint_inner_right (K.moorePenrose hK z) z).symm
      _ = 0 := by rw [hKadj0, inner_zero_right]
  exact (inner_self_eq_zero (𝕜 := 𝕜)).mp hinner

/-- Sufficiency characterization via $b$-completeness and synthesis bounds: if `x` is
$b$-Besselian, $b$-complete on `K.range`, `(bSynthesisCLM b x).range ≤ K.range` (automatic when
`K` is surjective, e.g. `K = id`), and `bSynthesisCLM b x` satisfies two-sided `ℓ²` bounds
`0 < c₀ ≤ B₀`, then `(bSynthesisCLM b x).range = K.range` and `x` is a $K$-$b$-frame for `Z`. -/
theorem isKBFrame_of_isBCompleteOn_and_synthesis_bounds {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {c₀ B₀ : ℝ} (hcomp : IsBCompleteOn b K.range x) (hBess : IsBBessel b x)
    (hrange_le : (bSynthesisCLM b x).range ≤ K.range) (hc₀ : 0 < c₀)
    (hbounds : ∀ c : lp (fun _ : ι ↦ H) 2,
      c₀ * ‖c‖ ^ 2 ≤ ‖bSynthesisCLM b x c‖ ^ 2 ∧ ‖bSynthesisCLM b x c‖ ^ 2 ≤ B₀ * ‖c‖ ^ 2) :
    (bSynthesisCLM b x).range = K.range ∧ IsKBFrame b K x := by
  classical
  let T := bSynthesisCLM b x
  let sc : ℝ≥0 := ⟨Real.sqrt c₀, Real.sqrt_nonneg c₀⟩
  have hanti : AntilipschitzWith sc⁻¹ T := T.antilipschitz_of_bound (K := sc⁻¹) fun c ↦ by
    rw [NNReal.coe_inv]
    refine (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc₀)).mpr ?_
    rw [← Real.sqrt_sq (norm_nonneg (T c)), ← Real.sqrt_sq (norm_nonneg c),
      ← Real.sqrt_mul hc₀.le]
    exact Real.sqrt_le_sqrt (hbounds c).1
  have hTclosed : IsClosed (T.range : Set Z) := by
    rw [LinearMap.coe_range]
    exact hanti.isClosed_range T.uniformContinuous
  have _ : CompleteSpace T.range := hTclosed.completeSpace_coe
  have hK_le_T : K.range ≤ T.range := fun z hz ↦ by
    let p : Z := T.range.starProjection z
    let q : Z := z - p
    have hpT : p ∈ T.range := T.range.starProjection_apply_mem z
    have hqK : q ∈ K.range := K.range.sub_mem hz (hrange_le hpT)
    have hq_orth : q ∈ T.rangeᗮ := T.range.sub_starProjection_mem_orthogonal z
    have hq_zero : q = 0 := isBCompleteOn_iff.mp hcomp hqK fun i ↦
      ext_inner_left 𝕜 fun h ↦ by
        rw [inner_bDual_right, inner_zero_right, ← bSynthesisCLM_single hBess i h]
        exact inner_eq_zero_symm.mp
          ((Submodule.mem_orthogonal' T.range q).mp hq_orth _ ⟨lp.single 2 i h, rfl⟩)
    rw [show z = p + q by simp [q], hq_zero, add_zero]
    exact hpT
  exact ⟨le_antisymm hrange_le hK_le_T, isKBFrame_iff_range_le_bSynthesisCLM.mpr ⟨hBess, hK_le_T⟩⟩

/-- For an injective synthesis operator (`K = id`), `x` is a $b$-frame if and only if `x` is
$b$-complete, $b$-Besselian, and `bSynthesisCLM b x` satisfies two-sided Riesz bounds. -/
theorem isBFrame_iff_isBComplete_and_synthesis_bounds_of_injective {b : H →L[𝕜] B →L[𝕜] Z}
    {x : ι → B} (hinj : Function.Injective (bSynthesisCLM b x)) :
    IsBFrame b x ↔
      IsBComplete b x ∧ IsBBessel b x ∧
        ∃ c₀ B₀ : ℝ, 0 < c₀ ∧ c₀ ≤ B₀ ∧ ∀ c : lp (fun _ : ι ↦ H) 2,
          c₀ * ‖c‖ ^ 2 ≤ ‖bSynthesisCLM b x c‖ ^ 2 ∧
            ‖bSynthesisCLM b x c‖ ^ 2 ≤ B₀ * ‖c‖ ^ 2 := by
  constructor
  · intro hx
    obtain ⟨A, B₁, hAB₁⟩ := isBFrame_iff.mp hx
    have hBess : IsBBessel b x := hAB₁.isBBesselWithBound.isBBessel
    have hrange := (isKBFrame_iff_range_le_bSynthesisCLM.mp (isKBFrame_id_iff.mpr hx)).2
    have hsurj : Function.Surjective (bSynthesisCLM b x) := fun z ↦ hrange ⟨z, rfl⟩
    let e : lp (fun _ : ι ↦ H) 2 ≃L[𝕜] Z :=
      ContinuousLinearEquiv.ofBijective (bSynthesisCLM b x)
        (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
    let M : ℝ := max ‖(e.symm : Z →L[𝕜] lp (fun _ : ι ↦ H) 2)‖ 1
    have hM_ge_one : 1 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
    refine ⟨hAB₁.isBComplete, hBess, (M ^ 2)⁻¹, max B₁ 1, inv_pos.mpr (sq_pos_of_pos hM_pos),
      (inv_le_one_of_one_le₀ (one_le_pow₀ hM_ge_one)).trans (le_max_right _ _), fun c ↦ ⟨?_, ?_⟩⟩
    · have hc_le : ‖c‖ ≤ M * ‖bSynthesisCLM b x c‖ := by
        calc ‖c‖ = ‖e.symm (bSynthesisCLM b x c)‖ := by
              conv_lhs => rw [← e.symm_apply_apply c]
              rfl
          _ ≤ ‖(e.symm : Z →L[𝕜] lp (fun _ : ι ↦ H) 2)‖ * ‖bSynthesisCLM b x c‖ :=
              (e.symm : Z →L[𝕜] lp (fun _ : ι ↦ H) 2).le_opNorm _
          _ ≤ M * ‖bSynthesisCLM b x c‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      exact (inv_mul_le_iff₀ (sq_pos_of_pos hM_pos)).mpr
        ((pow_le_pow_left₀ (norm_nonneg c) hc_le 2).trans_eq (mul_pow _ _ 2))
    · calc ‖bSynthesisCLM b x c‖ ^ 2
          ≤ (‖bSynthesisCLM b x‖ * ‖c‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((bSynthesisCLM b x).le_opNorm c) 2
        _ ≤ (Real.sqrt B₁ * ‖c‖) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hAB₁.isBBesselWithBound.opNorm_bSynthesisCLM_le
                (norm_nonneg c)) 2
        _ = B₁ * ‖c‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hAB₁.isBBesselWithBound.nonneg]
        _ ≤ max B₁ 1 * ‖c‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · rintro ⟨hcomp, hBess, c₀, _, hc₀, -, hbounds⟩
    have hid_range : (ContinuousLinearMap.id 𝕜 Z).range = ⊤ :=
      LinearMap.range_eq_top.mpr fun z ↦ ⟨z, rfl⟩
    have hcompOn : IsBCompleteOn b (ContinuousLinearMap.id 𝕜 Z).range x := by
      rwa [hid_range, isBCompleteOn_top_iff]
    exact isKBFrame_id_iff.mp ((isKBFrame_of_isBCompleteOn_and_synthesis_bounds hcompOn hBess
      (by rw [hid_range]; exact le_top) hc₀ hbounds).2)

/-- Under `IsBOrthonormal b x` and `(bSynthesisCLM b x).range ≤ K.range` with `K` having closed
range, any `(A, B₀)`-$K$-$b$-frame on `K.range` satisfies both $b$-completeness on `K.range` and
the synthesis inequality `(A / ‖K.moorePenrose hK‖ ^ 2) * ‖c‖ ^ 2 ≤ ‖T c‖ ^ 2 ≤ B₀ * ‖c‖ ^ 2`;
moreover `IsKBFrame b K x ↔ IsBCompleteOn b K.range x`. -/
theorem isKBFrameOnWithBounds_iff_of_isBOrthonormal {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ} (hK : IsClosed (K.range : Set Z)) (horth : IsBOrthonormal b x)
    (hrange_le : (bSynthesisCLM b x).range ≤ K.range) :
    (IsKBFrameOnWithBounds b K K.range x A B₀ →
      IsBCompleteOn b K.range x ∧
        ∀ c : lp (fun _ : ι ↦ H) 2,
          (A / ‖K.moorePenrose hK‖ ^ 2) * ‖c‖ ^ 2 ≤ ‖bSynthesisCLM b x c‖ ^ 2 ∧
            ‖bSynthesisCLM b x c‖ ^ 2 ≤ B₀ * ‖c‖ ^ 2) ∧
      (IsKBFrame b K x ↔ IsBCompleteOn b K.range x) := by
  have hBess : IsBBessel b x := horth.isBBesselWithBound.isBBessel
  have hlp_sq : ∀ c : lp (fun _ : ι ↦ H) 2, HasSum (fun j ↦ ‖c j‖ ^ 2) (‖c‖ ^ 2) := fun c ↦ by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hlp := lp.hasSum_norm (p := 2) (by rw [h2]; positivity) c
    simp only [h2, Real.rpow_two] at hlp
    exact hlp
  have hiso : ∀ c : lp (fun _ : ι ↦ H) 2, ‖bSynthesisCLM b x c‖ ^ 2 = ‖c‖ ^ 2 := fun c ↦
    (horth.hasSum_norm_sq_eq (hasSum_bSynthesisCLM hBess c)).unique (hlp_sq c)
  refine ⟨fun hx ↦ ?_, ⟨fun hkb ↦ ?_, fun hcomp ↦ ?_⟩⟩
  · obtain ⟨hA_pos, -, hbounds⟩ := isKBFrameOnWithBounds_iff.mp hx
    refine ⟨hx.isBCompleteOn_range hK, fun c ↦ ?_⟩
    let z : Z := bSynthesisCLM b x c
    have hz_mem : z ∈ K.range := hrange_le ⟨c, rfl⟩
    have hc_eq : ∀ j : ι, c j = bDual b z (x j) :=
      horth.eq_bDual_of_hasSum (hasSum_bSynthesisCLM hBess c)
    have htsum_eq : (∑' j, ‖bDual b z (x j)‖ ^ 2) = ‖c‖ ^ 2 :=
      (by simpa only [hc_eq] using hlp_sq c : HasSum _ _).tsum_eq
    refine ⟨?_, ?_⟩
    · rw [hiso c]
      by_cases hmp0 : ‖K.moorePenrose hK‖ ^ 2 = 0
      · rw [hmp0, div_zero, zero_mul]; exact sq_nonneg ‖c‖
      · have hmp_pos : 0 < ‖K.moorePenrose hK‖ ^ 2 :=
          lt_of_le_of_ne (sq_nonneg _) (Ne.symm hmp0)
        rw [div_mul_eq_mul_div, div_le_iff₀ hmp_pos]
        have hz_le := norm_le_opNorm_moorePenrose_mul_norm_adjoint hK hz_mem
        calc A * ‖c‖ ^ 2 = A * ‖z‖ ^ 2 := by rw [← hiso c]
          _ ≤ A * (‖K.moorePenrose hK‖ * ‖K.adjoint z‖) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg z) hz_le 2) hA_pos.le
          _ = (A * ‖K.adjoint z‖ ^ 2) * ‖K.moorePenrose hK‖ ^ 2 := by ring
          _ ≤ (∑' j, ‖bDual b z (x j)‖ ^ 2) * ‖K.moorePenrose hK‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (hbounds hz_mem).2.1 hmp_pos.le
          _ = ‖c‖ ^ 2 * ‖K.moorePenrose hK‖ ^ 2 := by rw [htsum_eq]
    · rw [hiso c]
      have hup := (hbounds hz_mem).2.2
      rwa [htsum_eq, show ‖z‖ ^ 2 = ‖c‖ ^ 2 from hiso c] at hup
  · obtain ⟨_, _, hAB'⟩ := isKBFrame_iff.mp hkb
    exact (hAB'.isKBFrameOnWithBounds K.range).isBCompleteOn_range hK
  · exact (isKBFrame_of_isBCompleteOn_and_synthesis_bounds hcomp hBess hrange_le zero_lt_one
      fun c ↦ ⟨by rw [hiso c, one_mul], by rw [hiso c, one_mul]⟩).2

end CompletenessAndSynthesisBounds

/-- Explicit counterexample on `ℂ` showing that a tight `(2, 2)`-$K$-$b$-frame with `K = id` need
not satisfy any positive lower synthesis bound `c₀ * ‖c‖ ^ 2 ≤ ‖bSynthesisCLM b x c‖ ^ 2` (and in
particular violates `(A / ‖K.moorePenrose hK‖ ^ 2) * ‖c‖ ^ 2 ≤ ‖bSynthesisCLM b x c‖ ^ 2`). -/
theorem exists_isKBFrame_not_synthesis_lower_bound :
    ∃ (b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (K : ℂ →L[ℂ] ℂ) (hK : IsClosed (K.range : Set ℂ)) (x : ℕ → ℂ),
      IsKBFrameWithBounds b K x 2 2 ∧
        IsKBFrameOnWithBounds b K K.range x 2 2 ∧
        0 < ‖K.moorePenrose hK‖ ∧
        (∃ c : lp (fun _ : ℕ ↦ ℂ) 2, c ≠ 0 ∧ bSynthesisCLM b x c = 0) ∧
        ¬ (∀ c : lp (fun _ : ℕ ↦ ℂ) 2,
          (2 / ‖K.moorePenrose hK‖ ^ 2) * ‖c‖ ^ 2 ≤ ‖bSynthesisCLM b x c‖ ^ 2) := by
  let b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  let K : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
  have hK : IsClosed (K.range : Set ℂ) := Submodule.isClosed_of_finiteDimensional _
  let x : ℕ → ℂ := fun n ↦ if n = 0 then 1 else if n = 1 then 1 else 0
  have hbDual1 : ∀ z : ℂ, bDual b z 1 = z := fun z ↦
    (eq_bDual_iff_forall_inner_eq.mpr fun h ↦ by simp [b]).symm
  have hsum_z : ∀ z : ℂ, HasSum (fun n ↦ ‖bDual b z (x n)‖ ^ 2) (2 * ‖z‖ ^ 2) := fun z ↦ by
    have hs := hasSum_nat_two (fun n ↦ ‖bDual b z (x n)‖ ^ 2) fun n hn0 hn1 ↦ by
      simp [x, hn0, hn1]
    have hval : ‖bDual b z (x 0)‖ ^ 2 + ‖bDual b z (x 1)‖ ^ 2 = 2 * ‖z‖ ^ 2 := by
      rw [show x 0 = 1 from rfl, show x 1 = 1 from rfl, hbDual1]; ring
    exact hval ▸ hs
  have hframe : IsKBFrameWithBounds b K x 2 2 := by
    rw [isKBFrameWithBounds_iff]
    refine ⟨by norm_num, le_rfl, fun z ↦ ⟨(hsum_z z).summable, ?_, ?_⟩⟩
    · rw [(hsum_z z).tsum_eq]; simp [K, ContinuousLinearMap.adjoint_id]
    · rw [(hsum_z z).tsum_eq]
  have hmp_pos : 0 < ‖K.moorePenrose hK‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h1 := K.apply_moorePenrose_of_mem_range hK ⟨1, rfl⟩
    simp [K, h0] at h1
  let c : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1 - lp.single 2 1 1
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (u : ℕ → ℂ) 0) h0
    simp [c] at hcoord
  have hTc : bSynthesisCLM b x c = 0 := by
    simp only [c, map_sub, bSynthesisCLM_single hframe.isBBesselWithBound.isBBessel]; simp [b, x]
  have hnot_low : ¬ (∀ u : lp (fun _ : ℕ ↦ ℂ) 2,
      (2 / ‖K.moorePenrose hK‖ ^ 2) * ‖u‖ ^ 2 ≤ ‖bSynthesisCLM b x u‖ ^ 2) := fun hlow ↦ by
    have hle := hlow c
    rw [hTc, norm_zero, zero_pow two_ne_zero] at hle
    have hpos : 0 < (2 / ‖K.moorePenrose hK‖ ^ 2) * ‖c‖ ^ 2 :=
      mul_pos (div_pos two_pos (sq_pos_of_pos hmp_pos)) (sq_pos_of_pos (norm_pos_iff.mpr hc_ne))
    linarith
  exact ⟨b, K, hK, x, hframe, hframe.isKBFrameOnWithBounds K.range, hmp_pos, ⟨c, hc_ne, hTc⟩,
    hnot_low⟩

private def evenProjLp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun z ↦
        ⟨fun m ↦ if Even m then z m else 0, by
          have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
          have hsum_z := (lp.memℓp z).summable hp
          exact memℓp_gen (hsum_z.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ by
            by_cases hm : Even m
            · simp [hm]
            · simp [hm])⟩
      map_add' := fun z w ↦ by
        ext m
        change (if Even m then z m + w m else 0) =
          (if Even m then z m else 0) + (if Even m then w m else 0)
        by_cases hm : Even m <;> simp [hm]
      map_smul' := fun c z ↦ by
        ext m
        change (if Even m then c * z m else 0) = c * (if Even m then z m else 0)
        by_cases hm : Even m <;> simp [hm] }
    1 fun z ↦ by
      rw [one_mul]
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      refine lp.norm_le_of_tsum_le hp (norm_nonneg z) ?_
      rw [lp.norm_rpow_eq_tsum hp z]
      have hsum_z := (lp.memℓp z).summable hp
      have hle : ∀ m : ℕ,
          ‖(if Even m then z m else 0 : ℂ)‖ ^ (2 : ℝ≥0∞).toReal ≤
            ‖z m‖ ^ (2 : ℝ≥0∞).toReal := fun m ↦ by
        by_cases hm : Even m
        · simp [hm]
        · simp [hm]
      exact (hsum_z.of_nonneg_of_le (fun _ ↦ by positivity) hle).tsum_le_tsum hle hsum_z

@[simp]
private lemma evenProjLp_apply (z : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    evenProjLp z m = if Even m then z m else 0 := rfl

private lemma evenProjLp_comp_self : evenProjLp ∘L evenProjLp = evenProjLp := by
  ext z m; by_cases hm : Even m <;> simp [hm]

private lemma isSelfAdjoint_evenProjLp : IsSelfAdjoint evenProjLp :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun z w ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext m; by_cases hm : Even m <;> simp [hm]

private lemma isClosed_range_evenProjLp :
    IsClosed (evenProjLp.range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  have heq : evenProjLp.range =
      (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) - evenProjLp).ker := by
    ext y
    simp only [LinearMap.mem_range, coe_coe, LinearMap.mem_ker, sub_apply, id_apply, sub_eq_zero]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ (DFunLike.congr_fun evenProjLp_comp_self z).symm,
      fun hy ↦ ⟨y, hy.symm⟩⟩
  rw [heq]; exact (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) - evenProjLp).isClosed_ker

private lemma opNorm_moorePenrose_evenProjLp :
    ‖evenProjLp.moorePenrose isClosed_range_evenProjLp‖ = 1 := by
  let f : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := evenProjLp
  have hcomp : f.comp f = f := LinearMap.ext fun y ↦ DFunLike.congr_fun evenProjLp_comp_self y
  have hsym := isSelfAdjoint_evenProjLp.isSymmetric
  have hmp : LinearMap.IsMoorePenroseInverse f f :=
    ⟨by rw [← LinearMap.comp_assoc, hcomp, hcomp], by rw [← LinearMap.comp_assoc, hcomp, hcomp],
      by rw [hcomp]; exact hsym, by rw [hcomp]; exact hsym⟩
  have hmp_eq : evenProjLp.moorePenrose isClosed_range_evenProjLp = evenProjLp :=
    ((evenProjLp.eq_moorePenrose_iff_isMoorePenroseInverse isClosed_range_evenProjLp
      evenProjLp).mp hmp).symm
  rw [hmp_eq]
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
  have hKe₀ : evenProjLp e₀ = e₀ := by
    ext m; by_cases hm : m = 0
    · subst hm; simp [e₀]
    · simp [e₀, hm]
  have hle := evenProjLp.le_opNorm e₀
  rwa [hKe₀, show ‖e₀‖ = 1 by simp [e₀], mul_one] at hle

private lemma star_inv_nat_add_one (n : ℕ) : star ((n + 1 : ℂ)⁻¹) = (n + 1 : ℂ)⁻¹ := by
  have hcast : (((n + 1 : ℕ) : ℂ)) = (n + 1 : ℂ) := by push_cast; rfl
  rw [← hcast, star_inv₀, RCLike.star_def, RCLike.conj_natCast]

private lemma inner_lp_single_single (i j : ℕ) (a d : ℂ) :
    ⟪(lp.single 2 i a : lp (fun _ : ℕ ↦ ℂ) 2), lp.single 2 j d⟫_ℂ =
      if i = j then star a * d else 0 := by
  rw [lp.inner_eq_tsum]
  by_cases hij : i = j
  · subst hij
    rw [tsum_eq_single i fun m hm ↦ by simp [hm]]
    simp [RCLike.inner_apply, RCLike.star_def, mul_comm]
  · simp only [hij, ↓reduceIte]
    convert tsum_zero with m
    by_cases hmi : m = i
    · subst hmi; simp [hij]
    · simp [hmi]

/-- Explicit counterexample on `Z = lp (fun _ : ℕ ↦ ℂ) 2` showing that $b$-completeness on
`K.range` together with two-sided synthesis bounds does not imply `IsKBFrameOn b K K.range x`
without the synthesis range inclusion: `K = evenProjLp` has closed range with
`‖K.moorePenrose hK‖ = 1`, `x` is $b$-complete on `K.range`, and `bSynthesisCLM b x` satisfies
`(1 / ‖K.moorePenrose hK‖ ^ 2) * ‖c‖ ^ 2 ≤ ‖bSynthesisCLM b x c‖ ^ 2 ≤ 2 * ‖c‖ ^ 2`, yet `x` is
neither a $K$-$b$-frame on `K.range` nor a global $K$-$b$-frame on `Z`. -/
theorem exists_isBCompleteOn_and_synthesis_bounds_not_isKBFrameOn :
    ∃ (b : ℂ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (hK : IsClosed (K.range : Set (lp (fun _ : ℕ ↦ ℂ) 2)))
      (x : ℕ → lp (fun _ : ℕ ↦ ℂ) 2),
      IsBCompleteOn b K.range x ∧ IsBBesselWithBound b x 2 ∧
        (∀ c : lp (fun _ : ℕ ↦ ℂ) 2,
          (1 / ‖K.moorePenrose hK‖ ^ 2) * ‖c‖ ^ 2 ≤ ‖bSynthesisCLM b x c‖ ^ 2 ∧
            ‖bSynthesisCLM b x c‖ ^ 2 ≤ 2 * ‖c‖ ^ 2) ∧
        ¬ IsKBFrameOn b K K.range x ∧ ¬ IsKBFrame b K x := by
  let Z₀ := lp (fun _ : ℕ ↦ ℂ) 2
  let b : ℂ →L[ℂ] Z₀ →L[ℂ] Z₀ := ContinuousLinearMap.lsmul ℂ ℂ
  have hK : IsClosed (evenProjLp.range : Set Z₀) := isClosed_range_evenProjLp
  let x : ℕ → Z₀ := fun n ↦ lp.single 2 (2 * n) ((n + 1 : ℂ)⁻¹) + lp.single 2 (2 * n + 1) 1
  have hbDual : ∀ (z : Z₀) (n : ℕ),
      bDual b z (x n) = ((n + 1 : ℂ)⁻¹) * z (2 * n) + z (2 * n + 1) := fun z n ↦ by
    have h1 : ⟪(1 : ℂ), bDual b z (x n)⟫_ℂ = ⟪b 1 (x n), z⟫_ℂ := inner_bDual_right b 1 z (x n)
    rw [show ⟪(1 : ℂ), bDual b z (x n)⟫_ℂ = bDual b z (x n) by simp,
      show b 1 (x n) = x n by simp [b], show x n = _ from rfl, inner_add_left,
      lp.inner_single_left, lp.inner_single_left] at h1
    have h1' : bDual b z (x n) =
        z (2 * n) * (starRingEnd ℂ) ((n + 1 : ℂ)⁻¹) + z (2 * n + 1) * (starRingEnd ℂ) 1 := h1
    rw [← RCLike.star_def, star_inv_nat_add_one n, star_one] at h1'
    linear_combination h1'
  have hcomp : IsBCompleteOn b evenProjLp.range x := isBCompleteOn_iff.mpr fun z hz hzero ↦ by
    rcases hz with ⟨w, rfl⟩; ext m
    have hnot_odd : ∀ k : ℕ, ¬ Even (2 * k + 1) := fun _ ⟨k, hk⟩ ↦ by omega
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · have hz0 : bDual b (evenProjLp w) (x n) = 0 := hzero n
      rw [hbDual (evenProjLp w) n, show evenProjLp w (2 * n + 1) = 0 by simp [hnot_odd n],
        add_zero] at hz0
      exact (mul_eq_zero.mp hz0).resolve_left
        (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))
    · change evenProjLp w (2 * n + 1) = 0; simp [hnot_odd n]
  have horth_x : ∀ {i j : ℕ}, i ≠ j → ∀ c d : ℂ, ⟪b c (x i), b d (x j)⟫_ℂ = 0 :=
    fun {i j} hij c d ↦ by
      have h2ne : 2 * i ≠ 2 * j := fun h ↦ hij (Nat.mul_left_cancel two_pos h)
      have h21 : 2 * i ≠ 2 * j + 1 := by omega
      have h12 : 2 * i + 1 ≠ 2 * j := by omega
      simp only [b, ContinuousLinearMap.lsmul_apply, x, inner_smul_left, inner_smul_right,
        inner_add_left, inner_add_right]
      rw [inner_lp_single_single, inner_lp_single_single, inner_lp_single_single,
        inner_lp_single_single]
      simp [h2ne, h21, h12]
  have hnorm_x : ∀ (n : ℕ) (c : ℂ),
      ‖c‖ ^ 2 ≤ ‖b c (x n)‖ ^ 2 ∧ ‖b c (x n)‖ ^ 2 ≤ 2 * ‖c‖ ^ 2 := fun n c ↦ by
    have hinner : ‖b c (x n)‖ ^ 2 = ‖c‖ ^ 2 * (‖((n + 1 : ℂ)⁻¹)‖ ^ 2 + 1) := by
      rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]
      have h21 : 2 * n ≠ 2 * n + 1 := by omega
      simp only [b, ContinuousLinearMap.lsmul_apply, x, inner_smul_left, inner_smul_right,
        inner_add_left, inner_add_right]
      rw [inner_lp_single_single, inner_lp_single_single, inner_lp_single_single,
        inner_lp_single_single]
      simp only [↓reduceIte, h21, h21.symm, star_inv_nat_add_one, star_one, one_mul, add_zero,
        zero_add]
      have hcast : ((n + 1 : ℕ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
      have hnorm_inv : ‖((n + 1 : ℂ)⁻¹)‖ = ((n + 1 : ℝ)⁻¹) := by
        rw [← hcast, norm_inv, RCLike.norm_natCast]; push_cast; rfl
      have hcc : (starRingEnd ℂ) c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]; rfl
      calc c * ((starRingEnd ℂ) c * ((↑n + 1)⁻¹ * (↑n + 1)⁻¹) + (starRingEnd ℂ) c * 1)
          = ((starRingEnd ℂ) c * c) * ((↑n + 1)⁻¹ * (↑n + 1)⁻¹ + 1) := by ring
        _ = ((‖c‖ ^ 2 * ((n + 1 : ℝ)⁻¹ ^ 2 + 1) : ℝ) : ℂ) := by
            rw [hcc]; push_cast; ring
        _ = ((‖c‖ ^ 2 * (‖((n + 1 : ℂ)⁻¹)‖ ^ 2 + 1) : ℝ) : ℂ) := by
            rw [hnorm_inv]
    have hn1 : 1 ≤ ‖(n + 1 : ℂ)‖ := by
      have hcast : ((n + 1 : ℕ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
      rw [← hcast, RCLike.norm_natCast]; exact_mod_cast Nat.succ_pos n
    have hinv_le : ‖((n + 1 : ℂ)⁻¹)‖ ^ 2 ≤ 1 := by
      rw [norm_inv]
      exact (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ hn1) 2).trans_eq (one_pow 2)
    rw [hinner]
    exact ⟨by nlinarith [sq_nonneg ‖c‖, sq_nonneg ‖((n + 1 : ℂ)⁻¹)‖],
      by nlinarith [sq_nonneg ‖c‖]⟩
  have hRiesz : InnerProductSpace.IsGRieszSequenceWithBounds (bOperatorFamily b x) 1 2 := by
    rw [InnerProductSpace.isGRieszSequenceWithBounds_iff]
    refine ⟨zero_lt_one, one_le_two, fun s g ↦ ?_⟩
    simp only [adjoint_bOperatorFamily_apply]
    have hpyth : ‖∑ i ∈ s, b (g i) (x i)‖ ^ 2 = ∑ i ∈ s, ‖b (g i) (x i)‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]; simp_rw [inner_sum]
      have hdiag : ∀ i ∈ s, ∑ j ∈ s, ⟪b (g i) (x i), b (g j) (x j)⟫_ℂ =
          ⟪b (g i) (x i), b (g i) (x i)⟫_ℂ := fun i hi ↦
        Finset.sum_eq_single i (fun j _ hji ↦ horth_x hji.symm (g i) (g j))
          (fun hni ↦ (hni hi).elim)
      rw [Finset.sum_congr rfl hdiag, map_sum]; simp_rw [inner_self_eq_norm_sq]
    rw [hpyth, one_mul, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ ↦ (hnorm_x i (g i)).1,
      Finset.sum_le_sum fun i _ ↦ (hnorm_x i (g i)).2⟩
  have hBess : IsBBesselWithBound b x 2 :=
    isBBesselWithBound_iff_isGBesselWithBound.mpr hRiesz.isGBesselWithBound
  have hsyn_bounds : ∀ c : Z₀,
      (1 / ‖evenProjLp.moorePenrose hK‖ ^ 2) * ‖c‖ ^ 2 ≤ ‖bSynthesisCLM b x c‖ ^ 2 ∧
        ‖bSynthesisCLM b x c‖ ^ 2 ≤ 2 * ‖c‖ ^ 2 := fun c ↦ by
    rw [opNorm_moorePenrose_evenProjLp, one_pow, div_one]
    refine ⟨by rw [bSynthesisCLM_def]; exact hRiesz.le_norm_gSynthesisCLM_sq c, ?_⟩
    calc ‖bSynthesisCLM b x c‖ ^ 2 ≤ (‖bSynthesisCLM b x‖ * ‖c‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((bSynthesisCLM b x).le_opNorm c) 2
      _ ≤ (Real.sqrt 2 * ‖c‖) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hBess.opNorm_bSynthesisCLM_le (norm_nonneg c)) 2
      _ = 2 * ‖c‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hnot_frameOn : ¬ IsKBFrameOn b evenProjLp evenProjLp.range x := fun hOn ↦ by
    obtain ⟨A', B', hAB'⟩ := isKBFrameOn_iff.mp hOn
    obtain ⟨hA'_pos, -, hbounds'⟩ := isKBFrameOnWithBounds_iff.mp hAB'
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt A')⁻¹
    let zN : Z₀ := lp.single 2 (2 * N) 1
    have hzN_K : evenProjLp zN = zN := by
      ext m; by_cases hm : m = 2 * N <;> simp [zN, hm]
    have hlow := (hbounds' ⟨zN, hzN_K⟩).2.1
    have hKzN_norm : ‖evenProjLp.adjoint zN‖ ^ 2 = 1 := by
      rw [isSelfAdjoint_evenProjLp.adjoint_eq, hzN_K]; simp [zN]
    have hsum_zN : HasSum (fun n ↦ ‖bDual b zN (x n)‖ ^ 2) ((((N : ℝ) + 1)⁻¹) ^ 2) := by
      have hf : ‖bDual b zN (x N)‖ ^ 2 = (((N : ℝ) + 1)⁻¹) ^ 2 := by
        have h21 : 2 * N + 1 ≠ 2 * N := by omega
        rw [hbDual zN N]
        simp only [zN, lp.coeFn_single, Pi.single_eq_same, Pi.single_eq_of_ne h21, mul_one,
          add_zero, norm_inv]
        have hcast : ((N + 1 : ℕ) : ℂ) = (N + 1 : ℂ) := by push_cast; rfl
        rw [← hcast, RCLike.norm_natCast]; push_cast; rfl
      refine hf ▸ hasSum_single N fun n hn ↦ ?_
      have h2ne : 2 * n ≠ 2 * N := fun h ↦ hn (Nat.mul_left_cancel two_pos h)
      have h21ne : 2 * n + 1 ≠ 2 * N := by omega
      rw [hbDual zN n]; simp [zN, h2ne, h21ne]
    rw [hKzN_norm, mul_one, hsum_zN.tsum_eq] at hlow
    have hposN : (0 : ℝ) < (N : ℝ) + 1 := Nat.cast_add_one_pos N
    have hsqrt_le : Real.sqrt A' ≤ ((N : ℝ) + 1)⁻¹ := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hposN.le)]; exact Real.sqrt_le_sqrt hlow
    have hprod : Real.sqrt A' * ((N : ℝ) + 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hsqrt_le hposN.le).trans_eq (inv_mul_cancel₀ hposN.ne')
    have hlt : (N : ℝ) + 1 ≤ (Real.sqrt A')⁻¹ := by
      simpa only [mul_one] using (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hA'_pos)).mpr hprod
    linarith
  exact ⟨b, evenProjLp, hK, x, hcomp, hBess, hsyn_bounds, hnot_frameOn, fun hkb ↦ hnot_frameOn
    (let ⟨_, _, h⟩ := isKBFrame_iff.mp hkb; (h.isKBFrameOnWithBounds evenProjLp.range).isKBFrameOn)⟩

end Papers.arxiv_2303_16057
