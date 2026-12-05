module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Arndt, Alexander Denker, Sören
   Dittmer, Nick Heilenkötter, Meira Iske, Tobias Kluth, Peter Maass, Judith Nickel, "Invertible
   residual networks in the context of regularization theory for linear inverse problems",
   arXiv:2306.01335, https://arxiv.org/abs/2306.01335, DOI:
   https://doi.org/10.1088/1361-6420/ad0660. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01335.OneParamNetwork
public import Papers.arxiv_2306_01335.ReLUActivation
public import Papers.arxiv_2306_01335.SoftThresholdTrain
public import Papers.arxiv_2306_01335.SoftThresholdApprox

/-!
# Intended-Domain Joint Witnesses on Infinite-Dimensional `lp 2`

Constructs the non-degenerate compact operator `shiftedHarmonicOp` on `lp (fun _ : ℕ ↦ ℝ) 2`
with `‖shiftedHarmonicOp‖ = 1`, nontrivial kernel (`e_0 ∈ ker`), and explicit countable SVD
(`u n = e_n`, `v n = e_{n+1}`, `σ n = (n + 1)⁻¹`), and jointly instantiates the hypotheses and
convergence/optimality/approximation conclusions of Theorem 3.1, Remark 3.1, repaired Lemma 3.3,
repaired Lemma 4.1, Lemma 4.2, Corollaries 4.1–4.2, repaired Lemma 4.4, repaired Lemma 4.5, and
Lemma 4.6 on a nonzero infinitely supported ground truth
`intendedGroundTruth ∈ (ker shiftedHarmonicOp)ᗮ`.

## Main declarations

* `not_finiteDimensional_l2`, `shiftedHarmonicOp`, `shiftedHarmonicOp_apply`,
  `isSVD_shiftedHarmonicOp`, `isCompactOperator_shiftedHarmonicOp_and_norm`,
  `intendedGroundTruth`, `intendedNoisyObs`, `intendedSchedule`, `intendedSchedule_mem_Ico`,
  `intendedPairData`.
* `intendedDomain_convergence_and_holderRate`, `intendedDomain_spectralFilterWithBias_repaired`,
  `intendedDomain_oneParam_repaired`, `intendedDomain_diagAffine_and_corollaries`,
  `intendedDomain_reluLinear_repaired`, `intendedDomain_softThreshLinear_repaired`,
  `intendedDomain_softThreshApprox_repaired`.

## Source correspondence

Corresponds to `main_1.tex` (`arXiv:2306.01335`) Section 2,
Theorem 3.1, Remark 3.1, Lemma 3.3, Lemmas 4.1–4.2, Corollaries 4.1–4.2, and Lemmas 4.4–4.6.
-/

public section

namespace Papers.arxiv_2306_01335

open Filter Topology
open ContinuousLinearMap (harmonicSvdOp isCompactOperator_harmonicSvdOp_and_norm
  isSVD_harmonicSvdOp not_isCompactOperator_of_isSVD_id opNorm_le_bound spectralDiagOp
  spectralDiagOp_apply_orthonormal spectralFilterOp_def spectralFilterWithBias
  spectralFilterWithBias_apply inner_spectralDiagOp norm_spectralDiagOp_le)
open InnerProductSpace (hasSum_orthonormalDiagOp inner_orthonormalDiagOp norm_orthonormalDiagOp_le
  orthonormalDiagOp orthonormalDiagOp_eq_orthonormalDiagMap)
open scoped InnerProductSpace NNReal

/-! ### Part A: Infinite-Dimensional `lp 2` Intended-Domain Joint Witnesses -/

section ShiftedHarmonic

/-- The Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` is not finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  fun hfin ↦ not_isCompactOperator_of_isSVD_id.2
    (isCompactOperator_id_iff_finiteDimensional.mpr hfin)

private theorem inner_stdL2 (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    ⟪x, HilbertBasis.stdL2Basis n⟫_ℝ = x n := by
  rw [real_inner_comm, ← HilbertBasis.repr_apply_apply, HilbertBasis.stdL2Basis_repr_apply]

private theorem orthonormal_stdL2_succ :
    Orthonormal ℝ (fun n : ℕ ↦ HilbertBasis.stdL2Basis (n + 1)) :=
  HilbertBasis.stdL2Basis.orthonormal.comp Nat.succ Nat.succ_injective

private theorem bddAbove_const_one : BddAbove (Set.range fun _ : ℕ ↦ |(1 : ℝ)|) :=
  ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩

private noncomputable def leftShiftL2 :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  spectralDiagOp orthonormal_stdL2_succ HilbertBasis.stdL2Basis.orthonormal
    (fun _ ↦ (1 : ℝ)) bddAbove_const_one

private theorem leftShiftL2_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    leftShiftL2 x n = x (n + 1) := by
  rw [← inner_stdL2]
  dsimp only [leftShiftL2]
  rw [inner_spectralDiagOp, one_mul, inner_stdL2]

/-- Compact operator on `lp (fun _ : ℕ ↦ ℝ) 2` mapping `e_0 ↦ 0` and
`e_{n+1} ↦ (n + 1)⁻¹ • e_n` for `n : ℕ`. -/
noncomputable def shiftedHarmonicOp :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  harmonicSvdOp.comp leftShiftL2

/-- Coordinate evaluation of `shiftedHarmonicOp`. -/
@[simp, grind =]
theorem shiftedHarmonicOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    shiftedHarmonicOp x n = ((n : ℝ) + 1)⁻¹ * x (n + 1) := by
  change harmonicSvdOp (leftShiftL2 x) n = _
  rw [ContinuousLinearMap.harmonicSvdOp_apply, leftShiftL2_apply]

/-- Explicit countable SVD of `shiftedHarmonicOp` with `u n = e_n`, `v n = e_{n+1}`, and
`σ n = (n + 1)⁻¹`. -/
theorem isSVD_shiftedHarmonicOp :
    shiftedHarmonicOp.IsSVD HilbertBasis.stdL2Basis
      (fun n : ℕ ↦ HilbertBasis.stdL2Basis (n + 1)) (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
  refine ⟨HilbertBasis.stdL2Basis.orthonormal, orthonormal_stdL2_succ,
    fun n ↦ by positivity, ?_, ?_⟩
  · ext x
    rw [Submodule.mem_orthogonal', LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · intro hx
      ext n
      rw [shiftedHarmonicOp_apply, lp.coeFn_zero, Pi.zero_apply]
      have hxn : ⟪x, HilbertBasis.stdL2Basis (n + 1)⟫_ℝ = 0 :=
        hx _ (Submodule.subset_span ⟨n, rfl⟩)
      rw [inner_stdL2] at hxn
      rw [hxn, mul_zero]
    · intro hx z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun r _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hz
      rintro _ ⟨n, rfl⟩
      have h0 : shiftedHarmonicOp x n = 0 := by rw [hx, lp.coeFn_zero, Pi.zero_apply]
      rw [shiftedHarmonicOp_apply] at h0
      rw [inner_stdL2]
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (by positivity))
  · intro x
    refine (HilbertBasis.stdL2Basis.hasSum_repr (shiftedHarmonicOp x)).congr_fun fun n ↦ ?_
    rw [HilbertBasis.stdL2Basis_repr_apply, shiftedHarmonicOp_apply, inner_stdL2]

/-- `shiftedHarmonicOp` is compact on `lp (fun _ : ℕ ↦ ℝ) 2`, has operator norm `1`, and has
nontrivial kernel (`e_0 ∈ ker shiftedHarmonicOp`). -/
theorem isCompactOperator_shiftedHarmonicOp_and_norm :
    IsCompactOperator shiftedHarmonicOp ∧ ‖shiftedHarmonicOp‖ = 1 ∧
      Nontrivial (LinearMap.ker (shiftedHarmonicOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
        lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have hcomp : IsCompactOperator shiftedHarmonicOp :=
    isCompactOperator_harmonicSvdOp_and_norm.1.comp_clm leftShiftL2
  have hnorm_le : ‖shiftedHarmonicOp‖ ≤ 1 := by
    calc
      ‖shiftedHarmonicOp‖ ≤ ‖harmonicSvdOp‖ * ‖leftShiftL2‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := by
        rw [isCompactOperator_harmonicSvdOp_and_norm.2]
        exact mul_le_mul_of_nonneg_left
          (norm_spectralDiagOp_le _ _ _ _ zero_le_one fun _ ↦ by norm_num) zero_le_one
      _ = 1 := one_mul 1
  have hnorm : ‖shiftedHarmonicOp‖ = 1 :=
    le_antisymm hnorm_le (by simpa using isSVD_shiftedHarmonicOp.singularValue_le_opNorm 0)
  have hker : Nontrivial (LinearMap.ker (shiftedHarmonicOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
      lp (fun _ : ℕ ↦ ℝ) 2)) := by
    rw [Submodule.nontrivial_iff_ne_bot, ne_eq, Submodule.eq_bot_iff]
    push Not
    refine ⟨HilbertBasis.stdL2Basis 0, ?_, ?_⟩
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      ext n
      rw [shiftedHarmonicOp_apply, lp.coeFn_zero, Pi.zero_apply, ← inner_stdL2,
        HilbertBasis.stdL2Basis.orthonormal.inner_eq_zero (Nat.zero_ne_add_one n), mul_zero]
    · intro h0
      have h1 := HilbertBasis.stdL2Basis.orthonormal.norm_eq_one 0
      rw [h0, norm_zero] at h1
      norm_num at h1
  exact ⟨hcomp, hnorm, hker⟩

private theorem memℓp_geo_shifted :
    Memℓp (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (2⁻¹ : ℝ) ^ k) 2 := by
  refine memℓp_gen ((summable_geometric_of_lt_one (r := (4⁻¹ : ℝ)) (by norm_num)
    (by norm_num)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_)
  split_ifs with hk
  · rw [ENNReal.toReal_ofNat, norm_zero, Real.zero_rpow two_ne_zero]; positivity
  · have hnn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k := by positivity
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg hnn, Real.rpow_two, ← pow_right_comm]
    norm_num

/-- Nonzero infinitely supported ground truth `x† = (0, 2⁻¹, 2⁻², …)` in
`(ker shiftedHarmonicOp)ᗮ`. -/
noncomputable def intendedGroundTruth : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k ↦ if k = 0 then 0 else (2⁻¹ : ℝ) ^ k, memℓp_geo_shifted⟩

/-- Coordinate evaluation of `intendedGroundTruth`. -/
@[simp, grind =]
theorem intendedGroundTruth_apply (k : ℕ) :
    intendedGroundTruth k = if k = 0 then 0 else (2⁻¹ : ℝ) ^ k := by
  rfl

/-- Right singular coordinates of `intendedGroundTruth`: `⟪x†, e_{n+1}⟫ = (2⁻¹)^(n+1) > 0`. -/
theorem inner_intendedGroundTruth_succ (n : ℕ) :
    ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (n + 1)⟫_ℝ = (2⁻¹ : ℝ) ^ (n + 1) := by
  rw [inner_stdL2, intendedGroundTruth_apply]
  simp only [Nat.succ_ne_zero, ↓reduceIte]

/-- `intendedGroundTruth` is nonzero and belongs to `(ker shiftedHarmonicOp)ᗮ`. -/
theorem intendedGroundTruth_mem_orthogonal_ker :
    intendedGroundTruth ≠ 0 ∧
      intendedGroundTruth ∈ (LinearMap.ker (shiftedHarmonicOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
        lp (fun _ : ℕ ↦ ℝ) 2))ᗮ := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h1 := inner_intendedGroundTruth_succ 0
    rw [h0, inner_zero_left] at h1
    norm_num at h1
  · rw [← isSVD_shiftedHarmonicOp.closure_span_right_eq_orthogonal_ker,
      mem_closure_span_iff_hasSum orthonormal_stdL2_succ]
    refine ⟨fun n ↦ (2⁻¹ : ℝ) ^ (n + 1), ?_⟩
    have hrepr := HilbertBasis.stdL2Basis.hasSum_repr intendedGroundTruth
    rw [← hasSum_nat_add_iff' 1] at hrepr
    simp only [Finset.sum_range_one, HilbertBasis.stdL2Basis_repr_apply,
      intendedGroundTruth_apply, ↓reduceIte, zero_smul, sub_zero] at hrepr
    exact hrepr.congr_fun fun n ↦ by simp only [Nat.succ_ne_zero, ↓reduceIte]

/-- Noisy observation `y^δ = shiftedHarmonicOp x† + δ • e_0` with exact noise magnitude `δ`. -/
noncomputable def intendedNoisyObs (δ : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  shiftedHarmonicOp intendedGroundTruth + δ • HilbertBasis.stdL2Basis 0

/-- Definitional formula for `intendedNoisyObs`. -/
theorem intendedNoisyObs_def :
    intendedNoisyObs = fun δ ↦ shiftedHarmonicOp intendedGroundTruth +
      δ • HilbertBasis.stdL2Basis 0 := by rfl

/-- Evaluation formula for `intendedNoisyObs`. -/
@[simp, grind =]
theorem intendedNoisyObs_apply (δ : ℝ) :
    intendedNoisyObs δ = shiftedHarmonicOp intendedGroundTruth +
      δ • HilbertBasis.stdL2Basis 0 := by rfl

/-- Exact noise bound `‖intendedNoisyObs δ - shiftedHarmonicOp intendedGroundTruth‖ ≤ δ`. -/
theorem norm_intendedNoisyObs_sub_le {δ : ℝ} (hδ : 0 < δ) :
    ‖intendedNoisyObs δ - shiftedHarmonicOp intendedGroundTruth‖ ≤ δ := by
  rw [intendedNoisyObs_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ,
    HilbertBasis.stdL2Basis.orthonormal.norm_eq_one 0, mul_one]

/-- Parameter schedule `L(δ) = max 0 (1 - √δ)` mapping `(0, ∞)` into `[0, 1)`. -/
noncomputable def intendedSchedule (δ : ℝ) : ℝ := max 0 (1 - Real.sqrt δ)

/-- Definitional formula for `intendedSchedule`. -/
theorem intendedSchedule_def : intendedSchedule = fun δ ↦ max 0 (1 - Real.sqrt δ) := by rfl

/-- Evaluation formula for `intendedSchedule`. -/
@[simp, grind =]
theorem intendedSchedule_apply (δ : ℝ) : intendedSchedule δ = max 0 (1 - Real.sqrt δ) := by rfl

/-- For every `δ > 0`, `intendedSchedule δ ∈ [0, 1)`. -/
theorem intendedSchedule_mem_Ico {δ : ℝ} (hδ : 0 < δ) :
    intendedSchedule δ ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_lt zero_lt_one (sub_lt_self 1 (Real.sqrt_pos.mpr hδ))⟩

private theorem tendsto_intendedSchedule : Tendsto intendedSchedule (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun δ : ℝ ↦ max 0 (1 - Real.sqrt δ) :=
    continuous_const.max (continuous_const.sub Real.continuous_sqrt)
  simpa [intendedSchedule_def] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem tendsto_div_one_sub_intendedSchedule :
    Tendsto (fun δ ↦ δ / (1 - intendedSchedule δ)) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hsqrt.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  have hsq_le : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ.2.le
  rw [intendedSchedule_apply, max_eq_right (sub_nonneg.mpr hsq_le), sub_sub_cancel]
  exact (div_eq_of_eq_mul (Real.sqrt_pos.mpr hδ.1).ne'
    (Real.mul_self_sqrt hδ.1.le).symm).symm

private theorem tendsto_mul_sqrt_ciSup_of_le_inv {r : ℝ → ℝ → ℝ}
    (hr : ∀ M ∈ Set.Ico (0 : ℝ) 1, ∀ i : ℕ, |r M (((i : ℝ) + 1)⁻¹ ^ 2)| ≤ (1 - M)⁻¹) :
    Tendsto (fun δ ↦ δ * Real.sqrt (⨆ i : ℕ, |r (intendedSchedule δ) (((i : ℝ) + 1)⁻¹ ^ 2)|))
      (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero'
    (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ mul_nonneg hδ.le (Real.sqrt_nonneg _))
    ?_ tendsto_div_one_sub_intendedSchedule
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  have hM := intendedSchedule_mem_Ico hδ.1
  have h1M_pos : 0 < 1 - intendedSchedule δ := sub_pos.mpr hM.2
  have h1M_le : 1 - intendedSchedule δ ≤ 1 := by linarith [hM.1]
  have hsup : (⨆ i : ℕ, |r (intendedSchedule δ) (((i : ℝ) + 1)⁻¹ ^ 2)|) ≤
      (1 - intendedSchedule δ)⁻¹ := ciSup_le fun i ↦ hr _ hM i
  have hinv_ge : 1 ≤ (1 - intendedSchedule δ)⁻¹ := one_le_inv₀ h1M_pos |>.mpr h1M_le
  have hsqrt_le : Real.sqrt (1 - intendedSchedule δ)⁻¹ ≤ (1 - intendedSchedule δ)⁻¹ :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  calc
    δ * Real.sqrt (⨆ i : ℕ, |r (intendedSchedule δ) (((i : ℝ) + 1)⁻¹ ^ 2)|)
      ≤ δ * Real.sqrt (1 - intendedSchedule δ)⁻¹ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsup) hδ.1.le
    _ ≤ δ * (1 - intendedSchedule δ)⁻¹ := mul_le_mul_of_nonneg_left hsqrt_le hδ.1.le
    _ = δ / (1 - intendedSchedule δ) := (div_eq_mul_inv _ _).symm

private theorem nat_add_one_pow_four_le (n : ℕ) :
    ((n : ℝ) + 1) ^ 4 ≤ 16 * (3 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k <;> norm_num
    · have hkr : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hlin : (k : ℝ) + 2 ≤ (5 / 4 : ℝ) * ((k : ℝ) + 1) := by linarith
      have hpow4 : ((k : ℝ) + 2) ^ 4 ≤ ((5 / 4 : ℝ) * ((k : ℝ) + 1)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hlin 4
      have h625 : ((5 / 4 : ℝ) * ((k : ℝ) + 1)) ^ 4 =
          (625 / 256 : ℝ) * ((k : ℝ) + 1) ^ 4 := by ring
      have hnn4 : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := by positivity
      have hstep : ((k : ℝ) + 2) ^ 4 ≤ 3 * ((k : ℝ) + 1) ^ 4 := by linarith
      push_cast
      calc
        ((k : ℝ) + 1 + 1) ^ 4 = ((k : ℝ) + 2) ^ 4 := by ring
        _ ≤ 3 * ((k : ℝ) + 1) ^ 4 := hstep
        _ ≤ 3 * (16 * (3 : ℝ) ^ (k + 1)) := by linarith
        _ = 16 * (3 : ℝ) ^ (k + 1 + 1) := by rw [pow_succ]; ring

/-- Joint `lp 2` intended-domain witness for Theorem 3.1 and Remark 3.1 (Hölder rate `O(δ^(1/2))`)
on `shiftedHarmonicOp`, `intendedGroundTruth`, `intendedNoisyObs`, and `intendedSchedule`. -/
theorem intendedDomain_convergence_and_holderRate :
    let h := isSVD_shiftedHarmonicOp
    let σ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let f : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun M x ↦
      orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ M)
        (bddAbove_abs_diagAffineWeightOpt h M) x
    have hnorm : ‖shiftedHarmonicOp‖ ≤ 1 := isCompactOperator_shiftedHarmonicOp_and_norm.2.1.le
    have hlip : ∀ M ∈ Set.Ico (0 : ℝ) 1, LipschitzWith M.toNNReal (f M) := fun M hM ↦ by
      simpa only [f, add_zero] using lipschitzWith_diagAffineOpt h hnorm hM.1 0
    HasLocalApproxProperty shiftedHarmonicOp f (fun t : ℝ ↦ t ^ (1 : ℝ)) intendedGroundTruth ∧
      Tendsto (fun δ ↦ if hδ : 0 < δ then
          iResNetReconstruct shiftedHarmonicOp (f (intendedSchedule δ))
            (Real.toNNReal_lt_one.mpr (intendedSchedule_mem_Ico hδ).2)
            (hlip _ (intendedSchedule_mem_Ico hδ)) (intendedNoisyObs δ)
        else intendedGroundTruth) (𝓝[>] 0) (𝓝 intendedGroundTruth) ∧
      ((fun δ ↦ (if hδ : 0 < δ then
          iResNetReconstruct shiftedHarmonicOp (f (intendedSchedule δ))
            (Real.toNNReal_lt_one.mpr (intendedSchedule_mem_Ico hδ).2)
            (hlip _ (intendedSchedule_mem_Ico hδ)) (intendedNoisyObs δ)
        else intendedGroundTruth) - intendedGroundTruth) =O[𝓝[>] 0]
        fun δ : ℝ ↦ δ ^ ((1 : ℝ) / (1 + 1))) := by
  intro h σ f hnorm hlip
  have hsum_full : Summable fun n : ℕ ↦
      ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (n + 1)⟫_ℝ ^ 2 :=
    (h.orthonormal_right.inner_products_summable intendedGroundTruth).congr fun n ↦ by
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  have htail : (fun β : ℝ ↦ ∑' n : ℕ, if σ n ^ 2 ≤ β then
      ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (n + 1)⟫_ℝ ^ 2 else 0) =O[𝓝[>] 0]
      fun β : ℝ ↦ (β ^ (1 : ℝ)) ^ 2 := by
    have hgeo : Summable fun n : ℕ ↦ (3 / 4 : ℝ) ^ (n + 1) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
    refine Asymptotics.IsBigO.of_bound (16 * ∑' n : ℕ, (3 / 4 : ℝ) ^ (n + 1)) ?_
    filter_upwards [eventually_nhdsWithin_of_forall fun _ hβ ↦ hβ] with β (hβ : 0 < β)
    have hnn : 0 ≤ ∑' n : ℕ, if σ n ^ 2 ≤ β then
        ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (n + 1)⟫_ℝ ^ 2 else 0 :=
      tsum_nonneg fun n ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      Real.rpow_one]
    have hsum_lhs : Summable fun n : ℕ ↦ if σ n ^ 2 ≤ β then
        ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (n + 1)⟫_ℝ ^ 2 else 0 :=
      hsum_full.of_nonneg_of_le
        (fun n ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
        (fun n ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
    have hle : (∑' n : ℕ, if σ n ^ 2 ≤ β then
          ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (n + 1)⟫_ℝ ^ 2 else 0) ≤
        ∑' n : ℕ, (16 * β ^ 2) * (3 / 4 : ℝ) ^ (n + 1) := by
      refine hasSum_le (fun n ↦ ?_) hsum_lhs.hasSum (hgeo.mul_left (16 * β ^ 2)).hasSum
      split_ifs with hle
      · rw [inner_intendedGroundTruth_succ]
        have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 4 := by positivity
        have h1 : (σ n ^ 2) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle 2
        have h2 : ((2⁻¹ : ℝ) ^ (n + 1)) ^ 2 = (4⁻¹ : ℝ) ^ (n + 1) := by
          rw [← pow_right_comm]; norm_num
        have h3 : (σ n ^ 2) ^ 2 = (((n : ℝ) + 1) ^ 4)⁻¹ := by
          dsimp only [σ]; rw [← pow_mul, inv_pow]
        have h4 : (4⁻¹ : ℝ) ^ (n + 1) ≤ 16 * (((n : ℝ) + 1) ^ 4)⁻¹ * (3 / 4 : ℝ) ^ (n + 1) := by
          calc
            (4⁻¹ : ℝ) ^ (n + 1)
              = (((n : ℝ) + 1) ^ 4)⁻¹ * (((n : ℝ) + 1) ^ 4 * (4⁻¹ : ℝ) ^ (n + 1)) := by
                field_simp [hpos.ne']
            _ ≤ (((n : ℝ) + 1) ^ 4)⁻¹ * ((16 * (3 : ℝ) ^ (n + 1)) * (4⁻¹ : ℝ) ^ (n + 1)) := by
                gcongr; exact nat_add_one_pow_four_le n
            _ = 16 * (((n : ℝ) + 1) ^ 4)⁻¹ * (3 / 4 : ℝ) ^ (n + 1) := by
                rw [div_eq_mul_inv, mul_pow]; ring
        calc
          ((2⁻¹ : ℝ) ^ (n + 1)) ^ 2 = (4⁻¹ : ℝ) ^ (n + 1) := h2
          _ ≤ 16 * (σ n ^ 2) ^ 2 * (3 / 4 : ℝ) ^ (n + 1) := by rwa [h3]
          _ ≤ 16 * β ^ 2 * (3 / 4 : ℝ) ^ (n + 1) := by gcongr
      · positivity
    calc
      (∑' n : ℕ, if σ n ^ 2 ≤ β then
          ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (n + 1)⟫_ℝ ^ 2 else 0)
        ≤ ∑' n : ℕ, (16 * β ^ 2) * (3 / 4 : ℝ) ^ (n + 1) := hle
      _ = (16 * β ^ 2) * ∑' n : ℕ, (3 / 4 : ℝ) ^ (n + 1) := tsum_mul_left
      _ = 16 * (∑' n : ℕ, (3 / 4 : ℝ) ^ (n + 1)) * β ^ 2 := by ring
  have happrox : HasLocalApproxProperty shiftedHarmonicOp f (fun t : ℝ ↦ t ^ (1 : ℝ))
      intendedGroundTruth := by
    rw [hasLocalApproxProperty_iff_exists_bound]
    obtain ⟨C, hC⟩ := htail.bound
    have h1sub : Tendsto (fun M : ℝ ↦ 1 - M) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, eventually_nhdsWithin_of_forall fun _ h ↦ sub_pos.mpr h⟩
      have hcont : Continuous fun M : ℝ ↦ (1 : ℝ) - M := continuous_const.sub continuous_id
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    refine ⟨Real.isIndexFunction_rpow zero_lt_one, Real.sqrt (max C 0), Real.sqrt_nonneg _, ?_⟩
    filter_upwards [h1sub.eventually hC, Ico_mem_nhdsLT zero_lt_one] with
      M hMC (hM : M ∈ Set.Ico (0 : ℝ) 1)
    have h1M_pos : 0 < 1 - M := sub_pos.mpr hM.2
    have hnn_tail : 0 ≤ ∑' n : ℕ, if σ n ^ 2 ≤ 1 - M then
        ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (n + 1)⟫_ℝ ^ 2 else 0 :=
      tsum_nonneg fun n ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn_tail, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), Real.rpow_one] at hMC
    have htail_le : (∑' n : ℕ, if σ n ^ 2 ≤ 1 - M then
        ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (n + 1)⟫_ℝ ^ 2 else 0) ≤
        max C 0 * (1 - M) ^ 2 :=
      hMC.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
    have hf_map : f M intendedGroundTruth = InnerProductSpace.orthonormalDiagMap
        (fun n : ℕ ↦ HilbertBasis.stdL2Basis (n + 1)) (fun j s ↦ diagAffineWeightOpt σ M j * s)
        intendedGroundTruth :=
      orthonormalDiagOp_eq_orthonormalDiagMap h.orthonormal_right _ _ _
    have hsum_g : Summable fun j : ℕ ↦
        (diagAffineWeightOpt σ M j * ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (j + 1)⟫_ℝ) ^
          2 := by
      refine (hsum_full.mul_left 1).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ ?_
      rw [one_mul, mul_pow]
      have hwj : |diagAffineWeightOpt σ M j| ≤ 1 :=
        (abs_diagAffineWeightOpt_le h hnorm hM.1 j).trans hM.2.le
      have hwsq : diagAffineWeightOpt σ M j ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact (pow_le_one₀ (abs_nonneg _) hwj)
      exact mul_le_of_le_one_left (sq_nonneg _) hwsq
    have hhasSum := hasSum_norm_sq_gramOp_sub_diagPhi h intendedGroundTruth_mem_orthogonal_ker.2
      hsum_g
    have hphi_eq : iResNetPhi (f M) intendedGroundTruth =
        iResNetPhi (InnerProductSpace.orthonormalDiagMap
          (fun n : ℕ ↦ HilbertBasis.stdL2Basis (n + 1)) (fun j s ↦ diagAffineWeightOpt σ M j * s))
          intendedGroundTruth := by
      rw [iResNetPhi_apply, iResNetPhi_apply, hf_map]
    have htail_sum : Summable fun j : ℕ ↦ if σ j ^ 2 ≤ 1 - M then
        ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (j + 1)⟫_ℝ ^ 2 else 0 :=
      hsum_full.of_nonneg_of_le (fun j ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
    have hnorm_sq : ‖gramOp shiftedHarmonicOp intendedGroundTruth -
        iResNetPhi (f M) intendedGroundTruth‖ ^ 2 ≤
        (Real.sqrt (max C 0) * ((1 - M) * (1 - M) ^ (1 : ℝ))) ^ 2 := by
      rw [hphi_eq]
      have hsum_le := hasSum_le (fun j ↦ ?_) hhasSum (htail_sum.hasSum.mul_left ((1 - M) ^ 2))
      · calc
          ‖gramOp shiftedHarmonicOp intendedGroundTruth -
              iResNetPhi (InnerProductSpace.orthonormalDiagMap
                (fun n : ℕ ↦ HilbertBasis.stdL2Basis (n + 1))
                (fun j s ↦ diagAffineWeightOpt σ M j * s)) intendedGroundTruth‖ ^ 2
            ≤ (1 - M) ^ 2 * ∑' j : ℕ, if σ j ^ 2 ≤ 1 - M then
                ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (j + 1)⟫_ℝ ^ 2 else 0 := hsum_le
          _ ≤ (1 - M) ^ 2 * (max C 0 * (1 - M) ^ 2) :=
              mul_le_mul_of_nonneg_left htail_le (sq_nonneg _)
          _ = (Real.sqrt (max C 0) * ((1 - M) * (1 - M) ^ (1 : ℝ))) ^ 2 := by
              rw [Real.rpow_one, mul_pow, mul_pow, Real.sq_sqrt (le_max_right C 0)]; ring
      · rw [diagAffineWeightOpt_apply]
        by_cases hj : σ j ^ 2 ≤ 1 - M
        · simp only [hj, ↓reduceIte]
          have hmin : min (1 - σ j ^ 2) M = M := min_eq_right (by linarith)
          rw [hmin, show (M * ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (j + 1)⟫_ℝ -
              (1 - σ j ^ 2) * ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (j + 1)⟫_ℝ) ^ 2 =
              (1 - M - σ j ^ 2) ^ 2 *
                ⟪intendedGroundTruth, HilbertBasis.stdL2Basis (j + 1)⟫_ℝ ^ 2 by ring]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (by linarith) (by linarith [sq_nonneg (σ j)]) 2
        · simp only [hj, ↓reduceIte, mul_zero]
          have hmin : min (1 - σ j ^ 2) M = 1 - σ j ^ 2 := min_eq_left (by linarith)
          rw [hmin, sub_self, zero_pow two_ne_zero]
    have hrhs_nn : 0 ≤ Real.sqrt (max C 0) * ((1 - M) * (1 - M) ^ (1 : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg h1M_pos.le (Real.rpow_nonneg h1M_pos.le _))
    simpa only [Real.rpow_one] using
      (pow_le_pow_iff_left₀ (norm_nonneg _) hrhs_nn two_ne_zero).mp hnorm_sq
  have htheta : (fun δ : ℝ ↦ 1 - intendedSchedule δ) =Θ[𝓝[>] 0]
      fun δ : ℝ ↦ δ ^ ((1 : ℝ) / (1 + 1)) := by
    refine Asymptotics.IsTheta.of_norm_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hsq_le : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ.2.le
    rw [intendedSchedule_apply, max_eq_right (sub_nonneg.mpr hsq_le), sub_sub_cancel]
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hδ.1.le _), Real.sqrt_eq_rpow]
    norm_num
  exact ⟨happrox,
    tendsto_iResNetReconstruct_of_hasLocalApproxProperty shiftedHarmonicOp rfl
      (fun _ hδ ↦ norm_intendedNoisyObs_sub_le hδ) hlip happrox
      (fun _ hδ ↦ intendedSchedule_mem_Ico hδ) tendsto_intendedSchedule
      tendsto_div_one_sub_intendedSchedule,
    isBigO_iResNetReconstruct_rpow shiftedHarmonicOp rfl
      (fun _ hδ ↦ norm_intendedNoisyObs_sub_le hδ) hlip zero_lt_one happrox
      (fun _ hδ ↦ intendedSchedule_mem_Ico hδ) htheta⟩

/-- Joint `lp 2` intended-domain witness for repaired Lemma 3.3
(`tendsto_spectralFilterWithBias_repaired`) with genuinely nonzero bias
`diagAffineReconstructBiasVec` and `squaredSoftTSVDFilter` on `shiftedHarmonicOp`. -/
theorem intendedDomain_spectralFilterWithBias_repaired :
    let h := isSVD_shiftedHarmonicOp
    let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ HilbertBasis.stdL2Basis (n + 1)
    let σ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let μ : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ (n + 2)
    let b : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun M ↦ diagAffineReconstructBiasVec v σ M μ
    Tendsto (fun δ ↦ if hδ : 0 < δ then
        spectralFilterWithBias (b (intendedSchedule δ)) h
          (squaredSoftTSVDFilter (intendedSchedule δ))
          (h.bddAbove_abs_mul_singularValue (h.isPiecewiseContinuousOn_bddAbove_abs
            (squaredSoftTSVDFilter_isPiecewiseContinuousOn shiftedHarmonicOp
              (intendedSchedule_mem_Ico hδ)))) (intendedNoisyObs δ)
      else intendedGroundTruth) (𝓝[>] 0) (𝓝 intendedGroundTruth) := by
  intro h v σ μ b
  have hμ : Summable fun n : ℕ ↦ μ n ^ 2 :=
    ((summable_geometric_of_lt_one (r := (4⁻¹ : ℝ)) (by norm_num) (by norm_num)).comp_injective
      (fun _ _ hij ↦ Nat.add_right_cancel hij : Function.Injective fun n : ℕ ↦ n + 2)).congr
      fun n ↦ by dsimp only [μ]; rw [← pow_right_comm]; norm_num
  have hparam := tendsto_mul_sqrt_ciSup_of_le_inv (r := squaredSoftTSVDFilter) fun M hM i ↦ by
    have hden : 0 < 1 - M := sub_pos.mpr hM.2
    rw [squaredSoftTSVDFilter_apply, abs_of_pos (inv_pos.mpr (hden.trans_le (le_max_right _ _)))]
    exact inv_anti₀ hden (le_max_right _ _)
  exact tendsto_spectralFilterWithBias_repaired h squaredSoftTSVDFilter b
    (fun M hM ↦ squaredSoftTSVDFilter_isPiecewiseContinuousOn shiftedHarmonicOp hM)
    (fun j ↦ tendsto_squaredSoftTSVDFilter (sq_pos_of_pos (h.singularValue_pos j)))
    zero_lt_one (fun M hM j ↦ mul_abs_squaredSoftTSVDFilter_le_one hM.2 (σ j ^ 2))
    (tendsto_norm_diagAffineReconstructBiasVec h.orthonormal_right σ h.singularValue_pos hμ)
    intendedGroundTruth_mem_orthogonal_ker.2 (fun _ hδ ↦ norm_intendedNoisyObs_sub_le hδ)
    (fun _ hδ ↦ intendedSchedule_mem_Ico hδ) tendsto_intendedSchedule hparam

/-- Joint `lp 2` intended-domain witness for repaired Lemma 4.1: unique global training minimizer
`k = L` for every `L ∈ [0, 1)` and convergence of `iResNetReconstruct` on `shiftedHarmonicOp`. -/
theorem intendedDomain_oneParam_repaired (L : ℝ) (hL : L ∈ Set.Ico (0 : ℝ) 1) :
    let xData : Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2 := fun _ ↦ intendedGroundTruth
    let S : Set ℝ := {k : ℝ | LipschitzWith L.toNNReal (oneParamMap shiftedHarmonicOp k)}
    have hnorm : ‖shiftedHarmonicOp‖ ≤ 1 := isCompactOperator_shiftedHarmonicOp_and_norm.2.1.le
    (L ∈ S ∧ IsMinOn (fun k ↦ approxTrainingLoss shiftedHarmonicOp
          (oneParamMap shiftedHarmonicOp k) xData) S L ∧
        ∀ k ∈ S, approxTrainingLoss shiftedHarmonicOp (oneParamMap shiftedHarmonicOp k) xData ≤
          approxTrainingLoss shiftedHarmonicOp (oneParamMap shiftedHarmonicOp L) xData → k = L) ∧
      Tendsto (fun δ ↦ if hδ : 0 < δ then
          iResNetReconstruct shiftedHarmonicOp (oneParamMap shiftedHarmonicOp (intendedSchedule δ))
            (Real.toNNReal_lt_one.mpr (intendedSchedule_mem_Ico hδ).2)
            (lipschitzWith_oneParamMap_of_opNorm_le_one shiftedHarmonicOp hnorm
              (intendedSchedule_mem_Ico hδ).1) (intendedNoisyObs δ)
        else intendedGroundTruth) (𝓝[>] 0) (𝓝 intendedGroundTruth) := by
  intro xData S hnorm
  have hid : ‖ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) - gramOp shiftedHarmonicOp‖ = 1 :=
    norm_id_sub_gramOp_eq_one_of_ker_nontrivial shiftedHarmonicOp hnorm
      isCompactOperator_shiftedHarmonicOp_and_norm.2.2
  have hdata : ∃ i : Fin 1, gramOp shiftedHarmonicOp (xData i) ≠ xData i := by
    refine ⟨0, fun heq ↦ ?_⟩
    have hc := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ⟪z, HilbertBasis.stdL2Basis 2⟫_ℝ) heq
    dsimp only [xData] at hc
    rw [inner_gramOp_right isSVD_shiftedHarmonicOp intendedGroundTruth 1,
      inner_intendedGroundTruth_succ 1] at hc
    norm_num at hc
  exact ⟨isMinOn_and_unique_oneParam_approxTrainingLoss shiftedHarmonicOp hid hL xData hdata,
    tendsto_iResNetReconstruct_oneParam isSVD_shiftedHarmonicOp hnorm
      intendedGroundTruth_mem_orthogonal_ker.2 rfl (fun _ hδ ↦ norm_intendedNoisyObs_sub_le hδ)
      (fun _ hδ ↦ intendedSchedule_mem_Ico hδ) tendsto_intendedSchedule
      tendsto_div_one_sub_intendedSchedule⟩

/-- Two-sample dataset `![2 • x†, -x†]` on `lp (fun _ : ℕ ↦ ℝ) 2` having strictly positive,
strictly negative, and non-constant coordinates in every singular mode `e_{j+1}`. -/
noncomputable def intendedPairData : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
  ![(2 : ℝ) • intendedGroundTruth, -intendedGroundTruth]

/-- Definitional formula for `intendedPairData`. -/
theorem intendedPairData_def :
    intendedPairData = ![(2 : ℝ) • intendedGroundTruth, -intendedGroundTruth] := by
  rfl

/-- Evaluation formula for `intendedPairData` at sample index `i : Fin 2`. -/
@[simp, grind =]
theorem intendedPairData_apply (i : Fin 2) :
    intendedPairData i = (![(2 : ℝ) • intendedGroundTruth, -intendedGroundTruth] :
      Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2) i := by
  rfl

private theorem intendedPairData_inner_0 (j : ℕ) :
    ⟪intendedPairData 0, HilbertBasis.stdL2Basis (j + 1)⟫_ℝ = (2⁻¹ : ℝ) ^ j := by
  change ⟪(2 : ℝ) • intendedGroundTruth, HilbertBasis.stdL2Basis (j + 1)⟫_ℝ = _
  rw [real_inner_smul_left, inner_intendedGroundTruth_succ, pow_succ']; ring

private theorem intendedPairData_inner_1 (j : ℕ) :
    ⟪intendedPairData 1, HilbertBasis.stdL2Basis (j + 1)⟫_ℝ = -((2⁻¹ : ℝ) ^ (j + 1)) := by
  change ⟪-intendedGroundTruth, HilbertBasis.stdL2Basis (j + 1)⟫_ℝ = _
  rw [inner_neg_left, inner_intendedGroundTruth_succ]

/-- Joint `lp 2` intended-domain witness for Lemma 4.2, Corollary 4.1, and Corollary 4.2 on
`shiftedHarmonicOp` with an explicit `N = 2` dataset having nonzero variance and nonzero mean in
every singular mode. -/
theorem intendedDomain_diagAffine_and_corollaries (L : ℝ) (hL : L ∈ Set.Ico (0 : ℝ) 1) :
    let h := isSVD_shiftedHarmonicOp
    let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ HilbertBasis.stdL2Basis (n + 1)
    let σ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let μ := datasetMeanCoord intendedPairData v
    let WOpt := orthonormalDiagOp h.orthonormal_right
      (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L)
    let bOpt := diagAffineBiasVec v σ L μ
    let C : Set ((lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) × lp (fun _ : ℕ ↦ ℝ) 2) :=
      {p | IsDiagAffineParam h.orthonormal_right p.1 p.2 ∧
        LipschitzWith L.toNNReal (fun x ↦ p.1 x + p.2)}
    have hnorm : ‖shiftedHarmonicOp‖ ≤ 1 := isCompactOperator_shiftedHarmonicOp_and_norm.2.1.le
    ((WOpt, bOpt) ∈ C ∧
        IsMinOn (fun p ↦ approxTrainingLoss shiftedHarmonicOp (fun x ↦ p.1 x + p.2)
          intendedPairData) C (WOpt, bOpt) ∧
        ∀ p ∈ C, approxTrainingLoss shiftedHarmonicOp (fun x ↦ p.1 x + p.2) intendedPairData ≤
          approxTrainingLoss shiftedHarmonicOp (fun x ↦ WOpt x + bOpt) intendedPairData →
          p = (WOpt, bOpt)) ∧
      Tendsto (fun δ ↦ if hδ : 0 < δ then
          iResNetReconstruct shiftedHarmonicOp
            (fun z ↦ orthonormalDiagOp h.orthonormal_right
              (diagAffineWeightOpt σ (intendedSchedule δ))
              (bddAbove_abs_diagAffineWeightOpt h (intendedSchedule δ)) z +
              diagAffineBiasVec v σ (intendedSchedule δ) μ)
            (Real.toNNReal_lt_one.mpr (intendedSchedule_mem_Ico hδ).2)
            (lipschitzWith_diagAffineOpt h hnorm (intendedSchedule_mem_Ico hδ).1 _)
            (intendedNoisyObs δ)
        else intendedGroundTruth) (𝓝[>] 0) (𝓝 intendedGroundTruth) ∧
      approxPropertySet shiftedHarmonicOp
        (fun M x ↦ orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ M)
          (bddAbove_abs_diagAffineWeightOpt h M) x + diagAffineBiasVec v σ M μ) =
        ((LinearMap.ker (shiftedHarmonicOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
          lp (fun _ : ℕ ↦ ℝ) 2))ᗮ : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro h v σ μ WOpt bOpt C hnorm
  have hdata : ∀ j : ℕ, ∃ i : Fin 2, ⟪intendedPairData i, v j⟫_ℝ ≠
      datasetMeanCoord intendedPairData (fun n ↦ HilbertBasis.stdL2Basis (n + 1)) j :=
    fun j ↦ by
      refine ⟨0, ?_⟩
      rw [datasetMeanCoord_apply, Fin.sum_univ_two, intendedPairData_inner_0,
        intendedPairData_inner_1]
      have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ j := by positivity
      rw [pow_succ']
      intro heq
      linarith
  have hμ : Summable fun j ↦
      datasetMeanCoord intendedPairData (fun n ↦ HilbertBasis.stdL2Basis (n + 1)) j ^ 2 :=
    summable_datasetMeanCoord_sq intendedPairData h.orthonormal_right
  have hparam := tendsto_mul_sqrt_ciSup_of_le_inv (r := squaredSoftTSVDFilter) fun M hM i ↦ by
    have hden : 0 < 1 - M := sub_pos.mpr hM.2
    rw [squaredSoftTSVDFilter_apply, abs_of_pos (inv_pos.mpr (hden.trans_le (le_max_right _ _)))]
    exact inv_anti₀ hden (le_max_right _ _)
  exact ⟨isMinOn_and_unique_diagAffine_approxTrainingLoss h hnorm hL intendedPairData hdata,
    tendsto_iResNetReconstruct_diagAffine_via_filter h hnorm hμ
      intendedGroundTruth_mem_orthogonal_ker.2 (fun _ hδ ↦ norm_intendedNoisyObs_sub_le hδ)
      (fun _ hδ ↦ intendedSchedule_mem_Ico hδ) tendsto_intendedSchedule hparam,
    approxPropertySet_diagAffine_eq_orthogonal_ker h hμ⟩

/-- Joint `lp 2` intended-domain witness for repaired Lemma 4.4 on `shiftedHarmonicOp`
(`‖shiftedHarmonicOp‖ = 1`, `σ_0 = 1`) using `intendedPairData` (which has both strictly positive
and strictly negative coordinates in every mode) and end-to-end ReLU convergence on
`intendedGroundTruth`. -/
theorem intendedDomain_reluLinear_repaired (L : ℝ) (hL : L ∈ Set.Ico (0 : ℝ) 1) :
    let h := isSVD_shiftedHarmonicOp
    let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ HilbertBasis.stdL2Basis (n + 1)
    let σ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let WOpt := orthonormalDiagOp h.orthonormal_right
      (diagAffineWeightOpt σ L) (bddAbove_abs_diagAffineWeightOpt h L)
    let C : Set (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :=
      {W | IsDiagLinearParam h.orthonormal_right W ∧
        LipschitzWith L.toNNReal (reluLinearResidual v W)}
    have hnorm : ‖shiftedHarmonicOp‖ ≤ 1 := isCompactOperator_shiftedHarmonicOp_and_norm.2.1.le
    (WOpt ∈ C ∧
        IsMinOn (fun W ↦ approxTrainingLoss shiftedHarmonicOp (reluLinearResidual v W)
          intendedPairData) C WOpt ∧
        ∀ W ∈ C, approxTrainingLoss shiftedHarmonicOp (reluLinearResidual v W) intendedPairData ≤
          approxTrainingLoss shiftedHarmonicOp (reluLinearResidual v WOpt) intendedPairData →
          W = WOpt) ∧
      Tendsto (fun δ ↦ if hδ : 0 < δ then
          iResNetReconstruct shiftedHarmonicOp (reluLinearResidual v
            (orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ (intendedSchedule δ))
              (bddAbove_abs_diagAffineWeightOpt h (intendedSchedule δ))))
            (Real.toNNReal_lt_one.mpr (intendedSchedule_mem_Ico hδ).2)
            (lipschitzWith_reluLinearOpt h hnorm (intendedSchedule_mem_Ico hδ).1)
            (intendedNoisyObs δ)
        else intendedGroundTruth) (𝓝[>] 0) (𝓝 intendedGroundTruth) := by
  intro h v σ WOpt C hnorm
  have hpos : ∀ j : ℕ, ∃ i : Fin 2, 0 < ⟪intendedPairData i, v j⟫_ℝ := fun j ↦
    ⟨0, by rw [intendedPairData_inner_0]; positivity⟩
  have huniq : L = 0 ∨ ∀ j : ℕ, σ j < 1 ∨ ∃ i : Fin 2, ⟪intendedPairData i, v j⟫_ℝ < 0 :=
    Or.inr fun j ↦ Or.inr
      ⟨1, by rw [intendedPairData_inner_1]; exact neg_lt_zero.mpr (by positivity)⟩
  have hcone : ∀ j : ℕ, σ j < 1 → 0 ≤ ⟪intendedGroundTruth, v j⟫_ℝ := fun j _ ↦ by
    rw [inner_intendedGroundTruth_succ]; positivity
  exact ⟨isMinOn_and_unique_reluLinear_approxTrainingLoss h hnorm hL intendedPairData hpos huniq,
    tendsto_iResNetReconstruct_reluLinearOpt h hnorm intendedGroundTruth_mem_orthogonal_ker.2
      hcone rfl (fun _ hδ ↦ norm_intendedNoisyObs_sub_le hδ)
      (fun _ hδ ↦ intendedSchedule_mem_Ico hδ) tendsto_intendedSchedule
      tendsto_div_one_sub_intendedSchedule⟩

/-- Joint `lp 2` intended-domain witness for repaired Lemma 4.5 (`N = 1`) on `shiftedHarmonicOp`
(`‖shiftedHarmonicOp‖ = 1`) with strictly positive thresholds `α j = (L / 2) * (2⁻¹)^(j + 1)`. -/
theorem intendedDomain_softThreshLinear_repaired (L : ℝ) (hL : L ∈ Set.Ioo (0 : ℝ) 1) :
    let h := isSVD_shiftedHarmonicOp
    let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ HilbertBasis.stdL2Basis (n + 1)
    let σ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let α : ℕ → ℝ := fun j ↦ (L / 2) * (2⁻¹ : ℝ) ^ (j + 1)
    let xData : Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2 := fun _ ↦ intendedGroundTruth
    let pL := softThreshActiveRatio xData v α L
    let WOpt := orthonormalDiagOp h.orthonormal_right (softThreshWeightOpt σ α pL L)
      (bddAbove_abs_softThreshWeightOpt h (fun j ↦ by dsimp only [α]; have := hL.1; positivity)
        (softThreshActiveRatio_nonneg xData v α L) L)
    let C : Set (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :=
      {W | IsDiagLinearParam h.orthonormal_right W ∧
        LipschitzWith L.toNNReal (softThreshLinearResidual v α W)}
    (∀ j : ℕ, 0 < α j) ∧ WOpt ∈ C ∧
      IsMinOn (fun W ↦ approxTrainingLoss shiftedHarmonicOp
        (softThreshLinearResidual v α W) xData) C WOpt := by
  intro h v σ α xData pL WOpt C
  have hα_pos : ∀ j : ℕ, 0 < α j := fun j ↦ by dsimp only [α]; have := hL.1; positivity
  have hdata : ∀ j : ℕ, α j / L < |⟪xData 0, v j⟫_ℝ| := fun j ↦ by
    dsimp only [α, xData]
    rw [inner_intendedGroundTruth_succ, abs_of_pos (by positivity),
      show (L / 2) * (2⁻¹ : ℝ) ^ (j + 1) / L = (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ (j + 1) by
        field_simp [hL.1.ne']]
    have hpow : (0 : ℝ) < (2⁻¹ : ℝ) ^ (j + 1) := by positivity
    linarith
  exact ⟨hα_pos, isMinOn_softThreshLinear_approxTrainingLoss_single h
    isCompactOperator_shiftedHarmonicOp_and_norm.2.1.le hL (fun j ↦ (hα_pos j).le) xData hdata⟩

/-- Joint `lp 2` intended-domain witness for Lemma 4.6 (`hasLocalApproxProperty_softThreshOpt`
and `approxPropertySet_softThreshOpt_eq_orthogonal_ker`) on `shiftedHarmonicOp`
(`‖shiftedHarmonicOp‖ = 1`) with thresholds `α L j = (1 - L) ^ 2 * (2⁻¹) ^ (j + 1)` and
rate `β L = (1 - L) ^ 2 = (1 - L) * id (1 - L)`. -/
theorem intendedDomain_softThreshApprox_repaired :
    let h := isSVD_shiftedHarmonicOp
    let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ HilbertBasis.stdL2Basis (n + 1)
    let σ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let xData : Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2 := fun _ ↦ intendedGroundTruth
    let α : ℝ → ℕ → ℝ := fun L j ↦ (1 - L) ^ 2 * (2⁻¹ : ℝ) ^ (j + 1)
    let WSeq : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := fun L ↦
      orthonormalDiagOp h.orthonormal_right
        (softThreshWeightOpt σ (α L) (softThreshActiveRatio xData v (α L) L) L)
        (bddAbove_abs_softThreshWeightOpt h (fun j ↦ by dsimp only [α]; positivity)
          (softThreshActiveRatio_nonneg xData v (α L) L) L)
    (∃ ψtilde : ℝ → ℝ, HasLocalApproxProperty shiftedHarmonicOp
        (fun L ↦ softThreshLinearResidual v (α L) (WSeq L)) ψtilde intendedGroundTruth) ∧
      approxPropertySet shiftedHarmonicOp (fun L ↦ softThreshLinearResidual v (α L) (WSeq L)) =
        ((LinearMap.ker (shiftedHarmonicOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
          lp (fun _ : ℕ ↦ ℝ) 2))ᗮ : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro h v σ xData α WSeq
  let β : ℝ → ℝ := fun L ↦ (1 - L) ^ 2
  have hdata : ∀ j : ℕ, ∃ i : Fin 1, ⟪xData i, v j⟫_ℝ ≠ 0 := fun j ↦
    ⟨0, by dsimp only [xData]; rw [inner_intendedGroundTruth_succ]; positivity⟩
  have hα_nonneg : ∀ L j, 0 ≤ α L j := fun L j ↦ by dsimp only [α]; positivity
  have hratio : ∀ j : ℕ, softThreshFullRatio xData v j = (2⁻¹ : ℝ) ^ (j + 1) := fun j ↦ by
    dsimp only [xData]
    rw [softThreshFullRatio_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.sum_singleton, inner_intendedGroundTruth_succ,
      abs_of_pos (by positivity), sq, mul_div_cancel_right₀ _ (by positivity)]
  have hα_bound : ∀ᶠ L in 𝓝[<] 1,
      0 ≤ β L ∧ ∀ j, α L j ≤ softThreshFullRatio xData v j * β L :=
    Eventually.of_forall fun L ↦ ⟨sq_nonneg _, fun j ↦ by
      dsimp only [α, β]; rw [hratio j]; ring_nf; exact le_rfl⟩
  have hβ_rate : β =O[𝓝[<] 1] fun L ↦ (1 - L) * id (1 - L) :=
    (Asymptotics.isBigO_refl β _).congr_right fun L ↦ by dsimp only [β, id]; ring
  exact ⟨hasLocalApproxProperty_softThreshOpt h xData hdata α hα_nonneg β id
      Real.isIndexFunction_id hα_bound hβ_rate intendedGroundTruth_mem_orthogonal_ker.2,
    approxPropertySet_softThreshOpt_eq_orthogonal_ker h xData hdata α hα_nonneg β id
      Real.isIndexFunction_id hα_bound hβ_rate⟩

end ShiftedHarmonic

end Papers.arxiv_2306_01335
