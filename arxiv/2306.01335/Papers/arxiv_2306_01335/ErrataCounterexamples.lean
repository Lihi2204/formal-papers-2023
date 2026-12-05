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

public import Papers.arxiv_2306_01335.IntendedDomain

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies

Provides four compiling genuine-carrier disproofs for `README.md#formalization-notes`,
satisfying all standing assumptions of Section 2 (`‖Atilde‖ = 1`, `Atilde.IsSVD u v σ`, real
Hilbert spaces) and all local assumptions of the un-repaired source statements:

- `counterexample_lemma_3_3_unsquared_param` (Lemma 3.3, unsquared `(3.20)`),
- `counterexample_lemma_4_1_subnorm` (Lemma 4.1, finite-dimensional compact and
  infinite-dimensional bounded `IsSVD` sub-unit `‖id - gramOp Atilde‖` witnesses),
- `counterexample_lemma_4_4_unit_singularValue` (Lemma 4.4 non-uniqueness, `(4.16)` filter
  mismatch on `WAlt`, and `(4.17)` negative-coordinate membership at `σ_0 = 1`),
- `counterexample_lemma_4_5_unequal_active` (Lemma 4.5 strict suboptimality of `WOpt` under
  unequal active sample magnitudes at `N = 2`).

## Main declarations

* `oddPowSvdOp`, `oddPowSvdOp_apply`, `isSVD_oddPowSvdOp`,
  `isCompactOperator_oddPowSvdOp_and_norm`.
* `counterexample_lemma_3_3_unsquared_param`, `counterexample_lemma_4_1_subnorm`,
  `counterexample_lemma_4_4_unit_singularValue`, `counterexample_lemma_4_5_unequal_active`.

## Source correspondence

Corresponds to `main_1.tex` (`arXiv:2306.01335`) Lemma 3.3
(`(3.20)`), Lemma 4.1, Lemma 4.4 (`(4.16)`–`(4.17)`), and Lemma 4.5.
-/

public section

namespace Papers.arxiv_2306_01335

open Filter Topology
open ContinuousLinearMap (harmonicSvdOp isCompactOperator_harmonicSvdOp_and_norm
  isSVD_harmonicSvdOp opNorm_le_bound spectralDiagOp_apply_orthonormal spectralFilterOp_def
  spectralFilterWithBias spectralFilterWithBias_apply)
open InnerProductSpace (hasSum_orthonormalDiagOp inner_orthonormalDiagOp norm_orthonormalDiagOp_le
  orthonormalDiagOp)
open scoped ENNReal InnerProductSpace NNReal

private theorem inner_stdL2 (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    ⟪x, HilbertBasis.stdL2Basis n⟫_ℝ = x n := by
  rw [real_inner_comm, ← HilbertBasis.repr_apply_apply, HilbertBasis.stdL2Basis_repr_apply]

private theorem hasSum_sq_norm_inner_stdL2 (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasSum (fun n : ℕ ↦ ‖⟪x, HilbertBasis.stdL2Basis n⟫_ℝ‖ ^ 2) (‖x‖ ^ 2) := by
  have horth : Pairwise fun i j : ℕ ↦
      ⟪HilbertBasis.stdL2Basis.repr x i • HilbertBasis.stdL2Basis i,
        HilbertBasis.stdL2Basis.repr x j • HilbertBasis.stdL2Basis j⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp only
    rw [inner_smul_left, inner_smul_right,
      HilbertBasis.stdL2Basis.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
  refine (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth
    (HilbertBasis.stdL2Basis.hasSum_repr x)).congr_fun fun n ↦ ?_
  rw [HilbertBasis.repr_apply_apply, norm_smul,
    HilbertBasis.stdL2Basis.orthonormal.norm_eq_one, mul_one, real_inner_comm]

private theorem intendedSchedule_mem {δ : ℝ} (hδ : 0 < δ) :
    intendedSchedule δ ∈ Set.Ico (0 : ℝ) 1 :=
  intendedSchedule_mem_Ico hδ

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
  have hmul : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.1.le
  rw [intendedSchedule_apply, max_eq_right (sub_nonneg.mpr hsq_le), sub_sub_cancel]
  exact ((div_eq_iff (Real.sqrt_pos.mpr hδ.1).ne').mpr hmul.symm).symm

private theorem tendsto_mul_sqrt_ciSup_of_le_inv {r : ℝ → ℝ → ℝ}
    (hr : ∀ M ∈ Set.Ico (0 : ℝ) 1, ∀ i : ℕ, |r M (((i : ℝ) + 1)⁻¹ ^ 2)| ≤ (1 - M)⁻¹) :
    Tendsto (fun δ ↦ δ * Real.sqrt (⨆ i : ℕ, |r (intendedSchedule δ) (((i : ℝ) + 1)⁻¹ ^ 2)|))
      (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero'
    (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ mul_nonneg hδ.le (Real.sqrt_nonneg _))
    ?_ tendsto_div_one_sub_intendedSchedule
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  have hM := intendedSchedule_mem hδ.1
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

section Counterexample33

private noncomputable def oddPowSingVal : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 / 3 : ℝ) ^ (2 * n + 1)

private theorem oddPowSingVal_pos (n : ℕ) : 0 < oddPowSingVal n := by
  cases n <;> simp [oddPowSingVal]

private theorem oddPowSingVal_le_one (n : ℕ) : oddPowSingVal n ≤ 1 := by
  cases n with
  | zero => simp [oddPowSingVal]
  | succ k =>
    simp only [oddPowSingVal]
    exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem oddPowSingVal_mem_infty : Memℓp oddPowSingVal ∞ :=
  memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (oddPowSingVal_pos n)]
    exact oddPowSingVal_le_one n⟩

/-- Compact infinite-rank diagonal operator on `lp (fun _ : ℕ ↦ ℝ) 2` with singular values
`σ 0 = 1` and `σ (n + 1) = (1 / 3)^(2*n + 1)`. -/
noncomputable def oddPowSvdOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM ⟨oddPowSingVal, oddPowSingVal_mem_infty⟩

/-- Coordinate evaluation of `oddPowSvdOp`. -/
@[simp, grind =]
theorem oddPowSvdOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    oddPowSvdOp x n = (if n = 0 then 1 else (1 / 3 : ℝ) ^ (2 * (n - 1) + 1)) * x n := by
  change lp.diagonalCLM ⟨oddPowSingVal, oddPowSingVal_mem_infty⟩ x n = _
  rw [lp.diagonalCLM_apply]
  cases n <;> simp [oddPowSingVal]

/-- Explicit SVD of `oddPowSvdOp` along `HilbertBasis.stdL2Basis`. -/
theorem isSVD_oddPowSvdOp :
    oddPowSvdOp.IsSVD HilbertBasis.stdL2Basis HilbertBasis.stdL2Basis
      (fun n : ℕ ↦ if n = 0 then 1 else (1 / 3 : ℝ) ^ (2 * (n - 1) + 1)) := by
  have hσ_eq : ∀ n : ℕ, (if n = 0 then (1 : ℝ) else (1 / 3 : ℝ) ^ (2 * (n - 1) + 1)) =
      oddPowSingVal n := fun n ↦ by cases n <;> simp [oddPowSingVal]
  refine ⟨HilbertBasis.stdL2Basis.orthonormal, HilbertBasis.stdL2Basis.orthonormal,
    fun n ↦ by dsimp only; rw [hσ_eq]; exact oddPowSingVal_pos n, ?_, ?_⟩
  · have hker : LinearMap.ker (oddPowSvdOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
        lp (fun _ : ℕ ↦ ℝ) 2) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      ext n
      have hn : oddPowSvdOp x n = oddPowSvdOp y n :=
        congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z n) hxy
      rw [oddPowSvdOp_apply, oddPowSvdOp_apply, hσ_eq] at hn
      exact mul_left_cancel₀ (oddPowSingVal_pos n).ne' hn
    rw [hker, Submodule.topologicalClosure_eq_top_iff.mp HilbertBasis.stdL2Basis.dense_span]
  · intro x
    refine (HilbertBasis.stdL2Basis.hasSum_repr (oddPowSvdOp x)).congr_fun fun n ↦ ?_
    rw [HilbertBasis.stdL2Basis_repr_apply, oddPowSvdOp_apply, inner_stdL2]

/-- `oddPowSvdOp` is compact on `lp (fun _ : ℕ ↦ ℝ) 2` and has operator norm `1`. -/
theorem isCompactOperator_oddPowSvdOp_and_norm :
    IsCompactOperator oddPowSvdOp ∧ ‖oddPowSvdOp‖ = 1 := by
  let w : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨oddPowSingVal, oddPowSingVal_mem_infty⟩
  have htend : Tendsto (fun n : ℕ ↦ ‖w n‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have hgeom : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hgeom
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ k =>
      dsimp only [w, oddPowSingVal]
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine ⟨lp.isCompactOperator_diagonalCLM (p := 2) w htend, le_antisymm ?_ ?_⟩
  · change ‖lp.diagonalCLM w‖ ≤ 1
    rw [lp.norm_diagonalCLM]
    exact lp.norm_le_of_forall_le zero_le_one fun n ↦ by
      dsimp only [w]
      rw [Real.norm_eq_abs, abs_of_pos (oddPowSingVal_pos n)]
      exact oddPowSingVal_le_one n
  · have h0 := isSVD_oddPowSvdOp.singularValue_le_opNorm 0
    simpa using h0

private noncomputable def oddSpike (k : ℕ) (u : ℝ) : ℝ :=
  (Set.Iic ((3 / 2 : ℝ) * (1 / 3 : ℝ) ^ (4 * k + 2))).indicator (1 : ℝ → ℝ) u -
    (Set.Iic ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (4 * k + 2))).indicator (1 : ℝ → ℝ) u

private theorem oddSpike_isPiecewiseContinuousOn (k : ℕ) :
    Real.IsPiecewiseContinuousOn 0 1 (oddSpike k) :=
  (Real.isPiecewiseContinuousOn_indicator_Iic 0 1 _).sub
    (Real.isPiecewiseContinuousOn_indicator_Iic 0 1 _)

private theorem oddSpike_eq_one_self (k : ℕ) :
    oddSpike k ((1 / 3 : ℝ) ^ (4 * k + 2)) = 1 := by
  have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ (4 * k + 2) := by positivity
  dsimp only [oddSpike]
  rw [Set.indicator_of_mem (by change _ ≤ _; linarith : _ ∈ Set.Iic _),
    Set.indicator_of_notMem (by change ¬ (_ ≤ _); linarith : _ ∉ Set.Iic _)]
  simp

private theorem oddSpike_eq_zero_of_lt_or_gt {k : ℕ} {u : ℝ}
    (h : u ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (4 * k + 2) ∨
      (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ (4 * k + 2) < u) : oddSpike k u = 0 := by
  have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ (4 * k + 2) := by positivity
  dsimp only [oddSpike]
  rcases h with hle | hgt
  · rw [Set.indicator_of_mem (by change _ ≤ _; linarith : u ∈ Set.Iic _),
      Set.indicator_of_mem (by exact hle : u ∈ Set.Iic _), sub_self]
  · rw [Set.indicator_of_notMem (not_le.mpr hgt : u ∉ Set.Iic _),
      Set.indicator_of_notMem (by change ¬ (_ ≤ _); linarith : u ∉ Set.Iic _), sub_self]

private theorem oddSpike_oddPow_eq_zero (k i : ℕ) :
    oddSpike k (oddPowSingVal i) = 0 := by
  refine oddSpike_eq_zero_of_lt_or_gt ?_
  cases i with
  | zero =>
    right
    simp only [oddPowSingVal]
    have hpow : (1 / 3 : ℝ) ^ (4 * k + 2) ≤ (1 / 3 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
  | succ m =>
    simp only [oddPowSingVal]
    rcases lt_or_ge (2 * m + 1) (4 * k + 2) with hlt | hge
    · right
      have hle : 2 * m + 1 ≤ 4 * k + 1 := by omega
      have hpow : (1 / 3 : ℝ) ^ (4 * k + 1) ≤ (1 / 3 : ℝ) ^ (2 * m + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      have hmul : (1 / 3 : ℝ) ^ (4 * k + 2) = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (4 * k + 1) := by
        rw [pow_succ']
      have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ (4 * k + 1) := by positivity
      linarith
    · left
      have hge' : 4 * k + 3 ≤ 2 * m + 1 := by omega
      have hpow : (1 / 3 : ℝ) ^ (2 * m + 1) ≤ (1 / 3 : ℝ) ^ (4 * k + 3) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hge'
      have hmul : (1 / 3 : ℝ) ^ (4 * k + 3) = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (4 * k + 2) := by
        rw [pow_succ']
      have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ (4 * k + 2) := by positivity
      linarith

private theorem oddSpike_oddPow_sq_eq_zero {k j : ℕ} (hne : j ≠ k + 1) :
    oddSpike k (oddPowSingVal j ^ 2) = 0 := by
  refine oddSpike_eq_zero_of_lt_or_gt ?_
  cases j with
  | zero =>
    right
    simp only [oddPowSingVal, one_pow]
    have hpow : (1 / 3 : ℝ) ^ (4 * k + 2) ≤ (1 / 3 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
  | succ m =>
    have hmk : m ≠ k := fun h ↦ hne (congrArg Nat.succ h)
    simp only [oddPowSingVal, ← pow_mul]
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · right
      have hle : (2 * m + 1) * 2 ≤ 4 * k + 1 := by omega
      have hpow : (1 / 3 : ℝ) ^ (4 * k + 1) ≤ (1 / 3 : ℝ) ^ ((2 * m + 1) * 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      have hmul : (1 / 3 : ℝ) ^ (4 * k + 2) = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (4 * k + 1) := by
        rw [pow_succ']
      have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ (4 * k + 1) := by positivity
      linarith
    · left
      have hge : 4 * k + 3 ≤ (2 * m + 1) * 2 := by omega
      have hpow : (1 / 3 : ℝ) ^ ((2 * m + 1) * 2) ≤ (1 / 3 : ℝ) ^ (4 * k + 3) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
      have hmul : (1 / 3 : ℝ) ^ (4 * k + 3) = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (4 * k + 2) := by
        rw [pow_succ']
      have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ (4 * k + 2) := by positivity
      linarith

private theorem nat_add_one_sq_le_three_pow (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 ≤ (3 : ℝ) ^ (2 * n + 3) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hstep : ((k : ℝ) + 2) ^ 2 ≤ 9 * ((k : ℝ) + 1) ^ 2 := by nlinarith
    push_cast
    calc
      ((k : ℝ) + 1 + 1) ^ 2 = ((k : ℝ) + 2) ^ 2 := by ring
      _ ≤ 9 * ((k : ℝ) + 1) ^ 2 := hstep
      _ ≤ 9 * (3 : ℝ) ^ (2 * k + 3) := by linarith
      _ = (3 : ℝ) ^ (2 * (k + 1) + 3) := by
        rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega, pow_add]; ring

/-- **Counterexample to Lemma 3.3 with unsquared `(3.20)`**: on `lp (fun _ : ℕ ↦ ℝ) 2`, the compact
operator `oddPowSvdOp` (`‖oddPowSvdOp‖ = 1`) admits a piecewise-continuous filter family `rhat L`
satisfying `(i)`, `(ii)` (with `C = 2`), `(iii)` (`b L = 0`), and the unsquared parameter-choice
condition `δ * √(⨆ i, |rhat (L δ) (σ i)|) → 0` for `L δ = intendedSchedule δ`, yet the biased
spectral filter reconstruction fails to converge to `xdag = 0` for explicit noisy observations
`‖yd δ - oddPowSvdOp 0‖ ≤ δ`. -/
theorem counterexample_lemma_3_3_unsquared_param :
    let h := isSVD_oddPowSvdOp
    let σ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (1 / 3 : ℝ) ^ (2 * (n - 1) + 1)
    IsCompactOperator oddPowSvdOp ∧ ‖oddPowSvdOp‖ = 1 ∧
      ∃ (rhat : ℝ → ℝ → ℝ) (b : ℝ → lp (fun _ : ℕ ↦ ℝ) 2) (L : ℝ → ℝ)
        (yd : ℝ → lp (fun _ : ℕ ↦ ℝ) 2)
        (hpc : ∀ M ∈ Set.Ico (0 : ℝ) 1,
          Real.IsPiecewiseContinuousOn 0 (‖oddPowSvdOp‖ ^ 2) (rhat M))
        (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1),
        (∀ j : ℕ, Tendsto (fun M ↦ rhat M (σ j ^ 2)) (𝓝[<] 1) (𝓝 (σ j ^ 2)⁻¹)) ∧
        (∃ C > 0, ∀ M ∈ Set.Ico (0 : ℝ) 1, ∀ j : ℕ, σ j ^ 2 * |rhat M (σ j ^ 2)| ≤ C) ∧
        Tendsto (fun M ↦ ‖b M‖) (𝓝[<] 1) (𝓝 0) ∧
        (∀ δ > 0, ‖yd δ - oddPowSvdOp 0‖ ≤ δ) ∧
        Tendsto L (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun δ ↦ δ * Real.sqrt (⨆ i : ℕ, |rhat (L δ) (σ i)|)) (𝓝[>] 0) (𝓝 0) ∧
        ¬ Tendsto (fun δ ↦ if hδ : 0 < δ then
            spectralFilterWithBias (b (L δ)) h (rhat (L δ))
              (h.bddAbove_abs_mul_singularValue
                (h.isPiecewiseContinuousOn_bddAbove_abs (hpc (L δ) (hL_mem δ hδ)))) (yd δ)
          else 0) (𝓝[>] 0) (𝓝 0) := by
  intro h σ
  have hσ_eq : ∀ n : ℕ, σ n = oddPowSingVal n := fun n ↦ by cases n <;> simp [σ, oddPowSingVal]
  let idx : ℝ → ℕ := fun M ↦ Nat.floor ((1 - M)⁻¹)
  let rhat : ℝ → ℝ → ℝ := fun M u ↦
    squaredSoftTSVDFilter M u + (3 : ℝ) ^ (4 * idx M + 2) * oddSpike (idx M) u
  let b : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun _ ↦ 0
  let L : ℝ → ℝ := intendedSchedule
  let yd : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun δ ↦ δ • HilbertBasis.stdL2Basis (idx (L δ) + 1)
  have hpc : ∀ M ∈ Set.Ico (0 : ℝ) 1,
      Real.IsPiecewiseContinuousOn 0 (‖oddPowSvdOp‖ ^ 2) (rhat M) := fun M hM ↦ by
    refine (squaredSoftTSVDFilter_isPiecewiseContinuousOn oddPowSvdOp hM).add ?_
    rw [isCompactOperator_oddPowSvdOp_and_norm.2, one_pow]
    exact (oddSpike_isPiecewiseContinuousOn (idx M)).const_mul _
  have hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1 := fun _ hδ ↦ intendedSchedule_mem hδ
  refine ⟨isCompactOperator_oddPowSvdOp_and_norm.1, isCompactOperator_oddPowSvdOp_and_norm.2,
    rhat, b, L, yd, hpc, hL_mem, ?_, ?_, by simp [b], ?_, tendsto_intendedSchedule, ?_, ?_⟩
  · intro j
    refine (tendsto_squaredSoftTSVDFilter (sq_pos_of_pos (h.singularValue_pos j))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show 1 - ((j : ℝ) + 1)⁻¹ < 1 by
      linarith [inv_pos.mpr (show (0 : ℝ) < (j : ℝ) + 1 by positivity)])] with M hM
    have h1M_pos : 0 < 1 - M := sub_pos.mpr hM.2
    have h1M_lt : 1 - M < ((j : ℝ) + 1)⁻¹ := by linarith [hM.1]
    have hinv_gt : (j : ℝ) + 1 < (1 - M)⁻¹ :=
      (lt_inv_comm₀ h1M_pos (show (0 : ℝ) < (j : ℝ) + 1 by positivity)).mp h1M_lt
    have hidx_ge : j + 1 ≤ idx M := Nat.le_floor (by exact_mod_cast hinv_gt.le)
    have hj_eq := hσ_eq j
    dsimp only [σ] at hj_eq
    dsimp only [rhat]
    rw [hj_eq, hσ_eq j, oddSpike_oddPow_sq_eq_zero (by omega), mul_zero, add_zero]
  · refine ⟨2, by norm_num, fun M hM j ↦ ?_⟩
    rcases eq_or_ne j (idx M + 1) with rfl | hne
    · have hsq_eq : oddPowSingVal (idx M + 1) ^ 2 = (1 / 3 : ℝ) ^ (4 * idx M + 2) := by
        simp only [oddPowSingVal, ← pow_mul]; congr 1; omega
      dsimp only [rhat]
      rw [hσ_eq, hsq_eq, oddSpike_eq_one_self, mul_one]
      have hss_pos : 0 < squaredSoftTSVDFilter M ((1 / 3 : ℝ) ^ (4 * idx M + 2)) := by
        rw [squaredSoftTSVDFilter_apply]
        exact inv_pos.mpr ((sub_pos.mpr hM.2).trans_le (le_max_right _ _))
      rw [abs_of_pos (by positivity), mul_add, ← hsq_eq]
      have h1 : oddPowSingVal (idx M + 1) ^ 2 *
          squaredSoftTSVDFilter M (oddPowSingVal (idx M + 1) ^ 2) ≤ 1 := by
        have := mul_abs_squaredSoftTSVDFilter_le_one hM.2 (oddPowSingVal (idx M + 1) ^ 2)
        rwa [abs_of_pos (by rwa [hsq_eq])] at this
      have h2 : oddPowSingVal (idx M + 1) ^ 2 * (3 : ℝ) ^ (4 * idx M + 2) = 1 := by
        rw [hsq_eq, one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
      linarith
    · dsimp only [rhat]
      rw [hσ_eq j, oddSpike_oddPow_sq_eq_zero hne, mul_zero, add_zero]
      exact (mul_abs_squaredSoftTSVDFilter_le_one hM.2 _).trans (by norm_num)
  · intro δ hδ
    dsimp only [yd]
    rw [map_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hδ,
      HilbertBasis.stdL2Basis.orthonormal.norm_eq_one, mul_one]
  · refine (tendsto_mul_sqrt_ciSup_of_le_inv (r := squaredSoftTSVDFilter) fun M hM i ↦ by
        have hden : 0 < 1 - M := sub_pos.mpr hM.2
        rw [squaredSoftTSVDFilter_apply,
          abs_of_pos (inv_pos.mpr (hden.trans_le (le_max_right _ _)))]
        exact inv_anti₀ hden (le_max_right _ _)).congr' ?_
    filter_upwards [eventually_nhdsWithin_of_forall fun _ hδ ↦ hδ] with δ (hδ : 0 < δ)
    congr 2
    have hbdd_lhs : BddAbove (Set.range fun i : ℕ ↦ |rhat (L δ) (σ i)|) := by
      refine ⟨(1 - L δ)⁻¹, ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only [rhat]
      rw [hσ_eq i, oddSpike_oddPow_eq_zero, mul_zero, add_zero, squaredSoftTSVDFilter_apply]
      have hden := sub_pos.mpr (hL_mem δ hδ).2
      rw [abs_of_pos (inv_pos.mpr (hden.trans_le (le_max_right _ _)))]
      exact inv_anti₀ hden (le_max_right _ _)
    have hbdd_rhs : BddAbove (Set.range fun i : ℕ ↦
        |squaredSoftTSVDFilter (L δ) (((i : ℝ) + 1)⁻¹ ^ 2)|) := by
      refine ⟨(1 - L δ)⁻¹, ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only
      have hden := sub_pos.mpr (hL_mem δ hδ).2
      rw [squaredSoftTSVDFilter_apply,
        abs_of_pos (inv_pos.mpr (hden.trans_le (le_max_right _ _)))]
      exact inv_anti₀ hden (le_max_right _ _)
    symm
    refine le_antisymm (ciSup_le fun i ↦ ?_) (ciSup_le fun i ↦ ?_)
    · dsimp only [rhat]
      rw [hσ_eq i, oddSpike_oddPow_eq_zero, mul_zero, add_zero]
      have hden := sub_pos.mpr (hL_mem δ hδ).2
      have hle : |squaredSoftTSVDFilter (L δ) (oddPowSingVal i)| ≤ (1 - L δ)⁻¹ := by
        rw [squaredSoftTSVDFilter_apply,
          abs_of_pos (inv_pos.mpr (hden.trans_le (le_max_right _ _)))]
        exact inv_anti₀ hden (le_max_right _ _)
      have hev : ∃ m : ℕ, (((m : ℝ) + 1)⁻¹ ^ 2) ≤ 1 - L δ := by
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hden
        refine ⟨m, ?_⟩
        calc
          (((m : ℝ) + 1)⁻¹ ^ 2) ≤ ((m : ℝ) + 1)⁻¹ := by
            rw [sq]; exact mul_le_of_le_one_left (by positivity)
              (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]))
          _ = 1 / ((m : ℝ) + 1) := (one_div _).symm
          _ ≤ 1 - L δ := hm.le
      obtain ⟨m, hm⟩ := hev
      refine hle.trans (le_ciSup_of_le hbdd_rhs m ?_)
      rw [squaredSoftTSVDFilter_apply, max_eq_right hm, abs_of_pos (inv_pos.mpr hden)]
    · have hden := sub_pos.mpr (hL_mem δ hδ).2
      have hle : |squaredSoftTSVDFilter (L δ) (((i : ℝ) + 1)⁻¹ ^ 2)| ≤ (1 - L δ)⁻¹ := by
        rw [squaredSoftTSVDFilter_apply,
          abs_of_pos (inv_pos.mpr (hden.trans_le (le_max_right _ _)))]
        exact inv_anti₀ hden (le_max_right _ _)
      have hev : ∃ m : ℕ, oddPowSingVal m ≤ 1 - L δ := by
        have hgt : Tendsto (fun m : ℕ ↦ (1 / 3 : ℝ) ^ (2 * m + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_atTop_mono (fun m ↦ by omega : ∀ m : ℕ, m ≤ 2 * m + 1) tendsto_id)
        obtain ⟨m, hm⟩ := (hgt.eventually (Iio_mem_nhds hden)).exists
        exact ⟨m + 1, hm.le⟩
      obtain ⟨m, hm⟩ := hev
      refine hle.trans (le_ciSup_of_le (f := fun m : ℕ ↦ |rhat (L δ) (σ m)|) hbdd_lhs m ?_)
      dsimp only [rhat]
      rw [hσ_eq m, oddSpike_oddPow_eq_zero, mul_zero, add_zero, squaredSoftTSVDFilter_apply,
        max_eq_right hm, abs_of_pos (inv_pos.mpr hden)]
  · intro htend
    have hnorm := htend.norm
    rw [norm_zero, Metric.tendsto_nhdsWithin_nhds] at hnorm
    obtain ⟨r, hr_pos, hr⟩ := hnorm (1 / 2 : ℝ) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr_pos
    let k : ℕ := n + 1
    let δ : ℝ := (((k : ℝ) + 1) ^ 2)⁻¹
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hδ_lt_one : δ < 1 := by
      dsimp only [δ, k]
      rw [inv_lt_one_iff₀]; right
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      push_cast
      nlinarith
    have hδ_dist : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      have hle : δ ≤ 1 / ((n : ℝ) + 1) := by
        dsimp only [δ, k]; rw [one_div]; gcongr
        have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        push_cast; nlinarith
      exact hle.trans_lt hn
    have hlt := hr hδ_pos hδ_dist
    rw [dite_eq_left hδ_pos] at hlt
    have hLδ : L δ = 1 - ((k : ℝ) + 1)⁻¹ := by
      dsimp only [L, δ]
      rw [intendedSchedule_apply, Real.sqrt_inv, Real.sqrt_sq (by positivity),
        max_eq_right (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
          linarith [Nat.cast_nonneg (α := ℝ) k])))]
    have hidx : idx (L δ) = k + 1 := by
      dsimp only [idx]
      rw [hLδ, sub_sub_cancel, inv_inv]
      exact_mod_cast Nat.floor_natCast (k + 1)
    let j : ℕ := k + 2
    have hval : spectralFilterWithBias (b (L δ)) h (rhat (L δ))
          (h.bddAbove_abs_mul_singularValue
            (h.isPiecewiseContinuousOn_bddAbove_abs (hpc (L δ) (hL_mem δ hδ_pos)))) (yd δ) =
        (rhat (L δ) (σ j ^ 2) * σ j * δ) • HilbertBasis.stdL2Basis j := by
      rw [spectralFilterWithBias_apply, show b (L δ) = 0 from rfl, zero_add,
        spectralFilterOp_def, show yd δ = δ • HilbertBasis.stdL2Basis j from by
          simp [yd, hidx, j],
        map_smul, spectralDiagOp_apply_orthonormal, smul_smul]
      congr 1; ring
    have hsq_eq : oddPowSingVal j ^ 2 = (1 / 3 : ℝ) ^ (4 * (k + 1) + 2) := by
      simp only [j, oddPowSingVal, ← pow_mul]; congr 1; omega
    have hrhat_ge : (3 : ℝ) ^ (4 * (k + 1) + 2) ≤ rhat (L δ) (σ j ^ 2) := by
      dsimp only [rhat]
      rw [hσ_eq j, hidx, hsq_eq, oddSpike_eq_one_self, mul_one]
      have hss_pos : 0 ≤ squaredSoftTSVDFilter (L δ) ((1 / 3 : ℝ) ^ (4 * (k + 1) + 2)) := by
        rw [squaredSoftTSVDFilter_apply]
        exact inv_nonneg.mpr ((sub_pos.mpr (hL_mem δ hδ_pos).2).trans_le (le_max_right _ _)).le
      linarith
    have hcoeff_ge : 1 ≤ rhat (L δ) (σ j ^ 2) * σ j * δ := by
      have hσj : σ j = (1 / 3 : ℝ) ^ (2 * (k + 1) + 1) := by
        rw [hσ_eq j]; rfl
      have hprod : (3 : ℝ) ^ (4 * (k + 1) + 2) * σ j = (3 : ℝ) ^ (2 * (k + 1) + 1) := by
        rw [hσj, one_div, inv_pow,
          show 4 * (k + 1) + 2 = (2 * (k + 1) + 1) + (2 * (k + 1) + 1) by omega,
          pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      have hstep : (3 : ℝ) ^ (2 * (k + 1) + 1) * δ ≤ rhat (L δ) (σ j ^ 2) * σ j * δ := by
        rw [← hprod]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hrhat_ge (h.singularValue_nonneg j)) hδ_pos.le
      have hge1 : 1 ≤ (3 : ℝ) ^ (2 * (k + 1) + 1) * δ := by
        dsimp only [δ]
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
          ← div_eq_mul_inv, one_le_div (by positivity)]
        exact nat_add_one_sq_le_three_pow k
      exact hge1.trans hstep
    rw [hval, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
      Real.norm_eq_abs, HilbertBasis.stdL2Basis.orthonormal.norm_eq_one j, mul_one,
      abs_of_pos (lt_of_lt_of_le zero_lt_one hcoeff_ge)] at hlt
    linarith

end Counterexample33

section Counterexample41

private noncomputable def subnormFin2Sig (i : Fin 2) : ℝ := if i = 0 then 1 else 3 / 5

private theorem subnormFin2Sig_bdd : BddAbove (Set.range fun i : Fin 2 ↦ |subnormFin2Sig i|) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [subnormFin2Sig]; norm_num⟩

private noncomputable def subnormFin2Op :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  orthonormalDiagOp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
    subnormFin2Sig subnormFin2Sig_bdd

private noncomputable def subnormL2Sig : ℕ → ℝ
  | 0 => 1
  | _ + 1 => 3 / 5

private theorem subnormL2Sig_mem_infty : Memℓp subnormL2Sig ∞ :=
  memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    cases n <;> simp [subnormL2Sig]; norm_num⟩

private noncomputable def subnormL2Op :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM ⟨subnormL2Sig, subnormL2Sig_mem_infty⟩

private theorem subnormL2Op_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    subnormL2Op x n = subnormL2Sig n * x n := by
  change lp.diagonalCLM ⟨subnormL2Sig, subnormL2Sig_mem_infty⟩ x n = _
  rw [lp.diagonalCLM_apply]

/-- **Counterexample to un-repaired Lemma 4.1**: provides BOTH (a) a compact finite-dimensional
operator on `EuclideanSpace ℝ (Fin 2)` and (b) a bounded infinite-dimensional `IsSVD` operator on
`lp (fun _ : ℕ ↦ ℝ) 2`, both satisfying `‖Atilde‖ = 1` and `gramOp Atilde (xData 0) ≠ xData 0`,
for which at `L = 4 / 5 ∈ [0, 1)`, `k = 1` is `L`-Lipschitz and attains strictly smaller training
loss (`0`) than `k = L`. -/
theorem counterexample_lemma_4_1_subnorm :
    let L : ℝ := 4 / 5
    (∃ (Atilde : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (u v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (σ : Fin 2 → ℝ)
        (xData : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      IsCompactOperator Atilde ∧ ‖Atilde‖ = 1 ∧ Atilde.IsSVD u v σ ∧
        L ∈ Set.Ico (0 : ℝ) 1 ∧ gramOp Atilde (xData 0) ≠ xData 0 ∧
        LipschitzWith L.toNNReal (oneParamMap Atilde 1) ∧
        approxTrainingLoss Atilde (oneParamMap Atilde 1) xData = 0 ∧
        approxTrainingLoss Atilde (oneParamMap Atilde 1) xData <
          approxTrainingLoss Atilde (oneParamMap Atilde L) xData) ∧
    (∃ (Atilde : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
        (u v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (σ : ℕ → ℝ)
        (xData : Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2),
      ‖Atilde‖ = 1 ∧ Atilde.IsSVD u v σ ∧ ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        L ∈ Set.Ico (0 : ℝ) 1 ∧ gramOp Atilde (xData 0) ≠ xData 0 ∧
        LipschitzWith L.toNNReal (oneParamMap Atilde 1) ∧
        approxTrainingLoss Atilde (oneParamMap Atilde 1) xData = 0 ∧
        approxTrainingLoss Atilde (oneParamMap Atilde 1) xData <
          approxTrainingLoss Atilde (oneParamMap Atilde L) xData) := by
  intro L
  have hL : L ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num [L], by norm_num [L]⟩
  constructor
  · let e := EuclideanSpace.basisFun (Fin 2) ℝ
    have hid : IsCompactOperator (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
      isCompactOperator_id_iff_finiteDimensional.mpr
        (inferInstance : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
    have hcomp : IsCompactOperator subnormFin2Op := hid.comp_clm subnormFin2Op
    have hSVD : subnormFin2Op.IsSVD e e subnormFin2Sig := by
      refine ⟨e.orthonormal, e.orthonormal,
        fun i ↦ by fin_cases i <;> norm_num [subnormFin2Sig], ?_,
        fun x ↦ hasSum_orthonormalDiagOp e.orthonormal subnormFin2Sig subnormFin2Sig_bdd x⟩
      have hspan : Submodule.span ℝ (Set.range e) = ⊤ :=
        Submodule.eq_top_iff'.mpr fun x ↦ by
          rw [← e.sum_repr x]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hspan, Submodule.top_orthogonal_eq_bot]
      symm
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      apply e.repr.injective
      ext i
      have hxy' : subnormFin2Op x = subnormFin2Op y := hxy
      have hi : ⟪subnormFin2Op x, e i⟫_ℝ = ⟪subnormFin2Op y, e i⟫_ℝ := by rw [hxy']
      rw [subnormFin2Op, inner_orthonormalDiagOp, inner_orthonormalDiagOp] at hi
      have hσ : subnormFin2Sig i ≠ 0 := by fin_cases i <;> norm_num [subnormFin2Sig]
      have heq := mul_left_cancel₀ hσ hi
      simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm] using heq
    have hnorm : ‖subnormFin2Op‖ = 1 := le_antisymm
      (norm_orthonormalDiagOp_le e.orthonormal subnormFin2Sig subnormFin2Sig_bdd zero_le_one
        fun i ↦ by fin_cases i <;> simp [subnormFin2Sig]; norm_num)
      (by simpa [subnormFin2Sig] using hSVD.singularValue_le_opNorm 0)
    let xData : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 1
    have hne : gramOp subnormFin2Op (xData 0) ≠ xData 0 := by
      intro heq
      have h1 := congrArg (fun z ↦ ⟪z, e 1⟫_ℝ) heq
      dsimp only [xData] at h1
      rw [inner_gramOp_right hSVD, real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one 1] at h1
      norm_num [subnormFin2Sig] at h1
    have hsub_le : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        gramOp subnormFin2Op‖ ≤ 16 / 25 := by
      refine opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      have hsq : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
          gramOp subnormFin2Op) x‖ ^ 2 ≤ ((16 / 25 : ℝ) * ‖x‖) ^ 2 := by
        rw [mul_pow, ← e.sum_sq_norm_inner_right, ← e.sum_sq_norm_inner_right, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, sub_apply,
          ContinuousLinearMap.id_apply, inner_sub_right,
          real_inner_comm (gramOp subnormFin2Op x) (e i), inner_gramOp_right hSVD,
          real_inner_comm (e i) x]
        fin_cases i <;> simp [subnormFin2Sig] <;> nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
    have hlip1 : LipschitzWith L.toNNReal (oneParamMap subnormFin2Op 1) := by
      rw [lipschitzWith_oneParamMap_iff, Real.coe_toNNReal L hL.1, abs_one, one_mul]
      exact hsub_le.trans (by norm_num [L])
    have hloss0 : approxTrainingLoss subnormFin2Op (oneParamMap subnormFin2Op 1) xData = 0 := by
      rw [approxTrainingLoss_oneParamMap]; norm_num
    have hlossL_pos : 0 < approxTrainingLoss subnormFin2Op (oneParamMap subnormFin2Op L) xData := by
      rw [approxTrainingLoss_oneParamMap, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Nat.cast_one, inv_one, one_mul]
      have hpos : 0 < ‖xData 0 - gramOp subnormFin2Op (xData 0)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
      dsimp only [L]; positivity
    exact ⟨subnormFin2Op, e, e, subnormFin2Sig, xData, hcomp, hnorm, hSVD, hL, hne, hlip1,
      hloss0, hloss0.symm ▸ hlossL_pos⟩
  · have hSVD : subnormL2Op.IsSVD HilbertBasis.stdL2Basis HilbertBasis.stdL2Basis subnormL2Sig := by
      refine ⟨HilbertBasis.stdL2Basis.orthonormal, HilbertBasis.stdL2Basis.orthonormal,
        fun n ↦ by cases n <;> norm_num [subnormL2Sig], ?_, ?_⟩
      · have hker : LinearMap.ker (subnormL2Op : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
            lp (fun _ : ℕ ↦ ℝ) 2) = ⊥ := by
          rw [LinearMap.ker_eq_bot]
          intro x y hxy
          ext n
          have hn : subnormL2Op x n = subnormL2Op y n :=
            congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z n) hxy
          rw [subnormL2Op_apply, subnormL2Op_apply] at hn
          exact mul_left_cancel₀ (by cases n <;> norm_num [subnormL2Sig]) hn
        rw [hker, Submodule.topologicalClosure_eq_top_iff.mp HilbertBasis.stdL2Basis.dense_span]
      · intro x
        refine (HilbertBasis.stdL2Basis.hasSum_repr (subnormL2Op x)).congr_fun fun n ↦ ?_
        rw [HilbertBasis.stdL2Basis_repr_apply, inner_stdL2, subnormL2Op_apply]
    have hnorm : ‖subnormL2Op‖ = 1 := le_antisymm
      (by
        change ‖lp.diagonalCLM ⟨subnormL2Sig, subnormL2Sig_mem_infty⟩‖ ≤ 1
        rw [lp.norm_diagonalCLM]
        exact lp.norm_le_of_forall_le zero_le_one fun n ↦ by
          cases n <;> simp [subnormL2Sig]; norm_num)
      (by simpa [subnormL2Sig] using hSVD.singularValue_le_opNorm 0)
    let xData : Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2 := fun _ ↦ HilbertBasis.stdL2Basis 1
    have hne : gramOp subnormL2Op (xData 0) ≠ xData 0 := by
      intro heq
      have h1 := congrArg (fun z ↦ ⟪z, HilbertBasis.stdL2Basis 1⟫_ℝ) heq
      dsimp only [xData] at h1
      rw [inner_gramOp_right hSVD, real_inner_self_eq_norm_sq,
        HilbertBasis.stdL2Basis.orthonormal.norm_eq_one 1] at h1
      norm_num [subnormL2Sig] at h1
    have hsub_le : ‖ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
        gramOp subnormL2Op‖ ≤ 16 / 25 := by
      refine opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      have hsq : ‖(ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
          gramOp subnormL2Op) x‖ ^ 2 ≤ ((16 / 25 : ℝ) * ‖x‖) ^ 2 := by
        have h1 := hasSum_sq_norm_inner_stdL2
          ((ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) - gramOp subnormL2Op) x)
        have h2 := (hasSum_sq_norm_inner_stdL2 x).mul_left ((16 / 25) ^ 2)
        rw [mul_pow]
        refine hasSum_le (fun n ↦ ?_) h1 h2
        rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, sub_apply,
          ContinuousLinearMap.id_apply, inner_sub_left, inner_gramOp_right hSVD]
        cases n <;> simp [subnormL2Sig] <;> nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
    have hlip1 : LipschitzWith L.toNNReal (oneParamMap subnormL2Op 1) := by
      rw [lipschitzWith_oneParamMap_iff, Real.coe_toNNReal L hL.1, abs_one, one_mul]
      exact hsub_le.trans (by norm_num [L])
    have hloss0 : approxTrainingLoss subnormL2Op (oneParamMap subnormL2Op 1) xData = 0 := by
      rw [approxTrainingLoss_oneParamMap]; norm_num
    have hlossL_pos : 0 < approxTrainingLoss subnormL2Op (oneParamMap subnormL2Op L) xData := by
      rw [approxTrainingLoss_oneParamMap, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Nat.cast_one, inv_one, one_mul]
      have hpos : 0 < ‖xData 0 - gramOp subnormL2Op (xData 0)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
      dsimp only [L]; positivity
    exact ⟨subnormL2Op, HilbertBasis.stdL2Basis, HilbertBasis.stdL2Basis, subnormL2Sig, xData,
      hnorm, hSVD, not_finiteDimensional_l2, hL, hne, hlip1, hloss0, hloss0.symm ▸ hlossL_pos⟩

end Counterexample41

section Counterexample44

/-- **Three-part counterexample to un-repaired Lemma 4.4 and `(4.16)`–`(4.17)`**: on compact
`harmonicSvdOp` (`‖harmonicSvdOp‖ = 1`, `σ_0 = 1`), for every `L ∈ (0, 1)`:
(1) a strictly positive dataset admits an admissible `WAlt ≠ WOpt` attaining the exact same global
minimum training loss;
(2) `WAlt` violates the data-dependent filter formula `(4.16)` at `z = -v 0` (its inverse
coordinate is `-(1 + L)⁻¹ ≠ -1 = reluDataDepFilter L (σ 0 ^ 2) (-1) * (-1)`);
(3) `-v 0` belongs to `approxPropertySet` of `WOpt` despite `⟪-v 0, v 0⟫_ℝ = -1 < 0`, violating
the un-repaired nonnegativity cone characterization `(4.17)`. -/
theorem counterexample_lemma_4_4_unit_singularValue {L : ℝ} (hL : L ∈ Set.Ioo (0 : ℝ) 1) :
    let h := isSVD_harmonicSvdOp
    let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := HilbertBasis.stdL2Basis
    let σ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let WOpt := orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ L)
      (bddAbove_abs_diagAffineWeightOpt h L)
    let C := {W : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 |
      IsDiagLinearParam h.orthonormal_right W ∧ LipschitzWith L.toNNReal (reluLinearResidual v W)}
    IsCompactOperator harmonicSvdOp ∧ ‖harmonicSvdOp‖ = 1 ∧
      (∃ xData : Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2, (∀ j : ℕ, ∃ i : Fin 1, 0 < ⟪xData i, v j⟫_ℝ) ∧
        ∃ WAlt ∈ C, WAlt ≠ WOpt ∧
          approxTrainingLoss harmonicSvdOp (reluLinearResidual v WAlt) xData =
            approxTrainingLoss harmonicSvdOp (reluLinearResidual v WOpt) xData ∧
          ∃ (hLipAlt : LipschitzWith L.toNNReal (reluLinearResidual v WAlt)),
            ⟪iResNetInv (reluLinearResidual v WAlt) (Real.toNNReal_lt_one.mpr hL.2) hLipAlt
                (-v 0), v 0⟫_ℝ ≠
              reluDataDepFilter L (σ 0 ^ 2) ⟪-v 0, v 0⟫_ℝ * ⟪-v 0, v 0⟫_ℝ) ∧
      (-v 0 ∈ approxPropertySet harmonicSvdOp (fun M ↦ reluLinearResidual v
          (orthonormalDiagOp h.orthonormal_right (diagAffineWeightOpt σ M)
            (bddAbove_abs_diagAffineWeightOpt h M))) ∧ ⟪-v 0, v 0⟫_ℝ = -1) := by
  intro h v σ WOpt C
  obtain ⟨hcomp, hnorm, xData, hpos, WAlt, hWAlt_mem, hne, hloss⟩ :=
    not_unique_reluLinear_approxTrainingLoss_harmonicSvdOp hL
  refine ⟨hcomp, hnorm, ⟨xData, hpos, WAlt, hWAlt_mem, hne, hloss, hWAlt_mem.2, ?_⟩,
    mem_approxPropertySet_neg_basis_harmonicSvdOp⟩
  obtain ⟨wAlt, hwAlt_bdd, hWAlt_eq⟩ := (isDiagLinearParam_iff h.orthonormal_right WAlt).mp
    hWAlt_mem.1
  have hw0_ne : wAlt 0 ≠ 0 := by
    intro hw0
    have hall : ∀ n : ℕ, wAlt n = diagAffineWeightOpt σ L n := by
      intro n
      have hloss_le : approxTrainingLoss harmonicSvdOp (reluLinearResidual v WAlt) xData ≤
          approxTrainingLoss harmonicSvdOp (reluLinearResidual v WOpt) xData := hloss.le
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [hw0, diagAffineWeightOpt_apply]; dsimp only [σ]
        simp [min_eq_left hL.1.le]
      · have hσn : σ n < 1 := by
          dsimp only [σ]
          rw [inv_lt_one_iff₀]; right
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
          linarith
        have hOpt_sum := reluLinear_approxTrainingLoss_hasSum h xData (diagAffineWeightOpt σ L)
          (bddAbove_abs_diagAffineWeightOpt h L)
        have hAlt_sum := reluLinear_approxTrainingLoss_hasSum h xData wAlt hwAlt_bdd
        rw [← hWAlt_eq] at hAlt_sum
        have hwL : ∀ k, |wAlt k| ≤ L := by
          have := (lipschitzWith_reluLinearResidual_iff h.orthonormal_right wAlt hwAlt_bdd
            L.toNNReal).mp (hWAlt_eq ▸ hWAlt_mem.2)
          simpa only [Real.coe_toNNReal L hL.1.le] using this
        have hcoord_le : ∀ k : ℕ, ((1 - σ k ^ 2) * ⟪xData 0, v k⟫_ℝ -
              max 0 (diagAffineWeightOpt σ L k * ⟪xData 0, v k⟫_ℝ)) ^ 2 ≤
            ((1 - σ k ^ 2) * ⟪xData 0, v k⟫_ℝ - max 0 (wAlt k * ⟪xData 0, v k⟫_ℝ)) ^ 2 := by
          intro k
          obtain ⟨i, hi⟩ := hpos k
          rw [Subsingleton.elim i 0] at hi
          have hw_nn : 0 ≤ diagAffineWeightOpt σ L k := by
            rw [diagAffineWeightOpt_apply]
            exact le_min (sub_nonneg.mpr (h.singularValue_sq_le_one hnorm.le k)) hL.1.le
          have h1 : max 0 (diagAffineWeightOpt σ L k * ⟪xData 0, v k⟫_ℝ) =
              diagAffineWeightOpt σ L k * ⟪xData 0, v k⟫_ℝ :=
            max_eq_right (mul_nonneg hw_nn hi.le)
          have h2 : max 0 (wAlt k * ⟪xData 0, v k⟫_ℝ) = max 0 (wAlt k) * ⟪xData 0, v k⟫_ℝ := by
            rw [mul_comm (wAlt k), ← Real.relu_def, Real.relu_smul_of_nonneg hi.le,
              Real.relu_def, mul_comm]
          rw [h1, h2, show (1 - σ k ^ 2) * ⟪xData 0, v k⟫_ℝ -
                diagAffineWeightOpt σ L k * ⟪xData 0, v k⟫_ℝ =
                (1 - σ k ^ 2 - diagAffineWeightOpt σ L k) * ⟪xData 0, v k⟫_ℝ by ring,
            show (1 - σ k ^ 2) * ⟪xData 0, v k⟫_ℝ - max 0 (wAlt k) * ⟪xData 0, v k⟫_ℝ =
                (1 - σ k ^ 2 - max 0 (wAlt k)) * ⟪xData 0, v k⟫_ℝ by ring, mul_pow, mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [diagAffineWeightOpt_apply]
          have hmax_le : max 0 (wAlt k) ≤ L := max_le hL.1.le ((le_abs_self _).trans (hwL k))
          rcases le_total (1 - σ k ^ 2) L with htL | hLt
          · rw [min_eq_left htL, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
          · rw [min_eq_right hLt]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        have hdiff_zero : ((1 - σ n ^ 2) * ⟪xData 0, v n⟫_ℝ -
              max 0 (wAlt n * ⟪xData 0, v n⟫_ℝ)) ^ 2 -
            ((1 - σ n ^ 2) * ⟪xData 0, v n⟫_ℝ -
              max 0 (diagAffineWeightOpt σ L n * ⟪xData 0, v n⟫_ℝ)) ^ 2 = 0 := by
          have hsub_sum := hAlt_sum.summable.sub hOpt_sum.summable
          have htsum0 : ∑' k, ((∑ i : Fin 1, ((1 - σ k ^ 2) * ⟪xData i, v k⟫_ℝ -
                max 0 (wAlt k * ⟪xData i, v k⟫_ℝ)) ^ 2) -
              ∑ i : Fin 1, ((1 - σ k ^ 2) * ⟪xData i, v k⟫_ℝ -
                max 0 (diagAffineWeightOpt σ L k * ⟪xData i, v k⟫_ℝ)) ^ 2) = 0 := by
            rw [hAlt_sum.summable.tsum_sub hOpt_sum.summable, hAlt_sum.tsum_eq, hOpt_sum.tsum_eq,
              hloss, sub_self]
          have hle0 := (hsub_sum.le_tsum n fun k _ ↦ by
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
            exact sub_nonneg.mpr (hcoord_le k)).trans_eq htsum0
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hle0
          exact le_antisymm hle0 (sub_nonneg.mpr (hcoord_le n))
        obtain ⟨i, hi⟩ := hpos n
        rw [Subsingleton.elim i 0] at hi
        have hw_nn : 0 ≤ diagAffineWeightOpt σ L n := by
          rw [diagAffineWeightOpt_apply]
          exact le_min (sub_nonneg.mpr (h.singularValue_sq_le_one hnorm.le n)) hL.1.le
        have h1 : max 0 (diagAffineWeightOpt σ L n * ⟪xData 0, v n⟫_ℝ) =
            diagAffineWeightOpt σ L n * ⟪xData 0, v n⟫_ℝ := max_eq_right (mul_nonneg hw_nn hi.le)
        have h2 : max 0 (wAlt n * ⟪xData 0, v n⟫_ℝ) = max 0 (wAlt n) * ⟪xData 0, v n⟫_ℝ := by
          rw [mul_comm (wAlt n), ← Real.relu_def, Real.relu_smul_of_nonneg hi.le,
            Real.relu_def, mul_comm]
        rw [h1, h2] at hdiff_zero
        have hsq_eq : (1 - σ n ^ 2 - max 0 (wAlt n)) ^ 2 =
            (1 - σ n ^ 2 - diagAffineWeightOpt σ L n) ^ 2 := by
          have : ((1 - σ n ^ 2 - max 0 (wAlt n)) ^ 2 -
              (1 - σ n ^ 2 - diagAffineWeightOpt σ L n) ^ 2) * ⟪xData 0, v n⟫_ℝ ^ 2 = 0 := by
            linarith
          linarith [(mul_eq_zero.mp this).resolve_right (sq_pos_of_pos hi).ne']
        have hmax_le : max 0 (wAlt n) ≤ L := max_le hL.1.le ((le_abs_self _).trans (hwL n))
        have hmax_eq : max 0 (wAlt n) = diagAffineWeightOpt σ L n := by
          rw [diagAffineWeightOpt_apply] at hsq_eq ⊢
          rcases le_total (1 - σ n ^ 2) L with htL | hLt
          · rw [min_eq_left htL, sub_self, zero_pow two_ne_zero, sq_eq_zero_iff] at hsq_eq
            rw [min_eq_left htL]; linarith
          · rw [min_eq_right hLt] at hsq_eq ⊢
            have hle1 : 0 ≤ 1 - σ n ^ 2 - L := by linarith
            have hle2 : 0 ≤ 1 - σ n ^ 2 - max 0 (wAlt n) := by linarith
            nlinarith
        have hopt_pos : 0 < diagAffineWeightOpt σ L n := by
          rw [diagAffineWeightOpt_apply]
          exact lt_min (by nlinarith [h.singularValue_pos n]) hL.1
        have hw_pos : 0 < wAlt n := by
          by_contra hle; rw [max_eq_left (not_lt.mp hle)] at hmax_eq; linarith
        rwa [max_eq_right hw_pos.le] at hmax_eq
    exact hne (hWAlt_eq.trans (InnerProductSpace.orthonormalDiagOp_congr h.orthonormal_right
      hwAlt_bdd (bddAbove_abs_diagAffineWeightOpt h L) hall))
  have hw0_neg : wAlt 0 < 0 := by
    by_contra hge
    have hw0_pos : 0 < wAlt 0 := lt_of_le_of_ne (not_lt.mp hge) hw0_ne.symm
    obtain ⟨i, hi⟩ := hpos 0
    rw [Subsingleton.elim i 0] at hi
    have hAlt_sum := reluLinear_approxTrainingLoss_hasSum h xData wAlt hwAlt_bdd
    have hOpt_sum := reluLinear_approxTrainingLoss_hasSum h xData (diagAffineWeightOpt σ L)
      (bddAbove_abs_diagAffineWeightOpt h L)
    rw [← hWAlt_eq] at hAlt_sum
    have h0_pos :
        0 < ((1 - σ 0 ^ 2) * ⟪xData 0, v 0⟫_ℝ - max 0 (wAlt 0 * ⟪xData 0, v 0⟫_ℝ)) ^ 2 := by
      dsimp only [σ]
      rw [CharP.cast_eq_zero, zero_add, inv_one, one_pow, sub_self, zero_mul, zero_sub,
        max_eq_right (mul_nonneg hw0_pos.le hi.le), neg_sq]
      exact sq_pos_of_pos (mul_pos hw0_pos hi)
    have hwL : ∀ k, |wAlt k| ≤ L := by
      have := (lipschitzWith_reluLinearResidual_iff h.orthonormal_right wAlt hwAlt_bdd
        L.toNNReal).mp (hWAlt_eq ▸ hWAlt_mem.2)
      simpa only [Real.coe_toNNReal L hL.1.le] using this
    have hcoord_le : ∀ k : ℕ, ((1 - σ k ^ 2) * ⟪xData 0, v k⟫_ℝ -
          max 0 (diagAffineWeightOpt σ L k * ⟪xData 0, v k⟫_ℝ)) ^ 2 ≤
        ((1 - σ k ^ 2) * ⟪xData 0, v k⟫_ℝ - max 0 (wAlt k * ⟪xData 0, v k⟫_ℝ)) ^ 2 := by
      intro k
      obtain ⟨j, hj⟩ := hpos k
      rw [Subsingleton.elim j 0] at hj
      have hw_nn : 0 ≤ diagAffineWeightOpt σ L k := by
        rw [diagAffineWeightOpt_apply]
        exact le_min (sub_nonneg.mpr (h.singularValue_sq_le_one hnorm.le k)) hL.1.le
      rw [max_eq_right (mul_nonneg hw_nn hj.le),
        show max 0 (wAlt k * ⟪xData 0, v k⟫_ℝ) = max 0 (wAlt k) * ⟪xData 0, v k⟫_ℝ by
          rw [mul_comm (wAlt k), ← Real.relu_def, Real.relu_smul_of_nonneg hj.le,
            Real.relu_def, mul_comm],
        show (1 - σ k ^ 2) * ⟪xData 0, v k⟫_ℝ - diagAffineWeightOpt σ L k * ⟪xData 0, v k⟫_ℝ =
          (1 - σ k ^ 2 - diagAffineWeightOpt σ L k) * ⟪xData 0, v k⟫_ℝ by ring,
        show (1 - σ k ^ 2) * ⟪xData 0, v k⟫_ℝ - max 0 (wAlt k) * ⟪xData 0, v k⟫_ℝ =
          (1 - σ k ^ 2 - max 0 (wAlt k)) * ⟪xData 0, v k⟫_ℝ by ring, mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [diagAffineWeightOpt_apply]
      have hmax_le : max 0 (wAlt k) ≤ L := max_le hL.1.le ((le_abs_self _).trans (hwL k))
      rcases le_total (1 - σ k ^ 2) L with htL | hLt
      · rw [min_eq_left htL, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [min_eq_right hLt]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hlt_tot := (hAlt_sum.summable.sub hOpt_sum.summable).le_tsum 0 fun k _ ↦ by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact sub_nonneg.mpr (hcoord_le k)
    rw [hAlt_sum.summable.tsum_sub hOpt_sum.summable, hAlt_sum.tsum_eq, hOpt_sum.tsum_eq,
      hloss, sub_self] at hlt_tot
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hlt_tot
    dsimp only [σ] at hlt_tot
    rw [diagAffineWeightOpt_apply, CharP.cast_eq_zero, zero_add, inv_one, one_pow, sub_self,
      zero_mul, min_eq_left hL.1.le, zero_mul, max_self, sub_self, zero_pow two_ne_zero,
      sub_zero] at hlt_tot
    dsimp only [σ, v] at h0_pos
    rw [CharP.cast_eq_zero, zero_add, inv_one, one_pow, sub_self, zero_mul] at h0_pos
    linarith
  let t : ℝ := -(1 - wAlt 0)⁻¹
  have h1w_pos : 0 < 1 - wAlt 0 := by linarith
  have hphi_t : iResNetPhi (reluLinearResidual v WAlt) (t • v 0) = -v 0 := by
    rw [iResNetPhi_apply, hWAlt_eq, congrFun (reluLinearResidual_orthonormalDiagOp
      h.orthonormal_right wAlt hwAlt_bdd) (t • v 0),
      congrFun (InnerProductSpace.orthonormalDiagMap_def v _) (t • v 0)]
    have htsum : (∑' j : ℕ, Real.relu (wAlt j * ⟪t • v 0, v j⟫_ℝ) • v j) =
        (wAlt 0 * t) • v 0 := by
      rw [tsum_eq_single 0]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, h.orthonormal_right.norm_eq_one 0,
          one_pow, mul_one, Real.relu_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hw0_neg.le
            (neg_nonpos.mpr (inv_nonneg.mpr h1w_pos.le)))]
      · intro j hj
        rw [real_inner_smul_left, h.orthonormal_right.inner_eq_zero (Ne.symm hj), mul_zero,
          mul_zero, Real.relu_zero, zero_smul]
    rw [htsum, ← sub_smul]
    have hcoef : t - wAlt 0 * t = -1 := by
      dsimp only [t]; field_simp [h1w_pos.ne']; ring
    rw [hcoef, neg_one_smul]
  have hinv_eq : iResNetInv (reluLinearResidual v WAlt) (Real.toNNReal_lt_one.mpr hL.2)
      hWAlt_mem.2 (-v 0) = t • v 0 := by
    nth_rw 1 [← hphi_t]
    exact iResNetInv_iResNetPhi _ _ _ _
  rw [hinv_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, h.orthonormal_right.norm_eq_one 0,
    one_pow, mul_one, inner_neg_left, real_inner_self_eq_norm_sq, h.orthonormal_right.norm_eq_one 0,
    one_pow, reluDataDepFilter_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by norm_num),
    one_mul]
  dsimp only [t]
  intro heq
  have h1 : (1 - wAlt 0)⁻¹ = 1 := by linarith
  have h2 : 1 - wAlt 0 = 1 := inv_eq_one.mp h1
  linarith

end Counterexample44

section Counterexample45

private noncomputable def softExSingVal : ℕ → ℝ
  | 0 => 9 / 10
  | 1 => 1
  | n + 2 => ((n : ℝ) + 3)⁻¹

private theorem softExSingVal_pos (n : ℕ) : 0 < softExSingVal n := by
  match n with
  | 0 => norm_num [softExSingVal]
  | 1 => norm_num [softExSingVal]
  | k + 2 => simp only [softExSingVal]; positivity

private theorem softExSingVal_le_one (n : ℕ) : softExSingVal n ≤ 1 := by
  match n with
  | 0 => norm_num [softExSingVal]
  | 1 => norm_num [softExSingVal]
  | k + 2 =>
    simp only [softExSingVal]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])

private theorem softExSingVal_mem_infty : Memℓp softExSingVal ∞ :=
  memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (softExSingVal_pos n)]
    exact softExSingVal_le_one n⟩

private noncomputable def softExOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM ⟨softExSingVal, softExSingVal_mem_infty⟩

private theorem softExOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    softExOp x n = softExSingVal n * x n := by
  change lp.diagonalCLM ⟨softExSingVal, softExSingVal_mem_infty⟩ x n = _
  rw [lp.diagonalCLM_apply]

private theorem memℓp_softExVec (c : ℝ) :
    Memℓp (fun n : ℕ ↦ if n = 0 then c else (1 / 2 : ℝ) ^ n) 2 := by
  refine memℓp_gen (((hasSum_ite_eq 0 (c ^ 2)).summable.add
    (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_)
  split_ifs with hn
  · rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n by positivity]
  · have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg hnn, Real.rpow_two, ← pow_right_comm,
      zero_add]
    norm_num

/-- **Counterexample to un-repaired Lemma 4.5**: on `lp (fun _ : ℕ ↦ ℝ) 2`, a compact diagonal
operator `Atilde` with `‖Atilde‖ = 1` (`σ_0 = 9/10`, `σ_1 = 1`, `σ_{n+2} = (n+3)⁻¹`), thresholds
`α_0 = 1`, `α_{n+1} = 0`, `L = 9/10`, and an `N = 2` dataset with unequal active mode-`0`
magnitudes (`2` and `10`) admits an admissible `L`-Lipschitz diagonal operator `WAlt` (`wAlt 0 =
29/100`) attaining strictly smaller `approxTrainingLoss` than the paper's `WOpt`. -/
theorem counterexample_lemma_4_5_unequal_active :
    let L : ℝ := 9 / 10
    let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := HilbertBasis.stdL2Basis
    let α : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
    ∃ (Atilde : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) (σ : ℕ → ℝ)
      (h : Atilde.IsSVD v v σ) (xData : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2),
      IsCompactOperator Atilde ∧ ‖Atilde‖ = 1 ∧ L ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ j, 0 ≤ α j) ∧
      (∀ j, ∃ i : Fin 2, α j / L < |⟪xData i, v j⟫_ℝ|) ∧
      let pL := softThreshActiveRatio xData v α L
      let WOpt := orthonormalDiagOp h.orthonormal_right (softThreshWeightOpt σ α pL L)
        (bddAbove_abs_softThreshWeightOpt h (fun j ↦ by dsimp only [α]; split_ifs <;> norm_num)
          (softThreshActiveRatio_nonneg xData v α L) L)
      ∃ WAlt : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
        IsDiagLinearParam h.orthonormal_right WAlt ∧
        LipschitzWith L.toNNReal (softThreshLinearResidual v α WAlt) ∧
        approxTrainingLoss Atilde (softThreshLinearResidual v α WAlt) xData <
          approxTrainingLoss Atilde (softThreshLinearResidual v α WOpt) xData := by
  intro L v α
  have hL : L ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [L], by norm_num [L]⟩
  have hα : ∀ j : ℕ, 0 ≤ α j := fun j ↦ by dsimp only [α]; split_ifs <;> norm_num
  have hSVD : softExOp.IsSVD v v softExSingVal := by
    refine ⟨HilbertBasis.stdL2Basis.orthonormal, HilbertBasis.stdL2Basis.orthonormal,
      softExSingVal_pos, ?_, ?_⟩
    · have hker : LinearMap.ker (softExOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
          lp (fun _ : ℕ ↦ ℝ) 2) = ⊥ := by
        rw [LinearMap.ker_eq_bot]
        intro x y hxy
        ext n
        have hn : softExOp x n = softExOp y n :=
          congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z n) hxy
        rw [softExOp_apply, softExOp_apply] at hn
        exact mul_left_cancel₀ (softExSingVal_pos n).ne' hn
      rw [hker, Submodule.topologicalClosure_eq_top_iff.mp HilbertBasis.stdL2Basis.dense_span]
    · intro x
      refine (HilbertBasis.stdL2Basis.hasSum_repr (softExOp x)).congr_fun fun n ↦ ?_
      rw [HilbertBasis.stdL2Basis_repr_apply, inner_stdL2, softExOp_apply]
  have hcomp : IsCompactOperator softExOp := by
    let w : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨softExSingVal, softExSingVal_mem_infty⟩
    refine lp.isCompactOperator_diagonalCLM (p := 2) w ?_
    rw [Nat.cofinite_eq_atTop]
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdiv
    filter_upwards [eventually_ge_atTop 2] with n hn
    match n with
    | 0 => omega
    | 1 => omega
    | k + 2 =>
      dsimp only [w, softExSingVal]
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
      exact inv_anti₀ (by positivity) (by push_cast; linarith)
  have hnorm : ‖softExOp‖ = 1 := le_antisymm
    (by
      change ‖lp.diagonalCLM ⟨softExSingVal, softExSingVal_mem_infty⟩‖ ≤ 1
      rw [lp.norm_diagonalCLM]
      exact lp.norm_le_of_forall_le zero_le_one fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (softExSingVal_pos n)]
        exact softExSingVal_le_one n)
    (by simpa [softExSingVal] using hSVD.singularValue_le_opNorm 1)
  let x0 : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ if n = 0 then 2 else (1 / 2 : ℝ) ^ n, memℓp_softExVec 2⟩
  let x1 : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ if n = 0 then 10 else (1 / 2 : ℝ) ^ n,
    memℓp_softExVec 10⟩
  let xData : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 := ![x0, x1]
  have hx0_0 : ⟪xData 0, v 0⟫_ℝ = 2 := by rw [inner_stdL2]; rfl
  have hx1_0 : ⟪xData 1, v 0⟫_ℝ = 10 := by rw [inner_stdL2]; rfl
  have hact : ∀ j : ℕ, ∃ i : Fin 2, α j / L < |⟪xData i, v j⟫_ℝ| := fun j ↦ by
    refine ⟨0, ?_⟩
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hx0_0]; norm_num [α, L]
    · dsimp only [α]; simp only [hj, ↓reduceIte]; rw [zero_div, inner_stdL2]
      change 0 < |if j = 0 then (2 : ℝ) else (1 / 2 : ℝ) ^ j|
      simp only [hj, ↓reduceIte]; rw [abs_of_pos (by positivity)]; positivity
  let pL := softThreshActiveRatio xData v α L
  let wOpt := softThreshWeightOpt softExSingVal α pL L
  let wAlt : ℕ → ℝ := fun j ↦ if j = 0 then 29 / 100 else wOpt j
  have hwAlt_le : ∀ j : ℕ, |wAlt j| ≤ L := fun j ↦ by
    dsimp only [wAlt]
    split_ifs
    · norm_num [L]
    · exact abs_softThreshWeightOpt_le hSVD hnorm.le hL.1.le hα
        (softThreshActiveRatio_nonneg xData v α L) j
  have hwAlt_bdd : BddAbove (Set.range fun j ↦ |wAlt j|) :=
    ⟨L, by rintro _ ⟨j, rfl⟩; exact hwAlt_le j⟩
  let WAlt := orthonormalDiagOp hSVD.orthonormal_right wAlt hwAlt_bdd
  have hpL0 : pL 0 = 26 / 3 := by
    have hS0 : softThreshActiveFinset xData v α L 0 = Finset.univ := by
      ext i
      simp only [mem_softThreshActiveFinset_iff, Finset.mem_univ, iff_true]
      fin_cases i
      · change α 0 / L < |⟪xData 0, v 0⟫_ℝ|; rw [hx0_0]; norm_num [α, L]
      · change α 0 / L < |⟪xData 1, v 0⟫_ℝ|; rw [hx1_0]; norm_num [α, L]
    dsimp only [pL]
    rw [softThreshActiveRatio_apply, hS0, Fin.sum_univ_two, Fin.sum_univ_two, hx0_0, hx1_0]
    norm_num
  have hwOpt0 : wOpt 0 = 397 / 1300 := by
    dsimp only [wOpt]
    rw [softThreshWeightOpt_apply, hpL0]
    norm_num [α, softExSingVal, L]
  have hmode0_opt : (∑ i : Fin 2, ((1 - softExSingVal 0 ^ 2) * ⟪xData i, v 0⟫_ℝ -
        Real.softThreshold (α 0) (wOpt 0 * ⟪xData i, v 0⟫_ℝ)) ^ 2) = 71009 / 422500 := by
    rw [Fin.sum_univ_two, hx0_0, hx1_0, hwOpt0]
    have hst1 : Real.softThreshold (α 0) (397 / 1300 * 2) = 0 :=
      Real.softThreshold_of_abs_le (by norm_num [α])
    have hst2 : Real.softThreshold (α 0) (397 / 1300 * 10) = 397 / 1300 * 10 - 1 :=
      Real.softThreshold_of_ge (by norm_num [α]) (by norm_num [α])
    rw [hst1, hst2]
    norm_num [softExSingVal]
  have hmode0_alt : (∑ i : Fin 2, ((1 - softExSingVal 0 ^ 2) * ⟪xData i, v 0⟫_ℝ -
        Real.softThreshold (α 0) (wAlt 0 * ⟪xData i, v 0⟫_ℝ)) ^ 2) = 61009 / 422500 := by
    rw [Fin.sum_univ_two, hx0_0, hx1_0]
    have hwA0 : wAlt 0 = 29 / 100 := rfl
    rw [hwA0]
    have hst1 : Real.softThreshold (α 0) (29 / 100 * 2) = 0 :=
      Real.softThreshold_of_abs_le (by norm_num [α])
    have hst2 : Real.softThreshold (α 0) (29 / 100 * 10) = 29 / 100 * 10 - 1 :=
      Real.softThreshold_of_ge (by norm_num [α]) (by norm_num [α])
    rw [hst1, hst2]
    norm_num [softExSingVal]
  have hAlt_sum := hasSum_softThreshLinear_approxTrainingLoss hSVD hα xData wAlt hwAlt_bdd
  have hOpt_sum := hasSum_softThreshLinear_approxTrainingLoss hSVD hα xData wOpt
    (bddAbove_abs_softThreshWeightOpt hSVD hα (softThreshActiveRatio_nonneg xData v α L) L)
  have hdiff := hAlt_sum.sub hOpt_sum
  have hsingle : HasSum (fun j : ℕ ↦
      (∑ i : Fin 2, ((1 - softExSingVal j ^ 2) * ⟪xData i, v j⟫_ℝ -
          Real.softThreshold (α j) (wAlt j * ⟪xData i, v j⟫_ℝ)) ^ 2) -
      (∑ i : Fin 2, ((1 - softExSingVal j ^ 2) * ⟪xData i, v j⟫_ℝ -
          Real.softThreshold (α j) (wOpt j * ⟪xData i, v j⟫_ℝ)) ^ 2))
      (61009 / 422500 - 71009 / 422500) := by
    refine (hasSum_ite_eq 0 (61009 / 422500 - 71009 / 422500)).congr_fun fun j ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [↓reduceIte, hmode0_alt, hmode0_opt]
    · simp only [hj, ↓reduceIte]; dsimp only [wAlt]; simp only [hj, ↓reduceIte, sub_self]
  have hdiff_eq : (2 : ℝ) * approxTrainingLoss softExOp (softThreshLinearResidual v α WAlt) xData -
      (2 : ℝ) * approxTrainingLoss softExOp (softThreshLinearResidual v α
        (orthonormalDiagOp hSVD.orthonormal_right wOpt
          (bddAbove_abs_softThreshWeightOpt hSVD hα (softThreshActiveRatio_nonneg xData v α L) L)))
        xData = 61009 / 422500 - 71009 / 422500 := by
    have hu := hdiff.unique hsingle
    dsimp only [WAlt]
    norm_num at hu ⊢
    linarith
  refine ⟨softExOp, softExSingVal, hSVD, xData, hcomp, hnorm, hL, hα, hact, WAlt,
    (isDiagLinearParam_iff hSVD.orthonormal_right WAlt).mpr ⟨wAlt, hwAlt_bdd, rfl⟩,
    (lipschitzWith_softThreshLinearResidual_iff hSVD.orthonormal_right hα wAlt hwAlt_bdd
      L.toNNReal).mpr fun j ↦ by rw [Real.coe_toNNReal L hL.1.le]; exact hwAlt_le j,
    by linarith⟩

end Counterexample45

end Papers.arxiv_2306_01335
