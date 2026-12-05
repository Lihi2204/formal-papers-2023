module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, I. A. Limar, "Asymptotic
   analysis in multivariate worst case approximation with Gaussian kernels", arXiv:2306.14239
   (v1), https://arxiv.org/abs/2306.14239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14239.NormalLimit
public import Papers.arxiv_2306_14239.PoissonLimit
public import Papers.arxiv_2306_14239.WorstCaseComplexity

/-!
# Main Asymptotic and Tractability Theorems for Gaussian Kernel Approximation

This module establishes the main asymptotic and tractability results of Khartov and Limar for
worst-case multivariate approximation on the Gaussian reproducing kernel Hilbert space
`GaussRKHS d γ`:

1. **Tractability notions (`QPT`, `SPT`, `PT`, `EC-QPT`)**: `IsQPT`, `IsSPT`, `IsPT`, `IsECQPT`
   and their definitional lemmas.
2. **Combinatorial hockey-stick identity and explicit `QPT` upper bound**: exact binomial
   formulas `infoComplexity_eq_choose_add` and `infoComplexity_eq_choose_add'`, the explicit
   exponential-logarithmic upper bound `infoComplexity_le_exp_log`, and the proof (under standard
   Lean axioms) `isQPT` (`infoComplexity_le_exp_qpt` with `C = Real.exp 1` and
   `τ = 2 * cOmega γ`).
3. **Fixed-error asymptotic theorem (`\label{fixed_error_theorem}`)**:
   `n(d, ε) = d ^ N_ω(ε) / N_ω(ε)! + O(d ^ (N_ω(ε) - 1))` as `d → ∞` (`fixed_error_theorem`),
   together with the ratio limit `tendsto_infoComplexity_div_pow_maxCutoff`.
4. **Logarithmic non-fixed-error asymptotic theorem
   (`\label{logarithmic_nonfixed_error_theorem}`)**: sharp logarithmic asymptotics for `ε d → 0`
   (`logarithmic_nonfixed_error_theorem` and `logarithmic_nonfixed_error_theorem_exists`).
5. **Negative tractability and consistency**: disproofs under standard Lean axioms (`not_isPT`,
   `not_isSPT`, `not_isECQPT`), and the ratio limit `tendsto_qpt_ratio_of_tendsto_abs_log_sq_div`
   showing consistency of the super-polynomial regime `|ln ε_d²| / d → ∞` with `QPT`.
6. **Concrete intended-domain joint non-vacuity witness**: `joint_witness_fixed_and_varying`
   simultaneously exercising the positive/negative tractability predicates, spectral eigenvalue
   positivity, cutoff/complexity bounds at `γ = 1, ε₀ = 1 / 4, d = 2`, and the joint varying
   limit theorems for `ε d = 1 / (d + 2)`.

## Main declarations

- `Papers.«arxiv-2306.14239».IsQPT`, `Papers.«arxiv-2306.14239».IsSPT`,
  `Papers.«arxiv-2306.14239».IsPT`, `Papers.«arxiv-2306.14239».IsECQPT`, and `isQPT_def`,
  `isSPT_def`, `isPT_def`, `isECQPT_def`.
- `Papers.«arxiv-2306.14239».infoComplexity_eq_choose_add`,
  `Papers.«arxiv-2306.14239».infoComplexity_eq_choose_add'`,
  `Papers.«arxiv-2306.14239».infoComplexity_le_exp_log`,
  `Papers.«arxiv-2306.14239».infoComplexity_le_exp_qpt`, `Papers.«arxiv-2306.14239».isQPT`.
- `Papers.«arxiv-2306.14239».fixed_error_theorem`,
  `Papers.«arxiv-2306.14239».tendsto_infoComplexity_div_pow_maxCutoff`.
- `Papers.«arxiv-2306.14239».logarithmic_nonfixed_error_theorem`,
  `Papers.«arxiv-2306.14239».logarithmic_nonfixed_error_theorem_exists`.
- `Papers.«arxiv-2306.14239».isPT_of_isSPT`, `Papers.«arxiv-2306.14239».not_isPT`,
  `Papers.«arxiv-2306.14239».not_isSPT`, `Papers.«arxiv-2306.14239».not_isECQPT`,
  `Papers.«arxiv-2306.14239».tendsto_qpt_ratio_of_tendsto_abs_log_sq_div`.
- `Papers.«arxiv-2306.14239».joint_witness_fixed_and_varying`.

## Source correspondence

- `main.tex` (`arXiv:2306.14239v1`):
  - Section 2 (`\label{QPT}`, lines 204–213): `IsQPT`, `infoComplexity_le_exp_qpt`, `isQPT`.
  - Section 2 (lines 215–229): `IsSPT`, `IsPT`, `IsECQPT`, `isPT_of_isSPT`, `not_isPT`,
    `not_isSPT`, `not_isECQPT`.
  - Section 2 (`\label{fixed_error_theorem}`, `\label{result1-eqnarray}`, lines 233–240) and
    Section 4 (lines 648–678): `fixed_error_theorem`,
    `tendsto_infoComplexity_div_pow_maxCutoff`.
  - Section 2 (`\label{logarithmic_nonfixed_error_theorem}`, `\label{result2-eqnarray}`,
    lines 246–257) and Section 4 (lines 683–740): `infoComplexity_le_exp_log`,
    `logarithmic_nonfixed_error_theorem`, `logarithmic_nonfixed_error_theorem_exists`.
  - Section 2 (lines 259–271): `tendsto_qpt_ratio_of_tendsto_abs_log_sq_div`.
-/

public section

namespace Papers.arxiv_2306_14239

open MeasureTheory Filter ProbabilityTheory Real Set
open scoped Topology

/-! ## Tractability Predicates -/

/-- Quasi-polynomial tractability (`QPT`): there exist `C > 0` and `τ > 0` such that
`n(d, ε) ≤ C exp (τ (1 + ln d) (1 + ln ε⁻¹))` for all `d > 0` and `ε ∈ (0, 1)`. -/
def IsQPT (γ : ℝ) : Prop :=
  ∃ C > 0, ∃ τ > 0, ∀ d, 0 < d → ∀ ε ∈ Ioo (0 : ℝ) 1,
    (infoComplexity d γ ε : ℝ) ≤ C * Real.exp (τ * (1 + Real.log d) * (1 + Real.log ε⁻¹))

/-- Defining equivalence for `IsQPT`. -/
lemma isQPT_def (γ : ℝ) :
    IsQPT γ ↔
      ∃ C > 0, ∃ τ > 0, ∀ d, 0 < d → ∀ ε ∈ Ioo (0 : ℝ) 1,
        (infoComplexity d γ ε : ℝ) ≤ C * Real.exp (τ * (1 + Real.log d) * (1 + Real.log ε⁻¹)) :=
  Iff.rfl

/-- Strong polynomial tractability (`SPT`): there exist `C > 0` and `τ > 0` such that
`n(d, ε) ≤ C ε ^ (-τ)` for all `d > 0` and `ε ∈ (0, 1)`. -/
def IsSPT (γ : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ d, 0 < d → ∀ ε ∈ Ioo (0 : ℝ) 1,
    (infoComplexity d γ ε : ℝ) ≤ C * ε ^ (-τ)

/-- Defining equivalence for `IsSPT`. -/
lemma isSPT_def (γ : ℝ) :
    IsSPT γ ↔
      ∃ C > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ d, 0 < d → ∀ ε ∈ Ioo (0 : ℝ) 1,
        (infoComplexity d γ ε : ℝ) ≤ C * ε ^ (-τ) :=
  Iff.rfl

/-- Polynomial tractability (`PT`): there exist `C > 0`, `τ₁ > 0`, and `τ₂ > 0` such that
`n(d, ε) ≤ C ε ^ (-τ₁) d ^ τ₂` for all `d > 0` and `ε ∈ (0, 1)`. -/
def IsPT (γ : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ τ₁ > (0 : ℝ), ∃ τ₂ > (0 : ℝ), ∀ d, 0 < d → ∀ ε ∈ Ioo (0 : ℝ) 1,
    (infoComplexity d γ ε : ℝ) ≤ C * ε ^ (-τ₁) * (d : ℝ) ^ τ₂

/-- Defining equivalence for `IsPT`. -/
lemma isPT_def (γ : ℝ) :
    IsPT γ ↔
      ∃ C > (0 : ℝ), ∃ τ₁ > (0 : ℝ), ∃ τ₂ > (0 : ℝ), ∀ d, 0 < d → ∀ ε ∈ Ioo (0 : ℝ) 1,
        (infoComplexity d γ ε : ℝ) ≤ C * ε ^ (-τ₁) * (d : ℝ) ^ τ₂ :=
  Iff.rfl

/-- Exponential convergence and quasi-polynomial tractability (`EC-QPT`): there exist `C > 0`
and `τ > 0` such that
`n(d, ε) ≤ C exp (τ (1 + ln d) (1 + ln (1 + ln ε⁻¹)))` for all `d > 0` and `ε ∈ (0, 1)`. -/
def IsECQPT (γ : ℝ) : Prop :=
  ∃ C > 0, ∃ τ > 0, ∀ d, 0 < d → ∀ ε ∈ Ioo (0 : ℝ) 1,
    (infoComplexity d γ ε : ℝ) ≤
      C * Real.exp (τ * (1 + Real.log d) * (1 + Real.log (1 + Real.log ε⁻¹)))

/-- Defining equivalence for `IsECQPT`. -/
lemma isECQPT_def (γ : ℝ) :
    IsECQPT γ ↔
      ∃ C > 0, ∃ τ > 0, ∀ d, 0 < d → ∀ ε ∈ Ioo (0 : ℝ) 1,
        (infoComplexity d γ ε : ℝ) ≤
          C * Real.exp (τ * (1 + Real.log d) * (1 + Real.log (1 + Real.log ε⁻¹))) :=
  Iff.rfl

/-! ## Private Helpers -/

private lemma abs_log_sq_pos {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    0 < |Real.log (ε ^ 2)| := by
  have hsq : ε ^ 2 ∈ Ioo 0 1 :=
    ⟨sq_pos_of_pos hε.1, pow_lt_one₀ hε.1.le hε.2 (by norm_num)⟩
  exact abs_pos.mpr (Real.log_neg hsq.1 hsq.2).ne

private lemma abs_log_sq_eq_two_mul_log_inv {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    |Real.log (ε ^ 2)| = 2 * Real.log ε⁻¹ := by
  have hsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hsq_lt : ε ^ 2 < 1 := pow_lt_one₀ hε.1.le hε.2 (by norm_num)
  rw [abs_of_neg (Real.log_neg hsq_pos hsq_lt), Real.log_pow, Nat.cast_ofNat, Real.log_inv]
  ring

private lemma inv_natCast_isBigO_one :
    (fun d : ℕ ↦ (d : ℝ)⁻¹) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  refine Asymptotics.isBigO_of_le atTop fun d ↦ ?_
  rw [Real.norm_eq_abs, norm_one, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast hd)

private lemma one_add_div_pow_sub_one_isBigO (m : ℕ) (c : ℝ) :
    (fun d : ℕ ↦ (1 + c / (d : ℝ)) ^ m - 1) =O[atTop] fun d : ℕ ↦ (d : ℝ)⁻¹ := by
  refine Asymptotics.IsBigO.of_bound (|c| * (m : ℝ) * (1 + |c|) ^ m) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hgeom : (1 + c / (d : ℝ)) ^ m - 1 =
      (c / (d : ℝ)) * ∑ k ∈ Finset.range m, (1 + c / (d : ℝ)) ^ k := by
    have h := geom_sum_mul (1 + c / (d : ℝ)) m
    have hmul : (1 + c / (d : ℝ)) ^ m - 1 =
        ((1 + c / (d : ℝ)) - 1) * ∑ k ∈ Finset.range m, (1 + c / (d : ℝ)) ^ k := by
      rw [mul_comm]
      exact h.symm
    simpa only [add_sub_cancel_left] using hmul
  have hbase_le : ‖1 + c / (d : ℝ)‖ ≤ 1 + |c| := by
    rw [Real.norm_eq_abs]
    calc
      |1 + c / (d : ℝ)| ≤ |1| + |c / (d : ℝ)| := abs_add_le _ _
      _ = 1 + |c| / (d : ℝ) := by rw [abs_one, abs_div, abs_of_pos hd_pos]
      _ ≤ 1 + |c| := by gcongr; exact div_le_self (abs_nonneg c) h1d
  have hsum_le : ‖∑ k ∈ Finset.range m, (1 + c / (d : ℝ)) ^ k‖ ≤ (m : ℝ) * (1 + |c|) ^ m := by
    calc
      ‖∑ k ∈ Finset.range m, (1 + c / (d : ℝ)) ^ k‖
          ≤ ∑ k ∈ Finset.range m, ‖(1 + c / (d : ℝ)) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range m, (1 + |c|) ^ m := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_pow]
          have hkm : k ≤ m := (Finset.mem_range.mp hk).le
          exact (pow_le_pow_left₀ (norm_nonneg _) hbase_le k).trans
            (pow_le_pow_right₀ (by linarith [abs_nonneg c]) hkm)
      _ = (m : ℝ) * (1 + |c|) ^ m := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hgeom, norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos hd_pos,
    Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)]
  calc
    |c| / (d : ℝ) * ‖∑ k ∈ Finset.range m, (1 + c / (d : ℝ)) ^ k‖
        ≤ |c| / (d : ℝ) * ((m : ℝ) * (1 + |c|) ^ m) := by gcongr
    _ = |c| * (m : ℝ) * (1 + |c|) ^ m * (d : ℝ)⁻¹ := by ring

private lemma natCast_pow_isBigO_zpow_sub_one (m N : ℕ) (hm : m < N) :
    (fun d : ℕ ↦ (d : ℝ) ^ m) =O[atTop] fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hle : (m : ℤ) ≤ (N : ℤ) - 1 := by omega
  rw [Real.norm_of_nonneg (pow_nonneg hd_pos.le m),
    Real.norm_of_nonneg (zpow_nonneg hd_pos.le _), one_mul, ← zpow_natCast]
  exact zpow_le_zpow_right₀ h1d hle

private lemma one_add_div_pow_isBigO_pow (m : ℕ) {c : ℝ} (hc : 0 < c) :
    (fun d : ℕ ↦ (1 + (d : ℝ) / c) ^ m) =O[atTop] fun d : ℕ ↦ (d : ℝ) ^ m := by
  refine Asymptotics.IsBigO.of_bound ((1 + c⁻¹) ^ m) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbase : 1 + (d : ℝ) / c ≤ (1 + c⁻¹) * (d : ℝ) := by
    calc
      1 + (d : ℝ) / c ≤ (d : ℝ) + (d : ℝ) * c⁻¹ := by rw [div_eq_mul_inv]; linarith
      _ = (1 + c⁻¹) * (d : ℝ) := by ring
  rw [Real.norm_of_nonneg (pow_nonneg (by positivity) m),
    Real.norm_of_nonneg (pow_nonneg hd_pos.le m), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase m

private lemma natCast_pow_mul_inv_isBigO (N : ℕ) :
    (fun d : ℕ ↦ (d : ℝ) ^ N * (d : ℝ)⁻¹) =O[atTop] fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [one_mul, ← zpow_natCast, ← zpow_neg_one, ← zpow_add₀ hd_pos.ne', sub_eq_add_neg]

private lemma integral_tiltedSum_range_nuOpt {d : ℕ} (hd : 0 < d) {γ ε : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Ioo 0 1) :
    ∫ y, ∑ j ∈ Finset.range d, canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j y
        ∂geomInfSpace (tiltedSuccessProb γ (nuOpt d γ ε)) =
      |Real.log (ε ^ 2)| := by
  have hsum : (fun y : ℕ → ℕ ↦
      ∑ j ∈ Finset.range d, canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j y) =
      fun y ↦ ∑ j : Fin d, canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j.val y := by
    ext y
    exact (Fin.sum_univ_eq_sum_range _ d).symm
  rw [hsum]
  exact integral_tiltedSum_nuOpt hd (iIndepFun_canonicalGeomRV_fin _ _ d)
    (fun j ↦ measurable_canonicalGeomRV _ _ j.val) hγ hε
    (fun j k ↦ geomInfSpace_real_canonicalGeomRV_tiltedPMF hγ (nuOpt_lt_one hd hγ hε) j.val k)

private lemma variance_tiltedSum_range_nuOpt {d : ℕ} (hd : 0 < d) {γ ε : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Ioo 0 1) :
    Real.sqrt (variance (fun ω ↦
        ∑ j ∈ Finset.range d, canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j ω)
        (geomInfSpace (tiltedSuccessProb γ (nuOpt d γ ε)))) =
      Real.sqrt (|Real.log (omega γ)| *
        (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) * |Real.log (ε ^ 2)|) := by
  have hsum : (fun y : ℕ → ℕ ↦
      ∑ j ∈ Finset.range d, canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j y) =
      fun y ↦ ∑ j : Fin d, canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j.val y := by
    ext y
    exact (Fin.sum_univ_eq_sum_range _ d).symm
  rw [hsum, variance_tiltedSum_nuOpt hd (iIndepFun_canonicalGeomRV_fin _ _ d)
    (fun j ↦ measurable_canonicalGeomRV _ _ j.val) hγ hε
    (fun j k ↦ geomInfSpace_real_canonicalGeomRV_tiltedPMF hγ (nuOpt_lt_one hd hγ hε) j.val k)]

private lemma choose_add_ge_pow_div_factorial (N d : ℕ) :
    ((N : ℝ) + 1) ^ d / (d.factorial : ℝ) ≤ (Nat.choose (N + d) d : ℝ) := by
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr d.factorial_pos
  rw [div_le_iff₀ hfac_pos]
  have hnat : (N + 1) ^ d ≤ Nat.choose (N + d) d * d.factorial := by
    calc
      (N + 1) ^ d = ∏ _j ∈ Finset.range d, (N + 1) := by simp
      _ ≤ ∏ j ∈ Finset.range d, (N + d - j) := by
          refine Finset.prod_le_prod fun j hj ↦ ?_
          have hjd : j < d := Finset.mem_range.mp hj
          omega
      _ = (N + d).descFactorial d := (Nat.descFactorial_eq_prod_range (N + d) d).symm
      _ = Nat.choose (N + d) d * d.factorial := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  exact_mod_cast hnat

/-! ## Hockey-Stick Binomial Identity and Explicit QPT Upper Bound -/

/-- Exact hockey-stick binomial representation of information complexity
`n(d, ε) = Nat.choose (N_ω(ε) + d) N_ω(ε)`. -/
theorem infoComplexity_eq_choose_add {d : ℕ} (hd : 0 < d) {γ ε : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Ioo 0 1) :
    infoComplexity d γ ε = Nat.choose (maxCutoff γ ε + d) (maxCutoff γ ε) := by
  rw [infoComplexity_eq_sum_Iic_maxCutoff hγ hε]
  have hIic : Finset.Iic (maxCutoff γ ε) = Finset.range (maxCutoff γ ε + 1) := by
    ext m
    rw [Finset.mem_Iic, Finset.mem_range, Nat.lt_succ_iff]
  rw [hIic]
  have hsum : (∑ m ∈ Finset.range (maxCutoff γ ε + 1), Nat.choose (m + d - 1) m) =
      ∑ m ∈ Finset.range (maxCutoff γ ε + 1), d.multichoose m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.add_sub_assoc hd m, Nat.multichoose_eq, Nat.add_comm d m, Nat.add_sub_assoc hd m]
  rw [hsum, Nat.sum_range_multichoose, Nat.choose_symm_add]

/-- Symmetric binomial representation `n(d, ε) = Nat.choose (N_ω(ε) + d) d`. -/
theorem infoComplexity_eq_choose_add' {d : ℕ} (hd : 0 < d) {γ ε : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Ioo 0 1) :
    infoComplexity d γ ε = Nat.choose (maxCutoff γ ε + d) d := by
  rw [infoComplexity_eq_choose_add hd hγ hε, Nat.choose_symm_add]

/-- Explicit exponential-logarithmic upper bound on `infoComplexity d γ ε`:
`n(d, ε) ≤ exp (d ln (1 + c_ω |ln ε²| / d) + c_ω |ln ε²| ln (1 + d / (c_ω |ln ε²|)))`. -/
theorem infoComplexity_le_exp_log {d : ℕ} (hd : 0 < d) {γ ε : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Ioo 0 1) :
    (infoComplexity d γ ε : ℝ) ≤
      Real.exp ((d : ℝ) * Real.log (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) +
        cOmega γ * |Real.log (ε ^ 2)| *
          Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|))) := by
  let a : ℝ := |Real.log (ε ^ 2)|
  let c : ℝ := cOmega γ
  let κ : ℝ := c * Real.log (1 + (d : ℝ) / (c * a))
  let P : Measure (ℕ → ℕ) := geomInfSpace (tiltedSuccessProb γ (nuOpt d γ ε))
  let S : (ℕ → ℕ) → ℝ := fun ω ↦
    ∑ j ∈ Finset.range d, canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j ω
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ha_pos : 0 < a := abs_log_sq_pos hε
  have hc_pos : 0 < c := cOmega_pos hγ
  have hbase_pos : 0 < 1 + c * a / (d : ℝ) := by positivity
  have harg_pos : 0 < 1 + (d : ℝ) / (c * a) := by positivity
  have hκ_pos : 0 < κ := mul_pos hc_pos (Real.log_pos (lt_add_of_pos_right 1 (by positivity)))
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun j _ ↦ measurable_canonicalGeomRV _ _ j
  have hset_meas : MeasurableSet {ω | S ω < a} := hS_meas measurableSet_Iio
  have hbound : ∀ ω, {ω | S ω < a}.indicator (fun x ↦ Real.exp (κ * S x)) ω ≤ Real.exp (κ * a) :=
    fun ω ↦ Set.indicator_le'
      (fun _ hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hκ_pos.le))
      (fun _ _ ↦ (Real.exp_pos _).le) ω
  have hnonneg : ∀ ω, 0 ≤ {ω | S ω < a}.indicator (fun x ↦ Real.exp (κ * S x)) ω := fun ω ↦
    Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
  have hint : Integrable ({ω | S ω < a}.indicator (fun x ↦ Real.exp (κ * S x))) P := by
    refine (integrable_const (Real.exp (κ * a))).mono'
      ((hS_meas.const_mul κ).exp.indicator hset_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hnonneg ω)]
    exact hbound ω
  have hint_le :
      (∫ ω, {ω | S ω < a}.indicator (fun x ↦ Real.exp (κ * S x)) ω ∂P) ≤ Real.exp (κ * a) := by
    calc
      (∫ ω, {ω | S ω < a}.indicator (fun x ↦ Real.exp (κ * S x)) ω ∂P)
          ≤ ∫ _ : ℕ → ℕ, Real.exp (κ * a) ∂P :=
        integral_mono hint (integrable_const _) hbound
      _ = Real.exp (κ * a) := by simp [P]
  have hpow_eq : (1 + c * a / (d : ℝ)) ^ d =
      Real.exp ((d : ℝ) * Real.log (1 + c * a / (d : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hbase_pos]
  rw [equation_fourth_step_canonical hd hγ hε]
  calc
    (1 + c * a / (d : ℝ)) ^ d *
        ∫ ω, {ω | S ω < a}.indicator (fun x ↦ Real.exp (κ * S x)) ω ∂P
        ≤ (1 + c * a / (d : ℝ)) ^ d * Real.exp (κ * a) :=
      mul_le_mul_of_nonneg_left hint_le (pow_nonneg hbase_pos.le d)
    _ = Real.exp ((d : ℝ) * Real.log (1 + c * a / (d : ℝ))) * Real.exp (κ * a) := by rw [hpow_eq]
    _ = Real.exp ((d : ℝ) * Real.log (1 + c * a / (d : ℝ)) +
          c * a * Real.log (1 + (d : ℝ) / (c * a))) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [κ]
      ring

/-- Explicit quasi-polynomial tractability (`QPT`) bound with `C = Real.exp 1` and
`τ = 2 * cOmega γ`. -/
theorem infoComplexity_le_exp_qpt {d : ℕ} (hd : 0 < d) {γ ε : ℝ} (hγ : 0 < γ)
    (hε : ε ∈ Ioo 0 1) :
    (infoComplexity d γ ε : ℝ) ≤
      Real.exp 1 * Real.exp (2 * cOmega γ * (1 + Real.log d) * (1 + Real.log ε⁻¹)) := by
  let a : ℝ := |Real.log (ε ^ 2)|
  let c : ℝ := cOmega γ
  let x : ℝ := c * a
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha_pos : 0 < a := abs_log_sq_pos hε
  have hc_pos : 0 < c := cOmega_pos hγ
  have hx_pos : 0 < x := mul_pos hc_pos ha_pos
  have h1 : (d : ℝ) * Real.log (1 + x / (d : ℝ)) ≤ x := by
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x / (d : ℝ))
    calc
      (d : ℝ) * Real.log (1 + x / (d : ℝ)) ≤ (d : ℝ) * (x / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
      _ = x := mul_div_cancel₀ x hd_pos.ne'
  have h2 : x * Real.log (1 + (d : ℝ) / x) ≤ x * Real.log (d : ℝ) + 1 := by
    have harg : 1 + (d : ℝ) / x ≤ (d : ℝ) * (1 + 1 / x) := by
      calc
        1 + (d : ℝ) / x ≤ (d : ℝ) + (d : ℝ) / x := by linarith
        _ = (d : ℝ) * (1 + 1 / x) := by ring
    have hlog1 : Real.log (1 + (d : ℝ) / x) ≤ Real.log ((d : ℝ) * (1 + 1 / x)) :=
      Real.log_le_log (by positivity) harg
    have hlog2 : Real.log ((d : ℝ) * (1 + 1 / x)) = Real.log (d : ℝ) + Real.log (1 + 1 / x) :=
      Real.log_mul hd_pos.ne' (by positivity)
    have hlog3 : Real.log (1 + 1 / x) ≤ 1 / x := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / x)
      linarith
    calc
      x * Real.log (1 + (d : ℝ) / x) ≤ x * (Real.log (d : ℝ) + 1 / x) :=
        mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
      _ = x * Real.log (d : ℝ) + 1 := by field_simp [hx_pos.ne']
  have hlog_inv_nn : 0 ≤ Real.log ε⁻¹ :=
    (Real.log_pos ((one_lt_inv₀ hε.1).mpr hε.2)).le
  have h1_log_d_nn : 0 ≤ 1 + Real.log (d : ℝ) := by
    linarith [Real.log_nonneg h1d]
  have hx_eq : x = 2 * c * Real.log ε⁻¹ := by
    dsimp only [x, a]
    rw [abs_log_sq_eq_two_mul_log_inv hε]
    ring
  have hexp_le : (d : ℝ) * Real.log (1 + x / (d : ℝ)) + x * Real.log (1 + (d : ℝ) / x) ≤
      1 + 2 * c * (1 + Real.log d) * (1 + Real.log ε⁻¹) := by
    have hmul : x * (1 + Real.log (d : ℝ)) ≤ 2 * c * (1 + Real.log d) * (1 + Real.log ε⁻¹) := by
      rw [hx_eq]
      have hle : Real.log ε⁻¹ ≤ 1 + Real.log ε⁻¹ := le_add_of_nonneg_left zero_le_one
      calc
        2 * c * Real.log ε⁻¹ * (1 + Real.log (d : ℝ))
            = 2 * c * (1 + Real.log (d : ℝ)) * Real.log ε⁻¹ := by ring
        _ ≤ 2 * c * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  calc
    (infoComplexity d γ ε : ℝ)
        ≤ Real.exp ((d : ℝ) * Real.log (1 + x / (d : ℝ)) + x * Real.log (1 + (d : ℝ) / x)) :=
      infoComplexity_le_exp_log hd hγ hε
    _ ≤ Real.exp (1 + 2 * c * (1 + Real.log d) * (1 + Real.log ε⁻¹)) :=
      Real.exp_le_exp.mpr hexp_le
    _ = Real.exp 1 * Real.exp (2 * c * (1 + Real.log d) * (1 + Real.log ε⁻¹)) := Real.exp_add _ _

/-- Multivariate worst-case Gaussian kernel approximation is quasi-polynomially tractable (`QPT`)
for every shape parameter `γ > 0`. -/
theorem isQPT {γ : ℝ} (hγ : 0 < γ) : IsQPT γ := by
  rw [isQPT_def]
  exact ⟨Real.exp 1, Real.exp_pos 1, 2 * cOmega γ, mul_pos two_pos (cOmega_pos hγ),
    fun d hd ε hε ↦ infoComplexity_le_exp_qpt hd hγ hε⟩

/-! ## Fixed-Error Asymptotic Formula -/

/-- Fixed-error asymptotic formula: for any fixed `γ > 0` and `ε ∈ (0, 1)`,
`n(d, ε) - d ^ N_ω(ε) / N_ω(ε)! = O(d ^ (N_ω(ε) - 1))` as `d → ∞`, using integer exponent
`((maxCutoff γ ε : ℤ) - 1)` to avoid truncated natural subtraction at `maxCutoff γ ε = 0`. -/
theorem fixed_error_theorem {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) :
    (fun d : ℕ ↦ (infoComplexity d γ ε : ℝ) -
        (d : ℝ) ^ maxCutoff γ ε / ((maxCutoff γ ε).factorial : ℝ)) =O[atTop]
      fun d : ℕ ↦ (d : ℝ) ^ ((maxCutoff γ ε : ℤ) - 1) := by
  let N : ℕ := maxCutoff γ ε
  let c : ℝ := cOmega γ * |Real.log (ε ^ 2)|
  have hc_pos : 0 < c := mul_pos (cOmega_pos hγ) (abs_log_sq_pos hε)
  let p : ℕ → ℕ → ℝ := fun d m ↦
    (geomInfSpace (tiltedSuccessProb γ (nuOpt d γ ε))).real
      {ω | ∑ j ∈ Finset.range d, canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j ω =
        (m : ℝ) * |Real.log (omega γ)|}
  let L : ℕ → ℝ := fun m ↦ Real.exp (-c) * c ^ m / (m.factorial : ℝ)
  have hp_isBigO (m : ℕ) : (fun d : ℕ ↦ p d m - L m) =O[atTop] fun d : ℕ ↦ (d : ℝ)⁻¹ :=
    proposition_poisson_canonical hγ hε m
  have hp_bd (m : ℕ) : (fun d : ℕ ↦ p d m) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    have hadd : (fun d : ℕ ↦ (p d m - L m) + L m) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
      ((hp_isBigO m).trans inv_natCast_isBigO_one).add (Asymptotics.isBigO_const_one ℝ (L m) atTop)
    exact hadd.congr_left fun d ↦ sub_add_cancel (p d m) (L m)
  have hlow_term : ∀ m ∈ Finset.range N,
      (fun d : ℕ ↦ (1 + (d : ℝ) / c) ^ m * p d m) =O[atTop]
        fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) := by
    intro m hm
    have hmN : m < N := Finset.mem_range.mp hm
    have hmul : (fun d : ℕ ↦ (1 + (d : ℝ) / c) ^ m * p d m) =O[atTop]
        fun d : ℕ ↦ (d : ℝ) ^ m * (1 : ℝ) :=
      (one_add_div_pow_isBigO_pow m hc_pos).mul (hp_bd m)
    exact (hmul.congr_right fun d ↦ mul_one _).trans (natCast_pow_isBigO_zpow_sub_one m N hmN)
  have hlow_sum :
      (fun d : ℕ ↦ ∑ m ∈ Finset.range N, (1 + (d : ℝ) / c) ^ m * p d m) =O[atTop]
        fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) :=
    Asymptotics.IsBigO.fun_sum hlow_term
  have htop1 :
      (fun d : ℕ ↦ (1 + (d : ℝ) / c) ^ N * (p d N - L N)) =O[atTop]
        fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) :=
    ((one_add_div_pow_isBigO_pow N hc_pos).mul (hp_isBigO N)).trans (natCast_pow_mul_inv_isBigO N)
  have htop2 :
      (fun d : ℕ ↦ L N * ((1 + (d : ℝ) / c) ^ N - ((d : ℝ) / c) ^ N)) =O[atTop]
        fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) := by
    have hdiff : (fun d : ℕ ↦ (c⁻¹ ^ N : ℝ) * ((d : ℝ) ^ N * ((1 + c / (d : ℝ)) ^ N - 1))) =O[atTop]
        fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) := by
      have h1 : (fun d : ℕ ↦ (d : ℝ) ^ N * ((1 + c / (d : ℝ)) ^ N - 1)) =O[atTop]
          fun d : ℕ ↦ (d : ℝ) ^ N * (d : ℝ)⁻¹ :=
        (Asymptotics.isBigO_refl _ atTop).mul (one_add_div_pow_sub_one_isBigO N c)
      exact (h1.const_mul_left (c⁻¹ ^ N)).trans (natCast_pow_mul_inv_isBigO N)
    have hcongr : (fun d : ℕ ↦ L N * ((1 + (d : ℝ) / c) ^ N - ((d : ℝ) / c) ^ N)) =O[atTop]
        fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) := by
      refine (hdiff.const_mul_left (L N)).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcR : c ≠ 0 := hc_pos.ne'
      have hfactor : 1 + (d : ℝ) / c = (d : ℝ) / c * (1 + c / (d : ℝ)) := by
        field_simp [hdR, hcR]
        ring
      rw [hfactor, mul_pow]
      have hdiv : ((d : ℝ) / c) ^ N = c⁻¹ ^ N * (d : ℝ) ^ N := by
        rw [div_eq_mul_inv, mul_pow, mul_comm]
      rw [hdiv]
      ring
    exact hcongr
  let S : ℕ → ℝ := fun d ↦ ∑ m ∈ Finset.Iic N, (1 + (d : ℝ) / c) ^ m * p d m
  let M : ℕ → ℝ := fun d ↦ Real.exp (-c) * (d : ℝ) ^ N / (N.factorial : ℝ)
  have hS_sub_M : (fun d : ℕ ↦ S d - M d) =O[atTop] fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) := by
    have htop := htop1.add htop2
    have htot := hlow_sum.add htop
    refine htot.congr_left fun d ↦ ?_
    have hIic : Finset.Iic N = Finset.range (N + 1) := by
      ext m
      rw [Finset.mem_Iic, Finset.mem_range, Nat.lt_succ_iff]
    dsimp only [S, M, L]
    rw [hIic, Finset.sum_range_succ]
    have hcancel : Real.exp (-c) * c ^ N / (N.factorial : ℝ) * ((d : ℝ) / c) ^ N =
        Real.exp (-c) * (d : ℝ) ^ N / (N.factorial : ℝ) := by
      rw [div_pow]
      field_simp [hc_pos.ne']
    linarith [hcancel]
  let A : ℕ → ℝ := fun d ↦ (1 + c / (d : ℝ)) ^ d
  have hA_sub : (fun d : ℕ ↦ A d - Real.exp c) =O[atTop] fun d : ℕ ↦ (d : ℝ)⁻¹ :=
    one_add_div_pow_sub_exp_isBigO c
  have h1 : (fun d : ℕ ↦ (A d - Real.exp c) * (S d - M d)) =O[atTop]
      fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) := by
    have hm := (hA_sub.trans inv_natCast_isBigO_one).mul hS_sub_M
    exact hm.congr_right fun d ↦ one_mul _
  have h2 : (fun d : ℕ ↦ (A d - Real.exp c) * M d) =O[atTop]
      fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) := by
    have hM_isBigO : M =O[atTop] fun d : ℕ ↦ (d : ℝ) ^ N := by
      dsimp only [M]
      exact (Asymptotics.isBigO_refl _ atTop).const_mul_left (Real.exp (-c) / (N.factorial : ℝ))
        |>.congr_left fun d ↦ by ring
    have hm := hA_sub.mul hM_isBigO
    refine hm.trans ?_
    exact (natCast_pow_mul_inv_isBigO N).congr_left fun d ↦ mul_comm _ _
  have h3 : (fun d : ℕ ↦ Real.exp c * (S d - M d)) =O[atTop]
      fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) :=
    hS_sub_M.const_mul_left (Real.exp c)
  have hprod := (h1.add h2).add h3
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with d hd1
  have hd : 0 < d := hd1
  have hn_eq : (infoComplexity d γ ε : ℝ) = A d * S d := by
    rw [infoComplexity_eq_sum_prob_tilted_nuOpt_canonical hd hγ hε]
    dsimp only [A, S, p, c]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 2
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
      canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j ω) d]
  have hexp_cancel : Real.exp c * M d = (d : ℝ) ^ N / (N.factorial : ℝ) := by
    dsimp only [M]
    rw [← mul_div_assoc, ← mul_assoc, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos c).ne', one_mul]
  rw [hn_eq, ← hexp_cancel]
  ring

/-- Asymptotic ratio limit for fixed `γ > 0` and `ε ∈ (0, 1)`:
`n(d, ε) / (d ^ N_ω(ε) / N_ω(ε)!) → 1` as `d → ∞`. -/
theorem tendsto_infoComplexity_div_pow_maxCutoff {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) :
    Tendsto (fun d : ℕ ↦ (infoComplexity d γ ε : ℝ) /
        ((d : ℝ) ^ maxCutoff γ ε / ((maxCutoff γ ε).factorial : ℝ)))
      atTop (𝓝 1) := by
  let N : ℕ := maxCutoff γ ε
  let g : ℕ → ℝ := fun d ↦ (d : ℝ) ^ N / (N.factorial : ℝ)
  have hO := fixed_error_theorem hγ hε
  have hdiv_O : (fun d : ℕ ↦ (infoComplexity d γ ε : ℝ) / g d - 1) =O[atTop]
      fun d : ℕ ↦ (d : ℝ)⁻¹ := by
    have hdiv_g : (fun d : ℕ ↦ ((infoComplexity d γ ε : ℝ) - g d) * (g d)⁻¹) =O[atTop]
        fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) * (g d)⁻¹ :=
      hO.mul (Asymptotics.isBigO_refl (fun d ↦ (g d)⁻¹) atTop)
    have hg_ratio : (fun d : ℕ ↦ (d : ℝ) ^ ((N : ℤ) - 1) * (g d)⁻¹) =O[atTop]
        fun d : ℕ ↦ (d : ℝ)⁻¹ := by
      refine Asymptotics.IsBigO.of_bound (N.factorial : ℝ) ?_
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hfac_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr N.factorial_pos
      have hratio : (d : ℝ) ^ ((N : ℤ) - 1) * (g d)⁻¹ = (N.factorial : ℝ) * (d : ℝ)⁻¹ := by
        dsimp only [g]
        rw [← div_eq_mul_inv, div_div_eq_mul_div, ← zpow_natCast (d : ℝ) N, div_eq_mul_inv,
          mul_comm, ← mul_assoc, ← zpow_neg (d : ℝ) N, ← zpow_add₀ hd_pos.ne']
        have hexp : -(N : ℤ) + ((N : ℤ) - 1) = -1 := by ring
        rw [hexp, zpow_neg_one, mul_comm]
      rw [hratio, norm_mul, Real.norm_of_nonneg hfac_pos.le]
    refine (hdiv_g.trans hg_ratio).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hg_pos : 0 < g d := div_pos (pow_pos hd_pos N) (Nat.cast_pos.mpr N.factorial_pos)
    rw [← div_eq_mul_inv, sub_div, div_self hg_pos.ne']
  have hzero : Tendsto (fun d : ℕ ↦ (infoComplexity d γ ε : ℝ) / g d - 1) atTop (𝓝 0) :=
    hdiv_O.trans_tendsto (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa only [sub_add_cancel, zero_add] using hzero.add (tendsto_const_nhds (x := (1 : ℝ)))

/-! ## Logarithmic Non-Fixed-Error Asymptotics -/

private lemma tendsto_denom_nonfixed_atTop {γ : ℝ} (hγ : 0 < γ) {ε : ℕ → ℝ}
    (hε : ∀ d, 0 < d → ε d ∈ Ioo 0 1) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦
        |Real.log (ε d ^ 2)| * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε d ^ 2)|)))
      atTop atTop := by
  have ha_lim : Tendsto (fun d : ℕ ↦ |Real.log (ε d ^ 2)|) atTop atTop :=
    tendsto_abs_log_sq_atTop hε hε_lim
  have hinv_a : Tendsto (fun d : ℕ ↦ (|Real.log (ε d ^ 2)|)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ha_lim
  have hc_div_d : Tendsto (fun d : ℕ ↦ cOmega γ / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum_lim : Tendsto (fun d : ℕ ↦ cOmega γ / (d : ℝ) + (|Real.log (ε d ^ 2)|)⁻¹)
      atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [add_zero] using hc_div_d.add hinv_a
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hc_pos := cOmega_pos hγ
      have ha_pos := abs_log_sq_pos (hε d hd)
      exact add_pos (div_pos hc_pos hd_pos) (inv_pos.mpr ha_pos)
  have hlow_lim : Tendsto (fun d : ℕ ↦ (cOmega γ / (d : ℝ) + (|Real.log (ε d ^ 2)|)⁻¹)⁻¹)
      atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hsum_lim
  refine tendsto_atTop_mono' atTop ?_ hlow_lim
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc_pos := cOmega_pos hγ
  have ha_pos := abs_log_sq_pos (hε d hd)
  have harg_pos : 0 < 1 + (d : ℝ) / (cOmega γ * |Real.log (ε d ^ 2)|) := by positivity
  have hlog_ge := Real.one_sub_inv_le_log_of_pos harg_pos
  have hid : (cOmega γ / (d : ℝ) + (|Real.log (ε d ^ 2)|)⁻¹)⁻¹ =
      |Real.log (ε d ^ 2)| * (1 - (1 + (d : ℝ) / (cOmega γ * |Real.log (ε d ^ 2)|))⁻¹) := by
    field_simp [hd_pos.ne', hc_pos.ne', ha_pos.ne']
    ring
  rw [hid]
  exact mul_le_mul_of_nonneg_left hlog_ge ha_pos.le

private lemma tendsto_lowerInterval_prob_nonfixed {γ : ℝ} (hγ : 0 < γ) {ε : ℕ → ℝ}
    (hε : ∀ d, 0 < d → ε d ∈ Ioo 0 1) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦
        (geomInfSpace (tiltedSuccessProb γ (nuOpt d γ (ε d)))).real
          {ω | |Real.log (ε d ^ 2)| -
              Real.sqrt (|Real.log (omega γ)| *
                (1 + cOmega γ * |Real.log (ε d ^ 2)| / (d : ℝ)) * |Real.log (ε d ^ 2)|) <
            ∑ j ∈ Finset.range d,
              canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ (ε d))) γ j ω ∧
            ∑ j ∈ Finset.range d,
              canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ (ε d))) γ j ω ≤
            |Real.log (ε d ^ 2)| -
              Real.sqrt (|Real.log (omega γ)| *
                (1 + cOmega γ * |Real.log (ε d ^ 2)| / (d : ℝ)) * |Real.log (ε d ^ 2)|) / 2})
      atTop (𝓝 (cdf (gaussianReal 0 1) (-1 / 2) - cdf (gaussianReal 0 1) (-1))) := by
  let a : ℕ → ℝ := fun d ↦ |Real.log (ε d ^ 2)|
  let b : ℕ → ℝ := fun d ↦ Real.sqrt (|Real.log (omega γ)| *
    (1 + cOmega γ * a d / (d : ℝ)) * a d)
  let P : ℕ → Measure (ℕ → ℕ) := fun d ↦ geomInfSpace (tiltedSuccessProb γ (nuOpt d γ (ε d)))
  let S : ℕ → (ℕ → ℕ) → ℝ := fun d ω ↦
    ∑ j ∈ Finset.range d, canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ (ε d))) γ j ω
  let Z : ℕ → (ℕ → ℕ) → ℝ := fun d ω ↦ (S d ω - a d) / b d
  let Δ : ℕ → ℝ := fun d ↦ sSup (Set.range fun x : ℝ ↦
    |(P d).real {ω | (S d ω - ∫ y, S d y ∂P d) / Real.sqrt (variance (S d) (P d)) ≤ x} -
      cdf (gaussianReal 0 1) x|)
  have hΔ : Tendsto Δ atTop (𝓝 0) := proposition_normal_canonical hγ hε hε_lim
  have hbdd (d : ℕ) : BddAbove (Set.range fun x : ℝ ↦
      |(P d).real {ω | (S d ω - ∫ y, S d y ∂P d) / Real.sqrt (variance (S d) (P d)) ≤ x} -
        cdf (gaussianReal 0 1) x|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 : |(P d).real {ω | (S d ω - ∫ y, S d y ∂P d) /
        Real.sqrt (variance (S d) (P d)) ≤ x}| ≤ 1 :=
      (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
    have h2 : |cdf (gaussianReal 0 1) x| ≤ 1 :=
      (abs_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _)
    linarith [abs_sub ((P d).real {ω | (S d ω - ∫ y, S d y ∂P d) /
      Real.sqrt (variance (S d) (P d)) ≤ x}) (cdf (gaussianReal 0 1) x)]
  have hpt (x : ℝ) : Tendsto (fun d : ℕ ↦ (P d).real {ω | Z d ω ≤ x})
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hΔ
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hmean := integral_tiltedSum_range_nuOpt hd hγ (hε d hd)
    have hvar := variance_tiltedSum_range_nuOpt hd hγ (hε d hd)
    have hset : {ω | Z d ω ≤ x} =
        {ω | (S d ω - ∫ y, S d y ∂P d) / Real.sqrt (variance (S d) (P d)) ≤ x} := by
      ext ω
      dsimp only [Z]
      rw [hmean, hvar]
    rw [hset, Real.norm_eq_abs]
    exact le_csSup (hbdd d) ⟨x, rfl⟩
  have hdiff := (hpt (-1 / 2)).sub (hpt (-1))
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have ha_pos : 0 < a d := abs_log_sq_pos (hε d hd)
  have hb_pos : 0 < b d :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (abs_log_omega_pos hγ) (by
      have hc := cOmega_pos hγ
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      positivity)) ha_pos)
  have hS_meas : Measurable (S d) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_canonicalGeomRV _ _ j
  have hZ_meas : Measurable (Z d) := (hS_meas.sub_const _).div_const _
  let A : Set (ℕ → ℕ) := {ω | Z d ω ≤ -1 / 2}
  let B : Set (ℕ → ℕ) := {ω | Z d ω ≤ -1}
  have hB_meas : MeasurableSet B := hZ_meas measurableSet_Iic
  have hBA : B ⊆ A := fun ω (hω : Z d ω ≤ -1) ↦ hω.trans (by norm_num)
  have hE_eq : {ω | a d - b d < S d ω ∧ S d ω ≤ a d - b d / 2} = A \ B := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, A, B, Z]
    rw [div_le_iff₀ hb_pos, div_le_iff₀ hb_pos]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  rw [hE_eq, measureReal_sdiff hBA hB_meas]

private lemma logarithmic_nonfixed_error_lower_bound {γ ε : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hprob_ge : C₀ / 2 ≤
      (geomInfSpace (tiltedSuccessProb γ (nuOpt d γ ε))).real
        {ω | |Real.log (ε ^ 2)| -
            Real.sqrt (|Real.log (omega γ)| *
              (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) * |Real.log (ε ^ 2)|) <
          ∑ j ∈ Finset.range d,
            canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j ω ∧
          ∑ j ∈ Finset.range d,
            canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j ω ≤
          |Real.log (ε ^ 2)| -
            Real.sqrt (|Real.log (omega γ)| *
              (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) * |Real.log (ε ^ 2)|) / 2}) :
    -(cOmega γ * (Real.sqrt (|Real.log (omega γ)| *
        (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) * |Real.log (ε ^ 2)|) /
      |Real.log (ε ^ 2)|)) +
      Real.log (C₀ / 2) /
        (|Real.log (ε ^ 2)| * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|))) ≤
      (Real.log (infoComplexity d γ ε : ℝ) -
        ((d : ℝ) * Real.log (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) +
          cOmega γ * |Real.log (ε ^ 2)| *
            Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|)))) /
        (|Real.log (ε ^ 2)| * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|))) := by
  let a : ℝ := |Real.log (ε ^ 2)|
  let b : ℝ := Real.sqrt (|Real.log (omega γ)| * (1 + cOmega γ * a / (d : ℝ)) * a)
  let M : ℝ := (d : ℝ) * Real.log (1 + cOmega γ * a / (d : ℝ)) +
    cOmega γ * a * Real.log (1 + (d : ℝ) / (cOmega γ * a))
  let denom : ℝ := a * Real.log (1 + (d : ℝ) / (cOmega γ * a))
  let P : Measure (ℕ → ℕ) := geomInfSpace (tiltedSuccessProb γ (nuOpt d γ ε))
  let S : (ℕ → ℕ) → ℝ := fun ω ↦
    ∑ j ∈ Finset.range d, canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ ε)) γ j ω
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ha_pos : 0 < a := abs_log_sq_pos hε
  have hc_pos : 0 < cOmega γ := cOmega_pos hγ
  have hω_pos : 0 < |Real.log (omega γ)| := abs_log_omega_pos hγ
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hlog_arg : 0 < Real.log (1 + (d : ℝ) / (cOmega γ * a)) :=
    Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have hdenom_pos : 0 < denom := mul_pos ha_pos hlog_arg
  let κ : ℝ := cOmega γ * Real.log (1 + (d : ℝ) / (cOmega γ * a))
  have hκ_pos : 0 < κ := mul_pos hc_pos hlog_arg
  let E : Set (ℕ → ℕ) := {ω | a - b < S ω ∧ S ω ≤ a - b / 2}
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun j _ ↦ measurable_canonicalGeomRV _ _ j
  have hE_meas : MeasurableSet E :=
    (hS_meas measurableSet_Ioi).inter (hS_meas measurableSet_Iic)
  have hset_meas : MeasurableSet {ω | S ω < a} := hS_meas measurableSet_Iio
  have hESub : E ⊆ {ω | S ω < a} := fun ω hω ↦ by
    change S ω < a
    have h2 : S ω ≤ a - b / 2 := hω.2
    linarith [hb_pos]
  have hle_ind : ∀ ω, E.indicator (fun _ ↦ Real.exp (κ * (a - b))) ω ≤
      {ω | S ω < a}.indicator (fun x ↦ Real.exp (κ * S x)) ω := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hESub hω)]
      have h1 : a - b < S ω := hω.1
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1.le hκ_pos.le)
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
  have hint_E : Integrable (E.indicator (fun _ ↦ Real.exp (κ * (a - b)))) P :=
    (integrable_const _).indicator hE_meas
  have hint_S : Integrable
      ({ω | S ω < a}.indicator (fun x ↦ Real.exp (κ * S x))) P := by
    refine (integrable_const (Real.exp (κ * a))).mono'
      ((hS_meas.const_mul κ).exp.indicator hset_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω)]
    exact Set.indicator_le'
      (fun _ hx ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) hκ_pos.le))
      (fun _ _ ↦ (Real.exp_pos _).le) ω
  have hint_ge : P.real E * Real.exp (κ * (a - b)) ≤
      ∫ ω, {ω | S ω < a}.indicator (fun x ↦ Real.exp (κ * S x)) ω ∂P := by
    calc
      P.real E * Real.exp (κ * (a - b))
          = ∫ ω, E.indicator (fun _ ↦ Real.exp (κ * (a - b))) ω ∂P := by
            rw [integral_indicator_const _ hE_meas, smul_eq_mul]
      _ ≤ ∫ ω, {ω | S ω < a}.indicator (fun x ↦ Real.exp (κ * S x)) ω ∂P :=
            integral_mono hint_E hint_S hle_ind
  have hbase_pos : 0 < 1 + cOmega γ * a / (d : ℝ) := by positivity
  have hpow_eq : (1 + cOmega γ * a / (d : ℝ)) ^ d =
      Real.exp ((d : ℝ) * Real.log (1 + cOmega γ * a / (d : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hbase_pos]
  have hn_ge : Real.exp (M - κ * b) * (C₀ / 2) ≤ (infoComplexity d γ ε : ℝ) := by
    rw [equation_fourth_step_canonical hd hγ hε]
    calc
      Real.exp (M - κ * b) * (C₀ / 2)
          = Real.exp ((d : ℝ) * Real.log (1 + cOmega γ * a / (d : ℝ))) *
              Real.exp (κ * (a - b)) * (C₀ / 2) := by
            dsimp only [M, κ]
            rw [← Real.exp_add]
            ring_nf
      _ = Real.exp ((d : ℝ) * Real.log (1 + cOmega γ * a / (d : ℝ))) *
            ((C₀ / 2) * Real.exp (κ * (a - b))) := by ring
      _ ≤ (1 + cOmega γ * a / (d : ℝ)) ^ d *
            (P.real E * Real.exp (κ * (a - b))) := by
            rw [hpow_eq]
            gcongr
      _ ≤ (1 + cOmega γ * a / (d : ℝ)) ^ d *
            ∫ ω, {ω | S ω < a}.indicator (fun x ↦ Real.exp (κ * S x)) ω ∂P := by
            gcongr
  have hlog_ge : M - κ * b + Real.log (C₀ / 2) ≤ Real.log (infoComplexity d γ ε : ℝ) := by
    have hC_pos : 0 < Real.exp (M - κ * b) * (C₀ / 2) :=
      mul_pos (Real.exp_pos _) (half_pos hC₀_pos)
    calc
      M - κ * b + Real.log (C₀ / 2)
          = Real.log (Real.exp (M - κ * b) * (C₀ / 2)) := by
            rw [Real.log_mul (Real.exp_pos _).ne' (half_pos hC₀_pos).ne', Real.log_exp]
      _ ≤ Real.log (infoComplexity d γ ε : ℝ) := Real.log_le_log hC_pos hn_ge
  have hκ_div : κ * b / denom = cOmega γ * (b / a) := by
    have hid : κ * b / denom =
        (cOmega γ * b * Real.log (1 + (d : ℝ) / (cOmega γ * a))) /
          (a * Real.log (1 + (d : ℝ) / (cOmega γ * a))) := by
      dsimp only [κ, denom]
      ring
    rw [hid, mul_div_mul_right _ _ hlog_arg.ne', mul_div_assoc]
  calc
    -(cOmega γ * (b / a)) + Real.log (C₀ / 2) / denom
        = (-κ * b + Real.log (C₀ / 2)) / denom := by
          rw [← hκ_div]
          ring
    _ ≤ (Real.log (infoComplexity d γ ε : ℝ) - M) / denom := by
          gcongr
          linarith

/-- Logarithmic non-fixed-error asymptotics: for any `γ > 0` and sequence `ε d ∈ (0, 1)` with
`ε d → 0`,
`(ln n(d, ε_d) - (d ln (1 + c_ω |ln ε_d²| / d) + c_ω |ln ε_d²| ln (1 + d / (c_ω |ln ε_d²|)))) /
 (|ln ε_d²| ln (1 + d / (c_ω |ln ε_d²|))) → 0` as `d → ∞`. -/
theorem logarithmic_nonfixed_error_theorem {γ : ℝ} (hγ : 0 < γ) {ε : ℕ → ℝ}
    (hε : ∀ d, 0 < d → ε d ∈ Ioo 0 1) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun d : ℕ ↦
        (Real.log (infoComplexity d γ (ε d) : ℝ) -
          ((d : ℝ) * Real.log (1 + cOmega γ * |Real.log (ε d ^ 2)| / (d : ℝ)) +
            cOmega γ * |Real.log (ε d ^ 2)| *
              Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε d ^ 2)|)))) /
          (|Real.log (ε d ^ 2)| *
            Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε d ^ 2)|))))
      atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun d ↦ |Real.log (ε d ^ 2)|
  let b : ℕ → ℝ := fun d ↦ Real.sqrt (|Real.log (omega γ)| *
    (1 + cOmega γ * a d / (d : ℝ)) * a d)
  let M : ℕ → ℝ := fun d ↦
    (d : ℝ) * Real.log (1 + cOmega γ * a d / (d : ℝ)) +
      cOmega γ * a d * Real.log (1 + (d : ℝ) / (cOmega γ * a d))
  let denom : ℕ → ℝ := fun d ↦ a d * Real.log (1 + (d : ℝ) / (cOmega γ * a d))
  let P : ℕ → Measure (ℕ → ℕ) := fun d ↦ geomInfSpace (tiltedSuccessProb γ (nuOpt d γ (ε d)))
  let S : ℕ → (ℕ → ℕ) → ℝ := fun d ω ↦
    ∑ j ∈ Finset.range d, canonicalGeomRV (tiltedSuccessProb γ (nuOpt d γ (ε d))) γ j ω
  let C₀ : ℝ := cdf (gaussianReal 0 1) (-1 / 2) - cdf (gaussianReal 0 1) (-1)
  have hC₀_pos : 0 < C₀ :=
    sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num))
  have hprob_lim := tendsto_lowerInterval_prob_nonfixed hγ hε hε_lim
  have hprob_ev : ∀ᶠ d : ℕ in atTop,
      C₀ / 2 ≤ (P d).real {ω | a d - b d < S d ω ∧ S d ω ≤ a d - b d / 2} :=
    hprob_lim (Ici_mem_nhds (half_lt_self hC₀_pos))
  have hdenom_lim : Tendsto denom atTop atTop := tendsto_denom_nonfixed_atTop hγ hε hε_lim
  have ha_lim : Tendsto a atTop atTop := tendsto_abs_log_sq_atTop hε hε_lim
  have hω_pos : 0 < |Real.log (omega γ)| := abs_log_omega_pos hγ
  have hc_pos : 0 < cOmega γ := cOmega_pos hγ
  have hb_div_a_lim : Tendsto (fun d : ℕ ↦ b d / a d) atTop (𝓝 0) := by
    have hrad : Tendsto (fun d : ℕ ↦ |Real.log (omega γ)| *
        ((a d)⁻¹ + cOmega γ / (d : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun d : ℕ ↦ (a d)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ha_lim
      have h2 : Tendsto (fun d : ℕ ↦ cOmega γ / (d : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [add_zero, mul_zero] using (h1.add h2).const_mul |Real.log (omega γ)|
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hrad
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have ha_pos : 0 < a d := abs_log_sq_pos (hε d hd)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    dsimp only [b, Function.comp_def]
    have hinner : |Real.log (omega γ)| * ((a d)⁻¹ + cOmega γ / (d : ℝ)) =
        |Real.log (omega γ)| * (1 + cOmega γ * a d / (d : ℝ)) * a d / a d ^ 2 := by
      field_simp [ha_pos.ne', hd_pos.ne']
    rw [hinner, Real.sqrt_div (by positivity), Real.sqrt_sq ha_pos.le]
  have hlow_err : Tendsto (fun d : ℕ ↦
      -(cOmega γ * (b d / a d)) + Real.log (C₀ / 2) / denom d) atTop (𝓝 0) := by
    have h1 := (hb_div_a_lim.const_mul (cOmega γ)).neg
    have h2 : Tendsto (fun d : ℕ ↦ Real.log (C₀ / 2) / denom d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hdenom_lim
    simpa only [mul_zero, neg_zero, add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_err tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hprob_ev] with d hd hprob_ge
    exact logarithmic_nonfixed_error_lower_bound hd hγ (hε d hd) hC₀_pos hprob_ge
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hc_pos := cOmega_pos hγ
    have ha_pos : 0 < a d := abs_log_sq_pos (hε d hd)
    have hlog_arg : 0 < Real.log (1 + (d : ℝ) / (cOmega γ * a d)) :=
      Real.log_pos (lt_add_of_pos_right 1 (by positivity))
    have hdenom_pos : 0 < denom d := mul_pos ha_pos hlog_arg
    have hn_pos : (0 : ℝ) < infoComplexity d γ (ε d) := by
      exact_mod_cast one_le_infoComplexity hγ (hε d hd)
    have hlog_le : Real.log (infoComplexity d γ (ε d) : ℝ) ≤ M d := by
      have hexp := infoComplexity_le_exp_log hd hγ (hε d hd)
      calc
        Real.log (infoComplexity d γ (ε d) : ℝ) ≤ Real.log (Real.exp (M d)) :=
          Real.log_le_log hn_pos hexp
        _ = M d := Real.log_exp (M d)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog_le) hdenom_pos.le

/-- Existential remainder form of the logarithmic non-fixed-error asymptotic formula. -/
theorem logarithmic_nonfixed_error_theorem_exists {γ : ℝ} (hγ : 0 < γ) {ε : ℕ → ℝ}
    (hε : ∀ d, 0 < d → ε d ∈ Ioo 0 1) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ R : ℕ → ℝ,
      (∀ d, 0 < d →
        Real.log (infoComplexity d γ (ε d) : ℝ) =
          (d : ℝ) * Real.log (1 + cOmega γ * |Real.log (ε d ^ 2)| / (d : ℝ)) +
            cOmega γ * |Real.log (ε d ^ 2)| *
              Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε d ^ 2)|)) + R d) ∧
      Tendsto (fun d : ℕ ↦
        R d / (|Real.log (ε d ^ 2)| *
          Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε d ^ 2)|)))) atTop (𝓝 0) :=
  ⟨fun d ↦ Real.log (infoComplexity d γ (ε d) : ℝ) -
      ((d : ℝ) * Real.log (1 + cOmega γ * |Real.log (ε d ^ 2)| / (d : ℝ)) +
        cOmega γ * |Real.log (ε d ^ 2)| *
          Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε d ^ 2)|))),
    fun _ _ ↦ by ring,
    logarithmic_nonfixed_error_theorem hγ hε hε_lim⟩

/-! ## Negative Tractability and Consistency with QPT -/

/-- Strong polynomial tractability implies polynomial tractability. -/
theorem isPT_of_isSPT {γ : ℝ} (h : IsSPT γ) : IsPT γ := by
  rw [isSPT_def] at h
  rw [isPT_def]
  obtain ⟨C, hC, τ, hτ, hbound⟩ := h
  refine ⟨C, hC, τ, hτ, 1, zero_lt_one, fun d hd ε hε ↦ ?_⟩
  have h1d : (1 : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact_mod_cast hd
  calc
    (infoComplexity d γ ε : ℝ) ≤ C * ε ^ (-τ) := hbound d hd ε hε
    _ = (C * ε ^ (-τ)) * 1 := (mul_one _).symm
    _ ≤ C * ε ^ (-τ) * (d : ℝ) ^ (1 : ℝ) :=
      mul_le_mul_of_nonneg_left h1d (mul_nonneg hC.le (Real.rpow_nonneg hε.1.le _))

/-- Multivariate Gaussian kernel approximation is not polynomially tractable (`PT`) for any
`γ > 0`. -/
theorem not_isPT {γ : ℝ} (hγ : 0 < γ) : ¬ IsPT γ := by
  rw [isPT_def]
  rintro ⟨C, hC, τ₁, _, τ₂, hτ₂, hbound⟩
  let M : ℕ := Nat.floor τ₂ + 1
  let x : ℝ := ((M : ℝ) + 1) / cOmega γ
  let ε : ℝ := Real.exp (-x)
  have hc_pos : 0 < cOmega γ := cOmega_pos hγ
  have hx_pos : 0 < x := div_pos (by positivity) hc_pos
  have hε : ε ∈ Ioo 0 1 := ⟨Real.exp_pos (-x), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)⟩
  have hM_lt : (M : ℝ) < cOmega γ * |Real.log (ε ^ 2)| := by
    have heq : |Real.log (ε ^ 2)| = 2 * x := by
      dsimp only [ε]
      rw [abs_log_sq_eq_two_mul_log_inv hε, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [heq]
    dsimp only [x]
    rw [mul_left_comm, mul_div_cancel₀ _ hc_pos.ne']
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hMN : M ≤ maxCutoff γ ε := by
    have hmem := (mem_Iic_maxCutoff_iff hγ hε M).mpr hM_lt
    exact Finset.mem_Iic.mp hmem
  let N : ℕ := maxCutoff γ ε
  have hτ₂_lt : τ₂ < (N : ℝ) := by
    have hfloor : τ₂ < (M : ℝ) := by
      simpa [M] using Nat.lt_floor_add_one τ₂
    have hMN_R : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
    exact hfloor.trans_le hMN_R
  have hlim := tendsto_infoComplexity_div_pow_maxCutoff hγ hε
  have hev_ge : ∀ᶠ d : ℕ in atTop,
      (1 / 2 : ℝ) * ((d : ℝ) ^ N / (N.factorial : ℝ)) ≤ (infoComplexity d γ ε : ℝ) := by
    filter_upwards [eventually_ge_atTop 1,
      hlim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with d hd hratio
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hg_pos : 0 < (d : ℝ) ^ N / (N.factorial : ℝ) :=
      div_pos (pow_pos hd_pos N) (Nat.cast_pos.mpr N.factorial_pos)
    exact (le_div_iff₀ hg_pos).mp hratio
  have hK_bd : ∀ᶠ d : ℕ in atTop,
      (d : ℝ) ^ ((N : ℝ) - τ₂) ≤ 2 * (N.factorial : ℝ) * C * ε ^ (-τ₁) := by
    filter_upwards [eventually_ge_atTop 1, hev_ge] with d hd hge
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hfac_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr N.factorial_pos
    have hcomb : (1 / 2 : ℝ) * ((d : ℝ) ^ N / (N.factorial : ℝ)) ≤
        C * ε ^ (-τ₁) * (d : ℝ) ^ τ₂ := hge.trans (hbound d hd ε hε)
    have hmul := mul_le_mul_of_nonneg_right hcomb (by positivity : 0 ≤ 2 * (N.factorial : ℝ))
    have hlhs : (1 / 2 : ℝ) * ((d : ℝ) ^ N / (N.factorial : ℝ)) * (2 * (N.factorial : ℝ)) =
        (d : ℝ) ^ (N : ℝ) := by
      rw [Real.rpow_natCast]
      field_simp [hfac_pos.ne']
    rw [hlhs] at hmul
    have hrpow : (d : ℝ) ^ ((N : ℝ) - τ₂) = (d : ℝ) ^ (N : ℝ) / (d : ℝ) ^ τ₂ :=
      Real.rpow_sub hd_pos (N : ℝ) τ₂
    rw [hrpow, div_le_iff₀ (Real.rpow_pos_of_pos hd_pos τ₂)]
    linarith [show C * ε ^ (-τ₁) * (d : ℝ) ^ τ₂ * (2 * (N.factorial : ℝ)) =
      2 * (N.factorial : ℝ) * C * ε ^ (-τ₁) * (d : ℝ) ^ τ₂ by ring]
  have hrpow_lim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ ((N : ℝ) - τ₂)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hτ₂_lt)).comp tendsto_natCast_atTop_atTop
  obtain ⟨d, hd1, hd2⟩ := (hK_bd.and
    (hrpow_lim.eventually (eventually_gt_atTop (2 * (N.factorial : ℝ) * C * ε ^ (-τ₁))))).exists
  linarith

/-- Multivariate Gaussian kernel approximation is not strongly polynomially tractable (`SPT`) for
any `γ > 0`. -/
theorem not_isSPT {γ : ℝ} (hγ : 0 < γ) : ¬ IsSPT γ :=
  fun h ↦ not_isPT hγ (isPT_of_isSPT h)

/-- Multivariate Gaussian kernel approximation does not satisfy exponential convergence and
quasi-polynomial tractability (`EC-QPT`) for any `γ > 0`. -/
theorem not_isECQPT {γ : ℝ} (hγ : 0 < γ) : ¬ IsECQPT γ := by
  rw [isECQPT_def]
  rintro ⟨C, hC, τ, hτ, hbound⟩
  let k : ℕ := Nat.ceil (3 * τ) + 2
  let d : ℕ := k ^ 2
  have hk_ge : 2 ≤ k := by omega
  have hd_pos : 0 < d := by positivity
  have hk_gt : 3 * τ < (k : ℝ) := by
    have h1 : 3 * τ ≤ (Nat.ceil (3 * τ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (3 * τ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast rfl
    linarith
  let α : ℝ := τ * (1 + Real.log (d : ℝ))
  have hα_lt : α < (d : ℝ) := by
    have hk_pos : (0 : ℝ) < k := by positivity
    have h1k : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hd_eq : (d : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast rfl
    have hlog_d : Real.log (d : ℝ) = 2 * Real.log (k : ℝ) := by
      rw [hd_eq, Real.log_pow, Nat.cast_ofNat]
    have hlog_k : Real.log (k : ℝ) ≤ (k : ℝ) := Real.log_le_self hk_pos.le
    calc
      α = τ * (1 + 2 * Real.log (k : ℝ)) := by
          dsimp only [α]
          rw [hlog_d]
      _ ≤ τ * ((k : ℝ) + 2 * (k : ℝ)) := by
          gcongr
      _ = (3 * τ) * (k : ℝ) := by ring
      _ < (k : ℝ) * (k : ℝ) := mul_lt_mul_of_pos_right hk_gt hk_pos
      _ = (d : ℝ) := by rw [hd_eq, sq]
  have hα_nn : 0 ≤ α := mul_nonneg hτ.le (by
    have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    linarith [Real.log_nonneg h1d])
  let ε : ℕ → ℝ := fun n ↦ Real.exp (-((n : ℝ) + 1))
  have hε (n : ℕ) : ε n ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hlow (n : ℕ) : (2 * cOmega γ * ((n : ℝ) + 1)) ^ d / (d.factorial : ℝ) ≤
      (infoComplexity d γ (ε n) : ℝ) := by
    have hlog_inv : Real.log (ε n)⁻¹ = (n : ℝ) + 1 := by
      dsimp only [ε]
      rw [← Real.exp_neg, neg_neg, Real.log_exp]
    have hcut : 2 * cOmega γ * ((n : ℝ) + 1) ≤ (maxCutoff γ (ε n) : ℝ) + 1 := by
      calc
        2 * cOmega γ * ((n : ℝ) + 1) = cOmega γ * |Real.log ((ε n) ^ 2)| := by
          rw [abs_log_sq_eq_two_mul_log_inv (hε n), hlog_inv]
          ring
        _ ≤ (maxCutoff γ (ε n) : ℝ) + 1 := le_maxCutoff_add_one hγ (hε n)
    rw [infoComplexity_eq_choose_add' hd_pos hγ (hε n)]
    calc
      (2 * cOmega γ * ((n : ℝ) + 1)) ^ d / (d.factorial : ℝ)
          ≤ ((maxCutoff γ (ε n) : ℝ) + 1) ^ d / (d.factorial : ℝ) := by
        gcongr
        have hc := cOmega_pos hγ
        positivity
      _ ≤ (Nat.choose (maxCutoff γ (ε n) + d) d : ℝ) :=
        choose_add_ge_pow_div_factorial (maxCutoff γ (ε n)) d
  have hup (n : ℕ) : (infoComplexity d γ (ε n) : ℝ) ≤
      C * Real.exp α * (2 * ((n : ℝ) + 1)) ^ α := by
    have hlog_inv : Real.log (ε n)⁻¹ = (n : ℝ) + 1 := by
      dsimp only [ε]
      rw [← Real.exp_neg, neg_neg, Real.log_exp]
    have h1L : (1 : ℝ) + Real.log (ε n)⁻¹ ≤ 2 * ((n : ℝ) + 1) := by
      rw [hlog_inv]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos_L : 0 < 1 + Real.log (ε n)⁻¹ := by
      rw [hlog_inv]
      positivity
    calc
      (infoComplexity d γ (ε n) : ℝ)
          ≤ C * Real.exp (α * (1 + Real.log (1 + Real.log (ε n)⁻¹))) :=
        hbound d hd_pos (ε n) (hε n)
      _ = C * Real.exp α * Real.exp (α * Real.log (1 + Real.log (ε n)⁻¹)) := by
        rw [mul_add, mul_one, Real.exp_add, ← mul_assoc]
      _ = C * Real.exp α * (1 + Real.log (ε n)⁻¹) ^ α := by
        rw [mul_comm α, ← Real.rpow_def_of_pos hpos_L]
      _ ≤ C * Real.exp α * (2 * ((n : ℝ) + 1)) ^ α := by
        gcongr
  let K : ℝ := C * Real.exp α * 2 ^ α * (d.factorial : ℝ) / (2 * cOmega γ) ^ d
  have h_bd (n : ℕ) : ((n : ℝ) + 1) ^ ((d : ℝ) - α) ≤ K := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr d.factorial_pos
    have hc2_pos : 0 < (2 * cOmega γ) ^ d := pow_pos (mul_pos two_pos (cOmega_pos hγ)) d
    have hcomb := (hlow n).trans (hup n)
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) + 1) d,
      Real.mul_rpow (by positivity) hn1_pos.le] at hcomb
    have hmul := mul_le_mul_of_nonneg_right hcomb hfac_pos.le
    rw [div_mul_cancel₀ _ hfac_pos.ne'] at hmul
    have hrpow : ((n : ℝ) + 1) ^ ((d : ℝ) - α) = ((n : ℝ) + 1) ^ (d : ℝ) / ((n : ℝ) + 1) ^ α :=
      Real.rpow_sub hn1_pos (d : ℝ) α
    rw [hrpow, div_le_iff₀ (Real.rpow_pos_of_pos hn1_pos α)]
    have hdiv : ((n : ℝ) + 1) ^ (d : ℝ) ≤
        (C * Real.exp α * (2 ^ α * ((n : ℝ) + 1) ^ α) * (d.factorial : ℝ)) /
          (2 * cOmega γ) ^ d := by
      rwa [le_div_iff₀ hc2_pos, mul_comm (((n : ℝ) + 1) ^ (d : ℝ))]
    refine hdiv.trans_eq ?_
    dsimp only [K]
    ring
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ((d : ℝ) - α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα_lt)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_atTop K)).exists
  linarith [h_bd n]

/-- Consistency of the super-polynomial error regime `|ln ε_d²| / d → ∞` with `QPT`:
`d * ln (c_ω |ln ε_d²|) / (c_ω |ln ε_d²| * ln d) → 0` as `d → ∞`. -/
theorem tendsto_qpt_ratio_of_tendsto_abs_log_sq_div {γ : ℝ} (hγ : 0 < γ) {ε : ℕ → ℝ}
    (hε : ∀ d, 0 < d → ε d ∈ Ioo 0 1)
    (hdiv : Tendsto (fun d : ℕ ↦ |Real.log (ε d ^ 2)| / (d : ℝ)) atTop atTop) :
    Tendsto (fun d : ℕ ↦
        ((d : ℝ) * Real.log (cOmega γ * |Real.log (ε d ^ 2)|)) /
          (cOmega γ * |Real.log (ε d ^ 2)| * Real.log (d : ℝ)))
      atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun d ↦ cOmega γ * |Real.log (ε d ^ 2)| / (d : ℝ)
  have hu_lim : Tendsto u atTop atTop := by
    have hmul : Tendsto (fun d : ℕ ↦ cOmega γ * (|Real.log (ε d ^ 2)| / (d : ℝ))) atTop atTop :=
      hdiv.const_mul_atTop (cOmega_pos hγ)
    exact hmul.congr fun d ↦ by dsimp only [u]; ring
  have hlog_div : Tendsto (fun d : ℕ ↦ Real.log (u d) / u d) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hu_lim).tendsto_div_nhds_zero
  have hlog_d_inv : Tendsto (fun d : ℕ ↦ (Real.log (d : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hu_inv : Tendsto (fun d : ℕ ↦ (u d)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hu_lim
  have hcomb : Tendsto (fun d : ℕ ↦ (Real.log (u d) / u d) * (Real.log (d : ℝ))⁻¹ + (u d)⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hlog_div.mul hlog_d_inv).add hu_inv
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd)
  have ha_pos : 0 < |Real.log (ε d ^ 2)| := abs_log_sq_pos (hε d (by omega))
  have hc_pos := cOmega_pos hγ
  have hu_pos : 0 < u d := div_pos (mul_pos hc_pos ha_pos) hd_pos
  have harg_eq : cOmega γ * |Real.log (ε d ^ 2)| = u d * (d : ℝ) := by
    dsimp only [u]
    field_simp [hd_pos.ne']
  rw [harg_eq, Real.log_mul hu_pos.ne' hd_pos.ne']
  field_simp [hu_pos.ne', hlog_d_pos.ne', hd_pos.ne']

/-! ## Concrete Intended-Domain Joint Non-Vacuity Witness -/

/-- Concrete intended-domain joint non-vacuity witness at `γ = 1`:
at fixed parameter `ε₀ = 1 / 4` and dimension `d = 2`, we have `1 ≤ maxCutoff 1 (1 / 4)`,
`0 < sortedEigenval 2 1 0`, `3 ≤ infoComplexity 2 1 (1 / 4)`, `IsQPT 1`, `¬ IsPT 1`,
`¬ IsSPT 1`, and `¬ IsECQPT 1`, while the vanishing sequence `ε d = 1 / (d + 2)` jointly
satisfies the uniform normal limit (`proposition_normal_canonical`) and the logarithmic
non-fixed-error asymptotics (`logarithmic_nonfixed_error_theorem`). -/
theorem joint_witness_fixed_and_varying :
    1 ≤ maxCutoff 1 (1 / 4) ∧
    0 < sortedEigenval 2 1 0 ∧
    3 ≤ infoComplexity 2 1 (1 / 4) ∧
    IsQPT 1 ∧
    ¬ IsPT 1 ∧
    ¬ IsSPT 1 ∧
    ¬ IsECQPT 1 ∧
    (let ε : ℕ → ℝ := fun d ↦ 1 / ((d : ℝ) + 2);
      Tendsto (fun d : ℕ ↦ sSup (Set.range fun x : ℝ ↦
        |(geomInfSpace (tiltedSuccessProb 1 (nuOpt d 1 (ε d)))).real
          {ω | (∑ j ∈ Finset.range d,
              canonicalGeomRV (tiltedSuccessProb 1 (nuOpt d 1 (ε d))) 1 j ω -
            ∫ y, ∑ j ∈ Finset.range d,
              canonicalGeomRV (tiltedSuccessProb 1 (nuOpt d 1 (ε d))) 1 j y
              ∂geomInfSpace (tiltedSuccessProb 1 (nuOpt d 1 (ε d)))) /
            Real.sqrt (variance
              (fun ω ↦ ∑ j ∈ Finset.range d,
                canonicalGeomRV (tiltedSuccessProb 1 (nuOpt d 1 (ε d))) 1 j ω)
              (geomInfSpace (tiltedSuccessProb 1 (nuOpt d 1 (ε d))))) ≤ x} -
          cdf (gaussianReal 0 1) x|)) atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ ↦
        (Real.log (infoComplexity d 1 (ε d) : ℝ) -
          ((d : ℝ) * Real.log (1 + cOmega 1 * |Real.log (ε d ^ 2)| / (d : ℝ)) +
            cOmega 1 * |Real.log (ε d ^ 2)| *
              Real.log (1 + (d : ℝ) / (cOmega 1 * |Real.log (ε d ^ 2)|)))) /
          (|Real.log (ε d ^ 2)| *
            Real.log (1 + (d : ℝ) / (cOmega 1 * |Real.log (ε d ^ 2)|)))) atTop (𝓝 0)) := by
  have hε₀ : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hcut : 1 ≤ maxCutoff 1 (1 / 4) := by
    have hsqrt5 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hω_gt : (1 / 16 : ℝ) < omega 1 := by
      rw [omega_def]
      norm_num
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlog_lt : Real.log ((1 / 4 : ℝ) ^ 2) < Real.log (omega 1) :=
      Real.log_lt_log (by norm_num) (by linarith)
    have habs_lt : |Real.log (omega 1)| < |Real.log ((1 / 4 : ℝ) ^ 2)| := by
      rw [abs_log_omega zero_lt_one, abs_of_neg (Real.log_neg (by norm_num) (by norm_num))]
      linarith
    have h1_lt : (1 : ℝ) < cOmega 1 * |Real.log ((1 / 4 : ℝ) ^ 2)| := by
      rw [cOmega_def, ← div_eq_inv_mul, one_lt_div (abs_log_omega_pos zero_lt_one)]
      exact habs_lt
    exact Finset.mem_Iic.mp ((mem_Iic_maxCutoff_iff zero_lt_one hε₀ 1).mpr (by simpa using h1_lt))
  have hinfo : 3 ≤ infoComplexity 2 1 (1 / 4) := by
    rw [infoComplexity_eq_choose_add' (by decide : 0 < 2) zero_lt_one hε₀]
    have hmono : Nat.choose 3 2 ≤ Nat.choose (maxCutoff 1 (1 / 4) + 2) 2 :=
      Nat.choose_le_choose 2 (by omega)
    simpa using hmono
  let ε : ℕ → ℝ := fun d ↦ 1 / ((d : ℝ) + 2)
  have hε_mem : ∀ d, 0 < d → ε d ∈ Ioo 0 1 := fun d _ ↦ by
    refine ⟨by positivity, ?_⟩
    dsimp only [ε]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨hcut, sortedEigenval_pos (by decide : 0 < 2) zero_lt_one 0, hinfo,
    isQPT zero_lt_one, not_isPT zero_lt_one, not_isSPT zero_lt_one, not_isECQPT zero_lt_one,
    proposition_normal_canonical zero_lt_one hε_mem hε_lim,
    logarithmic_nonfixed_error_theorem zero_lt_one hε_mem hε_lim⟩

end Papers.arxiv_2306_14239
