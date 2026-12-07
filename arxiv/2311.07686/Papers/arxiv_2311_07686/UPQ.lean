module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dogan Kutay Pekcan, Ender Ayanoglu,
   "Achieving Optimum Received Power with Elementwise Updates in the Least Number of Steps for
   Discrete-Phase RISs", arXiv:2311.07686 (v2), https://arxiv.org/abs/2311.07686, DOI:
   https://doi.org/10.1109/OJCOMS.2024.3386559. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2311_07686.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Uniform Polar Quantization (UPQ) and Asymptotic Efficiency

Formalizes Subsection 4.1 (`\label{sec:upqSec}`) of Pekcan and Ayanoglu (`arXiv:2311.07686v2`),
covering the continuous phase relaxation, symmetric rounding, the UPQ phase-selection rule and
quantization error bound, compatibility with Proposition 1 (`\label{eqn:upqMu}`), cosine expansion
of quantized cascaded power, and the uniform-error $\mathrm{sinc}^2(1/K)$ expectation and
asymptotic efficiency analysis (`\label{tbl:ErxTable}`).

## Main declarations

- `contOptPhase`, `receivedPower_nonneg`, `receivedPower_le_sum_norm_sq`,
  `receivedPower_contOptPhase`: continuous relaxation upper bound and optimality.
- `symmRound`, `upqStepIdx`, `upqPhaseIdx`, `upqPhase`, `upqConfig`, `upqPhaseError`,
  `abs_upqPhaseError_le`, `upqStepIdx_eq_of_mem_openArc`,
  `upqPhaseIdx_eq_leftPhaseIdx_of_mem_openArc`: symmetric rounding, UPQ rule, phase-error bound,
  and compatibility with left-limit optimal phases.
- `norm_cascadedGain_sq_eq_cos_sum`, `norm_cascadedGain_upq_sq_eq`: cosine expansion of cascaded
  power.
- `normSinc`, `avg_cos_Icc`, `avg_cos_sub_Icc_Icc`, `prob_expect_cos_sub_uniform`,
  `expect_upq_cascadedPower`, `expect_upq_cascadedPower_ident`, `upqEfficiency`,
  `upqEfficiencyInf`, `tendsto_upqEfficiency_atTop`, `tendsto_upqEfficiencyInf_atTop`:
  expectation of quantized power, efficiency limit, and exact/numerical table values.

## Source correspondence

- `problem.tex`: Subsection `\label{sec:upqSec}`, equations
  `\label{eqn:eqn1rx}`–`\label{eqn:upqMu}`, and Table `\label{tbl:ErxTable}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2311_07686

open Complex Real MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

/-! ### Continuous Relaxation Upper Bound -/

/-- Received power is always nonnegative. -/
lemma receivedPower_nonneg {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) :
    0 ≤ receivedPower h₀ h θ := by
  rw [receivedPower_def]; exact sq_nonneg _

/-- Triangle-inequality upper bound on continuous or discrete received power:
$f_{\mathrm{rx}}(\boldsymbol{\theta}) \le (|h_0| + \sum_{n=1}^N |h_n|)^2$. -/
lemma receivedPower_le_sum_norm_sq {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) :
    receivedPower h₀ h θ ≤ (‖h₀‖ + ∑ n : Fin N, ‖h n‖) ^ 2 := by
  rw [receivedPower_def, receivedGain_def, cascadedGain_def]
  have hsum : ‖∑ n : Fin N, h n * unitPhasor (θ n)‖ ≤ ∑ n : Fin N, ‖h n‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [norm_mul, norm_unitPhasor, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by gcongr)) 2

/-- Unwrapped continuous optimal phase shift $\theta_n^{\mathrm{cont}} = \alpha_0 - \alpha_n$. -/
def contOptPhase {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (n : Fin N) : ℝ :=
  realMod (2 * Real.pi) (Complex.arg h₀) - chanPhase h n

@[simp]
theorem contOptPhase_apply {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (n : Fin N) :
    contOptPhase h₀ h n = realMod (2 * Real.pi) (Complex.arg h₀) - chanPhase h n := by
  unfold contOptPhase; rfl

/-- Modulo-$2\pi$ representative of `contOptPhase` lying in $[0, 2\pi)$. -/
def contOptPhaseMod {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (n : Fin N) : ℝ :=
  realMod (2 * Real.pi) (contOptPhase h₀ h n)

@[simp]
theorem contOptPhaseMod_apply {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (n : Fin N) :
    contOptPhaseMod h₀ h n = realMod (2 * Real.pi) (contOptPhase h₀ h n) := by
  unfold contOptPhaseMod; rfl

lemma contOptPhaseMod_mem_Ico {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (n : Fin N) :
    contOptPhaseMod h₀ h n ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [contOptPhaseMod_apply]; exact realMod_mem_Ico Real.two_pi_pos _

private lemma directLink_polar (h₀ : ℂ) :
    (‖h₀‖ : ℂ) * unitPhasor (realMod (2 * Real.pi) (Complex.arg h₀)) = h₀ := by
  rw [unitPhasor_realMod_two_pi, unitPhasor_def]
  exact Complex.norm_mul_exp_arg_mul_I h₀

lemma receivedPower_contOptPhase {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) :
    receivedPower h₀ h (contOptPhase h₀ h) = (‖h₀‖ + ∑ n : Fin N, ‖h n‖) ^ 2 := by
  set α₀ : ℝ := realMod (2 * Real.pi) (Complex.arg h₀)
  have hgain : receivedGain h₀ h (contOptPhase h₀ h) =
      ((‖h₀‖ + ∑ n : Fin N, ‖h n‖ : ℝ) : ℂ) * unitPhasor α₀ := by
    rw [receivedGain_def, cascadedGain_def]
    have hsum : (∑ n : Fin N, h n * unitPhasor (contOptPhase h₀ h n)) =
        ((∑ n : Fin N, ‖h n‖ : ℝ) : ℂ) * unitPhasor α₀ := by
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [contOptPhase_apply]
      conv_lhs => rw [← chanMag_mul_unitPhasor h n, chanMag_def, mul_assoc, ← unitPhasor_add]
      rw [show chanPhase h n + (α₀ - chanPhase h n) = α₀ by ring]
    rw [hsum]
    conv_lhs => rw [← directLink_polar h₀]
    push_cast; ring
  rw [receivedPower_def, hgain, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg h₀) (Finset.sum_nonneg fun n _ ↦ norm_nonneg (h n))),
    norm_unitPhasor, mul_one]

lemma receivedPower_contOptPhaseMod {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) :
    receivedPower h₀ h (contOptPhaseMod h₀ h) = (‖h₀‖ + ∑ n : Fin N, ‖h n‖) ^ 2 := by
  rw [receivedPower_def, receivedGain_def, cascadedGain_def,
    Finset.sum_congr rfl fun n _ ↦ by rw [contOptPhaseMod_apply, unitPhasor_realMod_two_pi],
    ← cascadedGain_def, ← receivedGain_def, ← receivedPower_def, receivedPower_contOptPhase]

/-! ### Symmetric Rounding and UPQ Rule -/

/-- Symmetric rounding $\lfloor x \rceil = \mathrm{sgn}(x) \lfloor |x| + 1/2 \rfloor$ implemented
explicitly as `if 0 ≤ x then ⌊x + 1 / 2⌋ else -⌊-x + 1 / 2⌋`. -/
def symmRound (x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊x + 1 / 2⌋ else -⌊-x + 1 / 2⌋

theorem symmRound_def (x : ℝ) :
    symmRound x = if 0 ≤ x then ⌊x + 1 / 2⌋ else -⌊-x + 1 / 2⌋ := by
  unfold symmRound; rfl

lemma symmRound_nonneg {x : ℝ} (hx : 0 ≤ x) : symmRound x = ⌊x + 1 / 2⌋ := by
  rw [symmRound_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

lemma symmRound_of_neg {x : ℝ} (hx : x < 0) : symmRound x = -⌊-x + 1 / 2⌋ := by
  rw [symmRound_def, ite_eq_right_iff.mpr (fun h ↦ absurd (not_le.mpr hx h) id)]

@[simp]
theorem symmRound_zero : symmRound 0 = 0 := by
  rw [symmRound_nonneg le_rfl, zero_add]
  exact Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩

lemma symmRound_neg (x : ℝ) : symmRound (-x) = -symmRound x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [symmRound_of_neg hx, symmRound_nonneg (neg_pos.mpr hx).le, neg_neg]
  · simp
  · rw [symmRound_nonneg hx.le, symmRound_of_neg (neg_lt_zero.mpr hx), neg_neg]

lemma symmRound_eq_sign_mul_floor (x : ℝ) :
    symmRound x = (SignType.sign x : ℤ) * ⌊|x| + 1 / 2⌋ := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [symmRound_of_neg hx, sign_neg hx, abs_of_neg hx]; simp
  · simp
  · rw [symmRound_nonneg hx.le, sign_pos hx, abs_of_pos hx]; simp

lemma abs_sub_symmRound_le_half (x : ℝ) : |x - symmRound x| ≤ 1 / 2 := by
  have hnonneg : ∀ y : ℝ, |y - ⌊y + 1 / 2⌋| ≤ 1 / 2 := fun y ↦ by
    have hlo : (⌊y + 1 / 2⌋ : ℝ) ≤ y + 1 / 2 := Int.floor_le (y + 1 / 2)
    have hhi : y + 1 / 2 < (⌊y + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (y + 1 / 2)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hx : 0 ≤ x
  · rw [symmRound_nonneg hx]; exact hnonneg x
  · rw [symmRound_of_neg (not_le.mp hx), Int.cast_neg, sub_neg_eq_add]
    rw [show x + (⌊-x + 1 / 2⌋ : ℝ) = -(-x - (⌊-x + 1 / 2⌋ : ℝ)) by ring, abs_neg]
    exact hnonneg (-x)

lemma symmRound_eq_of_mem_Ioo {x : ℝ} {k : ℤ}
    (hx : x ∈ Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) :
    symmRound x = k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    rw [symmRound_of_neg (by linarith [hx.2]), neg_eq_iff_eq_neg]
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> simp only [Int.cast_neg] <;> linarith [hx.1, hx.2]
  · simp only [Int.cast_zero, zero_sub, zero_add, Set.mem_Ioo] at hx
    by_cases hx0 : 0 ≤ x
    · rw [symmRound_nonneg hx0]
      exact Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith [hx.2]⟩
    · rw [symmRound_of_neg (not_le.mp hx0), neg_eq_zero]
      exact Int.floor_eq_zero_iff.mpr ⟨by linarith [not_le.mp hx0], by linarith [hx.1]⟩
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hk
    rw [symmRound_nonneg (by linarith [hx.1])]
    exact Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Signed integer step index $\lfloor (\alpha_0 - \alpha) / \omega \rceil$ of the UPQ rule. -/
def upqStepIdx (K : ℕ) (α₀ α : ℝ) : ℤ :=
  symmRound ((α₀ - α) / phaseStep K)

theorem upqStepIdx_def (K : ℕ) (α₀ α : ℝ) :
    upqStepIdx K α₀ α = symmRound ((α₀ - α) / phaseStep K) := by
  unfold upqStepIdx; rfl

/-- Canonical `Fin K` index of the UPQ phase modulo $K$. -/
def upqPhaseIdx (K : ℕ) (hK : 0 < K) (α₀ α : ℝ) : Fin K :=
  ⟨(upqStepIdx K α₀ α).natMod K, Int.natMod_lt hK.ne'⟩

theorem upqPhaseIdx_def (K : ℕ) (hK : 0 < K) (α₀ α : ℝ) :
    upqPhaseIdx K hK α₀ α = ⟨(upqStepIdx K α₀ α).natMod K, Int.natMod_lt hK.ne'⟩ := by
  unfold upqPhaseIdx; rfl

/-- Unwrapped UPQ phase
$\theta^{\mathrm{UPQ}} = \lfloor (\alpha_0 - \alpha)/\omega \rceil \omega$. -/
def upqPhase (K : ℕ) (α₀ α : ℝ) : ℝ :=
  (upqStepIdx K α₀ α : ℝ) * phaseStep K

theorem upqPhase_def (K : ℕ) (α₀ α : ℝ) :
    upqPhase K α₀ α = (upqStepIdx K α₀ α : ℝ) * phaseStep K := by
  unfold upqPhase; rfl

/-- UPQ discrete phase-index configuration in `Fin N → Fin K` for channel `(h₀, h)`. -/
def upqConfig {N : ℕ} (K : ℕ) (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) (n : Fin N) : Fin K :=
  upqPhaseIdx K hK (realMod (2 * Real.pi) (Complex.arg h₀)) (chanPhase h n)

@[simp]
theorem upqConfig_apply {N : ℕ} (K : ℕ) (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) (n : Fin N) :
    upqConfig K hK h₀ h n =
      upqPhaseIdx K hK (realMod (2 * Real.pi) (Complex.arg h₀)) (chanPhase h n) := by
  unfold upqConfig; rfl

lemma unitPhasor_upqPhase_eq {K : ℕ} (hK : 0 < K) (α₀ α : ℝ) :
    unitPhasor (upqPhase K α₀ α) = unitPhasor (discretePhase K (upqPhaseIdx K hK α₀ α)) := by
  rw [upqPhase_def, upqPhaseIdx_def]
  exact unitPhasor_mul_phaseStep_int K (upqStepIdx K α₀ α) hK

lemma receivedPower_upq_eq {N : ℕ} {K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    receivedPower h₀ h (configPhases K (upqConfig K hK h₀ h)) =
      receivedPower h₀ h
        (fun n ↦ upqPhase K (realMod (2 * Real.pi) (Complex.arg h₀)) (chanPhase h n)) := by
  rw [receivedPower_def, receivedPower_def, receivedGain_def, receivedGain_def,
    cascadedGain_def, cascadedGain_def]
  congr 3
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [configPhases_apply, upqConfig_apply, ← unitPhasor_upqPhase_eq hK]

/-- UPQ phase quantization error $\delta = \theta^{\mathrm{UPQ}} - (\alpha_0 - \alpha)$. -/
def upqPhaseError (K : ℕ) (α₀ α : ℝ) : ℝ :=
  upqPhase K α₀ α - (α₀ - α)

theorem upqPhaseError_def (K : ℕ) (α₀ α : ℝ) :
    upqPhaseError K α₀ α = upqPhase K α₀ α - (α₀ - α) := by
  unfold upqPhaseError; rfl

lemma abs_upqPhaseError_le {K : ℕ} (hK : 0 < K) (α₀ α : ℝ) :
    |upqPhaseError K α₀ α| ≤ Real.pi / K := by
  have hωpos : 0 < phaseStep K := phaseStep_pos hK
  have hωne : phaseStep K ≠ 0 := hωpos.ne'
  rw [upqPhaseError_def, upqPhase_def,
    show (upqStepIdx K α₀ α : ℝ) * phaseStep K - (α₀ - α) =
      ((upqStepIdx K α₀ α : ℝ) - (α₀ - α) / phaseStep K) * phaseStep K by field_simp,
    abs_mul, abs_of_pos hωpos]
  have hsub : |(upqStepIdx K α₀ α : ℝ) - (α₀ - α) / phaseStep K| ≤ 1 / 2 := by
    rw [abs_sub_comm, upqStepIdx_def]; exact abs_sub_symmRound_le_half _
  have h1 := mul_le_mul_of_nonneg_right hsub hωpos.le
  rwa [show (1 / 2 : ℝ) * phaseStep K = Real.pi / K by rw [phaseStep_def]; ring] at h1

lemma upqPhaseError_mem_Icc {K : ℕ} (hK : 0 < K) (α₀ α : ℝ) :
    upqPhaseError K α₀ α ∈ Set.Icc (-Real.pi / K) (Real.pi / K) := by
  rw [Set.mem_Icc, neg_div]
  exact abs_le.mp (abs_upqPhaseError_le hK α₀ α)

private lemma phaseStep_half_endpoints {K : ℕ} (k : ℤ) :
    (2 * (k : ℝ) - 1) * Real.pi / K = (k : ℝ) * phaseStep K - Real.pi / K ∧
      (2 * (k : ℝ) + 1) * Real.pi / K = (k : ℝ) * phaseStep K + Real.pi / K := by
  rw [phaseStep_def]; constructor <;> ring

lemma upqStepIdx_eq_of_sub_mem_Ioo {K : ℕ} (hK : 0 < K) (ϕ_μ α : ℝ) (k₀ : ℤ)
    (hmem : ϕ_μ - α ∈
      Set.Ioo ((2 * (k₀ : ℝ) - 1) * Real.pi / K) ((2 * (k₀ : ℝ) + 1) * Real.pi / K)) :
    upqStepIdx K ϕ_μ α = k₀ := by
  have hω : 0 < phaseStep K := phaseStep_pos hK
  obtain ⟨h1, h2⟩ := phaseStep_half_endpoints (K := K) k₀
  have hpi : phaseStep K / 2 = Real.pi / K := by rw [phaseStep_def]; ring
  rw [upqStepIdx_def]
  refine symmRound_eq_of_mem_Ioo ⟨?_, ?_⟩ <;> [rw [lt_div_iff₀ hω]; rw [div_lt_iff₀ hω]] <;>
    linarith [hmem.1, hmem.2]

lemma mem_openArc_of_sub_mem_Ioo {K : ℕ} (hK : 2 ≤ K) (ϕ_μ α : ℝ) (k₀ : ℤ)
    (hmem : ϕ_μ - α ∈
      Set.Ioo ((2 * (k₀ : ℝ) - 1) * Real.pi / K) ((2 * (k₀ : ℝ) + 1) * Real.pi / K)) :
    unitCirclePhasor ϕ_μ ∈
      openArc (boundaryCircle K α k₀) (boundaryCircle K α (k₀ + 1)) := by
  rw [unitCirclePhasor_def, mem_openArc_boundary_iff hK]
  refine ⟨0, ?_⟩
  simp only [Int.cast_zero, zero_mul, add_zero, Set.mem_Ioo, neg_div]
  obtain ⟨h1, h2⟩ := phaseStep_half_endpoints (K := K) k₀
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

lemma upqStepIdx_eq_of_mem_openArc {K : ℕ} (hK : 2 ≤ K) (ϕ_μ α : ℝ) (k₀ : ℤ)
    (harc : unitCirclePhasor ϕ_μ ∈
      openArc (boundaryCircle K α k₀) (boundaryCircle K α (k₀ + 1)))
    (hbranch : |ϕ_μ - (α + (k₀ : ℝ) * phaseStep K)| ≤ Real.pi) :
    upqStepIdx K ϕ_μ α = k₀ := by
  rw [unitCirclePhasor_def, mem_openArc_boundary_iff hK] at harc
  obtain ⟨m, hm⟩ := harc
  rw [Set.mem_Ioo, neg_div] at hm
  have hpiK : Real.pi / K ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hK)
  have hm_abs : |(m : ℝ) * (2 * Real.pi)| < Real.pi + Real.pi / K := by
    rw [show (m : ℝ) * (2 * Real.pi) = (ϕ_μ - (α + (k₀ : ℝ) * phaseStep K)) -
        (ϕ_μ - (α + (k₀ : ℝ) * phaseStep K + (m : ℝ) * (2 * Real.pi))) by ring]
    exact (abs_sub _ _).trans_lt (add_lt_add_of_le_of_lt hbranch (abs_lt.mpr hm))
  have hm0 : m = 0 := by
    by_contra hne
    have h1m : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2pi : 2 * Real.pi ≤ |(m : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
  obtain ⟨h1, h2⟩ := phaseStep_half_endpoints (K := K) k₀
  exact upqStepIdx_eq_of_sub_mem_Ioo (by omega) ϕ_μ α k₀ ⟨by linarith [hm.1], by linarith [hm.2]⟩

lemma upqPhaseIdx_eq_leftPhaseIdx_of_mem_openArc {K : ℕ} (hK : 2 ≤ K) (ϕ_μ α : ℝ) (k₀ : ℤ)
    (harc : unitCirclePhasor ϕ_μ ∈
      openArc (boundaryCircle K α k₀) (boundaryCircle K α (k₀ + 1))) :
    upqPhaseIdx K (by omega) ϕ_μ α = leftPhaseIdx K (by omega) α ϕ_μ := by
  have hKpos : 0 < K := by omega
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  rw [unitCirclePhasor_def, mem_openArc_boundary_iff hK] at harc
  obtain ⟨m, hm⟩ := harc
  rw [Set.mem_Ioo, neg_div] at hm
  have hshift : (k₀ : ℝ) * phaseStep K + (m : ℝ) * (2 * Real.pi) =
      ((k₀ + m * K : ℤ) : ℝ) * phaseStep K := by rw [phaseStep_def]; push_cast; field_simp
  obtain ⟨h1, h2⟩ := phaseStep_half_endpoints (K := K) (k₀ + m * K)
  have hmem : ϕ_μ - α ∈ Set.Ioo
      ((2 * ((k₀ + m * K : ℤ) : ℝ) - 1) * Real.pi / K)
      ((2 * ((k₀ + m * K : ℤ) : ℝ) + 1) * Real.pi / K) := by
    rw [h1, h2, ← hshift]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hupq : upqStepIdx K ϕ_μ α = k₀ + m * K := upqStepIdx_eq_of_sub_mem_Ioo hKpos ϕ_μ α _ hmem
  have hleft : leftStepIdx K α ϕ_μ = k₀ + m * K := by
    refine leftStepIdx_eq_of_mem_Ioc hKpos α (k₀ + m * K) ?_ ?_
    · rw [boundaryAngle_def, show (((k₀ + m * K : ℤ) : ℝ) - 1 / 2) * phaseStep K =
        (2 * ((k₀ + m * K : ℤ) : ℝ) - 1) * Real.pi / K by rw [phaseStep_def]; ring]
      linarith [hmem.1]
    · rw [boundaryAngle_def, show (((k₀ + m * K + 1 : ℤ) : ℝ) - 1 / 2) * phaseStep K =
        (2 * ((k₀ + m * K : ℤ) : ℝ) + 1) * Real.pi / K by rw [phaseStep_def]; push_cast; ring]
      linarith [hmem.2]
  rw [upqPhaseIdx_def, leftPhaseIdx_def, hupq, hleft]

/-! ### Cosine Expansion of Cascaded Power -/

lemma receivedPower_eq_shifted {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) :
    receivedPower h₀ h θ =
      ‖(‖h₀‖ : ℂ) + ∑ n : Fin N,
        (‖h n‖ : ℂ) * unitPhasor (θ n - contOptPhase h₀ h n)‖ ^ 2 := by
  set α₀ : ℝ := realMod (2 * Real.pi) (Complex.arg h₀)
  have hfactor : receivedGain h₀ h θ = unitPhasor α₀ *
      ((‖h₀‖ : ℂ) + ∑ n : Fin N,
        (‖h n‖ : ℂ) * unitPhasor (θ n - contOptPhase h₀ h n)) := by
    rw [receivedGain_def, cascadedGain_def, mul_add, Finset.mul_sum]
    congr 1
    · rw [mul_comm, directLink_polar h₀]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [contOptPhase_apply]
      have hexp : unitPhasor α₀ * unitPhasor (θ n - (α₀ - chanPhase h n)) =
          unitPhasor (chanPhase h n) * unitPhasor (θ n) := by
        rw [← unitPhasor_add, ← unitPhasor_add]; congr 1; ring
      conv_lhs => rw [← chanMag_mul_unitPhasor h n, chanMag_def, mul_assoc, ← hexp]
      ring
  rw [receivedPower_def, hfactor, norm_mul, norm_unitPhasor, one_mul]

lemma receivedPower_upq_eq_shifted {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    receivedPower h₀ h (configPhases K (upqConfig K hK h₀ h)) =
      ‖(‖h₀‖ : ℂ) + ∑ n : Fin N,
        (‖h n‖ : ℂ) * unitPhasor
          (upqPhaseError K (realMod (2 * Real.pi) (Complex.arg h₀)) (chanPhase h n))‖ ^ 2 := by
  rw [receivedPower_upq_eq hK, receivedPower_eq_shifted]
  simp_rw [upqPhaseError_def, contOptPhase_apply]

lemma norm_sum_mul_unitPhasor_sq {N : ℕ} (β δ : Fin N → ℝ) :
    ‖∑ n : Fin N, (β n : ℂ) * unitPhasor (δ n)‖ ^ 2 =
      (∑ n : Fin N, β n ^ 2) +
        2 * ∑ k : Fin N, ∑ l ∈ Finset.Iio k, β k * β l * Real.cos (δ k - δ l) := by
  let z : Fin N → ℂ := fun n ↦ (β n : ℂ) * unitPhasor (δ n)
  have hnorm_sq : ‖∑ n : Fin N, z n‖ ^ 2 =
      ∑ k : Fin N, ∑ l : Fin N, β k * β l * Real.cos (δ k - δ l) := by
    have hmul : ((Complex.normSq (∑ n : Fin N, z n) : ℝ) : ℂ) =
        ∑ k : Fin N, ∑ l : Fin N, z k * (starRingEnd ℂ) (z l) := by
      rw [← Complex.mul_conj, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    have hre := congrArg Complex.re hmul
    rw [Complex.ofReal_re, Complex.re_sum] at hre
    rw [← Complex.normSq_eq_norm_sq, hre]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hz : z k * (starRingEnd ℂ) (z l) = ((β k * β l : ℝ) : ℂ) * unitPhasor (δ k - δ l) := by
      simp only [z, map_mul, Complex.conj_ofReal, ← Complex.star_def, ← unitPhasor_neg,
        unitPhasor_add, sub_eq_add_neg]
      push_cast; ring
    rw [hz, unitPhasor_def, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hnorm_sq]
  have hsplit : ∀ k : Fin N, (∑ l : Fin N, β k * β l * Real.cos (δ k - δ l)) =
      β k ^ 2 + (∑ l ∈ Finset.Iio k, β k * β l * Real.cos (δ k - δ l)) +
        (∑ l ∈ Finset.Ioi k, β k * β l * Real.cos (δ k - δ l)) := fun k ↦ by
    have hpart : (Finset.univ : Finset (Fin N)) = insert k (Finset.Iio k ∪ Finset.Ioi k) := by
      ext l; rcases lt_trichotomy l k with h | rfl | h <;> simp [*]
    have hdisj : Disjoint (Finset.Iio k) (Finset.Ioi k) := Finset.disjoint_left.mpr fun l h1 h2 ↦
      lt_irrefl l (lt_trans (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2))
    rw [hpart, Finset.sum_insert (by simp), Finset.sum_union hdisj, sub_self, Real.cos_zero,
      mul_one, ← sq]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ k : Fin N, ∑ l ∈ Finset.Ioi k, β k * β l * Real.cos (δ k - δ l)) =
      ∑ l : Fin N, ∑ k ∈ Finset.Iio l, β l * β k * Real.cos (δ l - δ k) := by
    simp_rw [show ∀ k : Fin N, Finset.Ioi k = Finset.univ.filter (k < ·) from
        fun k ↦ Finset.ext fun _ ↦ by simp,
      show ∀ l : Fin N, Finset.Iio l = Finset.univ.filter (· < l) from
        fun l ↦ Finset.ext fun _ ↦ by simp, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> [rw [← Real.cos_neg (δ l - δ k), neg_sub, mul_comm (β k) (β l)]; rfl]
  rw [hswap]; ring

lemma norm_cascadedGain_sq_eq_cos_sum {N : ℕ} (h : Fin N → ℂ) (θ : Fin N → ℝ) :
    ‖cascadedGain h θ‖ ^ 2 =
      (∑ n : Fin N, ‖h n‖ ^ 2) +
        2 * ∑ k : Fin N, ∑ l ∈ Finset.Iio k,
          ‖h k‖ * ‖h l‖ * Real.cos ((θ k + chanPhase h k) - (θ l + chanPhase h l)) := by
  have hgain : cascadedGain h θ =
      ∑ n : Fin N, (‖h n‖ : ℂ) * unitPhasor (θ n + chanPhase h n) := by
    rw [cascadedGain_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    conv_lhs => rw [← chanMag_mul_unitPhasor h n, chanMag_def, mul_assoc, ← unitPhasor_add,
      add_comm]
  rw [hgain]
  exact norm_sum_mul_unitPhasor_sq (fun n ↦ ‖h n‖) (fun n ↦ θ n + chanPhase h n)

lemma norm_cascadedGain_upq_sq_eq {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    ‖cascadedGain h (configPhases K (upqConfig K hK h₀ h))‖ ^ 2 =
      (∑ n : Fin N, ‖h n‖ ^ 2) +
        2 * ∑ k : Fin N, ∑ l ∈ Finset.Iio k,
          ‖h k‖ * ‖h l‖ * Real.cos
            (upqPhaseError K (realMod (2 * Real.pi) (Complex.arg h₀)) (chanPhase h k) -
             upqPhaseError K (realMod (2 * Real.pi) (Complex.arg h₀)) (chanPhase h l)) := by
  set α₀ : ℝ := realMod (2 * Real.pi) (Complex.arg h₀)
  have hgain : cascadedGain h (configPhases K (upqConfig K hK h₀ h)) =
      cascadedGain h (fun n ↦ upqPhase K α₀ (chanPhase h n)) := by
    rw [cascadedGain_def, cascadedGain_def]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [configPhases_apply, upqConfig_apply, ← unitPhasor_upqPhase_eq hK]
  rw [hgain, norm_cascadedGain_sq_eq_cos_sum]
  simp_rw [show ∀ k l : Fin N,
      (upqPhase K α₀ (chanPhase h k) + chanPhase h k) -
        (upqPhase K α₀ (chanPhase h l) + chanPhase h l) =
        upqPhaseError K α₀ (chanPhase h k) - upqPhaseError K α₀ (chanPhase h l) by
    intro k l; rw [upqPhaseError_def, upqPhaseError_def]; ring]

/-! ### Uniform Expectation, $\mathrm{sinc}^2(1/K)$, and Asymptotic Efficiency -/

/-- Normalized cardinal sine function $\mathrm{sinc}(x) = \sin(\pi x)/(\pi x)$ (with value $1$ at
$0$), matching `Real.sinc (Real.pi * x)`. -/
def normSinc (x : ℝ) : ℝ :=
  Real.sinc (Real.pi * x)

theorem normSinc_def (x : ℝ) : normSinc x = Real.sinc (Real.pi * x) := by
  unfold normSinc; rfl

@[simp]
theorem normSinc_zero : normSinc 0 = 1 := by
  rw [normSinc_def, mul_zero, Real.sinc_zero]

lemma normSinc_div_nat (K : ℕ) : normSinc (1 / (K : ℝ)) = Real.sinc (Real.pi / K) := by
  rw [normSinc_def, mul_one_div]

lemma avg_cos_Icc {a : ℝ} (ha : 0 < a) :
    (1 / (2 * a)) * ∫ x in -a..a, Real.cos x = Real.sinc a := by
  rw [integral_cos, Real.sin_neg, Real.sinc_of_ne_zero ha.ne']; field_simp; ring

private lemma integral_sin_Icc (a : ℝ) : ∫ x in -a..a, Real.sin x = 0 := by
  rw [integral_sin, Real.cos_neg, sub_self]

lemma avg_cos_sub_Icc_Icc {a : ℝ} (ha : 0 < a) :
    (1 / (2 * a) ^ 2) * ∫ x in -a..a, ∫ y in -a..a, Real.cos (x - y) = (Real.sinc a) ^ 2 := by
  have hinner : ∀ x : ℝ, ∫ y in -a..a, Real.cos (x - y) = (2 * Real.sin a) * Real.cos x :=
    fun x ↦ by
      have hfun : (fun y ↦ Real.cos (x - y)) =
          fun y ↦ Real.cos x * Real.cos y + Real.sin x * Real.sin y := funext (Real.cos_sub x)
      rw [hfun, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos, integral_sin_Icc, Real.sin_neg, mul_zero, add_zero]
      ring
  simp_rw [hinner, intervalIntegral.integral_const_mul, integral_cos, Real.sin_neg]
  rw [Real.sinc_of_ne_zero ha.ne']; field_simp; ring

private lemma integral_continuous_uniform_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (huX : pdf.IsUniform X (Set.Icc (-a) a) P)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ω, f (X ω) ∂P = (1 / (2 * a)) * ∫ x in -a..a, f x := by
  have hvol : (volume (Set.Icc (-a) a))⁻¹.toReal = 1 / (2 * a) := by
    rw [Real.volume_Icc, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]; ring
  calc
    ∫ ω, f (X ω) ∂P = ∫ x, f x ∂(ProbabilityTheory.cond volume (Set.Icc (-a) a)) :=
      huX.integral_comp hf.aestronglyMeasurable
    _ = ((volume (Set.Icc (-a) a))⁻¹).toReal * ∫ x in Set.Icc (-a) a, f x := by
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
    _ = (1 / (2 * a)) * ∫ x in -a..a, f x := by
      rw [hvol, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

private lemma integral_cos_uniform_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (huX : pdf.IsUniform X (Set.Icc (-a) a) P) :
    ∫ ω, Real.cos (X ω) ∂P = Real.sinc a := by
  rw [integral_continuous_uniform_Icc ha huX Real.continuous_cos, avg_cos_Icc ha]

private lemma integral_sin_uniform_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (huX : pdf.IsUniform X (Set.Icc (-a) a) P) :
    ∫ ω, Real.sin (X ω) ∂P = 0 := by
  rw [integral_continuous_uniform_Icc ha huX Real.continuous_sin, integral_sin_Icc, mul_zero]

/-- Expectation $\mathbb{E}[\cos(X - Y)] = \mathrm{sinc}^2(\pi / K)$ for independent
$\mathcal{U}[-\pi/K, \pi/K]$ random variables $X, Y$. -/
lemma prob_expect_cos_sub_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K) {X Y : Ω → ℝ}
    (hXY : IndepFun X Y P)
    (huX : pdf.IsUniform X (Set.Icc (-Real.pi / K) (Real.pi / K)) P)
    (huY : pdf.IsUniform Y (Set.Icc (-Real.pi / K) (Real.pi / K)) P) :
    ∫ ω, Real.cos (X ω - Y ω) ∂P = (Real.sinc (Real.pi / K)) ^ 2 := by
  have ha : 0 < Real.pi / K := div_pos Real.pi_pos (Nat.cast_pos.mpr hK)
  rw [neg_div] at huX huY
  have hfun : (fun ω ↦ Real.cos (X ω - Y ω)) =
      fun ω ↦ Real.cos (X ω) * Real.cos (Y ω) + Real.sin (X ω) * Real.sin (Y ω) := by
    ext ω; exact Real.cos_sub (X ω) (Y ω)
  have hbound : ∀ (f : ℝ → ℝ), (∀ t, |f t| ≤ 1) → Continuous f →
      Integrable (fun ω ↦ f (X ω) * f (Y ω)) P := fun f hfb hfc ↦
    Integrable.of_bound
      ((hfc.measurable.comp_aemeasurable huX.aemeasurable).mul
        (hfc.measurable.comp_aemeasurable huY.aemeasurable)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hfb _) (hfb _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [hfun, integral_add (hbound Real.cos Real.abs_cos_le_one Real.continuous_cos)
      (hbound Real.sin Real.abs_sin_le_one Real.continuous_sin),
    hXY.integral_fun_comp_mul_comp huX.aemeasurable huY.aemeasurable
      Real.continuous_cos.aestronglyMeasurable Real.continuous_cos.aestronglyMeasurable,
    hXY.integral_fun_comp_mul_comp huX.aemeasurable huY.aemeasurable
      Real.continuous_sin.aestronglyMeasurable Real.continuous_sin.aestronglyMeasurable,
    integral_cos_uniform_Icc ha huX, integral_cos_uniform_Icc ha huY,
    integral_sin_uniform_Icc ha huX, integral_sin_uniform_Icc ha huY, mul_zero, add_zero, sq]

private lemma integrable_mul_cos_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b1 b2 d1 d2 : Ω → ℝ}
    (hb1 : MemLp b1 2 P) (hb2 : MemLp b2 2 P)
    (hd1 : AEMeasurable d1 P) (hd2 : AEMeasurable d2 P) :
    Integrable (fun ω ↦ b1 ω * b2 ω * Real.cos (d1 ω - d2 ω)) P := by
  have hb12 : Integrable (fun ω ↦ b1 ω * b2 ω) P := hb1.integrable_mul hb2
  have hae : AEStronglyMeasurable (fun ω ↦ b1 ω * b2 ω * Real.cos (d1 ω - d2 ω)) P :=
    hb12.aestronglyMeasurable.mul
      (Real.continuous_cos.measurable.comp_aemeasurable (hd1.sub hd2)).aestronglyMeasurable
  refine hb12.norm.mono' hae (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma memLp_two_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) : Integrable (fun ω ↦ f ω ^ 2) P := by
  simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_sq

private lemma integral_upq_sum_formula {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β δ : Fin N → Ω → ℝ}
    (hβ : ∀ i : Fin N, MemLp (β i) 2 P)
    (hδ : ∀ i : Fin N, AEMeasurable (δ i) P)
    (hcross : ∀ k l : Fin N, l < k →
      ∫ ω, β k ω * β l ω * Real.cos (δ k ω - δ l ω) ∂P =
        (∫ ω, β k ω ∂P) * (∫ ω, β l ω ∂P) * (Real.sinc (Real.pi / K)) ^ 2) :
    ∫ ω, ‖∑ n : Fin N, (β n ω : ℂ) * unitPhasor (δ n ω)‖ ^ 2 ∂P =
      (∑ n : Fin N, ∫ ω, β n ω ^ 2 ∂P) +
        2 * (∑ k : Fin N, ∑ l ∈ Finset.Iio k,
          (∫ ω, β k ω ∂P) * (∫ ω, β l ω ∂P)) * (Real.sinc (Real.pi / K)) ^ 2 := by
  have hpow : (fun ω ↦ ‖∑ n : Fin N, (β n ω : ℂ) * unitPhasor (δ n ω)‖ ^ 2) =
      fun ω ↦ (∑ n : Fin N, β n ω ^ 2) +
        2 * ∑ k : Fin N, ∑ l ∈ Finset.Iio k,
          β k ω * β l ω * Real.cos (δ k ω - δ l ω) := by
    ext ω; exact norm_sum_mul_unitPhasor_sq (fun n ↦ β n ω) (fun n ↦ δ n ω)
  have hint_sq : Integrable (fun ω ↦ ∑ n : Fin N, β n ω ^ 2) P :=
    integrable_finsetSum _ fun n _ ↦ memLp_two_integrable_sq (hβ n)
  have hint_term : ∀ k l : Fin N,
      Integrable (fun ω ↦ β k ω * β l ω * Real.cos (δ k ω - δ l ω)) P :=
    fun k l ↦ integrable_mul_cos_sub (hβ k) (hβ l) (hδ k) (hδ l)
  have hint_inner : ∀ k : Fin N,
      Integrable (fun ω ↦ ∑ l ∈ Finset.Iio k, β k ω * β l ω * Real.cos (δ k ω - δ l ω)) P :=
    fun k ↦ integrable_finsetSum _ fun l _ ↦ hint_term k l
  have hint_cross : Integrable (fun ω ↦ 2 * ∑ k : Fin N, ∑ l ∈ Finset.Iio k,
      β k ω * β l ω * Real.cos (δ k ω - δ l ω)) P :=
    (integrable_finsetSum _ fun k _ ↦ hint_inner k).const_mul 2
  rw [hpow, integral_add hint_sq hint_cross,
    integral_finsetSum _ fun n _ ↦ memLp_two_integrable_sq (hβ n),
    integral_const_mul, integral_finsetSum _ fun k _ ↦ hint_inner k]
  congr 1
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hint_term k l, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l hl ↦ hcross k l (Finset.mem_Iio.mp hl)

/-- Expected UPQ cascaded power when magnitudes $\beta_n$ and quantization errors $\delta_n$
are mutually independent, $\beta_n \in L^2(P)$, and $\delta_n \sim \mathcal{U}[-\pi/K, \pi/K]$. -/
theorem expect_upq_cascadedPower {N K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {β δ : Fin N → Ω → ℝ}
    (hindep : iIndepFun (Sum.elim β δ) P)
    (hβ : ∀ i : Fin N, MemLp (β i) 2 P)
    (hδ : ∀ i : Fin N, pdf.IsUniform (δ i) (Set.Icc (-Real.pi / K) (Real.pi / K)) P) :
    ∫ ω, ‖∑ n : Fin N, (β n ω : ℂ) * unitPhasor (δ n ω)‖ ^ 2 ∂P =
      (∑ n : Fin N, ∫ ω, β n ω ^ 2 ∂P) +
        2 * (∑ k : Fin N, ∑ l ∈ Finset.Iio k,
          (∫ ω, β k ω ∂P) * (∫ ω, β l ω ∂P)) * (Real.sinc (Real.pi / K)) ^ 2 := by
  have hmeas_sum : ∀ s : Fin N ⊕ Fin N, AEMeasurable (Sum.elim β δ s) P := by
    rintro (i | i)
    · exact (hβ i).aestronglyMeasurable.aemeasurable
    · exact (hδ i).aemeasurable
  refine integral_upq_sum_formula hβ (fun i ↦ (hδ i).aemeasurable) fun k l hlk ↦ ?_
  have hkl : k ≠ l := hlk.ne'
  let S : Finset (Fin N ⊕ Fin N) := {Sum.inl k, Sum.inl l}
  let T : Finset (Fin N ⊕ Fin N) := {Sum.inr k, Sum.inr l}
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦ by
    simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hxS hxT
    rcases hxS with rfl | rfl <;> rcases hxT with h1 | h2 <;> contradiction
  have hprod_indep :
      IndepFun (fun ω ↦ β k ω * β l ω) (fun ω ↦ Real.cos (δ k ω - δ l ω)) P :=
    (hindep.indepFun_finset₀ S T hST hmeas_sum).comp
      (φ := fun f : S → ℝ ↦
        f ⟨Sum.inl k, by simp [S]⟩ * f ⟨Sum.inl l, by simp [S]⟩)
      (ψ := fun g : T → ℝ ↦
        Real.cos (g ⟨Sum.inr k, by simp [T]⟩ - g ⟨Sum.inr l, by simp [T]⟩))
      (by fun_prop) (by fun_prop)
  have hβ_indep : IndepFun (β k) (β l) P := hindep.indepFun (Sum.inl_injective.ne hkl)
  have hδ_indep : IndepFun (δ k) (δ l) P := hindep.indepFun (Sum.inr_injective.ne hkl)
  rw [hprod_indep.integral_fun_mul_eq_mul_integral
      ((hβ k).aestronglyMeasurable.mul (hβ l).aestronglyMeasurable)
      (Real.continuous_cos.measurable.comp_aemeasurable
        ((hδ k).aemeasurable.sub (hδ l).aemeasurable)).aestronglyMeasurable,
    hβ_indep.integral_fun_mul_eq_mul_integral
      (hβ k).aestronglyMeasurable (hβ l).aestronglyMeasurable,
    prob_expect_cos_sub_uniform hK hδ_indep (hδ k) (hδ l)]

private lemma integral_mul_continuous_uniform_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b d : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hbd : IndepFun b d P) (hb : MemLp b 2 P)
    (hd : pdf.IsUniform d (Set.Icc (-a) a) P) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ω, b ω * f (d ω) ∂P = (∫ ω, b ω ∂P) * ((1 / (2 * a)) * ∫ x in -a..a, f x) := by
  have hae : AEStronglyMeasurable (f ∘ d) P :=
    (hf.measurable.comp_aemeasurable hd.aemeasurable).aestronglyMeasurable
  rw [show ∫ ω, b ω * f (d ω) ∂P = ∫ ω, (id ∘ b) ω * (f ∘ d) ω ∂P from rfl,
    (hbd.comp measurable_id hf.measurable).integral_fun_mul_eq_mul_integral
      hb.aestronglyMeasurable hae]
  change (∫ ω, b ω ∂P) * ∫ ω, f (d ω) ∂P = _
  rw [integral_continuous_uniform_Icc ha hd hf]

/-- Pairwise-independence variant of `expect_upq_cascadedPower` assuming independent `(β i, δ i)`
pairs together with within-element independence `β i ⟂ᵢ[P] δ i`. -/
theorem expect_upq_cascadedPower_of_pair {N K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {β δ : Fin N → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (β i ω, δ i ω)) P)
    (hbd : ∀ i : Fin N, IndepFun (β i) (δ i) P)
    (hβ : ∀ i : Fin N, MemLp (β i) 2 P)
    (hδ : ∀ i : Fin N, pdf.IsUniform (δ i) (Set.Icc (-Real.pi / K) (Real.pi / K)) P) :
    ∫ ω, ‖∑ n : Fin N, (β n ω : ℂ) * unitPhasor (δ n ω)‖ ^ 2 ∂P =
      (∑ n : Fin N, ∫ ω, β n ω ^ 2 ∂P) +
        2 * (∑ k : Fin N, ∑ l ∈ Finset.Iio k,
          (∫ ω, β k ω ∂P) * (∫ ω, β l ω ∂P)) * (Real.sinc (Real.pi / K)) ^ 2 := by
  have ha : 0 < Real.pi / K := div_pos Real.pi_pos (Nat.cast_pos.mpr hK)
  refine integral_upq_sum_formula hβ (fun i ↦ (hδ i).aemeasurable) fun k l hlk ↦ ?_
  have hpair_kl := hindep.indepFun hlk.ne'
  have hcos_indep :
      IndepFun (fun ω ↦ β k ω * Real.cos (δ k ω)) (fun ω ↦ β l ω * Real.cos (δ l ω)) P :=
    hpair_kl.comp (φ := fun p : ℝ × ℝ ↦ p.1 * Real.cos p.2)
      (ψ := fun p : ℝ × ℝ ↦ p.1 * Real.cos p.2) (by fun_prop) (by fun_prop)
  have hsin_indep :
      IndepFun (fun ω ↦ β k ω * Real.sin (δ k ω)) (fun ω ↦ β l ω * Real.sin (δ l ω)) P :=
    hpair_kl.comp (φ := fun p : ℝ × ℝ ↦ p.1 * Real.sin p.2)
      (ψ := fun p : ℝ × ℝ ↦ p.1 * Real.sin p.2) (by fun_prop) (by fun_prop)
  have hint_trig : ∀ (f : ℝ → ℝ), (∀ t, |f t| ≤ 1) → Continuous f → ∀ i,
      Integrable (fun ω ↦ β i ω * f (δ i ω)) P := fun f hfb hfc i ↦
    ((hβ i).integrable one_le_two).norm.mono'
      ((hβ i).aestronglyMeasurable.mul
        (hfc.measurable.comp_aemeasurable (hδ i).aemeasurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hfb _))
  have hint_c := hint_trig Real.cos Real.abs_cos_le_one Real.continuous_cos
  have hint_s := hint_trig Real.sin Real.abs_sin_le_one Real.continuous_sin
  have hEcos : ∀ i, ∫ ω, β i ω * Real.cos (δ i ω) ∂P =
      (∫ ω, β i ω ∂P) * Real.sinc (Real.pi / K) := fun i ↦ by
    have hu := hδ i; rw [neg_div] at hu
    rw [integral_mul_continuous_uniform_Icc ha (hbd i) (hβ i) hu Real.continuous_cos,
      avg_cos_Icc ha]
  have hEsin : ∀ i, ∫ ω, β i ω * Real.sin (δ i ω) ∂P = 0 := fun i ↦ by
    have hu := hδ i; rw [neg_div] at hu
    rw [integral_mul_continuous_uniform_Icc ha (hbd i) (hβ i) hu Real.continuous_sin,
      integral_sin_Icc, mul_zero, mul_zero]
  have hsplit_fun : (fun ω ↦ β k ω * β l ω * Real.cos (δ k ω - δ l ω)) =
      fun ω ↦ (β k ω * Real.cos (δ k ω)) * (β l ω * Real.cos (δ l ω)) +
        (β k ω * Real.sin (δ k ω)) * (β l ω * Real.sin (δ l ω)) := by
    ext ω; rw [Real.cos_sub]; ring
  have hc_int :
      Integrable (fun ω ↦ (β k ω * Real.cos (δ k ω)) * (β l ω * Real.cos (δ l ω))) P :=
    hcos_indep.integrable_mul (hint_c k) (hint_c l)
  have hs_int :
      Integrable (fun ω ↦ (β k ω * Real.sin (δ k ω)) * (β l ω * Real.sin (δ l ω))) P :=
    hsin_indep.integrable_mul (hint_s k) (hint_s l)
  rw [hsplit_fun, integral_add hc_int hs_int,
    hcos_indep.integral_fun_mul_eq_mul_integral (hint_c k).aestronglyMeasurable
      (hint_c l).aestronglyMeasurable,
    hsin_indep.integral_fun_mul_eq_mul_integral (hint_s k).aestronglyMeasurable
      (hint_s l).aestronglyMeasurable,
    hEcos k, hEcos l, hEsin k, hEsin l, mul_zero, add_zero]
  ring

private lemma two_mul_sum_card_Iio (N : ℕ) :
    (2 : ℝ) * ∑ k : Fin N, ((Finset.Iio k).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
  have hnat : 2 * ∑ k : Fin N, (Finset.Iio k).card = N * (N - 1) := by
    simp only [Fin.card_Iio]
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ x), mul_comm, Finset.sum_range_id_mul_two]
  have hcast : (2 : ℝ) * ∑ k : Fin N, ((Finset.Iio k).card : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hcast]
  cases N with
  | zero => simp
  | succ m => rw [Nat.cast_mul, Nat.add_sub_cancel, Nat.cast_succ]; ring

/-- Identically distributed magnitude corollary for expected UPQ cascaded power:
$N m_2 + N(N-1) m_{12} \mathrm{sinc}^2(\pi / K)$. -/
theorem expect_upq_cascadedPower_ident {N K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {β δ : Fin N → Ω → ℝ} {m2 m12 : ℝ}
    (hindep : iIndepFun (Sum.elim β δ) P)
    (hβ : ∀ i : Fin N, MemLp (β i) 2 P)
    (hδ : ∀ i : Fin N, pdf.IsUniform (δ i) (Set.Icc (-Real.pi / K) (Real.pi / K)) P)
    (hm2 : ∀ n : Fin N, ∫ ω, β n ω ^ 2 ∂P = m2)
    (hm12 : ∀ k l : Fin N, k ≠ l → ∫ ω, β k ω * β l ω ∂P = m12) :
    ∫ ω, ‖∑ n : Fin N, (β n ω : ℂ) * unitPhasor (δ n ω)‖ ^ 2 ∂P =
      (N : ℝ) * m2 + (N : ℝ) * ((N : ℝ) - 1) * m12 * (Real.sinc (Real.pi / K)) ^ 2 := by
  rw [expect_upq_cascadedPower hK hindep hβ hδ]
  have h1 : (∑ n : Fin N, ∫ ω, β n ω ^ 2 ∂P) = (N : ℝ) * m2 := by simp [hm2]
  have h2 : (∑ k : Fin N, ∑ l ∈ Finset.Iio k, (∫ ω, β k ω ∂P) * (∫ ω, β l ω ∂P)) =
      (∑ k : Fin N, ((Finset.Iio k).card : ℝ)) * m12 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hkl : k ≠ l := (Finset.mem_Iio.mp hl).ne'
    have hβ_indep : IndepFun (β k) (β l) P := hindep.indepFun (Sum.inl_injective.ne hkl)
    rw [← hβ_indep.integral_fun_mul_eq_mul_integral
      (hβ k).aestronglyMeasurable (hβ l).aestronglyMeasurable, hm12 k l hkl]
  rw [h1, h2, show (2 : ℝ) * ((∑ k : Fin N, ((Finset.Iio k).card : ℝ)) * m12) *
      (Real.sinc (Real.pi / K)) ^ 2 =
    ((2 : ℝ) * ∑ k : Fin N, ((Finset.Iio k).card : ℝ)) * m12 * (Real.sinc (Real.pi / K)) ^ 2
      by ring, two_mul_sum_card_Iio]

/-- Finite-$N$ normalized expected UPQ efficiency $E_N(K)$. -/
def upqEfficiency (N K : ℕ) (m2 m12 : ℝ) : ℝ :=
  ((N : ℝ) * m2 + (N : ℝ) * ((N : ℝ) - 1) * m12 * (Real.sinc (Real.pi / K)) ^ 2) /
    ((N : ℝ) * m2 + (N : ℝ) * ((N : ℝ) - 1) * m12)

theorem upqEfficiency_def (N K : ℕ) (m2 m12 : ℝ) :
    upqEfficiency N K m2 m12 =
      ((N : ℝ) * m2 + (N : ℝ) * ((N : ℝ) - 1) * m12 * (Real.sinc (Real.pi / K)) ^ 2) /
        ((N : ℝ) * m2 + (N : ℝ) * ((N : ℝ) - 1) * m12) := by
  unfold upqEfficiency; rfl

/-- Asymptotic UPQ efficiency $E_\infty(K) = \mathrm{sinc}^2(\pi / K)$. -/
def upqEfficiencyInf (K : ℕ) : ℝ :=
  (Real.sinc (Real.pi / K)) ^ 2

theorem upqEfficiencyInf_def (K : ℕ) :
    upqEfficiencyInf K = (Real.sinc (Real.pi / K)) ^ 2 := by
  unfold upqEfficiencyInf; rfl

lemma tendsto_upqEfficiency_atTop (K : ℕ) (m2 : ℝ) {m12 : ℝ} (hm12 : 0 < m12) :
    Filter.Tendsto (fun N : ℕ ↦ upqEfficiency N K m2 m12)
      Filter.atTop (nhds (Real.sinc (Real.pi / K) ^ 2)) := by
  have hinv : Filter.Tendsto (fun N : ℕ ↦ m2 / (((N : ℝ) - 1) * m12))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_mul_const hm12
      (Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop))
  have hdiv : Filter.Tendsto
      (fun N : ℕ ↦ (m2 / (((N : ℝ) - 1) * m12) + (Real.sinc (Real.pi / K)) ^ 2) /
        (m2 / (((N : ℝ) - 1) * m12) + 1))
      Filter.atTop (nhds ((Real.sinc (Real.pi / K)) ^ 2)) := by
    simpa only [Pi.div_def, Pi.add_def, zero_add, div_one] using
      (hinv.add (tendsto_const_nhds (x := Real.sinc (Real.pi / K) ^ 2))).div
        (hinv.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  rw [upqEfficiency_def]; field_simp

lemma tendsto_upqEfficiencyInf_atTop :
    Filter.Tendsto (fun K : ℕ ↦ upqEfficiencyInf K) Filter.atTop (nhds 1) := by
  have hdiv : Filter.Tendsto (fun K : ℕ ↦ Real.pi / (K : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsinc : Filter.Tendsto (fun K : ℕ ↦ Real.sinc (Real.pi / (K : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.sinc_zero] using
      (Real.continuous_sinc.tendsto 0).comp hdiv
  simpa [upqEfficiencyInf_def] using hsinc.pow 2

/-! ### Exact Formulas and Table Bounds for $E_\infty(K)$ -/

lemma upqEfficiencyInf_two : upqEfficiencyInf 2 = 4 / Real.pi ^ 2 := by
  rw [upqEfficiencyInf_def]; push_cast
  rw [Real.sinc_of_ne_zero (div_pos Real.pi_pos two_pos).ne', Real.sin_pi_div_two]
  field_simp; norm_num

lemma upqEfficiencyInf_three : upqEfficiencyInf 3 = 27 / (4 * Real.pi ^ 2) := by
  rw [upqEfficiencyInf_def]; push_cast
  rw [Real.sinc_of_ne_zero (div_pos Real.pi_pos (by norm_num)).ne', Real.sin_pi_div_three]
  field_simp; norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma upqEfficiencyInf_four : upqEfficiencyInf 4 = 8 / Real.pi ^ 2 := by
  rw [upqEfficiencyInf_def]; push_cast
  rw [Real.sinc_of_ne_zero (div_pos Real.pi_pos (by norm_num)).ne', Real.sin_pi_div_four]
  field_simp; norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma upqEfficiencyInf_six : upqEfficiencyInf 6 = 9 / Real.pi ^ 2 := by
  rw [upqEfficiencyInf_def]; push_cast
  rw [Real.sinc_of_ne_zero (div_pos Real.pi_pos (by norm_num)).ne', Real.sin_pi_div_six]
  field_simp; norm_num

lemma upqEfficiencyInf_eight :
    upqEfficiencyInf 8 = 32 * (1 - Real.sqrt 2 / 2) / Real.pi ^ 2 := by
  rw [upqEfficiencyInf_def]; push_cast
  rw [Real.sinc_of_ne_zero (div_pos Real.pi_pos (by norm_num)).ne', div_pow]
  have hsin_sq : Real.sin (Real.pi / 8) ^ 2 = (1 - Real.sqrt 2 / 2) / 2 := by
    have hcos : Real.cos (Real.pi / 4) = 1 - 2 * Real.sin (Real.pi / 8) ^ 2 := by
      rw [show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.cos_two_mul', Real.cos_sq']; ring
    rw [Real.cos_pi_div_four] at hcos; linarith
  rw [hsin_sq]; field_simp; ring

lemma upqEfficiencyInf_four_div_two : upqEfficiencyInf 4 / upqEfficiencyInf 2 = 2 := by
  rw [upqEfficiencyInf_four, upqEfficiencyInf_two]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
  field_simp; norm_num

lemma upqEfficiencyInf_six_div_two : upqEfficiencyInf 6 / upqEfficiencyInf 2 = 9 / 4 := by
  rw [upqEfficiencyInf_six, upqEfficiencyInf_two]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
  field_simp

private lemma div_pi_sq_mem_Ioo {c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : a * 3.141593 ^ 2 < c) (hhi : c < b * 3.141592 ^ 2) :
    c / Real.pi ^ 2 ∈ Set.Ioo a b := by
  have hpi2_lo : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d6]
  have hpi2_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith [Real.pi_lt_d6, Real.pi_pos.le]
  have hpi2_pos : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  exact ⟨(lt_div_iff₀ hpi2_pos).mpr (by nlinarith), (div_lt_iff₀ hpi2_pos).mpr (by nlinarith)⟩

lemma upqEfficiencyInf_two_bounds : upqEfficiencyInf 2 ∈ Set.Ioo (0.4052 : ℝ) 0.4054 := by
  rw [upqEfficiencyInf_two]
  exact div_pi_sq_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma upqEfficiencyInf_three_bounds : upqEfficiencyInf 3 ∈ Set.Ioo (0.6838 : ℝ) 0.6841 := by
  rw [upqEfficiencyInf_three, show (27 : ℝ) / (4 * Real.pi ^ 2) = (27 / 4) / Real.pi ^ 2 by ring]
  exact div_pi_sq_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma upqEfficiencyInf_four_bounds : upqEfficiencyInf 4 ∈ Set.Ioo (0.8105 : ℝ) 0.8107 := by
  rw [upqEfficiencyInf_four]
  exact div_pi_sq_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma upqEfficiencyInf_six_bounds : upqEfficiencyInf 6 ∈ Set.Ioo (0.9118 : ℝ) 0.9120 := by
  rw [upqEfficiencyInf_six]
  exact div_pi_sq_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma upqEfficiencyInf_eight_bounds : upqEfficiencyInf 8 ∈ Set.Ioo (0.9495 : ℝ) 0.9498 := by
  rw [upqEfficiencyInf_eight]
  have hsqrt2_lo : (1.41421 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2_hi : Real.sqrt 2 < (1.41422 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact div_pi_sq_mem_Ioo (by norm_num) (by norm_num) (by nlinarith) (by nlinarith)

end Papers.arxiv_2311_07686
