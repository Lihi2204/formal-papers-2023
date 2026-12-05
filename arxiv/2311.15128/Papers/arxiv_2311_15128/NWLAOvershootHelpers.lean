module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15128.NWLADelayHelpers

import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2311_15128.SequentialHelpers

/-!
# Helpers for Sharp O(1) Renewal Overshoot Bounds

Factored sub-lemmas supporting `NWLAOvershoot.lean`: negative-overshoot KL remainder bound
(`nwla_neg_kl_rem_le`), stopped-sum expectation bounds (`nwla_expected_stop_diff_le` and
`nwla_expected_stop_step1_le`), and high/low overshoot partition bounds
(`nwla_overshoot_high_low_le`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)
variable {d : ℕ} {μ : Measure (ObsSpace d)}

/-- Expected stopped shift of the true LLR over a window of length `w + 1`. -/
theorem nwla_shifted_trueLLR_prop [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w) (hIhat_pos : 0 < nwlaMeanDrift μ p₀ p₁ T w)
    (hint_Zhat : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁))
    (hZ_seq_int : ∀ n, Integrable (fun ω ↦ Real.log (p₁ (seqObs d n ω) / p₀ (seqObs d n ω)))
      (iidSeqMeasure μ p₁))
    (c : ℝ) :
    let P₁ := iidSeqMeasure μ p₁
    let I := (densityKLDiv μ p₁ p₀).toReal
    let τ_u := nwlaUnreflectedStoppingTime p₀ T w
    let σ (a : ℝ) (ω : TrajSpace d) : ℕ := (τ_u a ω).untopA
    let Z (n : ℕ) (ω : TrajSpace d) : ℝ := Real.log (p₁ (seqObs d n ω) / p₀ (seqObs d n ω))
    let ZS (a : ℝ) (ω : TrajSpace d) : ℝ := ∑ k ∈ Finset.range (w + 1), Z (σ a ω + (k + 1)) ω
    Integrable (ZS c) P₁ ∧ ∫ ω, ZS c ω ∂P₁ = ((w + 1 : ℕ) : ℝ) * I := by
  let P₁ := iidSeqMeasure μ p₁; let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let I := (densityKLDiv μ p₁ p₀).toReal
  let φ₁ : ObsSpace d → ℝ := fun x ↦ Real.log (p₁ x / p₀ x)
  have hφ₁_m : Measurable φ₁ := Real.measurable_log.comp (hp₁.measurable.div hp₀.measurable)
  have hZ₁_exp_0 : ∫ ω : TrajSpace d, φ₁ (ω 0) ∂P₁ = I := by
    dsimp only [I, φ₁]; rw [(toReal_densityKLDiv_eq_integral hp₁ hp₀ hI_fin).2,
      ← map_eval_iidSeqMeasure hp₁ 0,
      integral_map (measurable_pi_apply 0).aemeasurable hφ₁_m.aestronglyMeasurable]
  let τ_u := nwlaUnreflectedStoppingTime p₀ T w
  let σ (a : ℝ) (ω : TrajSpace d) : ℕ := (τ_u a ω).untopA
  let y (a : ℝ) : ℝ := (∫⁻ ω, ENat.toENNReal (τ_u a ω) ∂P₁).toReal
  have hτ_st (a : ℝ) := isStoppingTime_nwlaUnreflectedStoppingTime hp₀.measurable hT hw a
  have hτ_int (a : ℝ) := lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀.measurable hp₁ hT hw
    hIhat_pos hint_Zhat a
  have hae_fin (a : ℝ) := (hτ_st a).ae_ne_top_of_lintegral_toENNReal_ne_top (hτ_int a)
  let τ_plus : TrajSpace d → WithTop ℕ := fun ω ↦ τ_u c ω + ((w + 1 : ℕ) : WithTop ℕ)
  have hτ_plus_ae : (fun ω ↦ ENat.toENNReal (τ_plus ω)) =ᵐ[P₁]
      fun ω ↦ ENat.toENNReal (τ_u c ω) + ((w + 1 : ℕ) : ℝ≥0∞) :=
    (hae_fin c).mono fun ω hω ↦ by
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
      dsimp only [τ_plus, τ_u]; rw [← hm]
      change ENat.toENNReal ((m + (w + 1) : ℕ) : ENat) = ENat.toENNReal (m : ENat) + _
      rw [ENat.toENNReal_coe, ENat.toENNReal_coe]; push_cast; rfl
  have hτ_plus_lint : ∫⁻ ω, ENat.toENNReal (τ_plus ω) ∂P₁ =
      (∫⁻ ω, ENat.toENNReal (τ_u c ω) ∂P₁) + ((w + 1 : ℕ) : ℝ≥0∞) := by
    rw [lintegral_congr_ae hτ_plus_ae, lintegral_add_right _ measurable_const]; simp
  obtain ⟨h1_int, h1_eq⟩ := partialSum_seqShift_props hp₁ hφ₁_m (hZ_seq_int 1) (hτ_st c) (hτ_int c)
  obtain ⟨h2_int, h2_eq⟩ := partialSum_seqShift_props hp₁ hφ₁_m (hZ_seq_int 1)
    ((hτ_st c).add_const' (w + 1))
    (hτ_plus_lint ▸ ENNReal.add_ne_top.mpr ⟨hτ_int c, ENNReal.natCast_ne_top _⟩)
  let Z (n : ℕ) (ω : TrajSpace d) : ℝ := φ₁ (seqObs d n ω)
  let ZS (a : ℝ) (ω : TrajSpace d) : ℝ := ∑ k ∈ Finset.range (w + 1), Z (σ a ω + (k + 1)) ω
  have hae_zs : ZS c =ᵐ[P₁] fun ω ↦
      stoppedValue (partialSumProcess (fun k ω' ↦ φ₁ (ω' k))) τ_plus ω -
      stoppedValue (partialSumProcess (fun k ω' ↦ φ₁ (ω' k))) (τ_u c) ω :=
    (hae_fin c).mono fun ω hω ↦ by
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
      have hut_p : (τ_plus ω).untopA = m + (w + 1) := by
        rw [show τ_plus ω = ((m + (w + 1) : ℕ) : WithTop ℕ) from by
          dsimp only [τ_plus, τ_u]; rw [← hm]; rfl]; rfl
      change _ = ∑ k ∈ Finset.range (τ_plus ω).untopA, φ₁ (ω k) -
        ∑ k ∈ Finset.range (σ c ω), φ₁ (ω k)
      dsimp only [ZS]; rw [show σ c ω = m by dsimp only [σ, τ_u]; rw [← hm]; rfl, hut_p,
        Finset.sum_range_add (f := fun k ↦ φ₁ (ω k)) m (w + 1), add_sub_cancel_left]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Z, seqObs_def]
  have h1_int' : Integrable (fun ω ↦
      stoppedValue (partialSumProcess (fun k ω' ↦ φ₁ (ω' k))) (τ_u c) ω) P₁ := h1_int
  have h2_int' : Integrable (fun ω ↦
      stoppedValue (partialSumProcess (fun k ω' ↦ φ₁ (ω' k))) τ_plus ω) P₁ := h2_int
  have h1_eq' : ∫ ω, stoppedValue (partialSumProcess (fun k ω' ↦ φ₁ (ω' k))) (τ_u c) ω ∂P₁ =
      (∫ ω, φ₁ (ω 0) ∂P₁) * (∫⁻ ω, ENat.toENNReal (τ_u c ω) ∂P₁).toReal := h1_eq
  have h2_eq' : ∫ ω, stoppedValue (partialSumProcess (fun k ω' ↦ φ₁ (ω' k))) τ_plus ω ∂P₁ =
      (∫ ω, φ₁ (ω 0) ∂P₁) * (∫⁻ ω, ENat.toENNReal (τ_plus ω) ∂P₁).toReal := h2_eq
  refine ⟨(h2_int'.sub h1_int').congr hae_zs.symm, ?_⟩
  rw [integral_congr_ae hae_zs, integral_sub h2_int' h1_int', h2_eq', h1_eq', hZ₁_exp_0]
  have hy_plus' : (∫⁻ ω, ENat.toENNReal (τ_plus ω) ∂P₁).toReal = y c + ((w + 1 : ℕ) : ℝ) := by
    rw [hτ_plus_lint, ENNReal.toReal_add (hτ_int c) (ENNReal.natCast_ne_top _),
      ENNReal.toReal_natCast]
  change I * (∫⁻ ω, ENat.toENNReal (τ_plus ω) ∂P₁).toReal - I * y c = _
  rw [hy_plus']; ring

/-- Convexity remainder bound on expected `klFunStd` sums up to `τ_u b`. -/
theorem nwla_neg_kl_rem_le [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    (hp₁ : IsProbDensity μ p₁) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w)
    (hIhat_pos : 0 < nwlaMeanDrift μ p₀ p₁ T w)
    (hint_Zhat : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁))
    {c_kl : ℝ} (hc_kl_nn : 0 ≤ c_kl) (hkl_le : klLoss μ p₁ T w (w + 1) ≤ ENNReal.ofReal c_kl)
    (b : ℝ) :
    let P₁ := iidSeqMeasure μ p₁
    let σ (ω : TrajSpace d) : ℕ := (nwlaUnreflectedStoppingTime p₀ T w b ω).untopA
    let y : ℝ := (∫⁻ ω, ENat.toENNReal (nwlaUnreflectedStoppingTime p₀ T w b ω) ∂P₁).toReal
    let s_neg : ℝ := Real.sqrt (c_kl * (y + 1) / ((w + 1 : ℕ) : ℝ)) + 1 / ((w + 1 : ℕ) : ℝ)
    let R_neg : ℝ := 1 + 2 * Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl * (y + 1)) + c_kl * (y + 1)
    ((w + 1 : ℕ) : ℝ) * s_neg + (1 / s_neg + 1) *
      ∫ ω, ∑ i ∈ Finset.range (σ ω + 1), klFunStd (nwlaIncrement p₁ T w (w + 1 + i) ω) ∂P₁ ≤
        R_neg := by
  let P₁ := iidSeqMeasure μ p₁; let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let τ_u := nwlaUnreflectedStoppingTime p₀ T w b
  let σ (ω : TrajSpace d) : ℕ := (τ_u ω).untopA
  let y : ℝ := (∫⁻ ω, ENat.toENNReal (τ_u ω) ∂P₁).toReal
  have hy_nn : 0 ≤ y := ENNReal.toReal_nonneg
  let s_neg : ℝ := Real.sqrt (c_kl * (y + 1) / ((w + 1 : ℕ) : ℝ)) + 1 / ((w + 1 : ℕ) : ℝ)
  let R_neg : ℝ := 1 + 2 * Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl * (y + 1)) + c_kl * (y + 1)
  have hτ_st := isStoppingTime_nwlaUnreflectedStoppingTime hp₀ hT hw b
  have hτ_int := lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀ hp₁ hT hw hIhat_pos hint_Zhat b
  obtain ⟨hkl_std_int, hkl_std_le⟩ :=
    klFunStd_nwlaIncrement_integrable_and_le hp₁ hT hw hc_kl_nn hkl_le
  obtain ⟨_, hkl_sum_exp⟩ := integral_subcycle_shifted_sum_eq hp₁ hp₁.measurable hT hw
    measurable_klFunStd hkl_std_int hτ_st hτ_int
  have hw1 : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos w)
  have h1 : ((w + 1 : ℕ) : ℝ) * s_neg = Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl * (y + 1)) + 1 := by
    have heq : ((w + 1 : ℕ) : ℝ) ^ 2 * (c_kl * (y + 1) / ((w + 1 : ℕ) : ℝ)) =
        ((w + 1 : ℕ) : ℝ) * c_kl * (y + 1) := by field_simp [hw1.ne']
    calc ((w + 1 : ℕ) : ℝ) * s_neg
        = ((w + 1 : ℕ) : ℝ) * Real.sqrt (c_kl * (y + 1) / ((w + 1 : ℕ) : ℝ)) + 1 := by
          dsimp only [s_neg]; field_simp [hw1.ne']
      _ = Real.sqrt (((w + 1 : ℕ) : ℝ) ^ 2) * Real.sqrt (c_kl * (y + 1) / ((w + 1 : ℕ) : ℝ)) +
          1 := by rw [Real.sqrt_sq hw1.le]
      _ = Real.sqrt (((w + 1 : ℕ) : ℝ) ^ 2 * (c_kl * (y + 1) / ((w + 1 : ℕ) : ℝ))) + 1 := by
          rw [← Real.sqrt_mul (sq_nonneg _) _]
      _ = Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl * (y + 1)) + 1 := by rw [heq]
  have h2 : (1 / s_neg) * (c_kl * (y + 1)) ≤ Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl * (y + 1)) := by
    rcases eq_or_lt_of_le hc_kl_nn with h0 | hpos
    · rw [← h0, zero_mul, mul_zero]; exact Real.sqrt_nonneg _
    · have hrad : 0 < Real.sqrt (c_kl * (y + 1) / ((w + 1 : ℕ) : ℝ)) :=
        Real.sqrt_pos.mpr (div_pos (mul_pos hpos (by linarith)) hw1)
      have hs_le : Real.sqrt (c_kl * (y + 1) / ((w + 1 : ℕ) : ℝ)) ≤ s_neg := by
        dsimp only [s_neg]; linarith [show (0 : ℝ) < 1 / ((w + 1 : ℕ) : ℝ) by positivity]
      have hsq : Real.sqrt (c_kl * (y + 1) / ((w + 1 : ℕ) : ℝ)) *
          Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl * (y + 1)) = c_kl * (y + 1) := by
        rw [← Real.sqrt_mul (div_nonneg (mul_nonneg hpos.le (by linarith)) hw1.le),
          show (c_kl * (y + 1) / ((w + 1 : ℕ) : ℝ)) * (((w + 1 : ℕ) : ℝ) * c_kl * (y + 1)) =
            (c_kl * (y + 1)) ^ 2 by field_simp [hw1.ne'],
          Real.sqrt_sq (mul_nonneg hpos.le (by linarith))]
      calc (1 / s_neg) * (c_kl * (y + 1))
          ≤ (1 / Real.sqrt (c_kl * (y + 1) / ((w + 1 : ℕ) : ℝ))) * (c_kl * (y + 1)) :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hrad hs_le)
              (mul_nonneg hpos.le (by linarith))
        _ = (c_kl * (y + 1)) / Real.sqrt (c_kl * (y + 1) / ((w + 1 : ℕ) : ℝ)) :=
            one_div_mul_eq_div _ _
        _ = Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl * (y + 1)) :=
            (div_eq_iff hrad.ne').mpr (hsq.symm.trans (mul_comm _ _))
  have hint_le : ∫ ω, ∑ i ∈ Finset.range (σ ω + 1),
      klFunStd (nwlaIncrement p₁ T w (w + 1 + i) ω) ∂P₁ ≤ c_kl * (y + 1) := by
    rw [hkl_sum_exp]; exact mul_le_mul_of_nonneg_right hkl_std_le (by linarith)
  have hs_pos : 0 < 1 / s_neg + 1 := by
    have : 0 < s_neg := by dsimp only [s_neg]; positivity
    positivity
  calc ((w + 1 : ℕ) : ℝ) * s_neg + (1 / s_neg + 1) *
        ∫ ω, ∑ i ∈ Finset.range (σ ω + 1), klFunStd (nwlaIncrement p₁ T w (w + 1 + i) ω) ∂P₁
      ≤ ((w + 1 : ℕ) : ℝ) * s_neg + (1 / s_neg + 1) * (c_kl * (y + 1)) := by gcongr
    _ = ((w + 1 : ℕ) : ℝ) * s_neg + (1 / s_neg) * (c_kl * (y + 1)) + c_kl * (y + 1) := by ring
    _ ≤ (Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl * (y + 1)) + 1) +
          Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl * (y + 1)) + c_kl * (y + 1) := by linarith
    _ = R_neg := by dsimp only [R_neg]; ring

/-- Expected stopping-time difference bound `y b - y a ≤ (b - a + EZ + EL + R_neg) / Ihat`. -/
theorem nwla_expected_stop_diff_le [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w) (hIhat_pos : 0 < nwlaMeanDrift μ p₀ p₁ T w)
    (hpos_w : ∀ᵐ ω ∂iidSeqMeasure μ p₁, 0 < windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω))
    (hint_Zhat : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁))
    (hZ_seq_int : ∀ n, Integrable (fun ω ↦ Real.log (p₁ (seqObs d n ω) / p₀ (seqObs d n ω)))
      (iidSeqMeasure μ p₁))
    (hL_sq_int : Integrable (fun ω ↦ (nwlaIncrement p₁ T w (w + 1) ω) ^ 2) (iidSeqMeasure μ p₁))
    {c_kl : ℝ} (hc_kl_nn : 0 ≤ c_kl) (hkl_le : klLoss μ p₁ T w (w + 1) ≤ ENNReal.ofReal c_kl)
    (b : ℝ) :
    let P₁ := iidSeqMeasure μ p₁
    let Ihat := nwlaMeanDrift μ p₀ p₁ T w
    let τ_u := nwlaUnreflectedStoppingTime p₀ T w
    let σ (a : ℝ) (ω : TrajSpace d) : ℕ := (τ_u a ω).untopA
    let y (a : ℝ) : ℝ := (∫⁻ ω, ENat.toENNReal (τ_u a ω) ∂P₁).toReal
    let Z (n : ℕ) (ω : TrajSpace d) : ℝ := Real.log (p₁ (seqObs d n ω) / p₀ (seqObs d n ω))
    let L := nwlaIncrement p₁ T w
    let EZ : ℝ := ∫ ω, max (Z (σ b ω) ω) 0 ∂P₁
    let EL : ℝ := ∫ ω, max (L (σ b ω) ω) 0 ∂P₁
    let R_neg : ℝ := 1 + 2 * Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl * (y b + 1)) + c_kl * (y b + 1)
    (hZ_sig_int : Integrable (fun ω ↦ Z (σ b ω) ω) P₁) →
    (hL_sig_int : Integrable (fun ω ↦ L (σ b ω) ω) P₁) →
    ∀ a : ℝ, a ≤ b → y b - y a ≤ (b - a + EZ + EL + R_neg) / Ihat := by
  intro P₁ Ihat τ_u σ y Z L EZ EL R_neg hZ_sig_int hL_sig_int a hab
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  have hτ_st (c : ℝ) := isStoppingTime_nwlaUnreflectedStoppingTime hp₀.measurable hT hw c
  have hτ_int (c : ℝ) := lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀.measurable hp₁ hT hw
    hIhat_pos hint_Zhat c
  have hae_fin (c : ℝ) := (hτ_st c).ae_ne_top_of_lintegral_toENNReal_ne_top (hτ_int c)
  have hZ_pos_int : Integrable (fun ω ↦ max (Z (σ b ω) ω) 0) P₁ :=
    hZ_sig_int.sup (integrable_const 0)
  have hL_pos_int : Integrable (fun ω ↦ max (L (σ b ω) ω) 0) P₁ :=
    hL_sig_int.sup (integrable_const 0)
  let s_neg : ℝ := Real.sqrt (c_kl * (y b + 1) / ((w + 1 : ℕ) : ℝ)) + 1 / ((w + 1 : ℕ) : ℝ)
  have hs_neg_pos : 0 < s_neg := by positivity
  obtain ⟨hkl_std_int, _⟩ := klFunStd_nwlaIncrement_integrable_and_le hp₁ hT hw hc_kl_nn hkl_le
  obtain ⟨hkl_sum_int, _⟩ := integral_subcycle_shifted_sum_eq hp₁ hp₁.measurable hT hw
    measurable_klFunStd hkl_std_int (hτ_st b) (hτ_int b)
  have hR_neg_bd := nwla_neg_kl_rem_le hp₀.measurable hp₁ hT hw hIhat_pos hint_Zhat hc_kl_nn
    hkl_le b
  let ZS : ℝ → TrajSpace d → ℝ := fun c ω ↦ ∑ k ∈ Finset.range (w + 1), Z (σ c ω + (k + 1)) ω
  let LS_b : TrajSpace d → ℝ := fun ω ↦ ∑ k ∈ Finset.range (w + 1), L (σ b ω + (k + 1)) ω
  obtain ⟨hU_b_int, hU_b_eq⟩ := integral_nwlaUnreflectedWalk_add_succ_eq hp₀.measurable hp₁ hT hw
    hIhat_pos hint_Zhat b
  obtain ⟨hU_a_int, hU_a_eq⟩ := integral_nwlaUnreflectedWalk_add_succ_eq hp₀.measurable hp₁ hT hw
    hIhat_pos hint_Zhat a
  have hZS_prop (c : ℝ) := nwla_shifted_trueLLR_prop hp₀ hp₁ hI_fin hT hw hIhat_pos
    hint_Zhat hZ_seq_int c
  have hL_sp (k : ℕ) (hk : k ∈ Finset.range (w + 1)) :=
    integral_stopped_logRatio_shift_le_zero hp₀.measurable hp₁ hT hw hIhat_pos hint_Zhat
      hL_sq_int hpos_w b (Nat.succ_pos k) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
  have hLS_b_int : Integrable LS_b P₁ := integrable_finsetSum _ fun k hk ↦ (hL_sp k hk).1
  have hLS_b_le : ∫ ω, LS_b ω ∂P₁ ≤ 0 := by
    rw [integral_finsetSum _ fun k hk ↦ (hL_sp k hk).1]
    exact Finset.sum_nonpos fun k hk ↦ (hL_sp k hk).2
  let dom_neg : TrajSpace d → ℝ := fun ω ↦ ((w + 1 : ℕ) : ℝ) * s_neg +
    (1 / s_neg + 1) * ∑ i ∈ Finset.range (σ b ω + 1), klFunStd (L (w + 1 + i) ω)
  have hdom_neg_int : Integrable dom_neg P₁ := (integrable_const _).add (hkl_sum_int.const_mul _)
  have hae_incr : ∀ᵐ ω ∂P₁, ∀ n, w < n → nwlaIncrement p₀ T w n ω = Z n ω + L n ω :=
    ae_all_iff.mpr fun n ↦ if hwn : w < n then (ae_nwlaIncrement_eq_add hp₀ hp₁ hI_fin hT hw
      hpos_w hwn).mono fun _ h _ ↦ h else Eventually.of_forall fun _ h ↦ absurd h hwn
  have hτ_mono (ω : TrajSpace d) : τ_u a ω ≤ τ_u b ω := by
    refine le_sInf ?_; rintro _ ⟨n, ⟨hwn, hbn⟩, rfl⟩
    exact sInf_le ⟨n, ⟨hwn, hab.trans hbn⟩, rfl⟩
  have hpt_diff : (fun ω ↦ nwlaUnreflectedWalk p₀ T w (σ b ω + w + 1) ω -
      nwlaUnreflectedWalk p₀ T w (σ a ω + w + 1) ω) ≤ᵐ[P₁] fun ω ↦
      (b - a) + max (Z (σ b ω) ω) 0 + max (L (σ b ω) ω) 0 + (ZS b ω - ZS a ω) +
        LS_b ω + dom_neg ω := by
    filter_upwards [hae_fin a, hae_fin b, hae_incr] with ω ha_f hb_f hinc
    obtain ⟨ma, hma⟩ := WithTop.ne_top_iff_exists.mp ha_f
    obtain ⟨mb, hmb⟩ := WithTop.ne_top_iff_exists.mp hb_f
    have hσa : σ a ω = ma := by dsimp only [σ, τ_u]; rw [← hma]; rfl
    have hσb : σ b ω = mb := by dsimp only [σ, τ_u]; rw [← hmb]; rfl
    have hwa : w + 1 ≤ ma := by
      have h := nwlaUnreflectedStoppingTime_untopA_ge ha_f
      change w + 1 ≤ σ a ω at h; rwa [hσa] at h
    have hwb : w + 1 ≤ mb := by
      have h := nwlaUnreflectedStoppingTime_untopA_ge hb_f
      change w + 1 ≤ σ b ω at h; rwa [hσb] at h
    have hσ_le : ma ≤ mb := by
      have hle := hτ_mono ω; dsimp only [τ_u] at hle
      rw [← hma, ← hmb, WithTop.coe_le_coe] at hle; exact hle
    rw [hσa, hσb]; dsimp only [ZS, LS_b, dom_neg]; rw [hσa, hσb]
    have hsum_neg : ∑ k ∈ Finset.range (w + 1), max (-L (ma + (k + 1)) ω) 0 ≤
        ((w + 1 : ℕ) : ℝ) * s_neg + (1 / s_neg + 1) *
          ∑ i ∈ Finset.range (mb + 1), klFunStd (L (w + 1 + i) ω) := by
      have h1 : ∑ k ∈ Finset.range (w + 1), max (-L (ma + (k + 1)) ω) 0 ≤
          ∑ k ∈ Finset.range (w + 1), (s_neg + (1 / s_neg + 1) *
            klFunStd (L (ma + (k + 1)) ω)) :=
        Finset.sum_le_sum fun k _ ↦ max_neg_le_add_mul_klFunStd hs_neg_pos _
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum] at h1
      have hsub_sum : ∑ k ∈ Finset.range (w + 1), klFunStd (L (ma + (k + 1)) ω) ≤
          ∑ i ∈ Finset.range (mb + 1), klFunStd (L (w + 1 + i) ω) := by
        let f_kl : ℕ → ℝ := fun i ↦ klFunStd (L (w + 1 + i) ω)
        have hinj : ∑ k ∈ Finset.range (w + 1), f_kl (ma + (k + 1) - (w + 1)) =
            ∑ k ∈ Finset.range (w + 1), klFunStd (L (ma + (k + 1)) ω) :=
          Finset.sum_congr rfl fun k _ ↦ by dsimp only [f_kl]; congr 2; omega
        rw [← hinj, ← Finset.sum_image (g := fun k ↦ ma + (k + 1) - (w + 1))
          fun k₁ hk₁ k₂ hk₂ h ↦ by
            dsimp only at h; rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂; omega]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
          rw [Finset.mem_range] at hk ⊢; omega) fun _ _ _ ↦ klFunStd_nonneg _
      exact h1.trans (by gcongr)
    rcases eq_or_lt_of_le hσ_le with rfl | _
    · rw [sub_self, sub_self, add_zero]
      have hLS_pos : 0 ≤ ∑ k ∈ Finset.range (w + 1), L (ma + (k + 1)) ω +
          ∑ k ∈ Finset.range (w + 1), max (-L (ma + (k + 1)) ω) 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_nonneg fun k _ ↦ by linarith [le_max_left (-L (ma + (k + 1)) ω) 0]
      linarith [show 0 ≤ b - a by linarith, le_max_right (Z ma ω) 0, le_max_right (L ma ω) 0]
    · have hUb_lt : nwlaUnreflectedWalk p₀ T w (mb - 1) ω < b := by
        have hlt_tau : ((mb - 1 : ℕ) : WithTop ℕ) < τ_u b ω := by
          dsimp only [τ_u]; rw [← hmb]; exact Nat.cast_lt.mpr (by omega)
        exact not_le.mp fun hle ↦ not_le_of_gt hlt_tau (sInf_le ⟨mb - 1, ⟨by omega, hle⟩, rfl⟩)
      have hUa_ge : a ≤ nwlaUnreflectedWalk p₀ T w ma ω := by
        have hle_ma : τ_u a ω ≤ (ma : WithTop ℕ) := by dsimp only [τ_u]; exact hma.symm.le
        obtain ⟨j, hjm, hwj, haj⟩ := nwlaUnreflectedStoppingTime_le_iff.mp hle_ma
        have hτ_le_j : τ_u a ω ≤ (j : WithTop ℕ) := sInf_le ⟨j, ⟨hwj, haj⟩, rfl⟩
        have hma_le : ma ≤ j := Nat.cast_le.mp (by
          dsimp only [τ_u] at hτ_le_j; exact hma ▸ hτ_le_j)
        obtain rfl : ma = j := le_antisymm hma_le hjm
        exact haj
      have hUb_eq : nwlaUnreflectedWalk p₀ T w (mb + w + 1) ω =
          nwlaUnreflectedWalk p₀ T w (mb - 1) ω + Z mb ω + L mb ω +
          ∑ k ∈ Finset.range (w + 1), Z (mb + (k + 1)) ω +
          ∑ k ∈ Finset.range (w + 1), L (mb + (k + 1)) ω := by
        have hsp : nwlaUnreflectedWalk p₀ T w (mb + w + 1) ω =
            nwlaUnreflectedWalk p₀ T w (mb - 1) ω +
            ∑ k ∈ Finset.range (w + 2), nwlaIncrement p₀ T w (mb + k) ω := by
          have h1 : mb + w + 1 = w + (mb + 1) := by omega
          have h2 : mb - 1 = w + (mb - 1 - w) := by omega
          conv_lhs => rw [h1, nwlaUnreflectedWalk_add_eq_partialSumProcess, partialSumProcess_def]
          conv_rhs => arg 1; rw [h2, nwlaUnreflectedWalk_add_eq_partialSumProcess,
            partialSumProcess_def]
          dsimp only
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : mb - 1 - w ≤ mb + 1),
            Finset.sum_Ico_eq_sum_range, show mb + 1 - (mb - 1 - w) = w + 2 by omega]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
        rw [hsp, Finset.sum_range_succ' (fun k ↦ nwlaIncrement p₀ T w (mb + k) ω), add_zero,
          hinc mb (by omega), Finset.sum_congr rfl fun k _ ↦ hinc _ (by omega),
          Finset.sum_add_distrib]; ring
      have hUa_eq : nwlaUnreflectedWalk p₀ T w (ma + w + 1) ω =
          nwlaUnreflectedWalk p₀ T w ma ω + ∑ k ∈ Finset.range (w + 1), Z (ma + (k + 1)) ω +
          ∑ k ∈ Finset.range (w + 1), L (ma + (k + 1)) ω := by
        have hsp : nwlaUnreflectedWalk p₀ T w (ma + w + 1) ω = nwlaUnreflectedWalk p₀ T w ma ω +
            ∑ k ∈ Finset.range (w + 1), nwlaIncrement p₀ T w (ma + (k + 1)) ω := by
          have h1 : ma + w + 1 = w + (ma - w + (w + 1)) := by omega
          have h2 : ma = w + (ma - w) := by omega
          conv_lhs => rw [h1, nwlaUnreflectedWalk_add_eq_partialSumProcess, partialSumProcess_def]
          conv_rhs => arg 1; rw [h2, nwlaUnreflectedWalk_add_eq_partialSumProcess,
            partialSumProcess_def]
          dsimp only
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : ma - w ≤ ma - w + (w + 1)),
            Finset.sum_Ico_eq_sum_range, show ma - w + (w + 1) - (ma - w) = w + 1 by omega]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
        rw [hsp, Finset.sum_congr rfl fun k _ ↦ hinc _ (by omega), Finset.sum_add_distrib]; ring
      have hneg_La : -∑ k ∈ Finset.range (w + 1), L (ma + (k + 1)) ω ≤
          ∑ k ∈ Finset.range (w + 1), max (-L (ma + (k + 1)) ω) 0 := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun k _ ↦ le_max_left _ 0
      linarith [le_max_left (Z mb ω) 0, le_max_left (L mb ω) 0]
  have hrhs_int : Integrable (fun ω ↦ (b - a) + max (Z (σ b ω) ω) 0 + max (L (σ b ω) ω) 0 +
      (ZS b ω - ZS a ω) + LS_b ω + dom_neg ω) P₁ :=
    ((((((integrable_const _).add hZ_pos_int).add hL_pos_int).add
      ((hZS_prop b).1.sub (hZS_prop a).1)).add hLS_b_int).add hdom_neg_int)
  have hint_diff : ∫ ω, nwlaUnreflectedWalk p₀ T w (σ b ω + w + 1) ω ∂P₁ -
      ∫ ω, nwlaUnreflectedWalk p₀ T w (σ a ω + w + 1) ω ∂P₁ ≤
      ∫ ω, ((b - a) + max (Z (σ b ω) ω) 0 + max (L (σ b ω) ω) 0 + (ZS b ω - ZS a ω) +
        LS_b ω + dom_neg ω) ∂P₁ := by
    rw [← integral_sub hU_b_int hU_a_int]
    exact integral_mono_ae (hU_b_int.sub hU_a_int) hrhs_int hpt_diff
  have hU_diff_eq : ∫ ω, nwlaUnreflectedWalk p₀ T w (σ b ω + w + 1) ω ∂P₁ -
      ∫ ω, nwlaUnreflectedWalk p₀ T w (σ a ω + w + 1) ω ∂P₁ = Ihat * (y b - y a) := by
    rw [hU_b_eq, hU_a_eq]
    change nwlaMeanDrift μ p₀ p₁ T w * (y b + 1) - nwlaMeanDrift μ p₀ p₁ T w * (y a + 1) = _
    dsimp only [Ihat]; ring
  have hsplit_rhs : ∫ ω, ((b - a) + max (Z (σ b ω) ω) 0 + max (L (σ b ω) ω) 0 +
      (ZS b ω - ZS a ω) + LS_b ω + dom_neg ω) ∂P₁ =
      (b - a) + EZ + EL + ∫ ω, LS_b ω ∂P₁ + ∫ ω, dom_neg ω ∂P₁ := by
    have ha1 : Integrable (fun ω ↦ (b - a) + max (Z (σ b ω) ω) 0) P₁ :=
      (integrable_const (b - a) (μ := P₁)).add hZ_pos_int
    have ha2 : Integrable (fun ω ↦ (b - a) + max (Z (σ b ω) ω) 0 + max (L (σ b ω) ω) 0) P₁ :=
      ha1.add hL_pos_int
    have hZS_int (c : ℝ) : Integrable (ZS c) P₁ := (hZS_prop c).1
    have hZS_eq (c : ℝ) : ∫ ω, ZS c ω ∂P₁ = ((w + 1 : ℕ) : ℝ) * (densityKLDiv μ p₁ p₀).toReal :=
      (hZS_prop c).2
    have hZS_diff : Integrable (fun ω ↦ ZS b ω - ZS a ω) P₁ := (hZS_int b).sub (hZS_int a)
    have ha3 : Integrable (fun ω ↦ (b - a) + max (Z (σ b ω) ω) 0 + max (L (σ b ω) ω) 0 +
        (ZS b ω - ZS a ω)) P₁ := ha2.add hZS_diff
    have ha4 : Integrable (fun ω ↦ (b - a) + max (Z (σ b ω) ω) 0 + max (L (σ b ω) ω) 0 +
        (ZS b ω - ZS a ω) + LS_b ω) P₁ := ha3.add hLS_b_int
    rw [integral_add ha4 hdom_neg_int, integral_add ha3 hLS_b_int,
      integral_add ha2 hZS_diff, integral_add ha1 hL_pos_int,
      integral_add (integrable_const _) hZ_pos_int,
      integral_sub (hZS_int b) (hZS_int a), hZS_eq b, hZS_eq a, sub_self, add_zero]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, EZ, EL]
  have hdom_neg_exp : ∫ ω, dom_neg ω ∂P₁ ≤ R_neg := by
    dsimp only [dom_neg]
    rw [integral_add (integrable_const _) (hkl_sum_int.const_mul _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    exact hR_neg_bd
  exact (le_div_iff₀' hIhat_pos).mpr (by linarith)

/-- Step-1 expectation upper bound `Ihat * (y b + 1) ≤ b + (w + 1) * I + EL + EZ` for `1 ≤ b`. -/
theorem nwla_expected_stop_step1_le [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w) (hIhat_pos : 0 < nwlaMeanDrift μ p₀ p₁ T w)
    (hpos_w : ∀ᵐ ω ∂iidSeqMeasure μ p₁, 0 < windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω))
    (hint_Zhat : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁))
    (hZ_seq_int : ∀ n, Integrable (fun ω ↦ Real.log (p₁ (seqObs d n ω) / p₀ (seqObs d n ω)))
      (iidSeqMeasure μ p₁))
    (hL_sq_int : Integrable (fun ω ↦ (nwlaIncrement p₁ T w (w + 1) ω) ^ 2) (iidSeqMeasure μ p₁))
    {b : ℝ} (hb1 : 1 ≤ b) :
    let P₁ := iidSeqMeasure μ p₁
    let I := (densityKLDiv μ p₁ p₀).toReal
    let Ihat := nwlaMeanDrift μ p₀ p₁ T w
    let τ_u := nwlaUnreflectedStoppingTime p₀ T w b
    let σ (ω : TrajSpace d) : ℕ := (τ_u ω).untopA
    let y : ℝ := (∫⁻ ω, ENat.toENNReal (τ_u ω) ∂P₁).toReal
    let Z (n : ℕ) (ω : TrajSpace d) : ℝ := Real.log (p₁ (seqObs d n ω) / p₀ (seqObs d n ω))
    let L := nwlaIncrement p₁ T w
    let EZ : ℝ := ∫ ω, max (Z (σ ω) ω) 0 ∂P₁
    let EL : ℝ := ∫ ω, max (L (σ ω) ω) 0 ∂P₁
    (hZ_sig_int : Integrable (fun ω ↦ Z (σ ω) ω) P₁) →
    (hL_sig_int : Integrable (fun ω ↦ L (σ ω) ω) P₁) →
    Ihat * (y + 1) ≤ b + ((w + 1 : ℕ) : ℝ) * I + EL + EZ := by
  intro P₁ I Ihat τ_u σ y Z L EZ EL hZ_sig_int hL_sig_int
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  have hτ_st := isStoppingTime_nwlaUnreflectedStoppingTime hp₀.measurable hT hw b
  have hτ_int := lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀.measurable hp₁ hT hw
    hIhat_pos hint_Zhat b
  have hae_fin := hτ_st.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int
  have hZ_pos_int : Integrable (fun ω ↦ max (Z (σ ω) ω) 0) P₁ :=
    hZ_sig_int.sup (integrable_const 0)
  have hL_pos_int : Integrable (fun ω ↦ max (L (σ ω) ω) 0) P₁ :=
    hL_sig_int.sup (integrable_const 0)
  let ZS_b : TrajSpace d → ℝ := fun ω ↦ ∑ k ∈ Finset.range (w + 1), Z (σ ω + (k + 1)) ω
  let LS_b : TrajSpace d → ℝ := fun ω ↦ ∑ k ∈ Finset.range (w + 1), L (σ ω + (k + 1)) ω
  obtain ⟨hU_int, hU_wald⟩ := integral_nwlaUnreflectedWalk_add_succ_eq hp₀.measurable hp₁ hT hw
    hIhat_pos hint_Zhat b
  have hZS_prop := nwla_shifted_trueLLR_prop hp₀ hp₁ hI_fin hT hw hIhat_pos
    hint_Zhat hZ_seq_int b
  have hL_sp (k : ℕ) (hk : k ∈ Finset.range (w + 1)) :=
    integral_stopped_logRatio_shift_le_zero hp₀.measurable hp₁ hT hw hIhat_pos hint_Zhat
      hL_sq_int hpos_w b (Nat.succ_pos k) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
  have hLS_int : Integrable LS_b P₁ := integrable_finsetSum _ fun k hk ↦ (hL_sp k hk).1
  have hLS_exp : ∫ ω, LS_b ω ∂P₁ ≤ 0 := by
    rw [integral_finsetSum _ fun k hk ↦ (hL_sp k hk).1]
    exact Finset.sum_nonpos fun k hk ↦ (hL_sp k hk).2
  have hae_incr : ∀ᵐ ω ∂P₁, ∀ n, w < n → nwlaIncrement p₀ T w n ω = Z n ω + L n ω :=
    ae_all_iff.mpr fun n ↦ if hwn : w < n then (ae_nwlaIncrement_eq_add hp₀ hp₁ hI_fin hT hw
      hpos_w hwn).mono fun _ h _ ↦ h else Eventually.of_forall fun _ h ↦ absurd h hwn
  let rem : TrajSpace d → ℝ := fun ω ↦ Z (σ ω) ω + L (σ ω) ω + (ZS_b ω + LS_b ω)
  have hrem_int : Integrable rem P₁ := (hZ_sig_int.add hL_sig_int).add (hZS_prop.1.add hLS_int)
  have hU_decomp_ae : (fun ω ↦ nwlaUnreflectedWalk p₀ T w (σ ω + w + 1) ω) =ᵐ[P₁]
      fun ω ↦ nwlaUnreflectedWalk p₀ T w (σ ω - 1) ω + rem ω := by
    filter_upwards [hae_fin, hae_incr] with ω hω hinc
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
    have hσ : σ ω = m := by dsimp only [σ, τ_u]; rw [← hm]; rfl
    have hwm : w + 1 ≤ m := by
      have h := nwlaUnreflectedStoppingTime_untopA_ge hω
      change w + 1 ≤ σ ω at h; rwa [hσ] at h
    rw [hσ]; dsimp only [rem, ZS_b, LS_b]; rw [hσ]
    have hsplit : nwlaUnreflectedWalk p₀ T w (m + w + 1) ω = nwlaUnreflectedWalk p₀ T w
        (m - 1) ω + ∑ k ∈ Finset.range (w + 2), nwlaIncrement p₀ T w (m + k) ω := by
      have h1 : m + w + 1 = w + (m + 1) := by omega
      have h2 : m - 1 = w + (m - 1 - w) := by omega
      conv_lhs => rw [h1, nwlaUnreflectedWalk_add_eq_partialSumProcess, partialSumProcess_def]
      conv_rhs =>
        arg 1; rw [h2, nwlaUnreflectedWalk_add_eq_partialSumProcess, partialSumProcess_def]
      dsimp only
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : m - 1 - w ≤ m + 1),
        Finset.sum_Ico_eq_sum_range, show m + 1 - (m - 1 - w) = w + 2 by omega]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
    rw [hsplit, Finset.sum_range_succ' (fun k ↦ nwlaIncrement p₀ T w (m + k) ω), add_zero,
      hinc m (by omega), Finset.sum_congr rfl fun k _ ↦ hinc _ (by omega),
      Finset.sum_add_distrib]; ring
  have hU_prev_int : Integrable (fun ω ↦ nwlaUnreflectedWalk p₀ T w (σ ω - 1) ω) P₁ :=
    (hU_int.sub hrem_int).congr (hU_decomp_ae.mono fun _ hω ↦ by
      dsimp only [Pi.sub_apply]; linarith)
  have hU_prev_le : ∫ ω, nwlaUnreflectedWalk p₀ T w (σ ω - 1) ω ∂P₁ ≤ b := by
    rw [← show ∫ _ : TrajSpace d, b ∂P₁ = b by simp]
    refine integral_mono_ae hU_prev_int (integrable_const b) ?_
    filter_upwards [hae_fin] with ω hω
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
    have hσ : σ ω = m := by dsimp only [σ, τ_u]; rw [← hm]; rfl
    have hwm : w + 1 ≤ m := by
      have h := nwlaUnreflectedStoppingTime_untopA_ge hω
      change w + 1 ≤ σ ω at h; rwa [hσ] at h
    rw [hσ]; by_cases hmw : m - 1 ≤ w
    · rw [nwlaUnreflectedWalk_of_le p₀ T hmw]; linarith
    · have hlt : ((m - 1 : ℕ) : WithTop ℕ) < τ_u ω := by
        dsimp only [τ_u]; rw [← hm]; exact Nat.cast_lt.mpr (by omega)
      exact (not_le.mp fun hle ↦ not_le_of_gt hlt
        (sInf_le ⟨m - 1, ⟨not_le.mp hmw, hle⟩, rfl⟩)).le
  have hrem_eq : ∫ ω, rem ω ∂P₁ = (∫ ω, Z (σ ω) ω ∂P₁ + ∫ ω, L (σ ω) ω ∂P₁) +
      (∫ ω, ZS_b ω ∂P₁ + ∫ ω, LS_b ω ∂P₁) := by
    dsimp only [rem]
    rw [integral_add (f := fun ω ↦ Z (σ ω) ω + L (σ ω) ω) (g := fun ω ↦ ZS_b ω + LS_b ω)
        (hZ_sig_int.add hL_sig_int) (hZS_prop.1.add hLS_int),
      integral_add hZ_sig_int hL_sig_int, integral_add hZS_prop.1 hLS_int]
  have heq_int : Ihat * (y + 1) = ∫ ω, nwlaUnreflectedWalk p₀ T w (σ ω - 1) ω ∂P₁ +
      (∫ ω, Z (σ ω) ω ∂P₁ + ∫ ω, L (σ ω) ω ∂P₁) + (∫ ω, ZS_b ω ∂P₁ + ∫ ω, LS_b ω ∂P₁) := by
    rw [← hU_wald, integral_congr_ae hU_decomp_ae,
      integral_add (f := fun ω ↦ nwlaUnreflectedWalk p₀ T w (σ ω - 1) ω) (g := rem)
        hU_prev_int hrem_int, hrem_eq]
    ring
  have hZ_le_pos : ∫ ω, Z (σ ω) ω ∂P₁ ≤ EZ :=
    integral_mono hZ_sig_int hZ_pos_int fun ω ↦ le_max_left _ 0
  have hL_le_pos : ∫ ω, L (σ ω) ω ∂P₁ ≤ EL :=
    integral_mono hL_sig_int hL_pos_int fun ω ↦ le_max_left _ 0
  have hZS_le := hZS_prop.2.le
  linarith

/-- High-estimator and bounded-overshoot truncation pieces for `E[max (Z(τ_u)) 0]`. -/
theorem nwla_overshoot_high_low_le {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w) {M₂ M_cut : ℝ} (b : ℝ) :
    let P₁ := iidSeqMeasure μ p₁
    let τ_u := nwlaUnreflectedStoppingTime p₀ T w b
    let σ (ω : TrajSpace d) : ℕ := (τ_u ω).untopA
    let y : ℝ := (∫⁻ ω, ENat.toENNReal (τ_u ω) ∂P₁).toReal
    let K₀ : ℝ := 2 * Real.log (y + 2)
    let Z (n : ℕ) (ω : TrajSpace d) : ℝ := Real.log (p₁ (seqObs d n ω) / p₀ (seqObs d n ω))
    let L := nwlaIncrement p₁ T w
    let Z_pos (ω : TrajSpace d) : ℝ := max (Z (σ ω) ω) 0
    (hZ_m : ∀ n, Measurable (Z n)) → (hL_m : ∀ n, Measurable (L n)) →
    (hZ_pos_int : Integrable Z_pos P₁) →
    (hexp_int : Integrable (fun ω ↦ Real.exp (L (σ ω) ω)) P₁) →
    (hexp_le : ∫ ω, Real.exp (L (σ ω) ω) ∂P₁ ≤ y) →
    (hZ_sq_int : Integrable (fun ω ↦ (Z (σ ω) ω) ^ 2) P₁) →
    (hZ_sq_le : ∫ ω, (Z (σ ω) ω) ^ 2 ∂P₁ ≤ M₂ * y) →
    (hM2_nn : 0 ≤ M₂) → (hMcut_nn : 0 ≤ M_cut) →
    ∫ ω in {ω | K₀ < L (σ ω) ω}, Z_pos ω ∂P₁ ≤ (1 + M₂) / 2 ∧
    ∫ ω in {ω | L (σ ω) ω ≤ K₀ ∧ Z (σ ω) ω ≤ M_cut}, Z_pos ω ∂P₁ ≤ M_cut := by
  intro P₁ τ_u σ y K₀ Z L Z_pos hZ_m hL_m hZ_pos_int hexp_int hexp_le hZ_sq_int hZ_sq_le
    hM2_nn hMcut_nn
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  have hτ_st := isStoppingTime_nwlaUnreflectedStoppingTime hp₀ hT hw b
  have hy_nn : 0 ≤ y := ENNReal.toReal_nonneg
  refine ⟨?_, ?_⟩
  · let E_high : Set (TrajSpace d) := {ω | K₀ < L (σ ω) ω}
    have hE_m : MeasurableSet E_high :=
      measurableSet_lt measurable_const (measurable_nat_stopped hL_m hτ_st.measurable')
    have hpt : E_high.indicator Z_pos ≤
        fun ω ↦ (1 / (2 * (y + 2))) * (Real.exp (L (σ ω) ω) + (Z (σ ω) ω) ^ 2) := fun ω ↦ by
      by_cases hω : ω ∈ E_high
      · rw [Set.indicator_of_mem hω]
        have hlt : K₀ < L (σ ω) ω := hω
        have hexp_half : y + 2 ≤ Real.exp (L (σ ω) ω / 2) := by
          have : y + 2 = Real.exp (K₀ / 2) := by
            rw [show K₀ / 2 = Real.log (y + 2) by dsimp only [K₀]; ring,
              Real.exp_log (by linarith)]
          rw [this]; exact Real.exp_le_exp.mpr (by linarith)
        have hsq_e : Real.exp (L (σ ω) ω / 2) ^ 2 = Real.exp (L (σ ω) ω) := by
          rw [sq, ← Real.exp_add, add_halves]
        have hzp_sq : (Z_pos ω) ^ 2 ≤ (Z (σ ω) ω) ^ 2 := by
          dsimp only [Z_pos]; rcases le_total (Z (σ ω) ω) 0 with h | h
          · rw [max_eq_right h]; simp [sq_nonneg]
          · rw [max_eq_left h]
        have h2ab : 2 * ((y + 2) * Z_pos ω) ≤ Real.exp (L (σ ω) ω) + (Z (σ ω) ω) ^ 2 := by
          have : (y + 2) * Z_pos ω ≤ Real.exp (L (σ ω) ω / 2) * Z_pos ω :=
            mul_le_mul_of_nonneg_right hexp_half (le_max_right _ _)
          linarith [two_mul_le_add_sq (Real.exp (L (σ ω) ω / 2)) (Z_pos ω), hsq_e, hzp_sq]
        dsimp only; rw [one_div_mul_eq_div, le_div_iff₀ (by linarith : 0 < 2 * (y + 2))]
        linarith
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (by positivity) (add_nonneg (Real.exp_nonneg _) (sq_nonneg _))
    have hdom_int : Integrable (fun ω ↦ (1 / (2 * (y + 2))) *
        (Real.exp (L (σ ω) ω) + (Z (σ ω) ω) ^ 2)) P₁ :=
      (hexp_int.add hZ_sq_int).const_mul _
    rw [← integral_indicator hE_m]
    calc ∫ ω, E_high.indicator Z_pos ω ∂P₁
        ≤ ∫ ω, (1 / (2 * (y + 2))) * (Real.exp (L (σ ω) ω) + (Z (σ ω) ω) ^ 2) ∂P₁ :=
          integral_mono (hZ_pos_int.indicator hE_m) hdom_int hpt
      _ = (1 / (2 * (y + 2))) * (∫ ω, Real.exp (L (σ ω) ω) ∂P₁ +
            ∫ ω, (Z (σ ω) ω) ^ 2 ∂P₁) := by
          rw [integral_const_mul, integral_add hexp_int hZ_sq_int]
      _ ≤ (1 / (2 * (y + 2))) * (y + M₂ * y) :=
          mul_le_mul_of_nonneg_left (add_le_add hexp_le hZ_sq_le) (by positivity)
      _ ≤ (1 + M₂) / 2 := by
          have hy2_pos : 0 < y + 2 := by linarith
          have hfrac : y / (y + 2) ≤ 1 := (div_le_one hy2_pos).mpr (by linarith)
          have heq : (1 / (2 * (y + 2))) * (y + M₂ * y) = (1 + M₂) / 2 * (y / (y + 2)) := by
            field_simp [hy2_pos.ne']
          rw [heq]; exact mul_le_of_le_one_right (by positivity) hfrac
  · let E_low : Set (TrajSpace d) := {ω | L (σ ω) ω ≤ K₀ ∧ Z (σ ω) ω ≤ M_cut}
    have hE_m : MeasurableSet E_low := (measurableSet_le (measurable_nat_stopped hL_m
      hτ_st.measurable') measurable_const).inter (measurableSet_le (measurable_nat_stopped
      hZ_m hτ_st.measurable') measurable_const)
    rw [← integral_indicator hE_m]
    refine (integral_mono (hZ_pos_int.indicator hE_m) (integrable_const M_cut) fun ω ↦ ?_).trans_eq
      (by simp [probReal_univ])
    by_cases hω : ω ∈ E_low
    · rw [Set.indicator_of_mem hω]; exact max_le hω.2 hMcut_nn
    · rw [Set.indicator_of_notMem hω]; exact hMcut_nn

end Papers.arxiv_2311_15128

end
