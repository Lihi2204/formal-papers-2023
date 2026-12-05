module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, Kaushik
   Srinivasan, and James C. McWilliams, "The High-Frequency and Rare Events Barriers to Neural
   Closures of Atmospheric Dynamics", arXiv:2305.04331 (v3), https://arxiv.org/abs/2305.04331.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Papers.arxiv_2305_04331.BalanceManifold
public import Papers.arxiv_2305_04331.LobeTransitions
public import Papers.arxiv_2305_04331.NeuralParameterization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Moving-Average Filtering, High-Frequency Residuals, Neural Closure Flows, and Analytical Barriers

This module synthesizes the moving-average low-pass preprocessing, the high-frequency (HF)
offline residual diagnostics, the two-stage slow and single-stage vanilla neural closure
differential equations, and the analytical mechanisms behind offline-to-online sampling
sensitivity, filtered-input quadratic distortion, and attractor symmetry breaking for the
nine-dimensional Lorenz 1980 (L80) primitive-equation model studied in Chekroun, Liu, Srinivasan,
and McWilliams (`arXiv:2305.04331v3`).

## Main declarations

- **Moving-average low-pass filter and gravity-wave harmonic cancellation**:
  `Papers.arxiv_2305_04331.hlfRossbyFreq`, `Papers.arxiv_2305_04331.hlfGravityWaveFreq`,
  `Papers.arxiv_2305_04331.hlfGravityWavePeriod`, `Papers.arxiv_2305_04331.movingAverageScalar`,
  `Papers.arxiv_2305_04331.movingAverageVec`,
  `Papers.arxiv_2305_04331.movingAverageScalar_eq_periodAverage`,
  `Papers.arxiv_2305_04331.movingAverageVec_lobeInvolution`,
  `Papers.arxiv_2305_04331.movingAverageScalar_add_periodic_eq`,
  `Papers.arxiv_2305_04331.movingAverageVec_add_periodic_eq`,
  `Papers.arxiv_2305_04331.harmonicWave`,
  `Papers.arxiv_2305_04331.movingAverageScalar_add_harmonicWave_eq`.
- **High-frequency residual diagnostics**:
  `Papers.arxiv_2305_04331.hfResidualVec`, `Papers.arxiv_2305_04331.hfResidual`,
  `Papers.arxiv_2305_04331.hfResidualVec_slow_fast_decomp`,
  `Papers.arxiv_2305_04331.abs_sampleMean_hfResidual_sub_le_sqrt_stageTwoXLoss`,
  `Papers.arxiv_2305_04331.abs_sampleMean_hfResidual_le_sqrt_stageTwoXLoss_of_mean_eq`.
- **Slow and vanilla neural closure ODEs and flow well-posedness**:
  `Papers.arxiv_2305_04331.slowNeuralParam`, `Papers.arxiv_2305_04331.slowNeuralClosureRhs`,
  `Papers.arxiv_2305_04331.slowNeuralClosureVec`,
  `Papers.arxiv_2305_04331.IsSlowNeuralClosureSolution`,
  `Papers.arxiv_2305_04331.vanillaNeuralClosureRhs`,
  `Papers.arxiv_2305_04331.vanillaNeuralClosureVec`,
  `Papers.arxiv_2305_04331.IsVanillaNeuralClosureSolution`,
  `Papers.arxiv_2305_04331.contDiff_slowNeuralClosureVec`,
  `Papers.arxiv_2305_04331.contDiff_vanillaNeuralClosureVec`,
  `Papers.arxiv_2305_04331.exists_maximal_slowNeuralClosure`,
  `Papers.arxiv_2305_04331.exists_maximal_vanillaNeuralClosure`,
  `Papers.arxiv_2305_04331.eqOn_Ici_of_isSlowNeuralClosureSolution`,
  `Papers.arxiv_2305_04331.eqOn_Ici_of_isVanillaNeuralClosureSolution`.
- **Analytical closure barriers and intended-domain synthesis**:
  `Papers.arxiv_2305_04331.exists_equal_offline_loss_distinct_closureVecField`,
  `Papers.arxiv_2305_04331.yOsc`, `Papers.arxiv_2305_04331.movingAverageVec_yOsc_eq_zero`,
  `Papers.arxiv_2305_04331.movingAverageVec_beHeightMap_yOsc_zero`,
  `Papers.arxiv_2305_04331.beHeightMap_filtered_vs_unfiltered_commutator`,
  `Papers.arxiv_2305_04331.origin_modes_eq_zero_of_closureVecField_lobeInvolution`,
  `Papers.arxiv_2305_04331.asymVanillaSettingIMLP`,
  `Papers.arxiv_2305_04331.equivariantVanillaSettingIMLP`,
  `Papers.arxiv_2305_04331.vanillaNeuralClosureVec_asymVanillaSettingIMLP_breaks_lobeInvolution`,
  `Papers.arxiv_2305_04331.vanillaNeuralClosureVec_equivariantVanillaSettingIMLP_lobeInvolution`,
  `Papers.arxiv_2305_04331.joint_intended_domain_l80_closure_benchmark`.

## Source correspondence

From `L80_arXiv_v3.tex` (`arXiv:2305.04331v3`):

- Section II (`\label{Sec_sensitivity}`) and Appendix A (`\label{Sect_Appendix_HLF}`):
  `hlfRossbyFreq`, `hlfGravityWaveFreq`, `hlfGravityWavePeriod`, `movingAverageScalar`,
  `movingAverageVec`, `movingAverageScalar_eq_periodAverage`,
  `movingAverageScalar_add_periodic_eq`, `movingAverageVec_add_periodic_eq`, `harmonicWave`,
  `movingAverageScalar_add_harmonicWave_eq`.
- Section II, Eq. (5) (`\label{Eq_residual_err}`): `hfResidualVec`, `hfResidual`,
  `hfResidualVec_slow_fast_decomp`, `abs_sampleMean_hfResidual_sub_le_sqrt_stageTwoXLoss`,
  `abs_sampleMean_hfResidual_le_sqrt_stageTwoXLoss_of_mean_eq`.
- Section II, Eq. (6) (`\label{Eq_low-passNN}`) and Section IV (`\label{Sec_highfreq}`):
  `slowNeuralParam`, `slowNeuralClosureRhs`, `slowNeuralClosureRhs_apply`,
  `slowNeuralClosureVec`, `IsSlowNeuralClosureSolution`, `vanillaNeuralClosureRhs`,
  `vanillaNeuralClosureVec`, `IsVanillaNeuralClosureSolution`, `contDiff_slowNeuralClosureVec`,
  `contDiff_vanillaNeuralClosureVec`, `exists_maximal_slowNeuralClosure`,
  `exists_maximal_vanillaNeuralClosure`, `eqOn_Ici_of_isSlowNeuralClosureSolution`,
  `eqOn_Ici_of_isVanillaNeuralClosureSolution`.
- Section II (Figs. 2–3 / `\label{Fig_y3_timeseries}`, `\label{Fig_BE_vs_slowNN_closures}`),
  Section III (`\label{Sec_slow_erg}`), and Section IV (Fig. 7 / `\label{Fig_timeseries}`):
  `exists_equal_offline_loss_distinct_closureVecField`, `yOsc`,
  `beHeightMap_filtered_vs_unfiltered_commutator`,
  `origin_modes_eq_zero_of_closureVecField_lobeInvolution`, `asymVanillaSettingIMLP`,
  `equivariantVanillaSettingIMLP`,
  `vanillaNeuralClosureVec_asymVanillaSettingIMLP_breaks_lobeInvolution`,
  `vanillaNeuralClosureVec_equivariantVanillaSettingIMLP_lobeInvolution`,
  `joint_intended_domain_l80_closure_benchmark`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology

namespace Papers.arxiv_2305_04331

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-! ### 1. Moving-Average Low-Pass Filter and Gravity-Wave Harmonic Cancellation -/

section MovingAverageFilter

/-- Dominant Rossby-wave frequency `f_Ro = 0.31 day⁻¹` in the HLF regime of the L80 system. -/
noncomputable def hlfRossbyFreq : ℝ := 31 / 100

lemma hlfRossbyFreq_def : hlfRossbyFreq = 31 / 100 := rfl

/-- `hlfRossbyFreq` is strictly positive. -/
theorem hlfRossbyFreq_pos : 0 < hlfRossbyFreq := by
  rw [hlfRossbyFreq_def]; norm_num

/-- Dominant inertia-gravity wave (IGW) frequency `f_GW = 3.76 day⁻¹` in the HLF regime. -/
noncomputable def hlfGravityWaveFreq : ℝ := 376 / 100

lemma hlfGravityWaveFreq_def : hlfGravityWaveFreq = 376 / 100 := rfl

/-- `hlfGravityWaveFreq` is strictly positive. -/
theorem hlfGravityWaveFreq_pos : 0 < hlfGravityWaveFreq := by
  rw [hlfGravityWaveFreq_def]; norm_num

/-- Scale separation `f_Ro < f_GW` between Rossby and inertia-gravity wave frequencies in the HLF
regime. -/
theorem hlfRossbyFreq_lt_hlfGravityWaveFreq : hlfRossbyFreq < hlfGravityWaveFreq := by
  rw [hlfRossbyFreq_def, hlfGravityWaveFreq_def]; norm_num

/-- Dominant inertia-gravity wave period `T_GW = f_GW⁻¹` used as the moving-average window size. -/
noncomputable def hlfGravityWavePeriod : ℝ := hlfGravityWaveFreq⁻¹

lemma hlfGravityWavePeriod_def : hlfGravityWavePeriod = hlfGravityWaveFreq⁻¹ := rfl

/-- `hlfGravityWavePeriod` is strictly positive. -/
theorem hlfGravityWavePeriod_pos : 0 < hlfGravityWavePeriod := by
  rw [hlfGravityWavePeriod_def]
  exact inv_pos.mpr hlfGravityWaveFreq_pos

/-- Centered moving-average low-pass filter `T⁻¹ ∫_{t - T/2}^{t + T/2} g(s) ds` of window `T` on a
scalar time series `g : ℝ → ℝ`. -/
noncomputable def movingAverageScalar (T : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  T⁻¹ * ∫ s in (t - T / 2)..(t + T / 2), g s

lemma movingAverageScalar_def (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    movingAverageScalar T g t = T⁻¹ * ∫ s in (t - T / 2)..(t + T / 2), g s := rfl

/-- Coordinatewise centered moving-average low-pass filter of window `T` on three-mode signals
`u : ℝ → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def movingAverageVec (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ movingAverageScalar T (fun s ↦ u s i) t

lemma movingAverageVec_def (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    movingAverageVec T u t = WithLp.toLp 2 fun i ↦ movingAverageScalar T (fun s ↦ u s i) t := rfl

@[simp, grind =]
lemma movingAverageVec_apply (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    movingAverageVec T u t i = movingAverageScalar T (fun s ↦ u s i) t := rfl

/-- Exact bridge between centered `movingAverageScalar` and `Dynamics.periodAverage`. -/
theorem movingAverageScalar_eq_periodAverage (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    movingAverageScalar T g t = Dynamics.periodAverage T (fun s ↦ g (t - T / 2 + s)) := by
  rw [movingAverageScalar_def, Dynamics.periodAverage_def,
    intervalIntegral.integral_comp_add_left g (t - T / 2)]
  have h0 : t - T / 2 + 0 = t - T / 2 := by ring
  have h1 : t - T / 2 + T = t + T / 2 := by ring
  rw [h0, h1]

/-- For any nonzero window `T ≠ 0`, `movingAverageScalar T` preserves constant scalar signals. -/
@[simp]
theorem movingAverageScalar_const {T : ℝ} (hT : T ≠ 0) (c t : ℝ) :
    movingAverageScalar T (fun _ ↦ c) t = c := by
  rw [movingAverageScalar_eq_periodAverage, Dynamics.periodAverage_const hT]

/-- For any nonzero window `T ≠ 0`, `movingAverageVec T` preserves constant three-mode vectors. -/
@[simp]
theorem movingAverageVec_const {T : ℝ} (hT : T ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    movingAverageVec T (fun _ ↦ v) t = v := by
  ext i; simp [movingAverageScalar_const hT]

@[simp]
theorem movingAverageScalar_zero (T t : ℝ) :
    movingAverageScalar T (fun _ ↦ 0) t = 0 := by
  rw [movingAverageScalar_eq_periodAverage, Dynamics.periodAverage_zero]

@[simp]
theorem movingAverageVec_zero (T t : ℝ) :
    movingAverageVec T (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3))) t = 0 := by
  ext i; simp

/-- Homogeneity of `movingAverageScalar` under scalar multiplication. -/
@[simp]
theorem movingAverageScalar_smul (T c : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    movingAverageScalar T (fun s ↦ c * g s) t = c * movingAverageScalar T g t := by
  rw [movingAverageScalar_eq_periodAverage, movingAverageScalar_eq_periodAverage,
    Dynamics.periodAverage_smul]

@[simp]
theorem movingAverageScalar_neg (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    movingAverageScalar T (fun s ↦ -g s) t = -movingAverageScalar T g t := by
  simpa using movingAverageScalar_smul T (-1) g t

/-- Additivity of `movingAverageScalar` on signals interval-integrable over `[t - T/2, t + T/2]`. -/
theorem movingAverageScalar_add {T t : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (t - T / 2) (t + T / 2))
    (hg : IntervalIntegrable g volume (t - T / 2) (t + T / 2)) :
    movingAverageScalar T (fun s ↦ f s + g s) t =
      movingAverageScalar T f t + movingAverageScalar T g t := by
  rw [movingAverageScalar_def, movingAverageScalar_def, movingAverageScalar_def,
    intervalIntegral.integral_add hf hg, mul_add]

/-- Additivity of `movingAverageVec` on three-mode signals coordinatewise interval-integrable over
`[t - T/2, t + T/2]`. -/
theorem movingAverageVec_add {T t : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ i, IntervalIntegrable (fun s ↦ u s i) volume (t - T / 2) (t + T / 2))
    (hv : ∀ i, IntervalIntegrable (fun s ↦ v s i) volume (t - T / 2) (t + T / 2)) :
    movingAverageVec T (fun s ↦ u s + v s) t =
      movingAverageVec T u t + movingAverageVec T v t := by
  ext i
  exact movingAverageScalar_add (hu i) (hv i)

/-- Coordinatewise moving-average filtering commutes with the two-lobe involution
`lobeInvolution`. -/
theorem movingAverageVec_lobeInvolution (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    movingAverageVec T (fun s ↦ lobeInvolution (u s)) t =
      lobeInvolution (movingAverageVec T u t) := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [movingAverageVec_apply, lobeInvolution_apply_zero]
  · simp only [movingAverageVec_apply, lobeInvolution_apply_one, movingAverageScalar_neg]
  · simp only [movingAverageVec_apply, lobeInvolution_apply_two, movingAverageScalar_neg]

/-- For any `T`-periodic scalar signal `g`, its centered moving average `movingAverageScalar T g t`
is independent of `t` and equals `Dynamics.periodAverage T g`. -/
theorem movingAverageScalar_periodic_eq_periodAverage {T : ℝ} {g : ℝ → ℝ} (t : ℝ)
    (hg : Function.Periodic g T) :
    movingAverageScalar T g t = Dynamics.periodAverage T g := by
  rw [movingAverageScalar_eq_periodAverage, hg.periodAverage_add_left (t - T / 2)]

/-- Exact scalar cancellation of zero-mean `T`-periodic fast fluctuations: if `g` is continuous,
`T`-periodic, and has `Dynamics.periodAverage T g = 0`, then adding `g` to any interval-integrable
slow signal `f` leaves `movingAverageScalar T` unchanged. -/
theorem movingAverageScalar_add_periodic_eq {T t : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (t - T / 2) (t + T / 2))
    (hg_per : Function.Periodic g T) (hg_cont : Continuous g)
    (hg_mean : Dynamics.periodAverage T g = 0) :
    movingAverageScalar T (fun s ↦ f s + g s) t = movingAverageScalar T f t := by
  rw [movingAverageScalar_add hf (hg_cont.intervalIntegrable _ _),
    movingAverageScalar_periodic_eq_periodAverage t hg_per, hg_mean, add_zero]

/-- Exact three-mode vector cancellation of continuous, `T`-periodic, zero-period-mean fast
oscillations under `movingAverageVec T`. -/
theorem movingAverageVec_add_periodic_eq {T t : ℝ} {u w : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ i, IntervalIntegrable (fun s ↦ u s i) volume (t - T / 2) (t + T / 2))
    (hw_per : ∀ i, Function.Periodic (fun s ↦ w s i) T)
    (hw_cont : ∀ i, Continuous (fun s ↦ w s i))
    (hw_mean : ∀ i, Dynamics.periodAverage T (fun s ↦ w s i) = 0) :
    movingAverageVec T (fun s ↦ u s + w s) t = movingAverageVec T u t := by
  ext i
  exact movingAverageScalar_add_periodic_eq (hu i) (hw_per i) (hw_cont i) (hw_mean i)

/-- Harmonic fast wave `A cos(2π k s / T) + B sin(2π k s / T)` at integer multiple `k` of the
fundamental frequency `T⁻¹`. -/
noncomputable def harmonicWave (T : ℝ) (k : ℕ) (A B s : ℝ) : ℝ :=
  A * Real.cos (2 * Real.pi * (k : ℝ) * s / T) +
    B * Real.sin (2 * Real.pi * (k : ℝ) * s / T)

lemma harmonicWave_def (T : ℝ) (k : ℕ) (A B s : ℝ) :
    harmonicWave T k A B s =
      A * Real.cos (2 * Real.pi * (k : ℝ) * s / T) +
        B * Real.sin (2 * Real.pi * (k : ℝ) * s / T) := rfl

/-- Continuity of `harmonicWave T k A B`. -/
theorem continuous_harmonicWave (T : ℝ) (k : ℕ) (A B : ℝ) :
    Continuous (harmonicWave T k A B) :=
  (continuous_const.mul
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const T))).add
    (continuous_const.mul
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const T)))

/-- For any nonzero period `T ≠ 0` and `k : ℕ`, `harmonicWave T k A B` is `T`-periodic. -/
theorem periodic_harmonicWave {T : ℝ} (k : ℕ) (A B : ℝ) (hT : T ≠ 0) :
    Function.Periodic (harmonicWave T k A B) T := by
  intro s
  have harg : 2 * Real.pi * (k : ℝ) * (s + T) / T =
      2 * Real.pi * (k : ℝ) * s / T + k * (2 * Real.pi) := by
    field_simp [hT]
  rw [harmonicWave_def, harmonicWave_def, harg,
    (Real.cos_periodic.nat_mul k) _, (Real.sin_periodic.nat_mul k) _]

/-- Every positive harmonic (`1 ≤ k`, `0 < T`) has exact period average `0` over `[0, T]`. -/
theorem periodAverage_harmonicWave_eq_zero {T : ℝ} {k : ℕ} (A B : ℝ)
    (hT : 0 < T) (hk : 1 ≤ k) :
    Dynamics.periodAverage T (harmonicWave T k A B) = 0 := by
  let angFreq : ℝ := 2 * Real.pi * (k : ℝ) / T
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfreq : 0 < angFreq := div_pos (mul_pos Real.two_pi_pos hk_pos) hT
  have hfreqT : angFreq * T = k * (2 * Real.pi) := by
    dsimp [angFreq]
    rw [div_mul_cancel₀ _ hT.ne']
    ring
  have hcos : ∫ s in (0 : ℝ)..T, Real.cos (2 * Real.pi * (k : ℝ) * s / T) = 0 := by
    have hrew : (fun s : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * s / T)) =
        fun s ↦ Real.cos (angFreq * s) := by
      funext s; congr 1; dsimp [angFreq]; ring
    rw [hrew, intervalIntegral.integral_comp_mul_left Real.cos hfreq.ne', mul_zero, hfreqT,
      integral_cos, (Real.sin_periodic.nat_mul k).eq, sub_self, smul_zero]
  have hsin : ∫ s in (0 : ℝ)..T, Real.sin (2 * Real.pi * (k : ℝ) * s / T) = 0 := by
    have hrew : (fun s : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * s / T)) =
        fun s ↦ Real.sin (angFreq * s) := by
      funext s; congr 1; dsimp [angFreq]; ring
    rw [hrew, intervalIntegral.integral_comp_mul_left Real.sin hfreq.ne', mul_zero, hfreqT,
      integral_sin, (Real.cos_periodic.nat_mul k).eq, sub_self, smul_zero]
  have hc_int : IntervalIntegrable
      (fun s ↦ A * Real.cos (2 * Real.pi * (k : ℝ) * s / T)) volume 0 T :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const T))).intervalIntegrable 0 T
  have hs_int : IntervalIntegrable
      (fun s ↦ B * Real.sin (2 * Real.pi * (k : ℝ) * s / T)) volume 0 T :=
    (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).div_const T))).intervalIntegrable 0 T
  rw [Dynamics.periodAverage_def]
  simp_rw [harmonicWave_def]
  rw [intervalIntegral.integral_add hc_int hs_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hcos, hsin, mul_zero, mul_zero, add_zero, mul_zero]

/-- Moving-average low-pass filter of window `T > 0` annihilates every positive harmonic wave
(`1 ≤ k`) and leaves any interval-integrable slow component `f` invariant. -/
theorem movingAverageScalar_add_harmonicWave_eq {T t : ℝ} {k : ℕ} (A B : ℝ) {f : ℝ → ℝ}
    (hT : 0 < T) (hk : 1 ≤ k) (hf : IntervalIntegrable f volume (t - T / 2) (t + T / 2)) :
    movingAverageScalar T (fun s ↦ f s + harmonicWave T k A B s) t =
      movingAverageScalar T f t :=
  movingAverageScalar_add_periodic_eq hf (periodic_harmonicWave k A B hT.ne')
    (continuous_harmonicWave T k A B) (periodAverage_harmonicWave_eq_zero A B hT hk)

/-- Specialization to `f = 0`: `movingAverageScalar T (harmonicWave T k A B) t = 0` for `0 < T`
and `1 ≤ k`. -/
@[simp]
theorem movingAverageScalar_harmonicWave_eq_zero {T : ℝ} {k : ℕ} (A B t : ℝ)
    (hT : 0 < T) (hk : 1 ≤ k) :
    movingAverageScalar T (harmonicWave T k A B) t = 0 := by
  rw [movingAverageScalar_periodic_eq_periodAverage t (periodic_harmonicWave k A B hT.ne'),
    periodAverage_harmonicWave_eq_zero A B hT hk]

end MovingAverageFilter

/-! ### 2. High-Frequency (HF) Residual Diagnostics -/

section HighFrequencyResidual

/-- Three-mode high-frequency residual `E_NN(t) = x(t) - X(y(t), Z(y(t)))` evaluated on unfiltered
trajectories `x` and `y`. -/
noncomputable def hfResidualVec
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x y : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  x t - X (y t) (Z (y t))

lemma hfResidualVec_def
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x y : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    hfResidualVec Z X x y t = x t - X (y t) (Z (y t)) := rfl

/-- Scalar `j`-th modal component `E_NN^j(t) = x_j(t) - X^j(y(t), Z(y(t)))` of the high-frequency
residual. -/
noncomputable def hfResidual
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x y : ℝ → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (t : ℝ) : ℝ :=
  hfResidualVec Z X x y t j

lemma hfResidual_def
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x y : ℝ → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (t : ℝ) :
    hfResidual Z X x y j t = hfResidualVec Z X x y t j := rfl

@[simp, grind =]
lemma hfResidual_apply
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x y : ℝ → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (t : ℝ) :
    hfResidual Z X x y j t = x t j - X (y t) (Z (y t)) j := rfl

/-- Slow-fast decomposition of the high-frequency residual into the fast fluctuation
`x(t) - xSlow(t)` plus the slow parameterization error `xSlow(t) - X(y(t), Z(y(t)))`. -/
theorem hfResidualVec_slow_fast_decomp
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x xSlow y : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    hfResidualVec Z X x y t = (x t - xSlow t) + (xSlow t - X (y t) (Z (y t))) := by
  rw [hfResidualVec_def]
  abel

/-- Discrete Cauchy–Schwarz sample-mean bound: on any nonempty finite sample set `s : Finset ι`,
the difference between the empirical mean of `hfResidual` and the empirical mean of the fast
fluctuation `x(t_m) - xFiltered_m` is bounded by `√(stageTwoXLoss / |s|)`. -/
theorem abs_sampleMean_hfResidual_sub_le_sqrt_stageTwoXLoss {ι : Type*} {s : Finset ι}
    (tSample : ι → ℝ) (xFiltered : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x y : ℝ → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (hs : s.Nonempty) :
    |(s.card : ℝ)⁻¹ * (∑ m ∈ s, hfResidual Z X x y j (tSample m)) -
        (s.card : ℝ)⁻¹ * (∑ m ∈ s, (x (tSample m) j - xFiltered m j))| ≤
      Real.sqrt (stageTwoXLoss s xFiltered (fun m ↦ y (tSample m)) Z X / s.card) := by
  let r : ι → ℝ := fun m ↦ xFiltered m j - X (y (tSample m)) (Z (y (tSample m))) j
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hdiff : (s.card : ℝ)⁻¹ * (∑ m ∈ s, hfResidual Z X x y j (tSample m)) -
      (s.card : ℝ)⁻¹ * (∑ m ∈ s, (x (tSample m) j - xFiltered m j)) =
      (s.card : ℝ)⁻¹ * ∑ m ∈ s, r m := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hfResidual_apply]
    dsimp [r]
    ring
  rw [hdiff, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : ι ↦ (1 : ℝ)) r
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hle_loss : ∑ m ∈ s, r m ^ 2 ≤ stageTwoXLoss s xFiltered (fun m ↦ y (tSample m)) Z X := by
    rw [stageTwoXLoss_def]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum
      (f := fun i : Fin 3 ↦ (xFiltered m - X (y (tSample m)) (Z (y (tSample m)))) i ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  rw [mul_pow, inv_pow, ← div_eq_inv_mul]
  rw [div_le_div_iff₀ (sq_pos_of_pos hcard_pos) hcard_pos]
  calc
    (∑ m ∈ s, r m) ^ 2 * s.card
        ≤ (s.card * ∑ m ∈ s, r m ^ 2) * s.card :=
          mul_le_mul_of_nonneg_right hcs hcard_pos.le
    _ = (∑ m ∈ s, r m ^ 2) * (s.card : ℝ) ^ 2 := by ring
    _ ≤ stageTwoXLoss s xFiltered (fun m ↦ y (tSample m)) Z X * (s.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hle_loss (sq_nonneg _)

/-- When the filtered target preserves the discrete sample mean of `x_j` on `s`, the empirical
mean of the high-frequency residual `E_NN^j` is bounded in magnitude by
`√(stageTwoXLoss / |s|)`. -/
theorem abs_sampleMean_hfResidual_le_sqrt_stageTwoXLoss_of_mean_eq {ι : Type*} {s : Finset ι}
    (tSample : ι → ℝ) (xFiltered : ι → EuclideanSpace ℝ (Fin 3))
    (Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x y : ℝ → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (hs : s.Nonempty)
    (hmean : ∑ m ∈ s, xFiltered m j = ∑ m ∈ s, x (tSample m) j) :
    |(s.card : ℝ)⁻¹ * ∑ m ∈ s, hfResidual Z X x y j (tSample m)| ≤
      Real.sqrt (stageTwoXLoss s xFiltered (fun m ↦ y (tSample m)) Z X / s.card) := by
  have hzero : ∑ m ∈ s, (x (tSample m) j - xFiltered m j) = 0 := by
    rw [Finset.sum_sub_distrib, hmean, sub_self]
  simpa [hzero] using
    abs_sampleMean_hfResidual_sub_le_sqrt_stageTwoXLoss tSample xFiltered Z X x y j hs

end HighFrequencyResidual

/-! ### 3. Two-Stage Slow and Single-Stage Vanilla Neural Closure ODEs -/

section NeuralClosureODEs

/-- Two-stage slow neural parameterization `y ↦ X(y, Z(y))` composing a slow `Z` network
(`NormalizedMLP 3 wZ LZ 3`) with a conditioned `X` network (`NormalizedMLP 6 wX LX 3`). -/
noncomputable def slowNeuralParam {wZ LZ wX LX : ℕ}
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  evalConditionedMLP Mx y (Mz.evalEuclid y)

lemma slowNeuralParam_def {wZ LZ wX LX : ℕ}
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3)
    (y : EuclideanSpace ℝ (Fin 3)) :
    slowNeuralParam Mz Mx y = evalConditionedMLP Mx y (Mz.evalEuclid y) := rfl

@[simp, grind =]
lemma slowNeuralParam_apply {wZ LZ wX LX : ℕ}
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3)
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    slowNeuralParam Mz Mx y i = evalConditionedMLP Mx y (Mz.evalEuclid y) i := rfl

/-- Unweighted right-hand side of the two-stage slow neural closure ODE. -/
noncomputable def slowNeuralClosureRhs {wZ LZ wX LX : ℕ} (p : L80Params)
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  closureRhs p (slowNeuralParam Mz Mx)

lemma slowNeuralClosureRhs_def {wZ LZ wX LX : ℕ} (p : L80Params)
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3) :
    slowNeuralClosureRhs p Mz Mx = closureRhs p (slowNeuralParam Mz Mx) := rfl

/-- Explicit modal coordinate expansion of `slowNeuralClosureRhs p Mz Mx y i`. -/
@[simp, grind =]
theorem slowNeuralClosureRhs_apply {wZ LZ wX LX : ℕ} (p : L80Params)
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3)
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    slowNeuralClosureRhs p Mz Mx y i =
      -p.a (prevMode i) * p.b (prevMode i) *
          evalConditionedMLP Mx y (Mz.evalEuclid y) (nextMode i) * y (prevMode i) -
        p.a (nextMode i) * p.b (nextMode i) *
          y (nextMode i) * evalConditionedMLP Mx y (Mz.evalEuclid y) (prevMode i) +
        p.c * (p.a (prevMode i) - p.a (nextMode i)) * y (nextMode i) * y (prevMode i) -
        p.a i * evalConditionedMLP Mx y (Mz.evalEuclid y) i -
        p.nu0 * (p.a i) ^ 2 * y i := by
  rw [slowNeuralClosureRhs_def, closureRhs_apply]
  rfl

/-- Wavenumber-divided autonomous vector field of the two-stage slow neural closure on `ℝ³`. -/
noncomputable def slowNeuralClosureVec {wZ LZ wX LX : ℕ} (p : L80Params)
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  closureVecField p (slowNeuralParam Mz Mx)

lemma slowNeuralClosureVec_def {wZ LZ wX LX : ℕ} (p : L80Params)
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3) :
    slowNeuralClosureVec p Mz Mx = closureVecField p (slowNeuralParam Mz Mx) := rfl

@[simp, grind =]
lemma slowNeuralClosureVec_apply {wZ LZ wX LX : ℕ} (p : L80Params)
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3)
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    slowNeuralClosureVec p Mz Mx y i = (p.a i)⁻¹ * slowNeuralClosureRhs p Mz Mx y i := by
  rw [slowNeuralClosureVec_def, slowNeuralClosureRhs_def, closureVecField_apply]

/-- Solution predicate for the unweighted two-stage slow neural closure ODE
`aᵢ dyᵢ/dt = slowNeuralClosureRhsᵢ(y)`. -/
def IsSlowNeuralClosureSolution {wZ LZ wX LX : ℕ} (p : L80Params)
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3)
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsClosureSolution p (slowNeuralParam Mz Mx) y

lemma isSlowNeuralClosureSolution_def {wZ LZ wX LX : ℕ} (p : L80Params)
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3)
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsSlowNeuralClosureSolution p Mz Mx y = IsClosureSolution p (slowNeuralParam Mz Mx) y := rfl

@[simp, grind =]
lemma isSlowNeuralClosureSolution_iff {wZ LZ wX LX : ℕ} (p : L80Params)
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3)
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsSlowNeuralClosureSolution p Mz Mx y ↔
      Differentiable ℝ y ∧
        ∀ t i, p.a i * deriv (fun s ↦ y s i) t = slowNeuralClosureRhs p Mz Mx (y t) i :=
  isClosureSolution_iff p (slowNeuralParam Mz Mx) y

/-- Unweighted right-hand side of the single-stage vanilla neural closure ODE. -/
noncomputable def vanillaNeuralClosureRhs {wV LV : ℕ} (p : L80Params)
    (Mv : NormalizedMLP 3 wV LV 3) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  closureRhs p Mv.evalEuclid

lemma vanillaNeuralClosureRhs_def {wV LV : ℕ} (p : L80Params)
    (Mv : NormalizedMLP 3 wV LV 3) :
    vanillaNeuralClosureRhs p Mv = closureRhs p Mv.evalEuclid := rfl

/-- Explicit modal coordinate expansion of `vanillaNeuralClosureRhs p Mv y i`. -/
@[simp, grind =]
theorem vanillaNeuralClosureRhs_apply {wV LV : ℕ} (p : L80Params)
    (Mv : NormalizedMLP 3 wV LV 3) (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    vanillaNeuralClosureRhs p Mv y i =
      -p.a (prevMode i) * p.b (prevMode i) * Mv.evalEuclid y (nextMode i) * y (prevMode i) -
        p.a (nextMode i) * p.b (nextMode i) * y (nextMode i) * Mv.evalEuclid y (prevMode i) +
        p.c * (p.a (prevMode i) - p.a (nextMode i)) * y (nextMode i) * y (prevMode i) -
        p.a i * Mv.evalEuclid y i -
        p.nu0 * (p.a i) ^ 2 * y i := by
  rw [vanillaNeuralClosureRhs_def, closureRhs_apply]

/-- Wavenumber-divided autonomous vector field of the single-stage vanilla neural closure on
`ℝ³`. -/
noncomputable def vanillaNeuralClosureVec {wV LV : ℕ} (p : L80Params)
    (Mv : NormalizedMLP 3 wV LV 3) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  closureVecField p Mv.evalEuclid

lemma vanillaNeuralClosureVec_def {wV LV : ℕ} (p : L80Params)
    (Mv : NormalizedMLP 3 wV LV 3) :
    vanillaNeuralClosureVec p Mv = closureVecField p Mv.evalEuclid := rfl

@[simp, grind =]
lemma vanillaNeuralClosureVec_apply {wV LV : ℕ} (p : L80Params)
    (Mv : NormalizedMLP 3 wV LV 3) (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    vanillaNeuralClosureVec p Mv y i = (p.a i)⁻¹ * vanillaNeuralClosureRhs p Mv y i := by
  rw [vanillaNeuralClosureVec_def, vanillaNeuralClosureRhs_def, closureVecField_apply]

/-- Solution predicate for the unweighted single-stage vanilla neural closure ODE
`aᵢ dyᵢ/dt = vanillaNeuralClosureRhsᵢ(y)`. -/
def IsVanillaNeuralClosureSolution {wV LV : ℕ} (p : L80Params)
    (Mv : NormalizedMLP 3 wV LV 3) (y : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsClosureSolution p Mv.evalEuclid y

lemma isVanillaNeuralClosureSolution_def {wV LV : ℕ} (p : L80Params)
    (Mv : NormalizedMLP 3 wV LV 3) (y : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsVanillaNeuralClosureSolution p Mv y = IsClosureSolution p Mv.evalEuclid y := rfl

@[simp, grind =]
lemma isVanillaNeuralClosureSolution_iff {wV LV : ℕ} (p : L80Params)
    (Mv : NormalizedMLP 3 wV LV 3) (y : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsVanillaNeuralClosureSolution p Mv y ↔
      Differentiable ℝ y ∧
        ∀ t i, p.a i * deriv (fun s ↦ y s i) t = vanillaNeuralClosureRhs p Mv (y t) i :=
  isClosureSolution_iff p Mv.evalEuclid y

/-- Every two-stage slow neural closure vector field `slowNeuralClosureVec p Mz Mx` is `C^∞`
smooth on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_slowNeuralClosureVec {wZ LZ wX LX : ℕ} (p : L80Params)
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3) :
    ContDiff ℝ ⊤ (slowNeuralClosureVec p Mz Mx) := by
  rw [slowNeuralClosureVec_def]
  exact contDiff_closureVecField p (contDiff_evalConditionedMLP_comp Mx Mz)

/-- Every single-stage vanilla neural closure vector field `vanillaNeuralClosureVec p Mv` is `C^∞`
smooth on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_vanillaNeuralClosureVec {wV LV : ℕ} (p : L80Params)
    (Mv : NormalizedMLP 3 wV LV 3) :
    ContDiff ℝ ⊤ (vanillaNeuralClosureVec p Mv) := by
  rw [vanillaNeuralClosureVec_def]
  exact contDiff_closureVecField p Mv.contDiff_evalEuclid

/-- Maximal open-interval integral curve existence, uniqueness, and compact-escape alternative for
`slowNeuralClosureVec p Mz Mx` from any initial state `y₀`. -/
theorem exists_maximal_slowNeuralClosure {wZ LZ wX LX : ℕ} (p : L80Params)
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3)
    (y₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ (J : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = y₀ ∧
      (∀ t ∈ J, HasDerivAt γ (slowNeuralClosureVec p Mz Mx (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 3)), IsOpen I → I.OrdConnected →
        (0 : ℝ) ∈ I → δ 0 = y₀ → (∀ t ∈ I, HasDerivAt δ (slowNeuralClosureVec p Mz Mx (δ t)) t) →
        I ⊆ J ∧ EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 3)), 0 < T → δ 0 = y₀ →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (slowNeuralClosureVec p Mz Mx (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K →
        ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) := by
  rw [slowNeuralClosureVec_def]
  exact exists_maximal_closureIntegralCurve p (contDiff_evalConditionedMLP_comp Mx Mz) y₀

/-- Maximal open-interval integral curve existence, uniqueness, and compact-escape alternative for
`vanillaNeuralClosureVec p Mv` from any initial state `y₀`. -/
theorem exists_maximal_vanillaNeuralClosure {wV LV : ℕ} (p : L80Params)
    (Mv : NormalizedMLP 3 wV LV 3) (y₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ (J : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = y₀ ∧
      (∀ t ∈ J, HasDerivAt γ (vanillaNeuralClosureVec p Mv (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 3)), IsOpen I → I.OrdConnected →
        (0 : ℝ) ∈ I → δ 0 = y₀ → (∀ t ∈ I, HasDerivAt δ (vanillaNeuralClosureVec p Mv (δ t)) t) →
        I ⊆ J ∧ EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 3)), 0 < T → δ 0 = y₀ →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (vanillaNeuralClosureVec p Mv (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K →
        ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) := by
  rw [vanillaNeuralClosureVec_def]
  exact exists_maximal_closureIntegralCurve p Mv.contDiff_evalEuclid y₀

/-- Forward uniqueness on `[0, ∞)` for solutions of the two-stage slow neural closure ODE when
`∀ i, p.a i ≠ 0`. -/
theorem eqOn_Ici_of_isSlowNeuralClosureSolution {wZ LZ wX LX : ℕ} {p : L80Params}
    (Mz : NormalizedMLP 3 wZ LZ 3) (Mx : NormalizedMLP 6 wX LX 3)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ∀ i, p.a i ≠ 0)
    (h₁ : IsSlowNeuralClosureSolution p Mz Mx y₁)
    (h₂ : IsSlowNeuralClosureSolution p Mz Mx y₂) (h0 : y₁ 0 = y₂ 0) :
    EqOn y₁ y₂ (Ici 0) :=
  eqOn_Ici_of_isClosureSolution ha ((contDiff_evalConditionedMLP_comp Mx Mz).of_le (by simp))
    h₁ h₂ h0

/-- Forward uniqueness on `[0, ∞)` for solutions of the single-stage vanilla neural closure ODE
when `∀ i, p.a i ≠ 0`. -/
theorem eqOn_Ici_of_isVanillaNeuralClosureSolution {wV LV : ℕ} {p : L80Params}
    (Mv : NormalizedMLP 3 wV LV 3) {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ i, p.a i ≠ 0)
    (h₁ : IsVanillaNeuralClosureSolution p Mv y₁)
    (h₂ : IsVanillaNeuralClosureSolution p Mv y₂) (h0 : y₁ 0 = y₂ 0) :
    EqOn y₁ y₂ (Ici 0) :=
  eqOn_Ici_of_isClosureSolution ha (Mv.contDiff_evalEuclid.of_le (by simp)) h₁ h₂ h0

end NeuralClosureODEs

/-! ### 4. Analytical Barriers: Sampling Sensitivity, Filtered-Input Distortion, and Symmetry -/

section AnalyticalBarriers

/-! #### 4A. Offline-to-Online Sensitivity on Finite Sample Sets -/

/-- Offline-to-online non-identifiability on any finite sample set `D`: for every finite dataset
`D ⊂ ℝ³`, target map `xTarget`, and parameters `p` with `p.a 0 ≠ 0`, there exist two `C^∞`
parameterizations `Φ₁, Φ₂` achieving identical empirical `L²` loss on every subset `s ⊆ D` while
generating distinct online closure vector fields `closureVecField p Φ₁ ≠ closureVecField p Φ₂`. -/
theorem exists_equal_offline_loss_distinct_closureVecField
    (D : Finset (EuclideanSpace ℝ (Fin 3)))
    (xTarget : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {p : L80Params} (ha0 : p.a 0 ≠ 0) :
    ∃ Φ₁ Φ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ⊤ Φ₁ ∧ ContDiff ℝ ⊤ Φ₂ ∧
      (∀ s : Finset (EuclideanSpace ℝ (Fin 3)), s ⊆ D →
        vanillaXLoss s xTarget id Φ₁ = vanillaXLoss s xTarget id Φ₂) ∧
      closureVecField p Φ₁ ≠ closureVecField p Φ₂ := by
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let Φ₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  let Φ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ (∏ q ∈ D, ‖y - q‖ ^ 2) • e0
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) := fun i ↦ by
    let projCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj (p := 2) (β := fun _ : Fin 3 ↦ ℝ) i
    exact projCLM.contDiff
  have hsq_smooth : ∀ q : EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - q‖ ^ 2) := by
    intro q
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - q‖ ^ 2) =
        fun y ↦ ∑ i : Fin 3, (y i - q i) ^ 2 := by
      funext y
      rw [EuclideanSpace.real_norm_sq_eq]
      simp
    rw [heq]
    exact ContDiff.sum fun i _ ↦ ((hcoord i).sub contDiff_const).pow 2
  have hprod_smooth : ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ∏ q ∈ S, ‖y - q‖ ^ 2) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simpa using (contDiff_const : ContDiff ℝ ⊤ fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ))
    | @insert a s ha ih =>
      have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ∏ q ∈ insert a s, ‖y - q‖ ^ 2) =
          fun y ↦ ‖y - a‖ ^ 2 * ∏ q ∈ s, ‖y - q‖ ^ 2 := by
        funext y; exact Finset.prod_insert ha
      rw [heq]
      exact (hsq_smooth a).mul ih
  have hΦ₂_smooth : ContDiff ℝ ⊤ Φ₂ := (hprod_smooth D).smul contDiff_const
  refine ⟨Φ₁, Φ₂, contDiff_const, hΦ₂_smooth, fun s hs ↦ ?_, fun hvec ↦ ?_⟩
  · rw [vanillaXLoss_def, vanillaXLoss_def]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hprod : ∏ q ∈ D, ‖y - q‖ ^ 2 = 0 :=
      Finset.prod_eq_zero (hs hy) (by simp)
    simp [Φ₁, Φ₂, hprod]
  · let M : ℝ := ∑ q ∈ D, ‖q‖
    let yOut : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![M + 1, 0, 0]
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hyOut_norm : ‖yOut‖ = M + 1 := by
      have hsq : ‖yOut‖ ^ 2 = (M + 1) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [yOut]
      nlinarith [norm_nonneg yOut]
    have hprod_pos : 0 < ∏ q ∈ D, ‖yOut - q‖ ^ 2 := by
      refine Finset.prod_pos fun q hq ↦ sq_pos_of_pos (norm_sub_pos_iff.mpr ?_)
      intro heq
      have hle : ‖q‖ ≤ M :=
        Finset.single_le_sum (f := fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖)
          (fun _ _ ↦ norm_nonneg _) hq
      rw [← heq, hyOut_norm] at hle
      linarith
    have h0 := congrArg (fun V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ↦ V yOut 0)
      hvec
    rw [closureVecField_apply, closureVecField_apply, closureRhs_apply, closureRhs_apply] at h0
    simp only [nextMode_zero, prevMode_zero, Φ₁, Φ₂, yOut, e0, PiLp.zero_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, mul_one, mul_zero,
      sub_zero, zero_sub, zero_add] at h0
    have hmul := congrArg (fun r : ℝ ↦ p.a 0 * r) h0
    dsimp only at hmul
    rw [mul_inv_cancel_left₀ ha0, mul_inv_cancel_left₀ ha0] at hmul
    have hprod_zero : ∏ q ∈ D, ‖yOut - q‖ ^ 2 = 0 := by
      have h1 : p.a 0 * ∏ q ∈ D, ‖yOut - q‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left ha0
    exact hprod_pos.ne' hprod_zero

/-! #### 4B. Filtered-vs-Unfiltered Input Quadratic Commutator -/

/-- Pure high-frequency rotational signal
`yOsc(T, t) = (0, cos(2π t / T), cos(2π t / T))` oscillating at fundamental period `T`. -/
noncomputable def yOsc (T t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, Real.cos (2 * Real.pi * t / T), Real.cos (2 * Real.pi * t / T)]

lemma yOsc_def (T t : ℝ) :
    yOsc T t =
      WithLp.toLp 2 ![0, Real.cos (2 * Real.pi * t / T), Real.cos (2 * Real.pi * t / T)] := rfl

@[simp, grind =] lemma yOsc_apply_zero (T t : ℝ) : yOsc T t 0 = 0 := rfl
@[simp, grind =] lemma yOsc_apply_one (T t : ℝ) :
    yOsc T t 1 = Real.cos (2 * Real.pi * t / T) := rfl
@[simp, grind =] lemma yOsc_apply_two (T t : ℝ) :
    yOsc T t 2 = Real.cos (2 * Real.pi * t / T) := rfl

/-- Over window `T > 0`, the moving average of `yOsc T` vanishes identically. -/
@[simp]
theorem movingAverageVec_yOsc_eq_zero {T : ℝ} (t : ℝ) (hT : 0 < T) :
    movingAverageVec T (yOsc T) t = 0 := by
  have hcos_wave : (fun s : ℝ ↦ Real.cos (2 * Real.pi * s / T)) = harmonicWave T 1 1 0 := by
    funext s
    rw [harmonicWave_def]
    simp
  ext i
  fin_cases i
  · simp
  · simp [hcos_wave, movingAverageScalar_harmonicWave_eq_zero 1 0 t hT (le_refl 1)]
  · simp [hcos_wave, movingAverageScalar_harmonicWave_eq_zero 1 0 t hT (le_refl 1)]

/-- Mode-1 height output of `beHeightMap a c` after averaging `beHeightMap a c (yOsc T s)` over
one period `T > 0`: quadratic self-interaction rectifies the zero-mean oscillation into the nonzero
mean offset `-(c ^ 2 / a 0)`. -/
theorem movingAverageVec_beHeightMap_yOsc_zero (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    {T : ℝ} (t : ℝ) (hT : 0 < T) :
    movingAverageVec T (fun s ↦ beHeightMap a c (yOsc T s)) t 0 = -(c ^ 2 / a 0) := by
  let gSq : ℝ → ℝ := fun s ↦ Real.cos (2 * Real.pi / T * s) ^ 2
  have hgSq_per : Function.Periodic gSq T := by
    intro s
    dsimp [gSq]
    have harg : 2 * Real.pi / T * (s + T) = 2 * Real.pi / T * s + 2 * Real.pi := by
      field_simp [hT.ne']
    rw [harg, Real.cos_periodic _]
  have hfreq : 0 < 2 * Real.pi / T := div_pos Real.two_pi_pos hT
  have hT_eq : T = 2 * Real.pi / (2 * Real.pi / T) := by
    field_simp [Real.two_pi_pos.ne', hT.ne']
  have hgSq_avg : Dynamics.periodAverage T gSq = 1 / 2 := by
    rw [Dynamics.periodAverage_comp_mul_eq_phaseAverage hfreq hT_eq (fun θ ↦ Real.cos θ ^ 2),
      Dynamics.phaseAverage_sq_cos]
  have hfn : (fun s : ℝ ↦ beHeightMap a c (yOsc T s) 0) =
      fun s ↦ (-(2 * c ^ 2 / a 0)) * gSq s := by
    funext s
    rw [beHeightMap_apply, nextMode_zero, prevMode_zero, yOsc_apply_zero, yOsc_apply_one,
      yOsc_apply_two]
    dsimp [gSq]
    have harg : 2 * Real.pi * s / T = 2 * Real.pi / T * s := by ring
    rw [harg]
    ring
  rw [movingAverageVec_apply, hfn, movingAverageScalar_smul,
    movingAverageScalar_periodic_eq_periodAverage t hgSq_per, hgSq_avg]
  ring

/-- Analytical commutator barrier between filtered and unfiltered oscillatory inputs: for `0 < T`,
`c ≠ 0`, and `a 0 ≠ 0`, evaluating `beHeightMap` on the filtered input `movingAverageVec T (yOsc T)`
yields `0` on mode 1, whereas filtering the true balanced height `beHeightMap a c (yOsc T ·)`
yields `-(c ^ 2 / a 0) ≠ 0`. -/
theorem beHeightMap_filtered_vs_unfiltered_commutator {a : EuclideanSpace ℝ (Fin 3)} {c T : ℝ}
    (t : ℝ) (hT : 0 < T) (hc : c ≠ 0) (ha0 : a 0 ≠ 0) :
    beHeightMap a c (movingAverageVec T (yOsc T) t) 0 = 0 ∧
      movingAverageVec T (fun s ↦ beHeightMap a c (yOsc T s)) t 0 = -(c ^ 2 / a 0) ∧
      movingAverageVec T (fun s ↦ beHeightMap a c (yOsc T s)) t ≠
        beHeightMap a c (movingAverageVec T (yOsc T) t) := by
  have hf0 : beHeightMap a c (movingAverageVec T (yOsc T) t) 0 = 0 := by
    rw [movingAverageVec_yOsc_eq_zero t hT, beHeightMap_zero_y, PiLp.zero_apply]
  have hu0 := movingAverageVec_beHeightMap_yOsc_zero a c t hT
  refine ⟨hf0, hu0, fun heq ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  rw [hu0, hf0, neg_eq_zero, div_eq_zero_iff] at h0
  exact h0.elim (pow_ne_zero 2 hc) ha0

/-! #### 4C. Attractor Symmetry Breaking vs Equivariance of Vanilla NN Closures -/

/-- Necessary condition at the origin for two-lobe equivariance: if `closureVecField p V` commutes
with `lobeInvolution` at `0` and `p.a 1 ≠ 0`, `p.a 2 ≠ 0`, then `V 0 1 = 0 ∧ V 0 2 = 0`. -/
theorem origin_modes_eq_zero_of_closureVecField_lobeInvolution_zero {p : L80Params}
    {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (ha1 : p.a 1 ≠ 0) (ha2 : p.a 2 ≠ 0)
    (hsym0 : closureVecField p V (lobeInvolution 0) = lobeInvolution (closureVecField p V 0)) :
    V 0 1 = 0 ∧ V 0 2 = 0 := by
  rw [map_zero] at hsym0
  obtain ⟨hv1, hv2⟩ := (isHadleyModeOne_iff _).mp ((lobeInvolution_eq_self_iff _).mp hsym0.symm)
  rw [closureVecField_apply, closureRhs_apply] at hv1 hv2
  simp only [PiLp.zero_apply, mul_zero, zero_mul, add_zero, sub_zero, zero_sub] at hv1 hv2
  have h1 : V 0 1 = 0 := by
    have hm := congrArg (fun r : ℝ ↦ p.a 1 * r) hv1
    dsimp only at hm
    rwa [mul_zero, mul_inv_cancel_left₀ ha1, neg_eq_zero, mul_eq_zero, or_iff_right ha1] at hm
  have h2 : V 0 2 = 0 := by
    have hm := congrArg (fun r : ℝ ↦ p.a 2 * r) hv2
    dsimp only at hm
    rwa [mul_zero, mul_inv_cancel_left₀ ha2, neg_eq_zero, mul_eq_zero, or_iff_right ha2] at hm
  exact ⟨h1, h2⟩

/-- Global equivariance consequence: if `closureVecField p V` commutes everywhere with
`lobeInvolution` and `p.a 1 ≠ 0`, `p.a 2 ≠ 0`, then `V 0 1 = 0 ∧ V 0 2 = 0`. -/
theorem origin_modes_eq_zero_of_closureVecField_lobeInvolution {p : L80Params}
    {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (ha1 : p.a 1 ≠ 0) (ha2 : p.a 2 ≠ 0)
    (hsym : ∀ y, closureVecField p V (lobeInvolution y) = lobeInvolution (closureVecField p V y)) :
    V 0 1 = 0 ∧ V 0 2 = 0 :=
  origin_modes_eq_zero_of_closureVecField_lobeInvolution_zero ha1 ha2 (hsym 0)

/-- Explicit Setting-I (`NormalizedMLP 3 20 1 3`, `dims = [3, 20, 3]`) vanilla network with
nonzero mode-2 readout bias `(0, 1, 0)` that breaks two-lobe attractor symmetry. -/
def asymVanillaSettingIMLP : NormalizedMLP 3 20 1 3 where
  inNorm := ⟨1, 0⟩
  core := (⟨Matrix.of fun i j ↦ if i.val = j.val then 1 else 0, 0⟩,
    ⟨Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0, ![0, 1, 0]⟩)
  outRev := ⟨1, 0⟩

/-- Explicit zero-bias, genuinely nonlinear Setting-I (`NormalizedMLP 3 20 1 3`,
`dims = [3, 20, 3]`) vanilla network realizing `y ↦ (tanh y₀, tanh y₁, tanh y₂)` and preserving
`lobeInvolution` equivariance everywhere. -/
def equivariantVanillaSettingIMLP : NormalizedMLP 3 20 1 3 where
  inNorm := ⟨1, 0⟩
  core := (⟨Matrix.of fun i j ↦ if i.val = j.val then 1 else 0, 0⟩,
    ⟨Matrix.of fun i j ↦ if i.val = j.val then 1 else 0, 0⟩)
  outRev := ⟨1, 0⟩

private lemma eval_idLayer3 (x : Fin 3 → ℝ) :
    (⟨1, 0⟩ : NeuralNetwork.AffineLayer 3 3).eval x = x := by
  simp [NeuralNetwork.AffineLayer.eval_def]

private lemma eval_pad3to20 (x : Fin 3 → ℝ) (k : Fin 20) :
    (⟨Matrix.of fun i j ↦ if i.val = j.val then 1 else 0, 0⟩ :
      NeuralNetwork.AffineLayer 3 20).eval x k =
        if hk : k.val < 3 then x ⟨k.val, hk⟩ else 0 := by
  simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Pi.zero_apply, add_zero]
  by_cases h0 : k.val = 0
  · simp [h0]
  · by_cases h1 : k.val = 1
    · simp [h1]
    · by_cases h2 : k.val = 2
      · simp [h2]
      · have hge : ¬ k.val < 3 := by omega
        simp [h0, h1, h2, hge]

private lemma eval_proj20to3 (u : Fin 20 → ℝ) (i : Fin 3) :
    (⟨Matrix.of fun r s ↦ if r.val = s.val then 1 else 0, 0⟩ :
      NeuralNetwork.AffineLayer 20 3).eval u i = u ⟨i.val, by omega⟩ := by
  simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.zero_apply, add_zero]
  have hsum : (∑ j : Fin 20, (if i.val = j.val then (1 : ℝ) else 0) * u j) =
      ∑ j : Fin 20, if j = ⟨i.val, by omega⟩ then u j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (i.val = j.val) ↔ j = ⟨i.val, by omega⟩ :=
      ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by simp [h]⟩
    simp [hj]
  rw [hsum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- Exact coordinate formula for `equivariantVanillaSettingIMLP.evalEuclid`:
`equivariantVanillaSettingIMLP.evalEuclid y i = Real.tanh (y i)`. -/
theorem evalEuclid_equivariantVanillaSettingIMLP (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    equivariantVanillaSettingIMLP.evalEuclid y i = Real.tanh (y i) := by
  rw [NormalizedMLP.evalEuclid_apply, NormalizedMLP.evalCoord_eq_comp_inNorm_outRev]
  dsimp only [equivariantVanillaSettingIMLP]
  rw [eval_idLayer3, eval_idLayer3]
  change (⟨Matrix.of fun r s ↦ if r.val = s.val then 1 else 0, 0⟩ :
    NeuralNetwork.AffineLayer 20 3).eval (NeuralNetwork.multidimAct Real.tanh
      ((⟨Matrix.of fun r s ↦ if r.val = s.val then 1 else 0, 0⟩ :
        NeuralNetwork.AffineLayer 3 20).eval y.ofLp)) i = Real.tanh (y i)
  rw [eval_proj20to3, NeuralNetwork.multidimAct_apply, eval_pad3to20]
  have hi : i.val < 3 := i.isLt
  simp only [hi, ↓reduceDIte, Fin.eta]

/-- `asymVanillaSettingIMLP` has Setting-I architecture (`dims = [3, 20, 3]`, `paramCount = 143`)
and strictly breaks `lobeInvolution` symmetry of `vanillaNeuralClosureVec p` at `0` for every
`p : L80Params` with `p.HasPosWavenumbers`. -/
theorem vanillaNeuralClosureVec_asymVanillaSettingIMLP_breaks_lobeInvolution
    {p : L80Params} (hp : p.HasPosWavenumbers) :
    asymVanillaSettingIMLP.toANN.dims = [3, 20, 3] ∧
      asymVanillaSettingIMLP.toANN.paramCount = 143 ∧
      vanillaNeuralClosureVec p asymVanillaSettingIMLP (lobeInvolution 0) ≠
        lobeInvolution (vanillaNeuralClosureVec p asymVanillaSettingIMLP 0) := by
  refine ⟨(vanillaSettingI_arch_specs asymVanillaSettingIMLP).1,
    (vanillaSettingI_arch_specs asymVanillaSettingIMLP).2.2.2.1, fun hsym0 ↦ ?_⟩
  rw [vanillaNeuralClosureVec_def] at hsym0
  obtain ⟨hv1, _⟩ := origin_modes_eq_zero_of_closureVecField_lobeInvolution_zero
    (hp.a_ne_zero 1) (hp.a_ne_zero 2) hsym0
  rw [NormalizedMLP.evalEuclid_apply, NormalizedMLP.evalCoord_eq_comp_inNorm_outRev] at hv1
  dsimp only [asymVanillaSettingIMLP] at hv1
  rw [eval_idLayer3, eval_idLayer3] at hv1
  change (⟨Matrix.of fun r s ↦ if r.val = 0 ∧ s.val = 0 then 1 else 0, ![0, 1, 0]⟩ :
    NeuralNetwork.AffineLayer 20 3).eval (NeuralNetwork.multidimAct Real.tanh
      ((⟨Matrix.of fun r s ↦ if r.val = s.val then 1 else 0, 0⟩ :
        NeuralNetwork.AffineLayer 3 20).eval (0 : EuclideanSpace ℝ (Fin 3)).ofLp)) 1 = 0 at hv1
  have hzero_act : NeuralNetwork.multidimAct Real.tanh
      ((⟨Matrix.of fun r s ↦ if r.val = s.val then 1 else 0, 0⟩ :
        NeuralNetwork.AffineLayer 3 20).eval (0 : EuclideanSpace ℝ (Fin 3)).ofLp) = 0 := by
    ext k
    rw [NeuralNetwork.multidimAct_apply, eval_pad3to20]
    split_ifs <;> simp
  rw [hzero_act] at hv1
  simp [NeuralNetwork.AffineLayer.eval_apply] at hv1

/-- `equivariantVanillaSettingIMLP` is non-constant, has Setting-I architecture
(`dims = [3, 20, 3]`, `paramCount = 143`), commutes globally with `lobeInvolution`, induces a
`lobeInvolution`-equivariant closure vector field and solution set, and swaps `rightLobe yb` and
`leftLobe yb`. -/
theorem vanillaNeuralClosureVec_equivariantVanillaSettingIMLP_lobeInvolution
    (p : L80Params) (yb : ℝ) :
    equivariantVanillaSettingIMLP.toANN.dims = [3, 20, 3] ∧
      equivariantVanillaSettingIMLP.toANN.paramCount = 143 ∧
      equivariantVanillaSettingIMLP.evalEuclid 0 ≠
        equivariantVanillaSettingIMLP.evalEuclid (WithLp.toLp 2 ![1, 0, 0]) ∧
      (∀ y, equivariantVanillaSettingIMLP.evalEuclid (lobeInvolution y) =
        lobeInvolution (equivariantVanillaSettingIMLP.evalEuclid y)) ∧
      (∀ y, vanillaNeuralClosureVec p equivariantVanillaSettingIMLP (lobeInvolution y) =
        lobeInvolution (vanillaNeuralClosureVec p equivariantVanillaSettingIMLP y)) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        IsVanillaNeuralClosureSolution p equivariantVanillaSettingIMLP y →
          IsVanillaNeuralClosureSolution p equivariantVanillaSettingIMLP
            (fun t ↦ lobeInvolution (y t))) ∧
      lobeInvolution '' rightLobe yb = leftLobe yb ∧
      lobeInvolution '' leftLobe yb = rightLobe yb := by
  have hequiv : ∀ y, equivariantVanillaSettingIMLP.evalEuclid (lobeInvolution y) =
      lobeInvolution (equivariantVanillaSettingIMLP.evalEuclid y) := by
    intro y
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [evalEuclid_equivariantVanillaSettingIMLP, lobeInvolution_apply_zero,
        lobeInvolution_apply_zero, evalEuclid_equivariantVanillaSettingIMLP]
    · rw [evalEuclid_equivariantVanillaSettingIMLP, lobeInvolution_apply_one, Real.tanh_neg,
        lobeInvolution_apply_one, evalEuclid_equivariantVanillaSettingIMLP]
    · rw [evalEuclid_equivariantVanillaSettingIMLP, lobeInvolution_apply_two, Real.tanh_neg,
        lobeInvolution_apply_two, evalEuclid_equivariantVanillaSettingIMLP]
  refine ⟨(vanillaSettingI_arch_specs equivariantVanillaSettingIMLP).1,
    (vanillaSettingI_arch_specs equivariantVanillaSettingIMLP).2.2.2.1, ?_, hequiv,
    fun y ↦ ?_, fun y hsol ↦ ?_, image_lobeInvolution_rightLobe yb,
    image_lobeInvolution_leftLobe yb⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    rw [evalEuclid_equivariantVanillaSettingIMLP, evalEuclid_equivariantVanillaSettingIMLP] at h0
    change Real.tanh 0 = Real.tanh 1 at h0
    rw [Real.tanh_zero] at h0
    have hpos : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
    exact hpos.ne h0
  · rw [vanillaNeuralClosureVec_def]
    exact closureVecField_lobeInvolution p hequiv y
  · rw [isVanillaNeuralClosureSolution_def] at hsol ⊢
    exact hsol.lobeInvolution hequiv

end AnalyticalBarriers

/-! ### 5. Joint Intended-Domain Synthesis on the L80 HLF Closure Benchmark -/

section BenchmarkSynthesis

/-- Joint intended-domain non-vacuity and synthesis theorem simultaneously verifying on
`benchmarkL80Params`, `hlfGravityWavePeriod`, `hlfLobeThreshold`, `slowChaosBarrierDays`,
`canonicalSlowZMLP` (`[3, 5, 3]`), `canonicalSlowXMLP` (`[6, 5, 3]`), and Setting-I vanilla MLPs
(`[3, 20, 3]`):
1. Positive wavenumbers, mode-1 symmetry, and exact 9D `l80Involution` equivariance of the L80
   vector field;
2. Open-neighborhood invertibility around `0` of `l80BEMatrix benchmarkL80Params` and global
   `lobeInvolution` equivariance of `beClosureVecField benchmarkL80Params`;
3. Exact `hlfGravityWavePeriod`-window moving-average cancellation of fast gravity-wave harmonics
   alongside nonzero quadratic height rectification on `yOsc hlfGravityWavePeriod`;
4. Smooth (`C^∞`), uniformly bounded slow (`[3, 5, 3]` + `[6, 5, 3]`) and vanilla (`[3, 20, 3]`)
   neural parameterizations, smooth closure vector fields with unique forward trajectories on
   `[0, ∞)`, two-lobe symmetry breaking under asymmetric readout bias vs symmetry preservation
   under odd zero-bias weights, grey-zone fast-burst immunity at `hlfLobeThreshold`, and strictly
   positive HLF exponential sojourn tail mass above `slowChaosBarrierDays`. -/
theorem joint_intended_domain_l80_closure_benchmark :
    (benchmarkL80Params.HasPosWavenumbers ∧
      benchmarkL80Params.IsModeOneSymmetric ∧
      ∀ u, l80VectorField benchmarkL80Params (l80Involution u) =
        l80Involution (l80VectorField benchmarkL80Params u)) ∧
    ((∃ U : Set (EuclideanSpace ℝ (Fin 3)),
        IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ U ∧
          ∀ y ∈ U, IsUnit (l80BEMatrix benchmarkL80Params y
            (beHeightMap benchmarkL80Params.a benchmarkL80Params.c y)).det) ∧
      ∀ y, beClosureVecField benchmarkL80Params (lobeInvolution y) =
        lobeInvolution (beClosureVecField benchmarkL80Params y)) ∧
    ((∀ k : ℕ, 1 ≤ k → ∀ A B t : ℝ,
        movingAverageScalar hlfGravityWavePeriod (harmonicWave hlfGravityWavePeriod k A B) t = 0) ∧
      movingAverageVec hlfGravityWavePeriod
          (fun s ↦ beHeightMap benchmarkL80Params.a benchmarkL80Params.c
            (yOsc hlfGravityWavePeriod s)) 0 ≠
        beHeightMap benchmarkL80Params.a benchmarkL80Params.c
          (movingAverageVec hlfGravityWavePeriod (yOsc hlfGravityWavePeriod) 0)) ∧
    (ContDiff ℝ ⊤ (slowNeuralClosureVec benchmarkL80Params canonicalSlowZMLP canonicalSlowXMLP) ∧
      (∃ B ≥ 0, ∀ y, ‖slowNeuralParam canonicalSlowZMLP canonicalSlowXMLP y‖ ≤ B) ∧
      (∀ y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin 3),
        IsSlowNeuralClosureSolution benchmarkL80Params canonicalSlowZMLP canonicalSlowXMLP y₁ →
        IsSlowNeuralClosureSolution benchmarkL80Params canonicalSlowZMLP canonicalSlowXMLP y₂ →
        y₁ 0 = y₂ 0 → EqOn y₁ y₂ (Ici 0)) ∧
      ContDiff ℝ ⊤ (vanillaNeuralClosureVec benchmarkL80Params asymVanillaSettingIMLP) ∧
      vanillaNeuralClosureVec benchmarkL80Params asymVanillaSettingIMLP (lobeInvolution 0) ≠
        lobeInvolution (vanillaNeuralClosureVec benchmarkL80Params asymVanillaSettingIMLP 0) ∧
      (∀ y, vanillaNeuralClosureVec benchmarkL80Params equivariantVanillaSettingIMLP
          (lobeInvolution y) =
        lobeInvolution
          (vanillaNeuralClosureVec benchmarkL80Params equivariantVanillaSettingIMLP y)) ∧
      (∀ t : ℝ, ¬ IsRightLobeMax hlfLobeThreshold
          (greyZoneFastBurst hlfLobeThreshold (2 * Real.pi * hlfGravityWaveFreq)) t ∧
        ¬ IsLeftLobeMin hlfLobeThreshold
          (greyZoneFastBurst hlfLobeThreshold (2 * Real.pi * hlfGravityWaveFreq)) t) ∧
      0 < ∫ t in Set.Ioi slowChaosBarrierDays, expSojournFit hlfExpFitA hlfExpFitB t) := by
  have ha0 : benchmarkL80Params.a 0 ≠ 0 :=
    hasPosWavenumbers_benchmarkL80Params.a_ne_zero 0
  have hfreq_ne : 2 * Real.pi * hlfGravityWaveFreq ≠ 0 :=
    mul_ne_zero Real.two_pi_pos.ne' hlfGravityWaveFreq_pos.ne'
  refine ⟨⟨hasPosWavenumbers_benchmarkL80Params, isModeOneSymmetric_benchmarkL80Params,
      l80VectorField_l80Involution isModeOneSymmetric_benchmarkL80Params⟩,
    ⟨exists_open_nhds_zero_isUnit_det_benchmarkL80Params,
      beClosureVecField_benchmarkL80Params_lobeInvolution⟩,
    ⟨fun k hk A B t ↦ movingAverageScalar_harmonicWave_eq_zero A B t hlfGravityWavePeriod_pos hk,
      (beHeightMap_filtered_vs_unfiltered_commutator 0 hlfGravityWavePeriod_pos
        c_ne_zero_benchmarkL80Params ha0).2.2⟩,
    ⟨contDiff_slowNeuralClosureVec benchmarkL80Params canonicalSlowZMLP canonicalSlowXMLP,
      exists_bound_norm_evalConditionedMLP_comp canonicalSlowXMLP canonicalSlowZMLP (le_refl 1),
      fun y₁ y₂ h₁ h₂ h0 ↦ eqOn_Ici_of_isSlowNeuralClosureSolution canonicalSlowZMLP
        canonicalSlowXMLP hasPosWavenumbers_benchmarkL80Params.a_ne_zero h₁ h₂ h0,
      contDiff_vanillaNeuralClosureVec benchmarkL80Params asymVanillaSettingIMLP,
      (vanillaNeuralClosureVec_asymVanillaSettingIMLP_breaks_lobeInvolution
        hasPosWavenumbers_benchmarkL80Params).2.2,
      (vanillaNeuralClosureVec_equivariantVanillaSettingIMLP_lobeInvolution
        benchmarkL80Params hlfLobeThreshold).2.2.2.2.1,
      (greyZoneFastBurst_infinite_zeros_without_lobe_extrema hlfLobeThreshold_pos hfreq_ne).2.2.2,
      (integral_hlfExpSojournFit_Ioi_pos slowChaosBarrierDays).2.2.2⟩⟩

end BenchmarkSynthesis

end Papers.arxiv_2305_04331
