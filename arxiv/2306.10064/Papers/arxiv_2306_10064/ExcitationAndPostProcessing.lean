module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripides Georgiades, Michael J. S. Lowe,
   Richard V. Craster, "Computing leaky Lamb waves for waveguides between elastic half-spaces
   using spectral collocation", arXiv:2306.10064 (v2), https://arxiv.org/abs/2306.10064v2, DOI:
   https://doi.org/10.1121/10.0024467. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.RectangularDFT
public import Papers.arxiv_2306_10064.FiniteElementTimeStep

/-!
# Hann-Windowed Toneburst Excitation, Monitor Placement, and 2D-FFT Post-Processing

Hann-windowed toneburst source signals, broadband sixteen-frequency multi-modal excitation and
finite-element central-difference linear superposition, narrowband mode-shape modulated single-mode
excitation, monitor-line transverse placement across exterior half-spaces versus waveguide core,
and two-dimensional discrete Fourier transform (`ZMod.dft2D`) max-amplitude normalization and
plane-wave localization from `arXiv:2306.10064v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_10064.hannWindow`, `Papers.arxiv_2306_10064.hannToneburst`: compactly
  supported Hann window on `[0, T]` and `n`-cycle Hann-windowed cosine toneburst at central
  frequency `fc`, with endpoint vanishing, range bounds `[0, 1]`, midpoint peak, and symmetry
  `hannWindow T (T - t) = hannWindow T t`.
- `Papers.arxiv_2306_10064.multiModalToneburstFreq`,
  `Papers.arxiv_2306_10064.broadbandExcitationSignal`,
  `Papers.arxiv_2306_10064.isCentralDiffFEStep_broadband_sum`,
  `Papers.arxiv_2306_10064.modeModulatedToneburst`,
  `Papers.arxiv_2306_10064.planarModeExcitation`: sixteen central frequencies from `0.25` to
  `4` MHz in `0.25` MHz steps, uniform mesh resolution dominance at `4` MHz, broadband sum
  excitation, 16-toneburst finite-element central-difference linear superposition, and single-mode
  complex mode-shape amplitude/phase modulation.
- `Papers.arxiv_2306_10064.epoxyAluminiumWaveguide_monitor_multimodal`,
  `Papers.arxiv_2306_10064.epoxyAluminiumWaveguide_monitor_shearLeaky`,
  `Papers.arxiv_2306_10064.epoxyAluminiumWaveguide_monitor_nonRadiating`,
  `Papers.arxiv_2306_10064.epoxyAluminium_shearLeaky_modeExcitation_spec`,
  `Papers.arxiv_2306_10064.epoxyAluminium_nonLeaky_modeExcitation_spec`: transverse placement
  of the exterior leaky-wave monitor lines (`y = 2` mm, `y = 5` mm) and core-midpoint non-leaky
  monitor line (`y = 0` mm), plus 11-cycle single-mode narrowband excitation specifications at
  `1.03` MHz and `3.53` MHz.
- `Papers.arxiv_2306_10064.maxMonitorSpectrumAmp`,
  `Papers.arxiv_2306_10064.normalizedMonitorSpectrum`,
  `Papers.arxiv_2306_10064.discretePlaneWave`,
  `Papers.arxiv_2306_10064.maxMonitorSpectrumAmp_pos_iff`,
  `Papers.arxiv_2306_10064.exists_normalizedMonitorSpectrum_eq_one`,
  `Papers.arxiv_2306_10064.normalizedMonitorSpectrum_smul`,
  `Papers.arxiv_2306_10064.dft2D_discretePlaneWave`,
  `Papers.arxiv_2306_10064.normalizedMonitorSpectrum_discretePlaneWave`: 2D-FFT maximum
  amplitude and normalized amplitude spectrum on `ZMod Nx × ZMod Nt`, sharp positivity
  `0 < maxMonitorSpectrumAmp S ↔ S ≠ 0`, unit-interval bounds and peak attainment, nonzero scale
  invariance, and exact Kronecker-delta localization of discrete single-mode plane waves.

## Source correspondence

Corresponds to `ManuscriptArxiv.tex` (`arXiv:2306.10064v2`):
- Section 3.2 (lines 315–318) and Section 4 (lines 331, 353–367): `hannWindow`, `hannToneburst`,
  `multiModalToneburstFreq`, `broadbandExcitationSignal`, `isCentralDiffFEStep_broadband_sum`,
  `modeModulatedToneburst`, `planarModeExcitation`, `epoxyAluminiumWaveguide_monitor_multimodal`,
  `epoxyAluminiumWaveguide_monitor_shearLeaky`, `epoxyAluminiumWaveguide_monitor_nonRadiating`,
  `epoxyAluminium_shearLeaky_modeExcitation_spec`,
  `epoxyAluminium_nonLeaky_modeExcitation_spec`.
- Section 3.2 (line 318) and Section 4 (lines 331, 353, 359, 367): `maxMonitorSpectrumAmp`,
  `normalizedMonitorSpectrum`, `maxMonitorSpectrumAmp_pos_iff`,
  `exists_normalizedMonitorSpectrum_eq_one`, `normalizedMonitorSpectrum_smul`,
  `normalizedMonitorSpectrum_real_neg`, `discretePlaneWave`, `dft2D_discretePlaneWave`,
  `maxMonitorSpectrumAmp_discretePlaneWave`, `normalizedMonitorSpectrum_discretePlaneWave`.

## Formalization notes

None; `arXiv:2306.10064v2` replaces "non-radiating" with "non-leaky" in Section 3.2 (line 318)
and Section 4 (lines 362, 367) and explicitly states the 16-toneburst finite-element linear
superposition equivalence in Section 4 (line 331)
(`epoxyAluminiumWaveguide_monitor_nonRadiating` keeps its identifier for API stability).
-/

public section

namespace Papers.arxiv_2306_10064

/-! ### Hann-Windowed Toneburst Excitation -/

/-- Compactly supported Hann window `(1 / 2) * (1 - cos(2 π t / T))` on `[0, T]`, vanishing
outside `Set.Icc 0 T`. -/
noncomputable def hannWindow (T t : ℝ) : ℝ :=
  if t ∈ Set.Icc 0 T then (1 / 2) * (1 - Real.cos (2 * Real.pi * t / T)) else 0

/-- Function-level definitional formula for `hannWindow`. -/
lemma hannWindow_def (T : ℝ) : hannWindow T = fun t ↦
    if t ∈ Set.Icc 0 T then (1 / 2) * (1 - Real.cos (2 * Real.pi * t / T)) else 0 := by rfl

/-- Pointwise evaluation of `hannWindow`. -/
@[simp, grind =] lemma hannWindow_apply (T t : ℝ) : hannWindow T t =
    if t ∈ Set.Icc 0 T then (1 / 2) * (1 - Real.cos (2 * Real.pi * t / T)) else 0 := by rfl

/-- `hannWindow T t` vanishes outside `[0, T]`. -/
theorem hannWindow_eq_zero_of_not_mem_Icc {T t : ℝ} (ht : t ∉ Set.Icc 0 T) :
    hannWindow T t = 0 := by rw [hannWindow_apply]; exact ite_eq_right_iff.mpr fun h ↦ (ht h).elim

/-- Left endpoint vanishing `hannWindow T 0 = 0`. -/
theorem hannWindow_zero (T : ℝ) : hannWindow T 0 = 0 := by
  rw [hannWindow_apply]; split_ifs <;> simp

/-- Right endpoint vanishing `hannWindow T T = 0`. -/
theorem hannWindow_self (T : ℝ) : hannWindow T T = 0 := by
  by_cases hT : T = 0
  · subst hT; exact hannWindow_zero 0
  · rw [hannWindow_apply]; split_ifs
    · rw [mul_div_cancel_right₀ (2 * Real.pi) hT, Real.cos_two_pi, sub_self, mul_zero]
    · rfl

/-- Nonnegativity `0 ≤ hannWindow T t` for all `T, t ∈ ℝ`. -/
theorem hannWindow_nonneg (T t : ℝ) : 0 ≤ hannWindow T t := by
  rw [hannWindow_apply]; split_ifs
  · linarith [Real.cos_le_one (2 * Real.pi * t / T)]
  · exact le_rfl

/-- Unit upper bound `hannWindow T t ≤ 1` for all `T, t ∈ ℝ`. -/
theorem hannWindow_le_one (T t : ℝ) : hannWindow T t ≤ 1 := by
  rw [hannWindow_apply]; split_ifs
  · linarith [Real.neg_one_le_cos (2 * Real.pi * t / T)]
  · norm_num

/-- Magnitude bound `|hannWindow T t| ≤ 1` for all `T, t ∈ ℝ`. -/
theorem abs_hannWindow_le_one (T t : ℝ) : |hannWindow T t| ≤ 1 := by
  rw [abs_of_nonneg (hannWindow_nonneg T t)]; exact hannWindow_le_one T t

/-- Midpoint peak `hannWindow T (T / 2) = 1` for positive window duration `0 < T`. -/
theorem hannWindow_half {T : ℝ} (hT : 0 < T) : hannWindow T (T / 2) = 1 := by
  have hmem : T / 2 ∈ Set.Icc 0 T := ⟨by linarith, by linarith⟩
  rw [hannWindow_apply, ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]
  have harg : 2 * Real.pi * (T / 2) / T = Real.pi := by
    calc 2 * Real.pi * (T / 2) / T = Real.pi * T / T := by ring
      _ = Real.pi := mul_div_cancel_right₀ Real.pi hT.ne'
  rw [harg, Real.cos_pi]; norm_num

/-- Time-reversal symmetry `hannWindow T (T - t) = hannWindow T t` around `T / 2`. -/
theorem hannWindow_sub (T t : ℝ) : hannWindow T (T - t) = hannWindow T t := by
  have hiff : T - t ∈ Set.Icc 0 T ↔ t ∈ Set.Icc 0 T := by
    simp only [Set.mem_Icc]
    exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  by_cases ht : t ∈ Set.Icc 0 T
  · have hTt : T - t ∈ Set.Icc 0 T := hiff.mpr ht
    by_cases hT : T = 0
    · have ht0 : t = 0 := by linarith [ht.1, ht.2]
      subst hT ht0; simp
    · rw [hannWindow_apply, hannWindow_apply,
        ite_eq_left_iff.mpr fun h ↦ (h hTt).elim, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
      have harg : 2 * Real.pi * (T - t) / T = -(2 * Real.pi * t / T) + 2 * Real.pi := by
        calc 2 * Real.pi * (T - t) / T = -(2 * Real.pi * t / T) + 2 * Real.pi * T / T := by ring
          _ = -(2 * Real.pi * t / T) + 2 * Real.pi := by
            rw [mul_div_cancel_right₀ (2 * Real.pi) hT]
      rw [harg, Real.cos_add_two_pi, Real.cos_neg]
  · rw [hannWindow_eq_zero_of_not_mem_Icc (mt hiff.mp ht), hannWindow_eq_zero_of_not_mem_Icc ht]

/-- `nCycles`-cycle Hann-windowed cosine toneburst at central frequency `fc` and carrier phase
`phase`, supported on `[0, nCycles / fc]`. -/
noncomputable def hannToneburst (nCycles : ℕ) (fc phase t : ℝ) : ℝ :=
  hannWindow ((nCycles : ℝ) / fc) t * Real.cos (2 * Real.pi * fc * t + phase)

/-- Function-level definitional formula for `hannToneburst`. -/
lemma hannToneburst_def (nCycles : ℕ) (fc phase : ℝ) : hannToneburst nCycles fc phase = fun t ↦
    hannWindow ((nCycles : ℝ) / fc) t * Real.cos (2 * Real.pi * fc * t + phase) := by rfl

/-- Pointwise evaluation of `hannToneburst`. -/
@[simp, grind =] lemma hannToneburst_apply (nCycles : ℕ) (fc phase t : ℝ) :
    hannToneburst nCycles fc phase t =
      hannWindow ((nCycles : ℝ) / fc) t * Real.cos (2 * Real.pi * fc * t + phase) := by rfl

/-- Uniform unit amplitude bound `|hannToneburst nCycles fc phase t| ≤ 1`. -/
theorem abs_hannToneburst_le_one (nCycles : ℕ) (fc phase t : ℝ) :
    |hannToneburst nCycles fc phase t| ≤ 1 := by
  rw [hannToneburst_apply, abs_mul]
  calc |hannWindow ((nCycles : ℝ) / fc) t| * |Real.cos (2 * Real.pi * fc * t + phase)|
      ≤ 1 * 1 := mul_le_mul (abs_hannWindow_le_one _ _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `hannToneburst` vanishes outside the active window `[0, nCycles / fc]`. -/
theorem hannToneburst_eq_zero_of_not_mem_Icc (nCycles : ℕ) (fc phase : ℝ) {t : ℝ}
    (ht : t ∉ Set.Icc 0 ((nCycles : ℝ) / fc)) : hannToneburst nCycles fc phase t = 0 := by
  rw [hannToneburst_apply, hannWindow_eq_zero_of_not_mem_Icc ht, zero_mul]

/-- Initial vanishing `hannToneburst nCycles fc phase 0 = 0`. -/
theorem hannToneburst_zero (nCycles : ℕ) (fc phase : ℝ) :
    hannToneburst nCycles fc phase 0 = 0 := by rw [hannToneburst_apply, hannWindow_zero, zero_mul]

/-- Terminal vanishing `hannToneburst nCycles fc phase (nCycles / fc) = 0`. -/
theorem hannToneburst_end (nCycles : ℕ) (fc phase : ℝ) :
    hannToneburst nCycles fc phase ((nCycles : ℝ) / fc) = 0 := by
  rw [hannToneburst_apply, hannWindow_self, zero_mul]

/-! ### Multi-Modal Broadband vs Single-Mode Excitation and Monitor Placement -/

/-- Sixteen central frequencies `(k + 1) / 4` (`0.25` to `4` MHz in `0.25` MHz increments) for
broadband multi-modal Hann-windowed toneburst excitation. -/
noncomputable def multiModalToneburstFreq (k : Fin 16) : ℝ := ((k.1 + 1 : ℕ) : ℝ) / 4

/-- Function-level definitional formula for `multiModalToneburstFreq`. -/
lemma multiModalToneburstFreq_def :
    multiModalToneburstFreq = fun k : Fin 16 ↦ ((k.1 + 1 : ℕ) : ℝ) / 4 := by rfl

/-- Pointwise evaluation of `multiModalToneburstFreq`. -/
@[simp, grind =] lemma multiModalToneburstFreq_apply (k : Fin 16) :
    multiModalToneburstFreq k = ((k.1 + 1 : ℕ) : ℝ) / 4 := by rfl

/-- Strict positivity of every central frequency `multiModalToneburstFreq k`. -/
theorem multiModalToneburstFreq_pos (k : Fin 16) : 0 < multiModalToneburstFreq k := by
  rw [multiModalToneburstFreq_apply]; positivity

/-- Strict monotonicity of `multiModalToneburstFreq` across `Fin 16`. -/
theorem multiModalToneburstFreq_strictMono : StrictMono multiModalToneburstFreq := by
  intro j k hjk
  rw [multiModalToneburstFreq_apply, multiModalToneburstFreq_apply]
  exact div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hjk 1) (by norm_num)

/-- Lower endpoint `multiModalToneburstFreq 0 = 1 / 4` (`0.25` MHz). -/
theorem multiModalToneburstFreq_zero : multiModalToneburstFreq 0 = 1 / 4 := by
  rw [multiModalToneburstFreq_apply]; norm_num

/-- Upper endpoint `multiModalToneburstFreq 15 = 4` (`4` MHz). -/
theorem multiModalToneburstFreq_last : multiModalToneburstFreq 15 = 4 := by
  rw [multiModalToneburstFreq_apply]; norm_num

/-- Uniform `1 / 4` MHz increment between consecutive multi-modal central frequencies. -/
theorem multiModalToneburstFreq_step (k : Fin 15) :
    multiModalToneburstFreq k.succ - multiModalToneburstFreq k.castSucc = 1 / 4 := by
  rw [multiModalToneburstFreq_apply, multiModalToneburstFreq_apply, Fin.val_succ,
    Fin.val_castSucc]; push_cast; ring

/-- Range inclusion `multiModalToneburstFreq k ∈ [1 / 4, 4]` for all `k : Fin 16`. -/
theorem multiModalToneburstFreq_mem_Icc (k : Fin 16) :
    multiModalToneburstFreq k ∈ Set.Icc (1 / 4 : ℝ) 4 := by
  rw [Set.mem_Icc, multiModalToneburstFreq_apply]
  have hk : (k.1 : ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ k.2
  have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
  push_cast; constructor <;> linarith

/-- Evaluating `feMeshStep w` at the upper frequency `4` MHz yields a spatial step no coarser
than at any multi-modal toneburst frequency `multiModalToneburstFreq k`. -/
theorem feMeshStep_le_multiModalToneburstFreq (w : SandwichedWaveguide) (k : Fin 16) :
    feMeshStep w 4 ≤ feMeshStep w (multiModalToneburstFreq k) := by
  rw [feMeshStep_apply, feMeshStep_apply, minBulkWavelength_apply, minBulkWavelength_apply,
    bulkWavelength_apply, bulkWavelength_apply]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact div_le_div_of_nonneg_left (minBulkSpeed_pos w).le (multiModalToneburstFreq_pos k)
    (multiModalToneburstFreq_mem_Icc k).2

/-- Broadband multi-modal excitation waveform formed by summing sixteen single-cycle in-phase
Hann-windowed tonebursts across `multiModalToneburstFreq`. -/
noncomputable def broadbandExcitationSignal (t : ℝ) : ℝ :=
  ∑ k : Fin 16, hannToneburst 1 (multiModalToneburstFreq k) 0 t

/-- Function-level definitional formula for `broadbandExcitationSignal`. -/
lemma broadbandExcitationSignal_def : broadbandExcitationSignal = fun t ↦
    ∑ k : Fin 16, hannToneburst 1 (multiModalToneburstFreq k) 0 t := by rfl

/-- Pointwise evaluation of `broadbandExcitationSignal`. -/
@[simp, grind =] lemma broadbandExcitationSignal_apply (t : ℝ) : broadbandExcitationSignal t =
    ∑ k : Fin 16, hannToneburst 1 (multiModalToneburstFreq k) 0 t := by rfl

/-- Initial vanishing `broadbandExcitationSignal 0 = 0`. -/
theorem broadbandExcitationSignal_zero : broadbandExcitationSignal 0 = 0 := by
  rw [broadbandExcitationSignal_apply]
  exact Finset.sum_eq_zero fun k _ ↦ hannToneburst_zero 1 (multiModalToneburstFreq k) 0

/-- Amplitude bound `|broadbandExcitationSignal t| ≤ 16`. -/
theorem abs_broadbandExcitationSignal_le (t : ℝ) : |broadbandExcitationSignal t| ≤ 16 := by
  rw [broadbandExcitationSignal_apply]
  calc |∑ k : Fin 16, hannToneburst 1 (multiModalToneburstFreq k) 0 t|
      ≤ ∑ k : Fin 16, |hannToneburst 1 (multiModalToneburstFreq k) 0 t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 16, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ abs_hannToneburst_le_one 1 _ 0 t
    _ = 16 := by norm_num

/-- `broadbandExcitationSignal` vanishes outside `[0, 4]` (set by lowest frequency `1 / 4`). -/
theorem broadbandExcitationSignal_eq_zero_of_not_mem_Icc {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 4) :
    broadbandExcitationSignal t = 0 := by
  rw [broadbandExcitationSignal_apply]
  refine Finset.sum_eq_zero fun k _ ↦ hannToneburst_eq_zero_of_not_mem_Icc 1 _ 0 ?_
  intro hmem; apply ht
  have hdur : ((1 : ℕ) : ℝ) / multiModalToneburstFreq k ≤ 4 := by
    have hlo : (1 / 4 : ℝ) ≤ multiModalToneburstFreq k := (multiModalToneburstFreq_mem_Icc k).1
    calc ((1 : ℕ) : ℝ) / multiModalToneburstFreq k
        ≤ ((1 : ℕ) : ℝ) / (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hlo
      _ = 4 := by norm_num
  exact ⟨hmem.1, hmem.2.trans hdur⟩

/-- Sixteen-toneburst finite-element linear superposition: if each `U k` solves
`IsCentralDiffFEStep` under the `k`-th single-cycle Hann toneburst forcing at
`multiModalToneburstFreq k`, then `fun n ↦ ∑ k : Fin 16, U k n` solves `IsCentralDiffFEStep`
under `broadbandExcitationSignal`. -/
theorem isCentralDiffFEStep_broadband_sum {I : Type*} [Fintype I]
    {M C K : Matrix I I ℝ} {dt : ℝ} {load : I → ℝ} {U : Fin 16 → ℤ → I → ℝ} {m : ℤ}
    (h : ∀ k : Fin 16, IsCentralDiffFEStep M C K dt
      (fun n i ↦ hannToneburst 1 (multiModalToneburstFreq k) 0 ((n : ℝ) * dt) * load i)
      (U k) m) :
    IsCentralDiffFEStep M C K dt
      (fun n i ↦ broadbandExcitationSignal ((n : ℝ) * dt) * load i)
      (fun n ↦ ∑ k : Fin 16, U k n) m := by
  have hsum := IsCentralDiffFEStep.sum (s := Finset.univ)
    (F := fun k n i ↦ hannToneburst 1 (multiModalToneburstFreq k) 0 ((n : ℝ) * dt) * load i)
    (U := U) (m := m) fun k _ ↦ h k
  have hF : (fun (n : ℤ) ↦ ∑ k : Fin 16,
      fun i ↦ hannToneburst 1 (multiModalToneburstFreq k) 0 ((n : ℝ) * dt) * load i) =
      fun (n : ℤ) i ↦ broadbandExcitationSignal ((n : ℝ) * dt) * load i := by
    ext n i
    simp only [Finset.sum_apply, broadbandExcitationSignal_apply, Finset.sum_mul]
  rwa [hF] at hsum

/-- Single-mode narrowband excitation signal at a source node modulated by the complex mode-shape
displacement value `modeVal : ℂ` at central frequency `fc` over `nCycles` cycles. -/
noncomputable def modeModulatedToneburst (nCycles : ℕ) (fc : ℝ) (modeVal : ℂ) (t : ℝ) : ℝ :=
  hannWindow ((nCycles : ℝ) / fc) t *
    (modeVal * Complex.exp (Complex.I * (2 * Real.pi * fc * t : ℂ))).re

/-- Function-level definitional formula for `modeModulatedToneburst`. -/
lemma modeModulatedToneburst_def (nCycles : ℕ) (fc : ℝ) (modeVal : ℂ) :
    modeModulatedToneburst nCycles fc modeVal = fun t ↦
      hannWindow ((nCycles : ℝ) / fc) t *
        (modeVal * Complex.exp (Complex.I * (2 * Real.pi * fc * t : ℂ))).re := by rfl

/-- Pointwise evaluation of `modeModulatedToneburst`. -/
@[simp, grind =] lemma modeModulatedToneburst_apply (nCycles : ℕ) (fc : ℝ) (modeVal : ℂ)
    (t : ℝ) :
    modeModulatedToneburst nCycles fc modeVal t =
      hannWindow ((nCycles : ℝ) / fc) t *
        (modeVal * Complex.exp (Complex.I * (2 * Real.pi * fc * t : ℂ))).re := by rfl

/-- Additivity of `modeModulatedToneburst` with respect to the complex mode-shape value. -/
theorem modeModulatedToneburst_add (nCycles : ℕ) (fc : ℝ) (u v : ℂ) (t : ℝ) :
    modeModulatedToneburst nCycles fc (u + v) t =
      modeModulatedToneburst nCycles fc u t + modeModulatedToneburst nCycles fc v t := by
  simp only [modeModulatedToneburst_apply, add_mul, Complex.add_re, mul_add]

/-- Real scalar homogeneity of `modeModulatedToneburst` in `modeVal`. -/
theorem modeModulatedToneburst_smul (nCycles : ℕ) (fc c : ℝ) (u : ℂ) (t : ℝ) :
    modeModulatedToneburst nCycles fc (c • u) t = c * modeModulatedToneburst nCycles fc u t := by
  simp only [modeModulatedToneburst_apply, Complex.real_smul, mul_assoc, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring

/-- Norm bound `|modeModulatedToneburst nCycles fc modeVal t| ≤ ‖modeVal‖`. -/
theorem abs_modeModulatedToneburst_le_norm (nCycles : ℕ) (fc : ℝ) (modeVal : ℂ) (t : ℝ) :
    |modeModulatedToneburst nCycles fc modeVal t| ≤ ‖modeVal‖ := by
  rw [modeModulatedToneburst_apply, abs_mul]
  have hexp : Complex.I * (2 * Real.pi * fc * t : ℂ) =
      ((2 * Real.pi * fc * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hre : |(modeVal * Complex.exp (Complex.I * (2 * Real.pi * fc * t : ℂ))).re| ≤
      ‖modeVal‖ := by
    calc |(modeVal * Complex.exp (Complex.I * (2 * Real.pi * fc * t : ℂ))).re|
        ≤ ‖modeVal * Complex.exp (Complex.I * (2 * Real.pi * fc * t : ℂ))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖modeVal‖ * ‖Complex.exp (((2 * Real.pi * fc * t : ℝ) : ℂ) * Complex.I)‖ := by
          rw [hexp, norm_mul]
      _ = ‖modeVal‖ := by rw [Complex.norm_exp_ofReal_mul_I, mul_one]
  calc |hannWindow ((nCycles : ℝ) / fc) t| *
        |(modeVal * Complex.exp (Complex.I * (2 * Real.pi * fc * t : ℂ))).re|
      ≤ 1 * ‖modeVal‖ := mul_le_mul (abs_hannWindow_le_one _ _) hre (abs_nonneg _) zero_le_one
    _ = ‖modeVal‖ := one_mul _

/-- Polar amplitude-phase decomposition: when `modeVal = A * exp(i φ)` for `A, φ ∈ ℝ`,
`modeModulatedToneburst` equals `A * hannToneburst nCycles fc φ t`. -/
theorem modeModulatedToneburst_polar (nCycles : ℕ) (fc A φ t : ℝ) :
    modeModulatedToneburst nCycles fc ((A : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) t =
      A * hannToneburst nCycles fc φ t := by
  rw [modeModulatedToneburst_apply, hannToneburst_apply]
  have hprod : (A : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
      Complex.exp (Complex.I * (2 * Real.pi * fc * t : ℂ)) =
      (A : ℂ) * Complex.exp (((2 * Real.pi * fc * t + φ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]; ring

/-- Orthogonal two-component planar source-node excitation `(u_x, u_y)` modulated by a complex
mode-shape vector `modeDisp : Fin 2 → ℂ`. -/
noncomputable def planarModeExcitation (nCycles : ℕ) (fc : ℝ) (modeDisp : Fin 2 → ℂ) (t : ℝ) :
    Fin 2 → ℝ :=
  fun i ↦ modeModulatedToneburst nCycles fc (modeDisp i) t

/-- Vector-level definitional formula for `planarModeExcitation`. -/
lemma planarModeExcitation_def (nCycles : ℕ) (fc : ℝ) (modeDisp : Fin 2 → ℂ) (t : ℝ) :
    planarModeExcitation nCycles fc modeDisp t =
      fun i ↦ modeModulatedToneburst nCycles fc (modeDisp i) t := by rfl

/-- Componentwise evaluation of `planarModeExcitation`. -/
@[simp, grind =] lemma planarModeExcitation_apply (nCycles : ℕ) (fc : ℝ) (modeDisp : Fin 2 → ℂ)
    (t : ℝ) (i : Fin 2) :
    planarModeExcitation nCycles fc modeDisp t i =
      modeModulatedToneburst nCycles fc (modeDisp i) t := by rfl

/-- Summing single-cycle `planarModeExcitation` with unit in-phase mode vector `fun _ ↦ 1` over
all sixteen central frequencies reproduces `broadbandExcitationSignal` in both `x` and `y`. -/
theorem sum_planarModeExcitation_ones (t : ℝ) (i : Fin 2) :
    (∑ k : Fin 16, planarModeExcitation 1 (multiModalToneburstFreq k) (fun _ ↦ 1) t i) =
      broadbandExcitationSignal t := by
  rw [broadbandExcitationSignal_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
  simpa only [planarModeExcitation_apply, h1, one_mul] using
    modeModulatedToneburst_polar 1 (multiModalToneburstFreq k) 1 0 t

/-- Transverse placement of the multi-modal monitor line `y = 2` mm for
`epoxyAluminiumWaveguide`: strictly inside the exterior aluminium slab `(d, d + 5)` and outside
the waveguide core `[-d, d]`. -/
theorem epoxyAluminiumWaveguide_monitor_multimodal :
    epoxyAluminiumWaveguide.halfThickness < (2 : ℝ) ∧
      (2 : ℝ) < epoxyAluminiumWaveguide.halfThickness + 5 ∧
      (2 : ℝ) ∉ Set.Icc (-epoxyAluminiumWaveguide.halfThickness)
        epoxyAluminiumWaveguide.halfThickness := by
  simp [epoxyAluminiumWaveguide_halfThickness]; norm_num

/-- Transverse placement of the `1.03` MHz shear-leaky single-mode monitor line `y = 5` mm for
`epoxyAluminiumWaveguide`: strictly inside the exterior aluminium slab `(d, d + 5)` and outside
the waveguide core `[-d, d]`. -/
theorem epoxyAluminiumWaveguide_monitor_shearLeaky :
    epoxyAluminiumWaveguide.halfThickness < (5 : ℝ) ∧
      (5 : ℝ) < epoxyAluminiumWaveguide.halfThickness + 5 ∧
      (5 : ℝ) ∉ Set.Icc (-epoxyAluminiumWaveguide.halfThickness)
        epoxyAluminiumWaveguide.halfThickness := by
  simp [epoxyAluminiumWaveguide_halfThickness]; norm_num

/-- Transverse placement of the `3.53` MHz non-leaky single-mode monitor line `y = 0` mm for
`epoxyAluminiumWaveguide`: at the exact midpoint of the interfaces and strictly inside `(-d, d)`.
-/
theorem epoxyAluminiumWaveguide_monitor_nonRadiating :
    (0 : ℝ) = (epoxyAluminiumWaveguide.interfaceCoord 0 +
        epoxyAluminiumWaveguide.interfaceCoord 1) / 2 ∧
      (0 : ℝ) ∈ Set.Ioo (-epoxyAluminiumWaveguide.halfThickness)
        epoxyAluminiumWaveguide.halfThickness := by
  simp [epoxyAluminiumWaveguide_halfThickness]

private lemma modeModulatedToneburst_window_props (nCycles : ℕ) (fc : ℝ) (modeVal : ℂ) :
    modeModulatedToneburst nCycles fc modeVal 0 = 0 ∧
      modeModulatedToneburst nCycles fc modeVal ((nCycles : ℝ) / fc) = 0 ∧
      (∀ t ∉ Set.Icc 0 ((nCycles : ℝ) / fc), modeModulatedToneburst nCycles fc modeVal t = 0) ∧
      (∀ t : ℝ, |modeModulatedToneburst nCycles fc modeVal t| ≤ ‖modeVal‖) :=
  ⟨by rw [modeModulatedToneburst_apply, hannWindow_zero, zero_mul],
    by rw [modeModulatedToneburst_apply, hannWindow_self, zero_mul],
    fun _ ht ↦ by rw [modeModulatedToneburst_apply, hannWindow_eq_zero_of_not_mem_Icc ht, zero_mul],
    fun t ↦ abs_modeModulatedToneburst_le_norm nCycles fc modeVal t⟩

/-- Concrete `11`-cycle single-mode narrowband excitation specification for the shear-leaky
epoxy–aluminium mode at `fc = 1.03` MHz (`103 / 100`): exact window duration `11 / fc`,
endpoint vanishing at `t = 0` and `t = 11 / fc`, vanishing outside `[0, 11 / fc]`, and amplitude
bound `|modeModulatedToneburst 11 fc modeVal t| ≤ ‖modeVal‖`. -/
theorem epoxyAluminium_shearLeaky_modeExcitation_spec (modeVal : ℂ) :
    let fc : ℝ := 103 / 100
    (11 : ℝ) / fc = 1100 / 103 ∧
      modeModulatedToneburst 11 fc modeVal 0 = 0 ∧
      modeModulatedToneburst 11 fc modeVal (1100 / 103) = 0 ∧
      (∀ t ∉ Set.Icc (0 : ℝ) (1100 / 103), modeModulatedToneburst 11 fc modeVal t = 0) ∧
      (∀ t : ℝ, |modeModulatedToneburst 11 fc modeVal t| ≤ ‖modeVal‖) := by
  intro fc
  have hdur : (11 : ℝ) / fc = 1100 / 103 := by dsimp only [fc]; norm_num
  have hdurNat : ((11 : ℕ) : ℝ) / fc = 1100 / 103 := by dsimp only [fc]; norm_num
  obtain ⟨hz, he, hout, hbd⟩ := modeModulatedToneburst_window_props 11 fc modeVal
  exact ⟨hdur, hz, hdurNat ▸ he, fun t ht ↦ hout t (hdurNat ▸ ht), hbd⟩

/-- Concrete `11`-cycle single-mode narrowband excitation specification for the non-leaky
epoxy–aluminium mode at `fc = 3.53` MHz (`353 / 100`): exact window duration `11 / fc`,
endpoint vanishing at `t = 0` and `t = 11 / fc`, vanishing outside `[0, 11 / fc]`, and amplitude
bound `|modeModulatedToneburst 11 fc modeVal t| ≤ ‖modeVal‖`. -/
theorem epoxyAluminium_nonLeaky_modeExcitation_spec (modeVal : ℂ) :
    let fc : ℝ := 353 / 100
    (11 : ℝ) / fc = 1100 / 353 ∧
      modeModulatedToneburst 11 fc modeVal 0 = 0 ∧
      modeModulatedToneburst 11 fc modeVal (1100 / 353) = 0 ∧
      (∀ t ∉ Set.Icc (0 : ℝ) (1100 / 353), modeModulatedToneburst 11 fc modeVal t = 0) ∧
      (∀ t : ℝ, |modeModulatedToneburst 11 fc modeVal t| ≤ ‖modeVal‖) := by
  intro fc
  have hdur : (11 : ℝ) / fc = 1100 / 353 := by dsimp only [fc]; norm_num
  have hdurNat : ((11 : ℕ) : ℝ) / fc = 1100 / 353 := by dsimp only [fc]; norm_num
  obtain ⟨hz, he, hout, hbd⟩ := modeModulatedToneburst_window_props 11 fc modeVal
  exact ⟨hdur, hz, hdurNat ▸ he, fun t ht ↦ hout t (hdurNat ▸ ht), hbd⟩

/-! ### 2D-FFT Monitor Post-Processing and Max-Amplitude Normalization -/

section MonitorFFT

variable {Nx Nt : ℕ} [NeZero Nx] [NeZero Nt]

/-- Maximum spectral amplitude `max_q ‖dft2D S q‖` of a discrete spacetime monitor array
`S : ZMod Nx × ZMod Nt → ℂ`. -/
noncomputable def maxMonitorSpectrumAmp (S : ZMod Nx × ZMod Nt → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ‖ZMod.dft2D S q‖)

/-- Function-level definitional formula for `maxMonitorSpectrumAmp`. -/
lemma maxMonitorSpectrumAmp_def : maxMonitorSpectrumAmp (Nx := Nx) (Nt := Nt) =
    fun S ↦ Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ‖ZMod.dft2D S q‖) := by rfl

/-- Pointwise evaluation of `maxMonitorSpectrumAmp`. -/
@[simp, grind =] lemma maxMonitorSpectrumAmp_apply (S : ZMod Nx × ZMod Nt → ℂ) :
    maxMonitorSpectrumAmp S =
      Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ‖ZMod.dft2D S q‖) := by rfl

/-- Normalized 2D-FFT amplitude spectrum `‖dft2D S q‖ / maxMonitorSpectrumAmp S` in `(k_x, ω)`
index space. -/
noncomputable def normalizedMonitorSpectrum (S : ZMod Nx × ZMod Nt → ℂ)
    (q : ZMod Nx × ZMod Nt) : ℝ :=
  ‖ZMod.dft2D S q‖ / maxMonitorSpectrumAmp S

/-- Function-level definitional formula for `normalizedMonitorSpectrum`. -/
lemma normalizedMonitorSpectrum_def (S : ZMod Nx × ZMod Nt → ℂ) :
    normalizedMonitorSpectrum S = fun q ↦ ‖ZMod.dft2D S q‖ / maxMonitorSpectrumAmp S := by rfl

/-- Pointwise evaluation of `normalizedMonitorSpectrum`. -/
@[simp, grind =] lemma normalizedMonitorSpectrum_apply (S : ZMod Nx × ZMod Nt → ℂ)
    (q : ZMod Nx × ZMod Nt) :
    normalizedMonitorSpectrum S q = ‖ZMod.dft2D S q‖ / maxMonitorSpectrumAmp S := by rfl

/-- Every 2D-FFT bin magnitude is bounded above by `maxMonitorSpectrumAmp S`. -/
theorem norm_dft2D_le_maxMonitorSpectrumAmp (S : ZMod Nx × ZMod Nt → ℂ)
    (q : ZMod Nx × ZMod Nt) : ‖ZMod.dft2D S q‖ ≤ maxMonitorSpectrumAmp S := by
  rw [maxMonitorSpectrumAmp_apply]
  exact Finset.le_sup' (fun r ↦ ‖ZMod.dft2D S r‖) (Finset.mem_univ q)

/-- Attainment of `maxMonitorSpectrumAmp S` at some wavenumber-frequency bin `q₀`. -/
theorem exists_norm_dft2D_eq_maxMonitorSpectrumAmp (S : ZMod Nx × ZMod Nt → ℂ) :
    ∃ q₀ : ZMod Nx × ZMod Nt, ‖ZMod.dft2D S q₀‖ = maxMonitorSpectrumAmp S := by
  obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun q ↦ ‖ZMod.dft2D S q‖)
  exact ⟨q₀, hq₀.symm⟩

/-- Nonnegativity `0 ≤ maxMonitorSpectrumAmp S`. -/
theorem maxMonitorSpectrumAmp_nonneg (S : ZMod Nx × ZMod Nt → ℂ) :
    0 ≤ maxMonitorSpectrumAmp S := (norm_nonneg _).trans (norm_dft2D_le_maxMonitorSpectrumAmp S 0)

/-- Vanishing of `maxMonitorSpectrumAmp` on the zero monitor signal. -/
theorem maxMonitorSpectrumAmp_zero : maxMonitorSpectrumAmp (0 : ZMod Nx × ZMod Nt → ℂ) = 0 := by
  refine le_antisymm ?_ (maxMonitorSpectrumAmp_nonneg 0)
  rw [maxMonitorSpectrumAmp_apply]; exact Finset.sup'_le _ _ fun q _ ↦ by simp

/-- `maxMonitorSpectrumAmp S = 0` if and only if `S = 0` (by linear invertibility of
`ZMod.dft2D`). -/
theorem maxMonitorSpectrumAmp_eq_zero_iff (S : ZMod Nx × ZMod Nt → ℂ) :
    maxMonitorSpectrumAmp S = 0 ↔ S = 0 := by
  refine ⟨fun h0 ↦ ZMod.dft2D.map_eq_zero_iff.mp ?_, fun h ↦ h ▸ maxMonitorSpectrumAmp_zero⟩
  ext q; exact norm_le_zero_iff.mp ((norm_dft2D_le_maxMonitorSpectrumAmp S q).trans h0.le)

/-- Sharp positivity `0 < maxMonitorSpectrumAmp S ↔ S ≠ 0`. -/
theorem maxMonitorSpectrumAmp_pos_iff (S : ZMod Nx × ZMod Nt → ℂ) :
    0 < maxMonitorSpectrumAmp S ↔ S ≠ 0 := by
  rw [(maxMonitorSpectrumAmp_nonneg S).lt_iff_ne', ne_eq, maxMonitorSpectrumAmp_eq_zero_iff]

/-- Norm homogeneity `maxMonitorSpectrumAmp (c • S) = ‖c‖ * maxMonitorSpectrumAmp S`. -/
theorem maxMonitorSpectrumAmp_smul (c : ℂ) (S : ZMod Nx × ZMod Nt → ℂ) :
    maxMonitorSpectrumAmp (c • S) = ‖c‖ * maxMonitorSpectrumAmp S := by
  refine le_antisymm ?_ ?_
  · rw [maxMonitorSpectrumAmp_apply]; refine Finset.sup'_le _ _ fun q _ ↦ ?_
    rw [ZMod.dft2D.map_smul, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_dft2D_le_maxMonitorSpectrumAmp S q) (norm_nonneg c)
  · obtain ⟨q₀, hq₀⟩ := exists_norm_dft2D_eq_maxMonitorSpectrumAmp S
    calc ‖c‖ * maxMonitorSpectrumAmp S
        = ‖ZMod.dft2D (c • S) q₀‖ := by
          rw [← hq₀, ZMod.dft2D.map_smul, Pi.smul_apply, norm_smul]
      _ ≤ maxMonitorSpectrumAmp (c • S) := norm_dft2D_le_maxMonitorSpectrumAmp (c • S) q₀

/-- Nonnegativity `0 ≤ normalizedMonitorSpectrum S q` for every bin `q`. -/
theorem normalizedMonitorSpectrum_nonneg (S : ZMod Nx × ZMod Nt → ℂ) (q : ZMod Nx × ZMod Nt) :
    0 ≤ normalizedMonitorSpectrum S q := by
  rw [normalizedMonitorSpectrum_apply]
  exact div_nonneg (norm_nonneg _) (maxMonitorSpectrumAmp_nonneg S)

/-- Unit upper bound `normalizedMonitorSpectrum S q ≤ 1` for every bin `q`. -/
theorem normalizedMonitorSpectrum_le_one (S : ZMod Nx × ZMod Nt → ℂ) (q : ZMod Nx × ZMod Nt) :
    normalizedMonitorSpectrum S q ≤ 1 := by
  by_cases hS : S = 0
  · subst hS; simp [normalizedMonitorSpectrum_apply]
  · rw [normalizedMonitorSpectrum_apply, div_le_one ((maxMonitorSpectrumAmp_pos_iff S).mpr hS)]
    exact norm_dft2D_le_maxMonitorSpectrumAmp S q

/-- Peak attainment: every nonzero monitor signal `S ≠ 0` achieves normalized amplitude `1` at
some wavenumber-frequency bin `q₀`. -/
theorem exists_normalizedMonitorSpectrum_eq_one {S : ZMod Nx × ZMod Nt → ℂ} (hS : S ≠ 0) :
    ∃ q₀ : ZMod Nx × ZMod Nt, normalizedMonitorSpectrum S q₀ = 1 := by
  obtain ⟨q₀, hq₀⟩ := exists_norm_dft2D_eq_maxMonitorSpectrumAmp S
  have hpos : 0 < maxMonitorSpectrumAmp S := (maxMonitorSpectrumAmp_pos_iff S).mpr hS
  exact ⟨q₀, by rw [normalizedMonitorSpectrum_apply, hq₀, div_self hpos.ne']⟩

/-- Scale invariance of `normalizedMonitorSpectrum` under nonzero complex scaling `c ≠ 0`. -/
theorem normalizedMonitorSpectrum_smul {c : ℂ} (hc : c ≠ 0) (S : ZMod Nx × ZMod Nt → ℂ) :
    normalizedMonitorSpectrum (c • S) = normalizedMonitorSpectrum S := by
  ext q
  rw [normalizedMonitorSpectrum_apply, normalizedMonitorSpectrum_apply, ZMod.dft2D.map_smul,
    Pi.smul_apply, norm_smul, maxMonitorSpectrumAmp_smul,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

/-- Inversion symmetry of `normalizedMonitorSpectrum` for real spacetime monitor signals. -/
theorem normalizedMonitorSpectrum_real_neg (u : ZMod Nx × ZMod Nt → ℝ) (q : ZMod Nx × ZMod Nt) :
    normalizedMonitorSpectrum (fun p ↦ (u p : ℂ)) (-q) =
      normalizedMonitorSpectrum (fun p ↦ (u p : ℂ)) q := by
  rw [normalizedMonitorSpectrum_apply, normalizedMonitorSpectrum_apply, ZMod.dft2D_real_neg,
    norm_star]

/-- Discrete single-mode spacetime plane wave `stdAddChar(m * k₀) * stdAddChar(n * l₀)` at
wavenumber bin `k₀` and frequency bin `l₀`. -/
noncomputable def discretePlaneWave (k₀ : ZMod Nx) (l₀ : ZMod Nt) (p : ZMod Nx × ZMod Nt) : ℂ :=
  ZMod.stdAddChar (p.1 * k₀) * ZMod.stdAddChar (p.2 * l₀)

/-- Function-level definitional formula for `discretePlaneWave`. -/
lemma discretePlaneWave_def (k₀ : ZMod Nx) (l₀ : ZMod Nt) : discretePlaneWave k₀ l₀ =
    fun p ↦ ZMod.stdAddChar (p.1 * k₀) * ZMod.stdAddChar (p.2 * l₀) := by rfl

/-- Pointwise evaluation of `discretePlaneWave`. -/
@[simp, grind =] lemma discretePlaneWave_apply (k₀ : ZMod Nx) (l₀ : ZMod Nt)
    (p : ZMod Nx × ZMod Nt) :
    discretePlaneWave k₀ l₀ p = ZMod.stdAddChar (p.1 * k₀) * ZMod.stdAddChar (p.2 * l₀) := by rfl

/-- Exact 2D-FFT localization of `discretePlaneWave k₀ l₀`: `dft2D` vanishes at all bins except
`q = (k₀, l₀)`, where it equals `Nx * Nt`. -/
theorem dft2D_discretePlaneWave (k₀ : ZMod Nx) (l₀ : ZMod Nt) (q : ZMod Nx × ZMod Nt) :
    ZMod.dft2D (discretePlaneWave k₀ l₀) q = if q = (k₀, l₀) then (Nx * Nt : ℂ) else 0 := by
  let Y : ZMod Nx × ZMod Nt → ℂ := fun r ↦ if r = (k₀, l₀) then (Nx * Nt : ℂ) else 0
  have hN : ((Nx * Nt : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne Nx) (NeZero.ne Nt))
  have hsymm : discretePlaneWave k₀ l₀ = ZMod.dft2D.symm Y := by
    ext p
    rw [discretePlaneWave_apply, ZMod.dft2D_symm_apply]
    have hsum : (∑ r : ZMod Nx × ZMod Nt,
        (ZMod.stdAddChar (p.1 * r.1) * ZMod.stdAddChar (p.2 * r.2)) • Y r) =
        ((Nx * Nt : ℕ) : ℂ) * (ZMod.stdAddChar (p.1 * k₀) * ZMod.stdAddChar (p.2 * l₀)) := by
      have hite : ∀ r : ZMod Nx × ZMod Nt,
          (ZMod.stdAddChar (p.1 * r.1) * ZMod.stdAddChar (p.2 * r.2)) • Y r =
            if r = (k₀, l₀) then
              ((Nx * Nt : ℕ) : ℂ) * (ZMod.stdAddChar (p.1 * k₀) * ZMod.stdAddChar (p.2 * l₀))
            else 0 := by
        intro r; dsimp only [Y]; split_ifs with hr
        · subst hr; simp only [smul_eq_mul, Nat.cast_mul]; ring
        · simp
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum, smul_eq_mul, inv_mul_cancel_left₀ hN]
  have hval := congrFun (ZMod.dft2D.apply_symm_apply Y) q
  rwa [← hsymm] at hval

/-- Maximum 2D-FFT amplitude `maxMonitorSpectrumAmp (discretePlaneWave k₀ l₀) = Nx * Nt`. -/
theorem maxMonitorSpectrumAmp_discretePlaneWave (k₀ : ZMod Nx) (l₀ : ZMod Nt) :
    maxMonitorSpectrumAmp (discretePlaneWave k₀ l₀) = Nx * Nt := by
  have hN_nonneg : (0 : ℝ) ≤ Nx * Nt := by positivity
  have hnormN : ‖(Nx * Nt : ℂ)‖ = (Nx * Nt : ℝ) := by
    rw [← Nat.cast_mul, Complex.norm_natCast, Nat.cast_mul]
  refine le_antisymm ?_ ?_
  · rw [maxMonitorSpectrumAmp_apply]; refine Finset.sup'_le _ _ fun q _ ↦ ?_
    rw [dft2D_discretePlaneWave]; split_ifs
    · exact hnormN.le
    · simpa using hN_nonneg
  · calc (Nx * Nt : ℝ)
        = ‖ZMod.dft2D (discretePlaneWave k₀ l₀) (k₀, l₀)‖ := by
          simp only [dft2D_discretePlaneWave, ↓reduceIte, hnormN]
      _ ≤ maxMonitorSpectrumAmp (discretePlaneWave k₀ l₀) :=
          norm_dft2D_le_maxMonitorSpectrumAmp _ (k₀, l₀)

/-- Exact Kronecker-delta normalized 2D-FFT spectrum of `discretePlaneWave k₀ l₀`: unit peak `1`
at `(k₀, l₀)` and `0` everywhere else. -/
theorem normalizedMonitorSpectrum_discretePlaneWave (k₀ : ZMod Nx) (l₀ : ZMod Nt)
    (q : ZMod Nx × ZMod Nt) :
    normalizedMonitorSpectrum (discretePlaneWave k₀ l₀) q = if q = (k₀, l₀) then 1 else 0 := by
  have hpos : (0 : ℝ) < Nx * Nt :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos Nx)) (Nat.cast_pos.mpr (NeZero.pos Nt))
  rw [normalizedMonitorSpectrum_apply, dft2D_discretePlaneWave,
    maxMonitorSpectrumAmp_discretePlaneWave]
  split_ifs
  · rw [← Nat.cast_mul, Complex.norm_natCast, Nat.cast_mul, div_self hpos.ne']
  · simp

/-- Concrete `ZMod 4 × ZMod 6` plane-wave witness at bin `(1, 2)` isolating peak `1` at `(1, 2)`
and `0` at `(0, 0)`. -/
theorem normalizedMonitorSpectrum_discretePlaneWave_four_six :
    maxMonitorSpectrumAmp (discretePlaneWave (1 : ZMod 4) (2 : ZMod 6)) = 24 ∧
      normalizedMonitorSpectrum (discretePlaneWave (1 : ZMod 4) (2 : ZMod 6)) (1, 2) = 1 ∧
      normalizedMonitorSpectrum (discretePlaneWave (1 : ZMod 4) (2 : ZMod 6)) (0, 0) = 0 := by
  rw [maxMonitorSpectrumAmp_discretePlaneWave, normalizedMonitorSpectrum_discretePlaneWave,
    normalizedMonitorSpectrum_discretePlaneWave]
  refine ⟨by norm_num, by simp, ite_eq_right_iff.mpr fun h ↦ ?_⟩
  exact absurd (congrArg Prod.fst h) (by decide)

end MonitorFFT

end Papers.arxiv_2306_10064
