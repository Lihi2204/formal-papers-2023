module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ertugrul Basar, "Kirchhoff Meets Johnson:
   In Pursuit of Unconditionally Secure Communication", arXiv:2312.02042 (v1),
   https://arxiv.org/abs/2312.02042, DOI: https://doi.org/10.1002/eng2.12958. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02042.KLJNCircuit

import PaperLib.Probability.Concentration.SubGamma
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Wireless Thermal Noise Modulation (`TherMod`) and Noise Loop Modulation

Formalization under standard Lean axioms of wireless Thermal Noise Modulation (`TherMod`) and
full-duplex wireless Noise Loop Modulation as presented in Section VII (*Noise is in the Air*) and
Figure 7 (`TherMod.pdf`) of Ertugrul Basar, *"Kirchhoff Meets Johnson: In Pursuit of Unconditionally
Secure Communication"*, `arXiv:2312.02042v1`.

## Main declarations

- **Wireless `TherMod` Link Parameters & Baseband Variances**:
  `TherModLink`, `TherModLink.toKLJNCircuit`, `TherModLink.resHigh_pos`,
  `TherModLink.txSourceVar`, `TherModLink.txSourceVar_def`, `TherModLink.txSourceVar_false`,
  `TherModLink.txSourceVar_true`, `TherModLink.txSourceVar_eq_kljnSourceNoiseVar`,
  `TherModLink.txSourceVar_pos`, `TherModLink.txSourceVar_nonneg`,
  `TherModLink.txSourceVar_false_lt_true`, `TherModLink.basebandVar`,
  `TherModLink.basebandVar_def`, `TherModLink.basebandVar_false`,
  `TherModLink.basebandVar_true`, `TherModLink.basebandVar_pos`,
  `TherModLink.basebandVar_nonneg`, `TherModLink.basebandComponentVar`,
  `TherModLink.basebandComponentVar_def`, `TherModLink.basebandComponentVar_pos`,
  `TherModLink.basebandComponentVar_nonneg`, `TherModLink.basebandComponentVarNN`,
  `TherModLink.coe_basebandComponentVarNN`, `TherModLink.basebandComponentVarNN_pos`,
  `TherModLink.basebandVar_false_lt_true`, `TherModLink.basebandVar_sub_eq`.
- **Complex Baseband Sample Variance Estimator & Exponential BEP Decay**:
  `thermodSampleVar`, `thermodSampleVar_def`, `thermodSampleVar_zero`,
  `thermodSampleVar_nonneg`, `integral_thermodSampleVar`, `thermodDetect`,
  `thermodDetect_def`, `thermodDetect_eq_true_iff`, `thermodDetect_eq_false_iff`,
  `thermodDetect_noiseless`, `thermodDecayRate`, `thermodDecayRate_def`,
  `thermodDecayRate_pos`, `thermod_bep_le_exp`, `thermod_bep_exponential_decay`,
  `thermodBasebandLaw`, `thermodBasebandLaw_def`, `thermodCanonicalLaw`,
  `thermodCanonicalLaw_def`, `thermodCanonical_bep_exponential_decay`.
- **Eavesdropper Distinguishability in One-Way `TherMod` vs. Full-Duplex Noise Loop Secrecy**:
  `TherModLink.eavesdropperLink`, `thermod_eavesdropper_bep_decay`,
  `thermod_eavesdropper_midpoint_bep_decay`,
  `kljn_mixed_indistinguishable_vs_thermod_distinguishable`,
  `noiseLoopObservable`, `noiseLoopObservable_def`, `hasLaw_noiseLoopObservable`,
  `map_noiseLoopObservable_eq`, `map_noiseLoopObservable_mixed_symm`,
  `noiseLoop_alice_cancel`, `noiseLoop_bob_cancel`, `noiseLoop_alice_decode`,
  `noiseLoop_bob_decode`, `noiseLoop_secrecy_indepFun`,
  `noiseLoop_secrecy_mutualInfo_eq_zero`.
- **Room-Temperature Intended-Domain Witness**:
  `roomTempTherModLink`, `roomTempTherModLink_toKLJNCircuit`,
  `roomTempTherModLink_basebandVar_lt`, `roomTempTherModLink_basebandVar_sub_eq`,
  `roomTempTherModLink_detect_noiseless`, `roomTempTherModLink_decayRate_pos`,
  `roomTempTherModLink_bep_decay`, `noiseLoopCanonical_secrecy_verified`.

## Source correspondence

Corresponds to `nsr_sample.tex` (`arXiv:2312.02042v1`), Section VII
(*Noise is in the Air*, lines 471–480) and Figure 7 (`TherMod.pdf`, lines 455–461):
- Two-resistor thermal noise index modulation ($0 \mapsto R_L$ with PSD $4 k T R_L$,
  $1 \mapsto R_H$ with PSD $4 k T R_H$) over a line-of-sight wireless link with channel gain $g_B$
  and SDR receiver noise variance $\sigma_{\mathrm{rx}}^2$, yielding expected complex baseband
  variances $\tilde{\sigma}_0^2 < \tilde{\sigma}_1^2$ and separation
  $\tilde{\sigma}_1^2 - \tilde{\sigma}_0^2 = 4 k T g_B (R_H - R_L) \Delta f > 0$.
- Complex baseband sample variance estimator
  $\hat{\sigma}_s^2 = \frac{1}{N} \sum_{n=1}^N |s_B[n]|^2 = \frac{1}{N} \sum_{n=1}^N (s_I[n]^2 +
  s_Q[n]^2)$, unbiasedness $\mathbb{E}[\hat{\sigma}_s^2] = \tilde{\sigma}_b^2$, threshold
  comparator $\hat{\sigma}_s^2 \lessgtr \gamma$, and exponential decay of the bit error
  probability $\mathrm{BEP} \le 2 \exp(-2 r N)$ via sub-gamma concentration on $2 N$ real I/Q
  chi-squared degrees of freedom.
- Absence of unconditional secrecy in one-way `TherMod` (any passive wireless eavesdropper with
  positive channel gain $g_E > 0$ also enjoys exponential BEP decay, in contrast to KLJN where
  `01` and `10` share identical wire voltage variance) versus full-duplex wireless Noise Loop
  Modulation (identical Gaussian observable law across all four bit pairs `(bA, bB)` for any
  external observer together with exact self-interference cancellation by Alice and Bob).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2312_02042

section LinkParameters

/-- Physical and wireless channel parameters of a Thermal Noise Modulation (`TherMod`) link:
Boltzmann constant $k > 0$, noise temperature $T > 0$, noise bandwidth $\Delta f > 0$,
low/high resistors $0 < R_L < R_H$, positive wireless channel power gain $g_B > 0$, and
receiver chain additive noise variance $\sigma_{\mathrm{rx}}^2 \ge 0$. -/
@[ext]
structure TherModLink where
  /-- Boltzmann constant $k$ (in $\mathrm{J}/\mathrm{K}$). -/
  boltzmannK : ℝ
  /-- Absolute noise temperature $T$ (in $\mathrm{K}$). -/
  temperature : ℝ
  /-- Noise bandwidth $\Delta f$ (in $\mathrm{Hz}$). -/
  bandwidth : ℝ
  /-- Low-valued resistor $R_L$ representing bit `false` ($0$) (in $\Omega$). -/
  resLow : ℝ
  /-- High-valued resistor $R_H$ representing bit `true` ($1$) (in $\Omega$). -/
  resHigh : ℝ
  /-- Positive wireless channel power gain $g_B > 0$. -/
  channelGain : ℝ
  /-- Receiver chain additive noise variance $\sigma_{\mathrm{rx}}^2 \ge 0$. -/
  rxNoiseVar : ℝ
  /-- Positivity of Boltzmann's constant $k > 0$. -/
  boltzmannK_pos : 0 < boltzmannK
  /-- Positivity of absolute noise temperature $T > 0$. -/
  temperature_pos : 0 < temperature
  /-- Positivity of the noise bandwidth $\Delta f > 0$. -/
  bandwidth_pos : 0 < bandwidth
  /-- Positivity of the low resistor $R_L > 0$. -/
  resLow_pos : 0 < resLow
  /-- Strict ordering $R_L < R_H$ distinguishing bit `false` from bit `true`. -/
  resLow_lt_resHigh : resLow < resHigh
  /-- Positivity of the wireless channel power gain $g_B > 0$. -/
  channelGain_pos : 0 < channelGain
  /-- Nonnegativity of receiver chain additive noise variance $\sigma_{\mathrm{rx}}^2 \ge 0$. -/
  rxNoiseVar_nonneg : 0 ≤ rxNoiseVar

namespace TherModLink

/-- Underlying KLJN transmitter circuit parameters obtained by dropping the wireless channel gain
and receiver noise variance (corresponding to breaking the KLJN Kirchhoff loop). -/
def toKLJNCircuit (m : TherModLink) : KLJNCircuit where
  boltzmannK := m.boltzmannK
  temperature := m.temperature
  bandwidth := m.bandwidth
  resLow := m.resLow
  resHigh := m.resHigh
  boltzmannK_pos := m.boltzmannK_pos
  temperature_pos := m.temperature_pos
  bandwidth_pos := m.bandwidth_pos
  resLow_pos := m.resLow_pos
  resLow_lt_resHigh := m.resLow_lt_resHigh

/-- Positivity of the high resistor $R_H > 0$. -/
lemma resHigh_pos (m : TherModLink) : 0 < m.resHigh :=
  m.resLow_pos.trans m.resLow_lt_resHigh

/-- Transmitter thermal noise voltage variance $4 k T R_b \Delta f$ generated by switching to
resistor $R_L$ (`false`) or $R_H$ (`true`). -/
def txSourceVar (m : TherModLink) (b : Bool) : ℝ :=
  4 * m.boltzmannK * m.temperature * cond b m.resHigh m.resLow * m.bandwidth

/-- Definitional unfolding of `TherModLink.txSourceVar`. -/
lemma txSourceVar_def (m : TherModLink) (b : Bool) :
    m.txSourceVar b =
      4 * m.boltzmannK * m.temperature * cond b m.resHigh m.resLow * m.bandwidth := rfl

/-- Transmitter thermal noise variance for bit `false` ($0$): $4 k T R_L \Delta f$. -/
@[simp, grind =]
lemma txSourceVar_false (m : TherModLink) :
    m.txSourceVar false = 4 * m.boltzmannK * m.temperature * m.resLow * m.bandwidth := rfl

/-- Transmitter thermal noise variance for bit `true` ($1$): $4 k T R_H \Delta f$. -/
@[simp, grind =]
lemma txSourceVar_true (m : TherModLink) :
    m.txSourceVar true = 4 * m.boltzmannK * m.temperature * m.resHigh * m.bandwidth := rfl

/-- Agreement of the `TherMod` transmitter source variance with the single-branch KLJN source
noise variance `KLJNCircuit.sourceNoiseVar`. -/
lemma txSourceVar_eq_kljnSourceNoiseVar (m : TherModLink) (b : Bool) :
    m.txSourceVar b = m.toKLJNCircuit.sourceNoiseVar b := by
  rw [txSourceVar_def, KLJNCircuit.sourceNoiseVar_def, KLJNCircuit.resistor_def]
  rfl

/-- Positivity of the transmitter thermal noise variance for any bit `b`. -/
lemma txSourceVar_pos (m : TherModLink) (b : Bool) : 0 < m.txSourceVar b := by
  have hk := m.boltzmannK_pos
  have hT := m.temperature_pos
  have hf := m.bandwidth_pos
  cases b
  · rw [txSourceVar_false]
    have hr := m.resLow_pos
    positivity
  · rw [txSourceVar_true]
    have hr := m.resHigh_pos
    positivity

/-- Nonnegativity of the transmitter thermal noise variance for any bit `b`. -/
lemma txSourceVar_nonneg (m : TherModLink) (b : Bool) : 0 ≤ m.txSourceVar b :=
  (m.txSourceVar_pos b).le

/-- Strict ordering of transmitter thermal noise variances between bit `false` and bit `true`. -/
lemma txSourceVar_false_lt_true (m : TherModLink) :
    m.txSourceVar false < m.txSourceVar true := by
  rw [txSourceVar_false, txSourceVar_true]
  have hk := m.boltzmannK_pos
  have hT := m.temperature_pos
  have hf := m.bandwidth_pos
  have hscale : 0 < 4 * m.boltzmannK * m.temperature * m.bandwidth := by positivity
  have hlt := mul_lt_mul_of_pos_left m.resLow_lt_resHigh hscale
  linarith

/-- Expected complex baseband noise variance
$\tilde{\sigma}_b^2 = g_B \cdot \sigma_{\mathrm{tx},b}^2 + \sigma_{\mathrm{rx}}^2$
at the SDR receiver for transmitted bit `b`. -/
def basebandVar (m : TherModLink) (b : Bool) : ℝ :=
  m.channelGain * m.txSourceVar b + m.rxNoiseVar

/-- Definitional unfolding of `TherModLink.basebandVar`. -/
lemma basebandVar_def (m : TherModLink) (b : Bool) :
    m.basebandVar b = m.channelGain * m.txSourceVar b + m.rxNoiseVar := rfl

/-- Expected complex baseband noise variance $\tilde{\sigma}_0^2$ for bit `false` ($0$). -/
lemma basebandVar_false (m : TherModLink) :
    m.basebandVar false =
      m.channelGain * (4 * m.boltzmannK * m.temperature * m.resLow * m.bandwidth) +
        m.rxNoiseVar := rfl

/-- Expected complex baseband noise variance $\tilde{\sigma}_1^2$ for bit `true` ($1$). -/
lemma basebandVar_true (m : TherModLink) :
    m.basebandVar true =
      m.channelGain * (4 * m.boltzmannK * m.temperature * m.resHigh * m.bandwidth) +
        m.rxNoiseVar := rfl

/-- Positivity of the expected complex baseband noise variance $\tilde{\sigma}_b^2 > 0$. -/
lemma basebandVar_pos (m : TherModLink) (b : Bool) : 0 < m.basebandVar b := by
  rw [basebandVar_def]
  exact add_pos_of_pos_of_nonneg (mul_pos m.channelGain_pos (m.txSourceVar_pos b))
    m.rxNoiseVar_nonneg

/-- Nonnegativity of the expected complex baseband noise variance $\tilde{\sigma}_b^2 \ge 0$. -/
lemma basebandVar_nonneg (m : TherModLink) (b : Bool) : 0 ≤ m.basebandVar b :=
  (m.basebandVar_pos b).le

/-- Per-component real I/Q noise variance $\tilde{\sigma}_b^2 / 2$ of each real quadrature branch
$s_I[n]$ and $s_Q[n]$. -/
noncomputable def basebandComponentVar (m : TherModLink) (b : Bool) : ℝ :=
  m.basebandVar b / 2

/-- Definitional unfolding of `TherModLink.basebandComponentVar`. -/
lemma basebandComponentVar_def (m : TherModLink) (b : Bool) :
    m.basebandComponentVar b = m.basebandVar b / 2 := rfl

/-- Positivity of the per-component real I/Q noise variance $\tilde{\sigma}_b^2 / 2 > 0$. -/
lemma basebandComponentVar_pos (m : TherModLink) (b : Bool) : 0 < m.basebandComponentVar b :=
  half_pos (m.basebandVar_pos b)

/-- Nonnegativity of the per-component real I/Q noise variance $\tilde{\sigma}_b^2 / 2 \ge 0$. -/
lemma basebandComponentVar_nonneg (m : TherModLink) (b : Bool) : 0 ≤ m.basebandComponentVar b :=
  (m.basebandComponentVar_pos b).le

/-- Nonnegative-real per-component I/Q variance $\tilde{\sigma}_b^2 / 2 \in \mathbb{R}_{\ge 0}$
for each real Gaussian branch $s_I[n]$ and $s_Q[n]$. -/
noncomputable def basebandComponentVarNN (m : TherModLink) (b : Bool) : ℝ≥0 :=
  NNReal.mk (m.basebandVar b / 2) (m.basebandComponentVar_nonneg b)

/-- Coercion of `basebandComponentVarNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_basebandComponentVarNN (m : TherModLink) (b : Bool) :
    (m.basebandComponentVarNN b : ℝ) = m.basebandVar b / 2 := rfl

/-- Positivity of `basebandComponentVarNN` in `ℝ≥0`. -/
lemma basebandComponentVarNN_pos (m : TherModLink) (b : Bool) : 0 < m.basebandComponentVarNN b :=
  NNReal.coe_pos.mp (m.basebandComponentVar_pos b)

/-- Strict ordering of expected complex baseband noise variances
$\tilde{\sigma}_0^2 < \tilde{\sigma}_1^2$ between bit `false` ($0$) and bit `true` ($1$). -/
theorem basebandVar_false_lt_true (m : TherModLink) :
    m.basebandVar false < m.basebandVar true := by
  rw [basebandVar_def, basebandVar_def]
  exact add_lt_add_left (mul_lt_mul_of_pos_left m.txSourceVar_false_lt_true m.channelGain_pos) _

/-- Exact complex baseband noise variance separation between bit `true` ($1$) and bit `false` ($0$):
$\tilde{\sigma}_1^2 - \tilde{\sigma}_0^2 = 4 k T g_B (R_H - R_L) \Delta f > 0$. -/
theorem basebandVar_sub_eq (m : TherModLink) :
    m.basebandVar true - m.basebandVar false =
      4 * m.boltzmannK * m.temperature * m.channelGain * (m.resHigh - m.resLow) * m.bandwidth ∧
      0 < m.basebandVar true - m.basebandVar false := by
  have hdiff : m.basebandVar true - m.basebandVar false =
      4 * m.boltzmannK * m.temperature * m.channelGain * (m.resHigh - m.resLow) * m.bandwidth := by
    rw [basebandVar_true, basebandVar_false]
    ring
  exact ⟨hdiff, sub_pos.mpr m.basebandVar_false_lt_true⟩

end TherModLink

end LinkParameters

section DetectionAndConcentration

/-- Complex baseband sample variance estimator
$\hat{\sigma}_s^2 = \frac{1}{N} \sum_{n=1}^N |s_B[n]|^2 =
\frac{1}{N} \sum_{n=1}^N (s_I[n]^2 + s_Q[n]^2)$
from $N$ complex baseband I/Q sample pairs $(s_I[n], s_Q[n])$. -/
noncomputable def thermodSampleVar {Ω : Type*} (N : ℕ) (sI sQ : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, (sI n ω ^ 2 + sQ n ω ^ 2)

/-- Definitional unfolding of `thermodSampleVar`. -/
lemma thermodSampleVar_def {Ω : Type*} (N : ℕ) (sI sQ : Fin N → Ω → ℝ) (ω : Ω) :
    thermodSampleVar N sI sQ ω = (N : ℝ)⁻¹ * ∑ n : Fin N, (sI n ω ^ 2 + sQ n ω ^ 2) := rfl

/-- Vanishing of `thermodSampleVar` for zero samples ($N = 0$). -/
@[simp, grind =]
lemma thermodSampleVar_zero {Ω : Type*} (sI sQ : Fin 0 → Ω → ℝ) (ω : Ω) :
    thermodSampleVar 0 sI sQ ω = 0 := by
  simp [thermodSampleVar_def]

/-- Nonnegativity of the sample variance estimator `thermodSampleVar`. -/
lemma thermodSampleVar_nonneg {Ω : Type*} (N : ℕ) (sI sQ : Fin N → Ω → ℝ) (ω : Ω) :
    0 ≤ thermodSampleVar N sI sQ ω := by
  rw [thermodSampleVar_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun n _ ↦ add_nonneg (sq_nonneg (sI n ω)) (sq_nonneg (sQ n ω)))

private lemma integrable_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    Integrable (fun ω ↦ X ω ^ 2) P := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (P.map X) := by
    rw [hX.map_eq]
    exact (memLp_id_gaussianReal 2).integrable_sq
  exact (integrable_map_measure hint.aestronglyMeasurable hX.aemeasurable).mp hint

private lemma integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 2 ∂P = v := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (P.map X) := by
    rw [hX.map_eq]
    exact (memLp_id_gaussianReal 2).integrable_sq
  have hmap : ∫ ω, X ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v := by
    rw [← integral_map hX.aemeasurable hint.aestronglyMeasurable, hX.map_eq]
  have hvar : Var[fun x : ℝ ↦ x; gaussianReal 0 v] = v := variance_fun_id_gaussianReal
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa [hmap] using hvar

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P) ∧
      Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf' : ∀ j ∈ s, Integrable (f j) P := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    obtain ⟨hsum, hint⟩ := ih hf'
    have hfi := hf i (Finset.mem_insert_self i s)
    simp_rw [Finset.sum_insert hi]
    exact ⟨(integral_add hfi hint).trans (by rw [hsum]), hfi.add hint⟩

/-- Unbiasedness of the complex baseband sample variance estimator `thermodSampleVar`: for $N \ge 1$
and zero-mean Gaussian I/Q samples $s_I[n], s_Q[n] \sim \mathcal{N}(0, \tilde{\sigma}_b^2 / 2)$,
$\mathbb{E}[\hat{\sigma}_s^2] = \tilde{\sigma}_b^2$. -/
theorem integral_thermodSampleVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : TherModLink) (b : Bool) {N : ℕ} (hN : 1 ≤ N) (sI sQ : Fin N → Ω → ℝ)
    (hsI : ∀ n : Fin N, HasLaw (sI n) (gaussianReal 0 (m.basebandComponentVarNN b)) P)
    (hsQ : ∀ n : Fin N, HasLaw (sQ n) (gaussianReal 0 (m.basebandComponentVarNN b)) P) :
    ∫ ω, thermodSampleVar N sI sQ ω ∂P = m.basebandVar b := by
  have hintI : ∀ n : Fin N, Integrable (fun ω ↦ sI n ω ^ 2) P :=
    fun n ↦ integrable_sq_of_hasLaw_gaussianReal (hsI n)
  have hintQ : ∀ n : Fin N, Integrable (fun ω ↦ sQ n ω ^ 2) P :=
    fun n ↦ integrable_sq_of_hasLaw_gaussianReal (hsQ n)
  have hintAdd : ∀ n : Fin N, Integrable (fun ω ↦ sI n ω ^ 2 + sQ n ω ^ 2) P :=
    fun n ↦ (hintI n).add (hintQ n)
  have hsum : (fun ω ↦ thermodSampleVar N sI sQ ω) =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, (sI n ω ^ 2 + sQ n ω ^ 2) := rfl
  rw [hsum, integral_const_mul,
    (integral_finset_sum_real Finset.univ fun n _ ↦ hintAdd n).1]
  have hterm : ∀ n : Fin N,
      ∫ ω, sI n ω ^ 2 + sQ n ω ^ 2 ∂P = m.basebandVar b := fun n ↦ by
    rw [integral_add (hintI n) (hintQ n),
      integral_sq_of_hasLaw_gaussianReal (hsI n),
      integral_sq_of_hasLaw_gaussianReal (hsQ n),
      TherModLink.coe_basebandComponentVarNN, add_halves]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact inv_mul_cancel_left₀ hN_ne (m.basebandVar b)

/-- Threshold-based bit detector for wireless thermal noise modulation (`TherMod`):
outputs `true` (bit `1`) when $\hat{\sigma}_s^2 > \gamma$ and `false` (bit `0`) when
$\hat{\sigma}_s^2 \le \gamma$. -/
noncomputable def thermodDetect (γ σHat : ℝ) : Bool :=
  decide (γ < σHat)

/-- Definitional unfolding of `thermodDetect`. -/
lemma thermodDetect_def (γ σHat : ℝ) : thermodDetect γ σHat = decide (γ < σHat) := rfl

/-- Characterization of `thermodDetect` returning `true`. -/
@[simp, grind =]
lemma thermodDetect_eq_true_iff (γ σHat : ℝ) :
    thermodDetect γ σHat = true ↔ γ < σHat := by
  simp [thermodDetect_def]

/-- Characterization of `thermodDetect` returning `false`. -/
@[simp, grind =]
lemma thermodDetect_eq_false_iff (γ σHat : ℝ) :
    thermodDetect γ σHat = false ↔ σHat ≤ γ := by
  simp [thermodDetect_def]

/-- Exact bit recovery of the threshold detector on the expected complex baseband noise variances
$\tilde{\sigma}_0^2$ and $\tilde{\sigma}_1^2$ whenever $\tilde{\sigma}_0^2 < \gamma <
\tilde{\sigma}_1^2$. -/
theorem thermodDetect_noiseless (m : TherModLink) {γ : ℝ}
    (hγ0 : m.basebandVar false < γ) (hγ1 : γ < m.basebandVar true) :
    ∀ b : Bool, thermodDetect γ (m.basebandVar b) = b := by
  intro b
  cases b
  · simp [hγ0.le]
  · simp [hγ1]

/-- Explicit exponential BEP decay rate per complex baseband sample for a `TherMod` link `m` with
decision threshold $\gamma$:
$$r(m, \gamma) = \min\!\left(\frac{u_0^2}{4(1 + u_0)},\, \frac{u_1^2}{4(1 + u_1)}\right),$$
where $u_0 = (\gamma - \tilde{\sigma}_0^2)/\tilde{\sigma}_0^2$ and
$u_1 = (\tilde{\sigma}_1^2 - \gamma)/\tilde{\sigma}_1^2$. -/
noncomputable def thermodDecayRate (m : TherModLink) (γ : ℝ) : ℝ :=
  let u0 := (γ - m.basebandVar false) / m.basebandVar false
  let u1 := (m.basebandVar true - γ) / m.basebandVar true
  min (u0 ^ 2 / (4 * (1 + u0))) (u1 ^ 2 / (4 * (1 + u1)))

/-- Definitional unfolding of `thermodDecayRate`. -/
lemma thermodDecayRate_def (m : TherModLink) (γ : ℝ) :
    thermodDecayRate m γ =
      min (((γ - m.basebandVar false) / m.basebandVar false) ^ 2 /
          (4 * (1 + (γ - m.basebandVar false) / m.basebandVar false)))
        (((m.basebandVar true - γ) / m.basebandVar true) ^ 2 /
          (4 * (1 + (m.basebandVar true - γ) / m.basebandVar true))) := rfl

private lemma rate_term_pos {u : ℝ} (hu : 0 < u) : 0 < u ^ 2 / (4 * (1 + u)) :=
  div_pos (sq_pos_of_pos hu) (by positivity)

/-- Strict positivity of `thermodDecayRate m γ` whenever
$\tilde{\sigma}_0^2 < \gamma < \tilde{\sigma}_1^2$. -/
theorem thermodDecayRate_pos (m : TherModLink) {γ : ℝ}
    (hγ0 : m.basebandVar false < γ) (hγ1 : γ < m.basebandVar true) :
    0 < thermodDecayRate m γ := by
  rw [thermodDecayRate_def]
  have hu0 : 0 < (γ - m.basebandVar false) / m.basebandVar false :=
    div_pos (sub_pos.mpr hγ0) (m.basebandVar_pos false)
  have hu1 : 0 < (m.basebandVar true - γ) / m.basebandVar true :=
    div_pos (sub_pos.mpr hγ1) (m.basebandVar_pos true)
  exact lt_min (rate_term_pos hu0) (rate_term_pos hu1)

private lemma hasTwoSidedSubGammaMGF_sum_sq_div_sub_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {v : ℝ≥0} (hv : 0 < v) {f : Fin N ⊕ Fin N → Ω → ℝ}
    (hind : iIndepFun f P) (hlaw : ∀ i, HasLaw (f i) (gaussianReal 0 v) P) :
    HasTwoSidedSubGammaMGF
      (fun ω ↦ ∑ i : Fin N ⊕ Fin N, ((f i ω / √(v : ℝ)) ^ 2 - 1)) (4 * N) 2 P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hv_pos : (0 : ℝ) < v := hv
  have hZ_law : ∀ i : Fin N ⊕ Fin N,
      HasLaw (fun ω ↦ f i ω / √(v : ℝ)) (gaussianReal 0 1) P := fun i ↦ by
    have hdiv := gaussianReal_div_const (hlaw i) (√(v : ℝ))
    have hvar : v / NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) = 1 := by
      rw [← NNReal.coe_inj]
      simp [Real.sq_sqrt hv_pos.le, hv_pos.ne']
    rwa [zero_div, hvar] at hdiv
  have hZ_ind : iIndepFun (fun i ω ↦ f i ω / √(v : ℝ)) P :=
    hind.comp (fun _ (x : ℝ) ↦ x / √(v : ℝ)) (fun _ ↦ by fun_prop)
  have hW_ind : iIndepFun (fun i ω ↦ (f i ω / √(v : ℝ)) ^ 2 - 1) P :=
    hZ_ind.comp (fun _ (x : ℝ) ↦ x ^ 2 - 1) (fun _ ↦ by fun_prop)
  have hchi : HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - (1 : ℝ)) (2 * 1) 2
      ((gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2)) := by
    rw [TauCeti.Probability.gaussianReal_map_sq]
    simpa using ProbabilityTheory.hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure 1
  have hsq_sg : HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x ^ 2 - (1 : ℝ)) (2 * 1) 2
      (gaussianReal 0 1) :=
    hchi.of_map (by fun_prop)
  have hW_sg : ∀ i ∈ (Finset.univ : Finset (Fin N ⊕ Fin N)),
      HasTwoSidedSubGammaMGF (fun ω ↦ (f i ω / √(v : ℝ)) ^ 2 - 1) (2 * 1) 2 P := fun i _ ↦ by
    have hmap : HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x ^ 2 - (1 : ℝ)) (2 * 1) 2
        (P.map (fun ω ↦ f i ω / √(v : ℝ))) := by
      rw [(hZ_law i).map_eq]
      exact hsq_sg
    exact hmap.of_map (hZ_law i).aemeasurable
  have hsum := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hW_ind hW_sg
  have hne : (Finset.univ : Finset (Fin N ⊕ Fin N)).Nonempty :=
    ⟨Sum.inl ⟨0, hN⟩, Finset.mem_univ _⟩
  have hsup : (Finset.univ : Finset (Fin N ⊕ Fin N)).sup (fun _ ↦ (2 : ℝ≥0)) = 2 :=
    Finset.sup_const hne 2
  have hv_sum : (∑ _i ∈ (Finset.univ : Finset (Fin N ⊕ Fin N)), (2 * 1 : ℝ≥0)) = 4 * N := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← NNReal.coe_inj]
    push_cast
    ring
  rwa [hsup, hv_sum] at hsum

private lemma sum_sq_div_sub_one_eq {Ω : Type*} (m : TherModLink) (b : Bool) (N : ℕ)
    (sI sQ : Fin N → Ω → ℝ) (ω : Ω) :
    (∑ i : Fin N ⊕ Fin N, ((Sum.elim sI sQ i ω / √(m.basebandComponentVarNN b : ℝ)) ^ 2 - 1)) =
      (2 * N / m.basebandVar b) * (thermodSampleVar N sI sQ ω - m.basebandVar b) := by
  have hv_pos : 0 < m.basebandVar b := m.basebandVar_pos b
  have hv_ne : m.basebandVar b ≠ 0 := hv_pos.ne'
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_pow,
    TherModLink.coe_basebandComponentVarNN, ← Finset.sum_div]
  rw [Real.sq_sqrt (div_nonneg (m.basebandVar_nonneg b) zero_le_two),
    sub_add_sub_comm, ← add_div, ← Finset.sum_add_distrib, ← two_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hsample : ∑ n : Fin N, (sI n ω ^ 2 + sQ n ω ^ 2) =
        N * thermodSampleVar N sI sQ ω := by
      rw [thermodSampleVar_def, mul_inv_cancel_left₀ hN_ne]
    rw [hsample]
    field_simp

private lemma bit_error_prob_le_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : TherModLink) (b : Bool) {γ : ℝ}
    (hγ0 : m.basebandVar false < γ) (hγ1 : γ < m.basebandVar true)
    {N : ℕ} (hN : 1 ≤ N) (sI sQ : Fin N → Ω → ℝ)
    (hind : iIndepFun (Sum.elim sI sQ) P)
    (hsI : ∀ n : Fin N, HasLaw (sI n) (gaussianReal 0 (m.basebandComponentVarNN b)) P)
    (hsQ : ∀ n : Fin N, HasLaw (sQ n) (gaussianReal 0 (m.basebandComponentVarNN b)) P) :
    P.real {ω | thermodDetect γ (thermodSampleVar N sI sQ ω) ≠ b} ≤
      2 * Real.exp (-2 * thermodDecayRate m γ * N) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hlaw : ∀ i : Fin N ⊕ Fin N,
      HasLaw (Sum.elim sI sQ i) (gaussianReal 0 (m.basebandComponentVarNN b)) P := by
    rintro (n | n)
    · exact hsI n
    · exact hsQ n
  set S : Ω → ℝ := fun ω ↦
    ∑ i : Fin N ⊕ Fin N, ((Sum.elim sI sQ i ω / √(m.basebandComponentVarNN b : ℝ)) ^ 2 - 1)
  have hsg : HasTwoSidedSubGammaMGF S (4 * N) 2 P :=
    hasTwoSidedSubGammaMGF_sum_sq_div_sub_one hN (m.basebandComponentVarNN_pos b) hind hlaw
  have hS_eq : ∀ ω, S ω =
      (2 * N / m.basebandVar b) * (thermodSampleVar N sI sQ ω - m.basebandVar b) :=
    sum_sq_div_sub_one_eq m b N sI sQ
  have hb_pos : 0 < m.basebandVar b := m.basebandVar_pos b
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  cases b
  · set u : ℝ := (γ - m.basebandVar false) / m.basebandVar false
    have hu : 0 < u := div_pos (sub_pos.mpr hγ0) hb_pos
    set t : ℝ := 2 * N * u
    have ht : 0 ≤ t := by positivity
    have hsub : {ω | thermodDetect γ (thermodSampleVar N sI sQ ω) ≠ false} ⊆
        {ω | t ≤ |S ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, ne_eq, Bool.not_eq_false, thermodDetect_eq_true_iff] at hω
      rw [Set.mem_ofPred_eq, hS_eq ω]
      have hle : t ≤ (2 * N / m.basebandVar false) *
          (thermodSampleVar N sI sQ ω - m.basebandVar false) := by
        dsimp [t, u]
        rw [show 2 * (N : ℝ) * ((γ - m.basebandVar false) / m.basebandVar false) =
            (2 * N / m.basebandVar false) * (γ - m.basebandVar false) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact hle.trans (le_abs_self _)
    have htail := (measureReal_mono hsub).trans (hsg.measureReal_abs_ge_le ht)
    have hexp : -t ^ 2 / (2 * (((4 * (N : ℝ≥0) : ℝ≥0) : ℝ) + ((2 : ℝ≥0) : ℝ) * t)) =
        -2 * (u ^ 2 / (4 * (1 + u))) * N := by
      push_cast
      dsimp [t]
      have h1u : 1 + u ≠ 0 := (by positivity : 0 < 1 + u).ne'
      have hN_ne : (N : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < N).ne'
      field_simp
      ring
    have hr : thermodDecayRate m γ ≤ u ^ 2 / (4 * (1 + u)) := by
      rw [thermodDecayRate_def]
      exact min_le_left _ _
    refine htail.trans ?_
    rw [hexp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    nlinarith
  · set u : ℝ := (m.basebandVar true - γ) / m.basebandVar true
    have hu : 0 < u := div_pos (sub_pos.mpr hγ1) hb_pos
    set t : ℝ := 2 * N * u
    have ht : 0 ≤ t := by positivity
    have hsub : {ω | thermodDetect γ (thermodSampleVar N sI sQ ω) ≠ true} ⊆
        {ω | t ≤ |S ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, ne_eq, Bool.not_eq_true, thermodDetect_eq_false_iff] at hω
      rw [Set.mem_ofPred_eq, hS_eq ω]
      have hle : t ≤ -((2 * N / m.basebandVar true) *
          (thermodSampleVar N sI sQ ω - m.basebandVar true)) := by
        dsimp [t, u]
        rw [show 2 * (N : ℝ) * ((m.basebandVar true - γ) / m.basebandVar true) =
            (2 * N / m.basebandVar true) * (m.basebandVar true - γ) by ring,
          show -((2 * (N : ℝ) / m.basebandVar true) *
              (thermodSampleVar N sI sQ ω - m.basebandVar true)) =
            (2 * N / m.basebandVar true) * (m.basebandVar true - thermodSampleVar N sI sQ ω) by
              ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact hle.trans (neg_le_abs _)
    have htail := (measureReal_mono hsub).trans (hsg.measureReal_abs_ge_le ht)
    have hexp : -t ^ 2 / (2 * (((4 * (N : ℝ≥0) : ℝ≥0) : ℝ) + ((2 : ℝ≥0) : ℝ) * t)) =
        -2 * (u ^ 2 / (4 * (1 + u))) * N := by
      push_cast
      dsimp [t]
      have h1u : 1 + u ≠ 0 := (by positivity : 0 < 1 + u).ne'
      have hN_ne : (N : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < N).ne'
      field_simp
      ring
    have hr : thermodDecayRate m γ ≤ u ^ 2 / (4 * (1 + u)) := by
      rw [thermodDecayRate_def]
      exact min_le_right _ _
    refine htail.trans ?_
    rw [hexp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    nlinarith

/-- Explicit-rate exponential Bit Error Probability (BEP) bound for `TherMod` threshold detection:
for any `TherModLink` `m`, any threshold $\gamma$ with
$\tilde{\sigma}_0^2 < \gamma < \tilde{\sigma}_1^2$,
any sample count $N \ge 1$, any bit prior $p : \mathrm{PMF}\ \mathrm{Bool}$, and any independent
zero-mean Gaussian I/Q sample families $s_I, s_Q$ with component variance $\tilde{\sigma}_b^2 / 2$,
the total BEP is bounded by $2 \exp(-2 \cdot \mathrm{thermodDecayRate}(m, \gamma) \cdot N)$. -/
theorem thermod_bep_le_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : TherModLink) {γ : ℝ}
    (hγ0 : m.basebandVar false < γ) (hγ1 : γ < m.basebandVar true)
    {N : ℕ} (hN : 1 ≤ N) (p : PMF Bool) (sI sQ : Bool → Fin N → Ω → ℝ)
    (hind : ∀ b : Bool, iIndepFun (Sum.elim (sI b) (sQ b)) P)
    (hsI : ∀ b : Bool, ∀ n : Fin N,
      HasLaw (sI b n) (gaussianReal 0 (m.basebandComponentVarNN b)) P)
    (hsQ : ∀ b : Bool, ∀ n : Fin N,
      HasLaw (sQ b n) (gaussianReal 0 (m.basebandComponentVarNN b)) P) :
    ∑ b : Bool, (p b).toReal *
        P.real {ω | thermodDetect γ (thermodSampleVar N (sI b) (sQ b) ω) ≠ b} ≤
      2 * Real.exp (-2 * thermodDecayRate m γ * N) := by
  have hterm : ∀ b : Bool,
      (p b).toReal * P.real {ω | thermodDetect γ (thermodSampleVar N (sI b) (sQ b) ω) ≠ b} ≤
        (p b).toReal * (2 * Real.exp (-2 * thermodDecayRate m γ * N)) := fun b ↦
    mul_le_mul_of_nonneg_left
      (bit_error_prob_le_exp m b hγ0 hγ1 hN (sI b) (sQ b) (hind b) (hsI b) (hsQ b))
      ENNReal.toReal_nonneg
  calc
    ∑ b : Bool, (p b).toReal *
        P.real {ω | thermodDetect γ (thermodSampleVar N (sI b) (sQ b) ω) ≠ b}
      ≤ ∑ b : Bool, (p b).toReal * (2 * Real.exp (-2 * thermodDecayRate m γ * N)) :=
          Finset.sum_le_sum fun b _ ↦ hterm b
    _ = (∑ b : Bool, (p b).toReal) * (2 * Real.exp (-2 * thermodDecayRate m γ * N)) :=
          (Finset.sum_mul _ _ _).symm
    _ = 2 * Real.exp (-2 * thermodDecayRate m γ * N) := by
          have hpmf := p.tsum_coe
          rw [tsum_bool] at hpmf
          have hsum_pmf : (∑ b : Bool, (p b).toReal) = 1 := by
            rw [Fintype.sum_bool, add_comm,
              ← ENNReal.toReal_add (p.apply_ne_top false) (p.apply_ne_top true),
              hpmf, ENNReal.toReal_one]
          rw [hsum_pmf, one_mul]

/-- **Exponential decay of the `TherMod` Bit Error Probability (BEP)**: for any `TherModLink` `m`
and any decision threshold $\gamma$ with $\tilde{\sigma}_0^2 < \gamma < \tilde{\sigma}_1^2$,
there exists a positive exponential rate $r > 0$ depending only on $(m, \gamma)$ such that for
every sample count $N \ge 1$, every bit prior $p : \mathrm{PMF}\ \mathrm{Bool}$, and any
independent zero-mean Gaussian I/Q sample families $s_I, s_Q$ with per-component variance
$\tilde{\sigma}_b^2 / 2$, the total Bit Error Probability satisfies
$$\sum_{b \in \{0, 1\}} p(b)\,
\mathbb{P}\!\left[\mathrm{detect}_\gamma(\hat{\sigma}_s^2(b)) \ne b\right]
\le 2 \exp(-2 r N).$$ -/
theorem thermod_bep_exponential_decay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : TherModLink) {γ : ℝ}
    (hγ0 : m.basebandVar false < γ) (hγ1 : γ < m.basebandVar true) :
    ∃ r > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ (p : PMF Bool) (sI sQ : Bool → Fin N → Ω → ℝ),
      (∀ b : Bool, iIndepFun (Sum.elim (sI b) (sQ b)) P) →
      (∀ b : Bool, ∀ n : Fin N,
        HasLaw (sI b n) (gaussianReal 0 (m.basebandComponentVarNN b)) P) →
      (∀ b : Bool, ∀ n : Fin N,
        HasLaw (sQ b n) (gaussianReal 0 (m.basebandComponentVarNN b)) P) →
      ∑ b : Bool, (p b).toReal *
          P.real {ω | thermodDetect γ (thermodSampleVar N (sI b) (sQ b) ω) ≠ b} ≤
        2 * Real.exp (-2 * r * N) :=
  ⟨thermodDecayRate m γ, thermodDecayRate_pos m hγ0 hγ1, fun hN p sI sQ hind hsI hsQ ↦
    thermod_bep_le_exp m hγ0 hγ1 hN p sI sQ hind hsI hsQ⟩

/-- Canonical `N`-sample complex baseband Gaussian product measure on `Fin N ⊕ Fin N → ℝ` for bit
`b`, assigning independent $\mathcal{N}(0, \tilde{\sigma}_b^2 / 2)$ laws to the $N$ in-phase and
$N$ quadrature coordinates. -/
noncomputable def thermodBasebandLaw (m : TherModLink) (N : ℕ) (b : Bool) :
    Measure (Fin N ⊕ Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ⊕ Fin N ↦ gaussianReal 0 (m.basebandComponentVarNN b)

/-- Definitional unfolding of `thermodBasebandLaw`. -/
lemma thermodBasebandLaw_def (m : TherModLink) (N : ℕ) (b : Bool) :
    thermodBasebandLaw m N b =
      Measure.pi fun _ : Fin N ⊕ Fin N ↦ gaussianReal 0 (m.basebandComponentVarNN b) := rfl

/-- Probability measure instance for `thermodBasebandLaw`. -/
instance instIsProbabilityMeasureThermodBasebandLaw (m : TherModLink) (N : ℕ) (b : Bool) :
    IsProbabilityMeasure (thermodBasebandLaw m N b) := by
  dsimp [thermodBasebandLaw]
  infer_instance

/-- Canonical product probability space `Bool → Fin N ⊕ Fin N → ℝ` coupling both bit hypotheses
`false` and `true` with independent complex baseband I/Q Gaussian sample families. -/
noncomputable def thermodCanonicalLaw (m : TherModLink) (N : ℕ) :
    Measure (Bool → Fin N ⊕ Fin N → ℝ) :=
  Measure.pi fun b : Bool ↦ thermodBasebandLaw m N b

/-- Definitional unfolding of `thermodCanonicalLaw`. -/
lemma thermodCanonicalLaw_def (m : TherModLink) (N : ℕ) :
    thermodCanonicalLaw m N = Measure.pi fun b : Bool ↦ thermodBasebandLaw m N b := rfl

/-- Probability measure instance for `thermodCanonicalLaw`. -/
instance instIsProbabilityMeasureThermodCanonicalLaw (m : TherModLink) (N : ℕ) :
    IsProbabilityMeasure (thermodCanonicalLaw m N) := by
  dsimp [thermodCanonicalLaw]
  infer_instance

/-- Canonical instantiation and non-vacuity verification of `thermod_bep_le_exp` on the canonical
complex baseband Gaussian I/Q sample space `thermodCanonicalLaw m N`. -/
theorem thermodCanonical_bep_exponential_decay (m : TherModLink) {γ : ℝ}
    (hγ0 : m.basebandVar false < γ) (hγ1 : γ < m.basebandVar true)
    {N : ℕ} (hN : 1 ≤ N) (p : PMF Bool) :
    let P := thermodCanonicalLaw m N
    let sI : Bool → Fin N → (Bool → Fin N ⊕ Fin N → ℝ) → ℝ := fun b n ω ↦ ω b (Sum.inl n)
    let sQ : Bool → Fin N → (Bool → Fin N ⊕ Fin N → ℝ) → ℝ := fun b n ω ↦ ω b (Sum.inr n)
    ∑ b : Bool, (p b).toReal *
        P.real {ω | thermodDetect γ (thermodSampleVar N (sI b) (sQ b) ω) ≠ b} ≤
      2 * Real.exp (-2 * thermodDecayRate m γ * N) := by
  intro P sI sQ
  have heval_law : ∀ b : Bool, ∀ i : Fin N ⊕ Fin N,
      HasLaw (fun ω : Bool → Fin N ⊕ Fin N → ℝ ↦ ω b i)
        (gaussianReal 0 (m.basebandComponentVarNN b)) P := fun b i ↦ by
    have hmp1 : MeasurePreserving (fun ω : Bool → Fin N ⊕ Fin N → ℝ ↦ ω b)
        P (thermodBasebandLaw m N b) :=
      measurePreserving_eval (fun b' ↦ thermodBasebandLaw m N b') b
    have hmp2 : MeasurePreserving (fun x : Fin N ⊕ Fin N → ℝ ↦ x i)
        (thermodBasebandLaw m N b) (gaussianReal 0 (m.basebandComponentVarNN b)) :=
      measurePreserving_eval
        (fun _ : Fin N ⊕ Fin N ↦ gaussianReal 0 (m.basebandComponentVarNN b)) i
    exact ⟨(measurable_pi_apply i |>.comp (measurable_pi_apply b)).aemeasurable,
      (hmp2.comp hmp1).map_eq⟩
  have hind : ∀ b : Bool, iIndepFun (Sum.elim (sI b) (sQ b)) P := fun b ↦ by
    have hind_pi : iIndepFun (fun (i : Fin N ⊕ Fin N) (x : Fin N ⊕ Fin N → ℝ) ↦ x i)
        (thermodBasebandLaw m N b) :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hmp : MeasurePreserving (fun ω : Bool → Fin N ⊕ Fin N → ℝ ↦ ω b)
        P (thermodBasebandLaw m N b) :=
      measurePreserving_eval (fun b' ↦ thermodBasebandLaw m N b') b
    have hcomp_eq : Sum.elim (sI b) (sQ b) =
        fun (i : Fin N ⊕ Fin N) (ω : Bool → Fin N ⊕ Fin N → ℝ) ↦ ω b i := by
      ext (n | n) ω <;> rfl
    rw [hcomp_eq]
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (heval_law b i).aemeasurable]
    have hmap1 : P.map (fun ω i ↦ ω b i) =
        (thermodBasebandLaw m N b).map (fun (x : Fin N ⊕ Fin N → ℝ) i ↦ x i) := by
      have hid_meas : Measurable (fun (x : Fin N ⊕ Fin N → ℝ) i ↦ x i) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i
      have hcomp_fn : (fun (ω : Bool → Fin N ⊕ Fin N → ℝ) i ↦ ω b i) =
          (fun (x : Fin N ⊕ Fin N → ℝ) i ↦ x i) ∘ fun ω ↦ ω b := rfl
      rw [hcomp_fn, ← Measure.map_map hid_meas (measurable_pi_apply b), hmp.map_eq]
    rw [hmap1, hind_pi.map_fun_eq_pi_map fun i ↦ (measurable_pi_apply i).aemeasurable]
    congr 1
    funext i
    ext s hs
    have hmp_i := (measurePreserving_eval
      (fun _ : Fin N ⊕ Fin N ↦ gaussianReal 0 (m.basebandComponentVarNN b)) i).map_eq
    change (thermodBasebandLaw m N b).map (Function.eval i) s = (P.map fun ω ↦ ω b i) s
    dsimp [thermodBasebandLaw]
    rw [hmp_i, (heval_law b i).map_eq]
  refine thermod_bep_le_exp m hγ0 hγ1 hN p sI sQ hind ?_ ?_
  · intro b n
    simpa [sI] using heval_law b (Sum.inl n)
  · intro b n
    simpa [sQ] using heval_law b (Sum.inr n)

end DetectionAndConcentration

section SecrecyAndNoiseLoop

namespace TherModLink

/-- Passive wireless eavesdropper link induced by a one-way `TherModLink` `m` when Eve
observes the transmitter's wireless thermal noise emission through a channel with positive power
gain $g_E > 0$ and receiver noise variance $\sigma_{E,\mathrm{rx}}^2 \ge 0$. -/
def eavesdropperLink (m : TherModLink) (gE rxNoiseE : ℝ)
    (hgE : 0 < gE) (hrxE : 0 ≤ rxNoiseE) : TherModLink where
  boltzmannK := m.boltzmannK
  temperature := m.temperature
  bandwidth := m.bandwidth
  resLow := m.resLow
  resHigh := m.resHigh
  channelGain := gE
  rxNoiseVar := rxNoiseE
  boltzmannK_pos := m.boltzmannK_pos
  temperature_pos := m.temperature_pos
  bandwidth_pos := m.bandwidth_pos
  resLow_pos := m.resLow_pos
  resLow_lt_resHigh := m.resLow_lt_resHigh
  channelGain_pos := hgE
  rxNoiseVar_nonneg := hrxE

end TherModLink

/-- **Absence of unconditional secrecy in one-way `TherMod`**: for any passive wireless
eavesdropper with positive channel power gain $g_E > 0$ and receiver noise variance
$\sigma_{E,\mathrm{rx}}^2 \ge 0$, Eve's induced `TherModLink` satisfies
$\tilde{\sigma}_{E,0}^2 < \tilde{\sigma}_{E,1}^2$, and for any threshold $\gamma_E$ between
$\tilde{\sigma}_{E,0}^2$ and $\tilde{\sigma}_{E,1}^2$, there exists a positive rate $r_E > 0$
such that Eve's threshold detector Bit Error Probability decays exponentially
$\le 2 \exp(-2 r_E N)$ as $N \to \infty$. -/
theorem thermod_eavesdropper_bep_decay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : TherModLink) (gE rxNoiseE : ℝ) (hgE : 0 < gE) (hrxE : 0 ≤ rxNoiseE)
    {γE : ℝ}
    (hγ0 : (m.eavesdropperLink gE rxNoiseE hgE hrxE).basebandVar false < γE)
    (hγ1 : γE < (m.eavesdropperLink gE rxNoiseE hgE hrxE).basebandVar true) :
    let mE := m.eavesdropperLink gE rxNoiseE hgE hrxE
    mE.basebandVar false < mE.basebandVar true ∧
      ∃ rE > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ (p : PMF Bool) (sIE sQE : Bool → Fin N → Ω → ℝ),
        (∀ b : Bool, iIndepFun (Sum.elim (sIE b) (sQE b)) P) →
        (∀ b : Bool, ∀ n : Fin N,
          HasLaw (sIE b n) (gaussianReal 0 (mE.basebandComponentVarNN b)) P) →
        (∀ b : Bool, ∀ n : Fin N,
          HasLaw (sQE b n) (gaussianReal 0 (mE.basebandComponentVarNN b)) P) →
        ∑ b : Bool, (p b).toReal *
            P.real {ω | thermodDetect γE (thermodSampleVar N (sIE b) (sQE b) ω) ≠ b} ≤
          2 * Real.exp (-2 * rE * N) := by
  intro mE
  exact ⟨mE.basebandVar_false_lt_true, thermod_bep_exponential_decay mE hγ0 hγ1⟩

/-- Eavesdropper exponential BEP decay using the canonical midpoint threshold
$\gamma_E = (\tilde{\sigma}_{E,0}^2 + \tilde{\sigma}_{E,1}^2) / 2$ for any passive wireless
eavesdropper with $g_E > 0$ and $\sigma_{E,\mathrm{rx}}^2 \ge 0$. -/
theorem thermod_eavesdropper_midpoint_bep_decay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : TherModLink) (gE rxNoiseE : ℝ) (hgE : 0 < gE) (hrxE : 0 ≤ rxNoiseE) :
    let mE := m.eavesdropperLink gE rxNoiseE hgE hrxE
    let γE := (mE.basebandVar false + mE.basebandVar true) / 2
    ∃ rE > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ (p : PMF Bool) (sIE sQE : Bool → Fin N → Ω → ℝ),
      (∀ b : Bool, iIndepFun (Sum.elim (sIE b) (sQE b)) P) →
      (∀ b : Bool, ∀ n : Fin N,
        HasLaw (sIE b n) (gaussianReal 0 (mE.basebandComponentVarNN b)) P) →
      (∀ b : Bool, ∀ n : Fin N,
        HasLaw (sQE b n) (gaussianReal 0 (mE.basebandComponentVarNN b)) P) →
      ∑ b : Bool, (p b).toReal *
          P.real {ω | thermodDetect γE (thermodSampleVar N (sIE b) (sQE b) ω) ≠ b} ≤
        2 * Real.exp (-2 * rE * N) := by
  intro mE γE
  have hord := mE.basebandVar_false_lt_true
  exact thermod_bep_exponential_decay mE (by dsimp [γE]; linarith) (by dsimp [γE]; linarith)

/-- Structural contrast between KLJN and one-way `TherMod`: on the underlying KLJN loop circuit,
mixed bit pairs `(false, true)` and `(true, false)` produce identical wire voltage variance
$\sigma_{01}^2 = \sigma_{10}^2$, whereas in one-way `TherMod` any passive eavesdropper link with
$g_E > 0$ sees strictly separated variances $\tilde{\sigma}_{E,0}^2 < \tilde{\sigma}_{E,1}^2$ and
distinct single-sample Gaussian component laws. -/
theorem kljn_mixed_indistinguishable_vs_thermod_distinguishable
    (m : TherModLink) (gE rxNoiseE : ℝ) (hgE : 0 < gE) (hrxE : 0 ≤ rxNoiseE) :
    let mE := m.eavesdropperLink gE rxNoiseE hgE hrxE
    m.toKLJNCircuit.wireVoltageVar false true = m.toKLJNCircuit.wireVoltageVar true false ∧
      mE.basebandVar false < mE.basebandVar true ∧
      gaussianReal 0 (mE.basebandComponentVarNN false) ≠
        gaussianReal 0 (mE.basebandComponentVarNN true) := by
  intro mE
  refine ⟨m.toKLJNCircuit.wireVoltageVar_comm false true, mE.basebandVar_false_lt_true, ?_⟩
  intro hlaw
  rw [gaussianReal_ext_iff, ← NNReal.coe_inj, TherModLink.coe_basebandComponentVarNN,
    TherModLink.coe_basebandComponentVarNN] at hlaw
  linarith [mE.basebandVar_false_lt_true]

/-- Full-duplex wireless Noise Loop Modulation observable
$$y_{\mathrm{loop}}(b_A, b_B, \eta_A, \eta_B) = s(b_A)\,\eta_A + s(b_B)\,\eta_B,$$
where $s(\mathrm{true}) = +1$ and $s(\mathrm{false}) = -1$ modulate Alice's and Bob's
independent local Gaussian noise processes $\eta_A, \eta_B$. -/
def noiseLoopObservable (bA bB : Bool) (ηA ηB : ℝ) : ℝ :=
  (if bA then (1 : ℝ) else -1) * ηA + (if bB then (1 : ℝ) else -1) * ηB

/-- Definitional unfolding of `noiseLoopObservable`. -/
lemma noiseLoopObservable_def (bA bB : Bool) (ηA ηB : ℝ) :
    noiseLoopObservable bA bB ηA ηB =
      (if bA then (1 : ℝ) else -1) * ηA + (if bB then (1 : ℝ) else -1) * ηB := rfl

/-- Exact Gaussian law of the full-duplex wireless Noise Loop observable: for independent
zero-mean Gaussian local noise sources $\eta_A \sim \mathcal{N}(0, v_A)$ and
$\eta_B \sim \mathcal{N}(0, v_B)$,
$y_{\mathrm{loop}}(b_A, b_B, \eta_A, \eta_B)$ has distribution $\mathcal{N}(0, v_A + v_B)$ for
every bit pair $(b_A, b_B)$. -/
theorem hasLaw_noiseLoopObservable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (bA bB : Bool) {vA vB : ℝ≥0} {ηA ηB : Ω → ℝ} (hind : IndepFun ηA ηB P)
    (hηA : HasLaw ηA (gaussianReal 0 vA) P) (hηB : HasLaw ηB (gaussianReal 0 vB) P) :
    HasLaw (fun ω ↦ noiseLoopObservable bA bB (ηA ω) (ηB ω)) (gaussianReal 0 (vA + vB)) P := by
  set cA : ℝ := if bA then 1 else -1
  set cB : ℝ := if bB then 1 else -1
  have hcA_sq : cA ^ 2 = 1 := by cases bA <;> norm_num [cA]
  have hcB_sq : cB ^ 2 = 1 := by cases bB <;> norm_num [cB]
  have h1 : HasLaw (fun ω ↦ cA * ηA ω) (gaussianReal 0 vA) P := by
    have h := gaussianReal_const_mul hηA cA
    have hvar : NNReal.mk (cA ^ 2) (sq_nonneg _) * vA = vA := by
      rw [← NNReal.coe_inj]
      simp [hcA_sq]
    simpa [mul_zero, hvar] using h
  have h2 : HasLaw (fun ω ↦ cB * ηB ω) (gaussianReal 0 vB) P := by
    have h := gaussianReal_const_mul hηB cB
    have hvar : NNReal.mk (cB ^ 2) (sq_nonneg _) * vB = vB := by
      rw [← NNReal.coe_inj]
      simp [hcB_sq]
    simpa [mul_zero, hvar] using h
  have hind' : IndepFun (fun ω ↦ cA * ηA ω) (fun ω ↦ cB * ηB ω) P :=
    hind.comp (measurable_const_mul cA) (measurable_const_mul cB)
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hind' h1 h2
  have hfun : (fun ω ↦ noiseLoopObservable bA bB (ηA ω) (ηB ω)) =
      (fun ω ↦ cA * ηA ω) + (fun ω ↦ cB * ηB ω) := by
    ext ω
    rfl
  rw [hfun]
  refine ⟨h1.aemeasurable.add h2.aemeasurable, ?_⟩
  simpa [add_zero] using hmap

/-- **Eavesdropper distributional invariance in full-duplex Noise Loop Modulation**: for
independent zero-mean Gaussian local noises $\eta_A \sim \mathcal{N}(0, v_A)$ and
$\eta_B \sim \mathcal{N}(0, v_B)$,
the pushforward distribution of the wireless loop signal is identical across all four bit pairs
$(b_{A,1}, b_{B,1})$ and $(b_{A,2}, b_{B,2})$. -/
theorem map_noiseLoopObservable_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (bA₁ bB₁ bA₂ bB₂ : Bool) {vA vB : ℝ≥0} {ηA ηB : Ω → ℝ} (hind : IndepFun ηA ηB P)
    (hηA : HasLaw ηA (gaussianReal 0 vA) P) (hηB : HasLaw ηB (gaussianReal 0 vB) P) :
    P.map (fun ω ↦ noiseLoopObservable bA₁ bB₁ (ηA ω) (ηB ω)) =
      P.map (fun ω ↦ noiseLoopObservable bA₂ bB₂ (ηA ω) (ηB ω)) := by
  rw [(hasLaw_noiseLoopObservable bA₁ bB₁ hind hηA hηB).map_eq,
    (hasLaw_noiseLoopObservable bA₂ bB₂ hind hηA hηB).map_eq]

/-- Symmetry of the full-duplex Noise Loop observable distribution between mixed bit pairs
`(false, true)` and `(true, false)`. -/
theorem map_noiseLoopObservable_mixed_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {vA vB : ℝ≥0} {ηA ηB : Ω → ℝ} (hind : IndepFun ηA ηB P)
    (hηA : HasLaw ηA (gaussianReal 0 vA) P) (hηB : HasLaw ηB (gaussianReal 0 vB) P) :
    P.map (fun ω ↦ noiseLoopObservable false true (ηA ω) (ηB ω)) =
      P.map (fun ω ↦ noiseLoopObservable true false (ηA ω) (ηB ω)) :=
  map_noiseLoopObservable_eq false true true false hind hηA hηB

/-- **Alice's self-interference cancellation in full-duplex Noise Loop Modulation**: knowing her own
bit `bA` and local noise realization `ηA`, Alice subtracts `(if bA then 1 else -1) * ηA` from
`noiseLoopObservable bA bB ηA ηB` to recover `(if bB then 1 else -1) * ηB`. -/
theorem noiseLoop_alice_cancel (bA bB : Bool) (ηA ηB : ℝ) :
    noiseLoopObservable bA bB ηA ηB - (if bA then (1 : ℝ) else -1) * ηA =
      (if bB then (1 : ℝ) else -1) * ηB := by
  rw [noiseLoopObservable_def]
  ring

/-- **Bob's self-interference cancellation in full-duplex Noise Loop Modulation**: knowing his own
bit `bB` and local noise realization `ηB`, Bob subtracts `(if bB then 1 else -1) * ηB` from
`noiseLoopObservable bA bB ηA ηB` to recover `(if bA then 1 else -1) * ηA`. -/
theorem noiseLoop_bob_cancel (bA bB : Bool) (ηA ηB : ℝ) :
    noiseLoopObservable bA bB ηA ηB - (if bB then (1 : ℝ) else -1) * ηB =
      (if bA then (1 : ℝ) else -1) * ηA := by
  rw [noiseLoopObservable_def]
  ring

/-- Alice's exact bit recovery of Bob's bit `bB` after self-interference cancellation whenever
$\eta_B \ne 0$. -/
theorem noiseLoop_alice_decode {bA bB : Bool} {ηA ηB : ℝ} (hηB : ηB ≠ 0) :
    decide (0 < ηB * (noiseLoopObservable bA bB ηA ηB -
        (if bA then (1 : ℝ) else -1) * ηA)) = bB := by
  rw [noiseLoop_alice_cancel]
  have hsq : 0 < ηB * ηB := mul_self_pos.mpr hηB
  cases bB
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
    nlinarith
  · simp only [↓reduceIte, decide_eq_true_eq]
    nlinarith

/-- Bob's exact bit recovery of Alice's bit `bA` after self-interference cancellation whenever
$\eta_A \ne 0$. -/
theorem noiseLoop_bob_decode {bA bB : Bool} {ηA ηB : ℝ} (hηA : ηA ≠ 0) :
    decide (0 < ηA * (noiseLoopObservable bA bB ηA ηB -
        (if bB then (1 : ℝ) else -1) * ηB)) = bA := by
  rw [noiseLoop_bob_cancel]
  have hsq : 0 < ηA * ηA := mul_self_pos.mpr hηA
  cases bA
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
    nlinarith
  · simp only [↓reduceIte, decide_eq_true_eq]
    nlinarith

private lemma measurable_boolSign : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
  Measurable.of_discrete

private lemma noiseLoop_map_prod_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : PMF (Bool × Bool)) {vA vB : ℝ≥0} {bA bB : Ω → Bool} {ηA ηB : Ω → ℝ}
    (hPrior : HasLaw (fun ω ↦ (bA ω, bB ω)) p.toMeasure P)
    (hNoise : IndepFun (fun ω ↦ (bA ω, bB ω)) (fun ω ↦ (ηA ω, ηB ω)) P)
    (hindη : IndepFun ηA ηB P)
    (hηA : HasLaw ηA (gaussianReal 0 vA) P) (hηB : HasLaw ηB (gaussianReal 0 vB) P) :
    let Y : Ω → ℝ := fun ω ↦ noiseLoopObservable (bA ω) (bB ω) (ηA ω) (ηB ω)
    P.map (fun ω ↦ ((bA ω, bB ω), Y ω)) =
      p.toMeasure.prod (gaussianReal 0 (vA + vB)) := by
  intro Y
  have : IsProbabilityMeasure P := hPrior.isProbabilityMeasure
  have hb_meas : AEMeasurable (fun ω ↦ (bA ω, bB ω)) P := hPrior.aemeasurable
  have hη_meas : AEMeasurable (fun ω ↦ (ηA ω, ηB ω)) P :=
    hηA.aemeasurable.prodMk hηB.aemeasurable
  let Φ : (Bool × Bool) × (ℝ × ℝ) → (Bool × Bool) × ℝ :=
    fun x ↦ (x.1, noiseLoopObservable x.1.1 x.1.2 x.2.1 x.2.2)
  have hΦ_meas : Measurable Φ := by
    refine measurable_fst.prodMk ?_
    simp only [noiseLoopObservable_def]
    exact ((measurable_boolSign.comp (measurable_fst.comp measurable_fst)).mul
        (measurable_fst.comp measurable_snd)).add
      ((measurable_boolSign.comp (measurable_snd.comp measurable_fst)).mul
        (measurable_snd.comp measurable_snd))
  have hcomp : (fun ω ↦ ((bA ω, bB ω), Y ω)) =
      Φ ∘ (fun ω ↦ ((bA ω, bB ω), (ηA ω, ηB ω))) := rfl
  have hprod_map : P.map (fun ω ↦ ((bA ω, bB ω), (ηA ω, ηB ω))) =
      p.toMeasure.prod ((gaussianReal 0 vA).prod (gaussianReal 0 vB)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hb_meas hη_meas).1 hNoise, hPrior.map_eq,
      (indepFun_iff_map_prod_eq_prod_map_map hηA.aemeasurable hηB.aemeasurable).1 hindη,
      hηA.map_eq, hηB.map_eq]
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable
    (hb_meas.prodMk hη_meas), hprod_map]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hΦ_meas (hs.prod ht), Measure.prod_apply (hΦ_meas (hs.prod ht))]
  have hconst : (fun ab : Bool × Bool ↦
      ((gaussianReal 0 vA).prod (gaussianReal 0 vB))
        (Prod.mk ab ⁻¹' (Φ ⁻¹' (s ×ˢ t)))) =
      s.indicator (fun _ ↦ gaussianReal 0 (vA + vB) t) := by
    ext ab
    by_cases hab : ab ∈ s
    · rw [Set.indicator_of_mem hab]
      have hpre : Prod.mk ab ⁻¹' (Φ ⁻¹' (s ×ˢ t)) =
          (fun z : ℝ × ℝ ↦ noiseLoopObservable ab.1 ab.2 z.1 z.2) ⁻¹' t := by
        ext z
        simp [Φ, hab]
      have hmeas_z : Measurable (fun z : ℝ × ℝ ↦ noiseLoopObservable ab.1 ab.2 z.1 z.2) := by
        simp only [noiseLoopObservable_def]
        fun_prop
      rw [hpre, ← Measure.map_apply hmeas_z ht]
      have hind_z : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[(gaussianReal 0 vA).prod (gaussianReal 0 vB)]
          Prod.snd :=
        (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
          measurable_snd.aemeasurable).2 (by
            rw [show ((gaussianReal 0 vA).prod (gaussianReal 0 vB)).map
                (fun z : ℝ × ℝ ↦ (z.1, z.2)) =
                (gaussianReal 0 vA).prod (gaussianReal 0 vB) from Measure.map_id,
              ← Measure.fst, ← Measure.snd, Measure.fst_prod, Measure.snd_prod])
      have hfst_z : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 vA)
          ((gaussianReal 0 vA).prod (gaussianReal 0 vB)) :=
        ⟨measurable_fst.aemeasurable, by rw [← Measure.fst, Measure.fst_prod]⟩
      have hsnd_z : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 vB)
          ((gaussianReal 0 vA).prod (gaussianReal 0 vB)) :=
        ⟨measurable_snd.aemeasurable, by rw [← Measure.snd, Measure.snd_prod]⟩
      rw [(hasLaw_noiseLoopObservable ab.1 ab.2 hind_z hfst_z hsnd_z).map_eq]
    · rw [Set.indicator_of_notMem hab]
      have hpre : Prod.mk ab ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = ∅ := by
        ext z
        simp [Φ, hab]
      rw [hpre, measure_empty]
  rw [hconst, lintegral_indicator_const hs, mul_comm]

/-- **Statistical independence of full-duplex Noise Loop Modulation**: for any bit-pair prior
`p : PMF (Bool × Bool)`, independent zero-mean Gaussian local noises
$\eta_A \sim \mathcal{N}(0, v_A)$
and $\eta_B \sim \mathcal{N}(0, v_B)$ independent of $(b_A, b_B)$, and any measurable eavesdropper
observable `q : ℝ → β`, Eve's observation `q (noiseLoopObservable bA bB ηA ηB)` is statistically
independent of the entire transmitted bit pair `(bA, bB)`. -/
theorem noiseLoop_secrecy_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : PMF (Bool × Bool)) {vA vB : ℝ≥0} {bA bB : Ω → Bool} {ηA ηB : Ω → ℝ}
    (hPrior : HasLaw (fun ω ↦ (bA ω, bB ω)) p.toMeasure P)
    (hNoise : IndepFun (fun ω ↦ (bA ω, bB ω)) (fun ω ↦ (ηA ω, ηB ω)) P)
    (hindη : IndepFun ηA ηB P)
    (hηA : HasLaw ηA (gaussianReal 0 vA) P) (hηB : HasLaw ηB (gaussianReal 0 vB) P)
    {β : Type*} [MeasurableSpace β] {q : ℝ → β} (hq : Measurable q) :
    (fun ω ↦ (bA ω, bB ω)) ⟂ᵢ[P]
      (q ∘ fun ω ↦ noiseLoopObservable (bA ω) (bB ω) (ηA ω) (ηB ω)) := by
  have : IsProbabilityMeasure P := hPrior.isProbabilityMeasure
  let Y : Ω → ℝ := fun ω ↦ noiseLoopObservable (bA ω) (bB ω) (ηA ω) (ηB ω)
  have hb_meas : AEMeasurable (fun ω ↦ (bA ω, bB ω)) P := hPrior.aemeasurable
  have hY_meas : AEMeasurable Y P := by
    have h1 : AEMeasurable (fun ω ↦ if bA ω then (1 : ℝ) else -1) P :=
      measurable_boolSign.comp_aemeasurable (measurable_fst.comp_aemeasurable hb_meas)
    have h2 : AEMeasurable (fun ω ↦ if bB ω then (1 : ℝ) else -1) P :=
      measurable_boolSign.comp_aemeasurable (measurable_snd.comp_aemeasurable hb_meas)
    exact (h1.mul hηA.aemeasurable).add (h2.mul hηB.aemeasurable)
  have hprod := noiseLoop_map_prod_eq p hPrior hNoise hindη hηA hηB
  have hY_map : P.map Y = gaussianReal 0 (vA + vB) := by
    rw [← Measure.snd_map_prodMk₀ hb_meas hY_meas, hprod, Measure.snd_prod]
  have hind_raw : (fun ω ↦ (bA ω, bB ω)) ⟂ᵢ[P] Y :=
    (indepFun_iff_map_prod_eq_prod_map_map hb_meas hY_meas).2 (by
      rw [hprod, hPrior.map_eq, hY_map])
  exact hind_raw.comp measurable_id hq

/-- **Zero mutual information in full-duplex Noise Loop Modulation**: under the assumptions of
`noiseLoop_secrecy_indepFun`, the mutual information $I((b_A, b_B); q(y_{\mathrm{loop}}))$
between Alice and Bob's transmitted bit pair and any measurable eavesdropper observable `q`
vanishes identically. -/
theorem noiseLoop_secrecy_mutualInfo_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : PMF (Bool × Bool)) {vA vB : ℝ≥0} {bA bB : Ω → Bool} {ηA ηB : Ω → ℝ}
    (hPrior : HasLaw (fun ω ↦ (bA ω, bB ω)) p.toMeasure P)
    (hNoise : IndepFun (fun ω ↦ (bA ω, bB ω)) (fun ω ↦ (ηA ω, ηB ω)) P)
    (hindη : IndepFun ηA ηB P)
    (hηA : HasLaw ηA (gaussianReal 0 vA) P) (hηB : HasLaw ηB (gaussianReal 0 vB) P)
    {β : Type*} [MeasurableSpace β] {q : ℝ → β} (hq : Measurable q) :
    (InformationTheory.mutualInfoRV (fun ω ↦ (bA ω, bB ω))
      (q ∘ fun ω ↦ noiseLoopObservable (bA ω) (bB ω) (ηA ω) (ηB ω)) P).toReal = 0 := by
  have : IsProbabilityMeasure P := hPrior.isProbabilityMeasure
  have hb_meas : AEMeasurable (fun ω ↦ (bA ω, bB ω)) P := hPrior.aemeasurable
  have hY_meas : AEMeasurable (fun ω ↦ noiseLoopObservable (bA ω) (bB ω) (ηA ω) (ηB ω)) P := by
    have h1 : AEMeasurable (fun ω ↦ if bA ω then (1 : ℝ) else -1) P :=
      measurable_boolSign.comp_aemeasurable (measurable_fst.comp_aemeasurable hb_meas)
    have h2 : AEMeasurable (fun ω ↦ if bB ω then (1 : ℝ) else -1) P :=
      measurable_boolSign.comp_aemeasurable (measurable_snd.comp_aemeasurable hb_meas)
    exact (h1.mul hηA.aemeasurable).add (h2.mul hηB.aemeasurable)
  have hmi : InformationTheory.mutualInfoRV (fun ω ↦ (bA ω, bB ω))
      (q ∘ fun ω ↦ noiseLoopObservable (bA ω) (bB ω) (ηA ω) (ηB ω)) P = 0 :=
    (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hb_meas (hq.comp_aemeasurable hY_meas)).2
      (noiseLoop_secrecy_indepFun p hPrior hNoise hindη hηA hηB hq)
  simp [hmi]

end SecrecyAndNoiseLoop

section ConcreteWitness

/-- Room-temperature wireless Thermal Noise Modulation (`TherMod`) link witness:
$k = 1.380649 \times 10^{-23}\ \mathrm{J/K}$, $T = 300\ \mathrm{K}$, $\Delta f = 10^4\ \mathrm{Hz}$,
$R_L = 1000\ \Omega$, $R_H = 10000\ \Omega$, wireless channel power gain $g_B = 10^{-6}$, and
SDR receiver noise variance $\sigma_{\mathrm{rx}}^2 = 10^{-18}\ \mathrm{V}^2$. -/
def roomTempTherModLink : TherModLink where
  boltzmannK := 1.380649e-23
  temperature := 300
  bandwidth := 10000
  resLow := 1000
  resHigh := 10000
  channelGain := 1e-6
  rxNoiseVar := 1e-18
  boltzmannK_pos := by norm_num
  temperature_pos := by norm_num
  bandwidth_pos := by norm_num
  resLow_pos := by norm_num
  resLow_lt_resHigh := by norm_num
  channelGain_pos := by norm_num
  rxNoiseVar_nonneg := by norm_num

/-- The underlying KLJN transmitter circuit of `roomTempTherModLink` coincides with
`roomTempKLJNCircuit`. -/
lemma roomTempTherModLink_toKLJNCircuit :
    roomTempTherModLink.toKLJNCircuit = roomTempKLJNCircuit := by
  ext <;> rfl

/-- Strict complex baseband noise variance ordering $\tilde{\sigma}_0^2 < \tilde{\sigma}_1^2$
on `roomTempTherModLink`. -/
theorem roomTempTherModLink_basebandVar_lt :
    roomTempTherModLink.basebandVar false < roomTempTherModLink.basebandVar true :=
  roomTempTherModLink.basebandVar_false_lt_true

/-- Exact numerical complex baseband variance separation on `roomTempTherModLink`:
$\tilde{\sigma}_1^2 - \tilde{\sigma}_0^2 = 1.49110092 \times 10^{-18}\ \mathrm{V}^2 > 0$. -/
theorem roomTempTherModLink_basebandVar_sub_eq :
    roomTempTherModLink.basebandVar true - roomTempTherModLink.basebandVar false =
        1.49110092e-18 ∧
      0 < roomTempTherModLink.basebandVar true - roomTempTherModLink.basebandVar false := by
  obtain ⟨hdiff, hpos⟩ := roomTempTherModLink.basebandVar_sub_eq
  refine ⟨?_, hpos⟩
  rw [hdiff]
  norm_num [roomTempTherModLink]

/-- Strict positivity of `thermodDecayRate` on `roomTempTherModLink` at the midpoint threshold
$\gamma_{\mathrm{mid}} = (\tilde{\sigma}_0^2 + \tilde{\sigma}_1^2) / 2$. -/
theorem roomTempTherModLink_decayRate_pos :
    0 < thermodDecayRate roomTempTherModLink
      ((roomTempTherModLink.basebandVar false + roomTempTherModLink.basebandVar true) / 2) := by
  have hord := roomTempTherModLink_basebandVar_lt
  exact thermodDecayRate_pos roomTempTherModLink (by linarith) (by linarith)

/-- Concrete canonical exponential BEP decay verification on `roomTempTherModLink` at the
midpoint threshold $\gamma_{\mathrm{mid}} = (\tilde{\sigma}_0^2 + \tilde{\sigma}_1^2) / 2$. -/
theorem roomTempTherModLink_bep_decay {N : ℕ} (hN : 1 ≤ N) (p : PMF Bool) :
    let γMid := (roomTempTherModLink.basebandVar false + roomTempTherModLink.basebandVar true) / 2
    let P := thermodCanonicalLaw roomTempTherModLink N
    let sI : Bool → Fin N → (Bool → Fin N ⊕ Fin N → ℝ) → ℝ := fun b n ω ↦ ω b (Sum.inl n)
    let sQ : Bool → Fin N → (Bool → Fin N ⊕ Fin N → ℝ) → ℝ := fun b n ω ↦ ω b (Sum.inr n)
    ∑ b : Bool, (p b).toReal *
        P.real {ω | thermodDetect γMid (thermodSampleVar N (sI b) (sQ b) ω) ≠ b} ≤
      2 * Real.exp (-2 * thermodDecayRate roomTempTherModLink γMid * N) := by
  intro γMid P sI sQ
  have hord := roomTempTherModLink_basebandVar_lt
  exact thermodCanonical_bep_exponential_decay roomTempTherModLink
    (by dsimp [γMid]; linarith) (by dsimp [γMid]; linarith) hN p

/-- Noiseless threshold detection verification on `roomTempTherModLink` at the midpoint threshold
$\gamma_{\mathrm{mid}} = (\tilde{\sigma}_0^2 + \tilde{\sigma}_1^2) / 2$. -/
theorem roomTempTherModLink_detect_noiseless :
    let γMid := (roomTempTherModLink.basebandVar false + roomTempTherModLink.basebandVar true) / 2
    ∀ b : Bool, thermodDetect γMid (roomTempTherModLink.basebandVar b) = b := by
  intro γMid
  have hord := roomTempTherModLink_basebandVar_lt
  exact thermodDetect_noiseless roomTempTherModLink
    (by dsimp [γMid]; linarith) (by dsimp [γMid]; linarith)

/-- Canonical product-space instantiation and non-vacuity verification of
`noiseLoop_secrecy_indepFun` and `noiseLoop_secrecy_mutualInfo_eq_zero` for arbitrary bit-pair
prior `p : PMF (Bool × Bool)` and local Gaussian noise variances `vA vB : ℝ≥0`. -/
theorem noiseLoopCanonical_secrecy_verified (p : PMF (Bool × Bool)) (vA vB : ℝ≥0)
    {β : Type*} [MeasurableSpace β] {q : ℝ → β} (hq : Measurable q) :
    let P : Measure ((Bool × Bool) × (ℝ × ℝ)) :=
      p.toMeasure.prod ((gaussianReal 0 vA).prod (gaussianReal 0 vB))
    let bA : (Bool × Bool) × (ℝ × ℝ) → Bool := fun ω ↦ ω.1.1
    let bB : (Bool × Bool) × (ℝ × ℝ) → Bool := fun ω ↦ ω.1.2
    let ηA : (Bool × Bool) × (ℝ × ℝ) → ℝ := fun ω ↦ ω.2.1
    let ηB : (Bool × Bool) × (ℝ × ℝ) → ℝ := fun ω ↦ ω.2.2
    (fun ω ↦ (bA ω, bB ω)) ⟂ᵢ[P]
        (q ∘ fun ω ↦ noiseLoopObservable (bA ω) (bB ω) (ηA ω) (ηB ω)) ∧
      (InformationTheory.mutualInfoRV (fun ω ↦ (bA ω, bB ω))
        (q ∘ fun ω ↦ noiseLoopObservable (bA ω) (bB ω) (ηA ω) (ηB ω)) P).toReal = 0 := by
  intro P bA bB ηA ηB
  have hPrior : HasLaw (fun ω ↦ (bA ω, bB ω)) p.toMeasure P :=
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hNoise : IndepFun (fun ω ↦ (bA ω, bB ω)) (fun ω ↦ (ηA ω, ηB ω)) P :=
    indepFun_prod measurable_id measurable_id
  have hηA : HasLaw ηA (gaussianReal 0 vA) P :=
    ⟨(measurable_fst.comp measurable_snd).aemeasurable, by
      change P.map (Prod.fst ∘ Prod.snd) = gaussianReal 0 vA
      rw [← Measure.map_map measurable_fst measurable_snd, measurePreserving_snd.map_eq,
        ← Measure.fst, Measure.fst_prod]⟩
  have hηB : HasLaw ηB (gaussianReal 0 vB) P :=
    ⟨(measurable_snd.comp measurable_snd).aemeasurable, by
      change P.map (Prod.snd ∘ Prod.snd) = gaussianReal 0 vB
      rw [← Measure.map_map measurable_snd measurable_snd, measurePreserving_snd.map_eq,
        ← Measure.snd, Measure.snd_prod]⟩
  have hindη : IndepFun ηA ηB P :=
    (indepFun_iff_map_prod_eq_prod_map_map hηA.aemeasurable hηB.aemeasurable).2 (by
      change P.map (id ∘ Prod.snd) = (P.map ηA).prod (P.map ηB)
      rw [← Measure.map_map measurable_id measurable_snd, measurePreserving_snd.map_eq,
        Measure.map_id, hηA.map_eq, hηB.map_eq])
  exact ⟨noiseLoop_secrecy_indepFun p hPrior hNoise hindη hηA hηB hq,
    noiseLoop_secrecy_mutualInfo_eq_zero p hPrior hNoise hindη hηA hηB hq⟩

end ConcreteWitness

end Papers.arxiv_2312_02042
