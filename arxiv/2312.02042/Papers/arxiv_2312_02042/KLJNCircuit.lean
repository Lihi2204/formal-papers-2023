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

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasCondDistrib

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Kirchhoff-Law-Johnson-Noise (KLJN) Secure Key Exchange Circuit

Formalization of the statistical-physical Kirchhoff-Law-Johnson-Noise (KLJN) key exchange scheme
under standard Lean axioms, modeling resistor-indexed Johnson thermal noise, Kirchhoff loop
circuit equations, Gaussian wire voltage and loop current distributions, zero cross-covariance in
thermal equilibrium, full joint distribution symmetry on mixed-bit rounds, unconditional
information-theoretic secrecy, and legitimate key sifting.

## Main declarations

* `KLJNCircuit`: parameter bundle for a thermal-equilibrium KLJN loop with Boltzmann constant $k$,
  temperature $T$, noise bandwidth $\Delta f$, and distinct resistors $0 < R_L < R_H$.
* `KLJNCircuit.alpha`, `parallelResistance`, `johnsonNoisePSD`, `KLJNCircuit.resistor`,
  `KLJNCircuit.wireVoltagePSD`, `KLJNCircuit.wireVoltageVar`, `KLJNCircuit.wireCurrentVar`:
  resistance ratio $\alpha = R_H / R_L$, parallel resistance, Johnson noise power spectral density,
  and wire voltage/current noise variances.
* `wireVoltageVar_false_false`, `wireVoltageVar_mixed`, `wireVoltageVar_true_true`,
  `wireVoltageVar_strict_order`, `wireVoltageVar_ratio_mixed_eq`, `wireVoltageVar_ratio_high_eq`,
  `wireVoltageVar_alpha_ten_benchmark`: closed-form variance identities, strict variance ordering
  $\sigma_{00}^2 < \sigma_{01}^2 = \sigma_{10}^2 < \sigma_{11}^2$, variance ratios, and the
  $\alpha = 10$ benchmark.
* `kljnLoopCurrent`, `kljnWireVoltage`, `hasLaw_kljnWireVoltage`, `hasLaw_kljnLoopCurrent`,
  `integral_kljnWireVoltage_mul_loopCurrent_eq_zero`, `map_kljnWireVoltage_loopCurrent_symm`:
  Kirchhoff loop derivation of the exact zero-mean Gaussian laws of wire voltage and loop current,
  vanishing cross-covariance $\mathbb{E}[V_{\mathrm{wire}} I_{\mathrm{wire}}] = 0$, and exact
  equality of the joint $(V_{\mathrm{wire}}, I_{\mathrm{wire}})$ distribution between `01` and `10`.
* `kljn_partner_bit_from_var`, `kljnMixedRound_indepFun`,
  `kljnMixedRound_toReal_mutualInfo_eq_zero`, `kljnMixedRound_condMutualInfo_eq_zero`,
  `roomTempKLJNCircuit`: legitimate partner-bit recovery from exact variance, unconditional
  statistical independence and zero mutual information for any finite observable on $N$ wire
  samples given $b_A \ne b_B$, and a room-temperature witness.

## Source correspondence

* `arXiv:2312.02042v1`, Section II and Fig. 1 (`KLJN.pdf`): thermal noise spectrum indexing,
  four-resistor KLJN switch architecture, and four-round bit-exchange trace (`0110` vs. `0011`
  yielding mixed rounds at indices `1, 3` and shared key `10`).
* `arXiv:2312.02042v1`, Section III.A--III.B: Kirchhoff loop circuit analysis, power spectral
  density $S_v(f) = 4 k T R_A R_B / (R_A + R_B)$, variance identities for $00$, $01/10$, and $11$,
  numerical benchmark for $\alpha = 10$, legitimate partner-bit decoding, and passive
  eavesdropper indeterminacy on mixed-bit rounds.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2312_02042

section CircuitParameters

/-- Physical parameters of a Kirchhoff-Law-Johnson-Noise (KLJN) secure key exchange circuit in
thermal equilibrium: Boltzmann constant $k > 0$, temperature $T > 0$, bandwidth $\Delta f > 0$,
and low/high resistors $0 < R_L < R_H$. -/
@[ext]
structure KLJNCircuit where
  /-- Boltzmann constant $k$ (in $\mathrm{J}/\mathrm{K}$). -/
  boltzmannK : ℝ
  /-- Absolute temperature $T$ (in $\mathrm{K}$). -/
  temperature : ℝ
  /-- Noise bandwidth $\Delta f$ (in $\mathrm{Hz}$). -/
  bandwidth : ℝ
  /-- Low-valued resistor $R_L$ representing bit $0$ (in $\Omega$). -/
  resLow : ℝ
  /-- High-valued resistor $R_H$ representing bit $1$ (in $\Omega$). -/
  resHigh : ℝ
  /-- Positivity of Boltzmann's constant $k > 0$. -/
  boltzmannK_pos : 0 < boltzmannK
  /-- Positivity of absolute temperature $T > 0$. -/
  temperature_pos : 0 < temperature
  /-- Positivity of the noise bandwidth $\Delta f > 0$. -/
  bandwidth_pos : 0 < bandwidth
  /-- Positivity of the low resistor $R_L > 0$. -/
  resLow_pos : 0 < resLow
  /-- Strict ordering $R_L < R_H$ distinguishing bit $0$ from bit $1$. -/
  resLow_lt_resHigh : resLow < resHigh

namespace KLJNCircuit

/-- Positivity of the high resistor $R_H > 0$. -/
lemma resHigh_pos (c : KLJNCircuit) : 0 < c.resHigh :=
  c.resLow_pos.trans c.resLow_lt_resHigh

/-- Resistance ratio $\alpha = R_H / R_L$ of a KLJN circuit. -/
noncomputable def alpha (c : KLJNCircuit) : ℝ :=
  c.resHigh / c.resLow

/-- Definitional unfolding of `KLJNCircuit.alpha`. -/
lemma alpha_def (c : KLJNCircuit) : c.alpha = c.resHigh / c.resLow := rfl

/-- The resistance ratio satisfies $1 < \alpha$. -/
lemma one_lt_alpha (c : KLJNCircuit) : 1 < c.alpha :=
  (one_lt_div c.resLow_pos).2 c.resLow_lt_resHigh

/-- Positivity of the resistance ratio $\alpha > 0$. -/
lemma alpha_pos (c : KLJNCircuit) : 0 < c.alpha :=
  zero_lt_one.trans c.one_lt_alpha

/-- Expression of the high resistor as $R_H = \alpha R_L$. -/
lemma resHigh_eq_alpha_mul_resLow (c : KLJNCircuit) : c.resHigh = c.alpha * c.resLow :=
  (div_mul_cancel₀ c.resHigh c.resLow_pos.ne').symm

end KLJNCircuit

/-- Equivalent resistance $R_A R_B / (R_A + R_B)$ of two resistors connected in parallel. -/
noncomputable def parallelResistance (rA rB : ℝ) : ℝ :=
  rA * rB / (rA + rB)

/-- Definitional unfolding of `parallelResistance`. -/
lemma parallelResistance_def (rA rB : ℝ) :
    parallelResistance rA rB = rA * rB / (rA + rB) := rfl

/-- Symmetry of parallel resistance: $R_A \parallel R_B = R_B \parallel R_A$. -/
lemma parallelResistance_comm (rA rB : ℝ) :
    parallelResistance rA rB = parallelResistance rB rA := by
  simp only [parallelResistance_def, mul_comm, add_comm]

/-- Parallel combination of two identical resistors $R \parallel R = R / 2$. -/
@[simp, grind =]
lemma parallelResistance_self (r : ℝ) : parallelResistance r r = r / 2 := by
  by_cases hr : r = 0
  · simp [parallelResistance_def, hr]
  · rw [parallelResistance_def, ← two_mul, mul_div_mul_right r 2 hr]

/-- Positivity of parallel resistance for positive resistors. -/
lemma parallelResistance_pos {rA rB : ℝ} (hrA : 0 < rA) (hrB : 0 < rB) :
    0 < parallelResistance rA rB :=
  div_pos (mul_pos hrA hrB) (add_pos hrA hrB)

/-- One-sided Johnson thermal noise voltage power spectral density $4 k T R$. -/
def johnsonNoisePSD (k T r : ℝ) : ℝ :=
  4 * k * T * r

/-- Definitional unfolding of `johnsonNoisePSD`. -/
lemma johnsonNoisePSD_def (k T r : ℝ) : johnsonNoisePSD k T r = 4 * k * T * r := rfl

/-- Vanishing Johnson noise power spectral density at zero resistance. -/
@[simp, grind =]
lemma johnsonNoisePSD_zero_right (k T : ℝ) : johnsonNoisePSD k T 0 = 0 := by
  simp [johnsonNoisePSD_def]

/-- Positivity of Johnson thermal noise power spectral density for positive parameters. -/
lemma johnsonNoisePSD_pos {k T r : ℝ} (hk : 0 < k) (hT : 0 < T) (hr : 0 < r) :
    0 < johnsonNoisePSD k T r := by
  rw [johnsonNoisePSD_def]
  positivity

namespace KLJNCircuit

/-- Resistor selected by a party encoding bit `b` (`false` maps to $R_L$, `true` maps to $R_H$). -/
def resistor (c : KLJNCircuit) (b : Bool) : ℝ :=
  cond b c.resHigh c.resLow

/-- Definitional unfolding of `KLJNCircuit.resistor`. -/
lemma resistor_def (c : KLJNCircuit) (b : Bool) :
    c.resistor b = cond b c.resHigh c.resLow := rfl

/-- Bit `false` selects the low resistor $R_L$. -/
@[simp, grind =]
lemma resistor_false (c : KLJNCircuit) : c.resistor false = c.resLow := rfl

/-- Bit `true` selects the high resistor $R_H$. -/
@[simp, grind =]
lemma resistor_true (c : KLJNCircuit) : c.resistor true = c.resHigh := rfl

/-- Positivity of the resistor selected for any bit `b`. -/
lemma resistor_pos (c : KLJNCircuit) (b : Bool) : 0 < c.resistor b := by
  cases b <;> simp [c.resLow_pos, c.resHigh_pos]

/-- Thermal noise voltage variance $4 k T R_b \Delta f$ of a single branch for bit `b`. -/
def sourceNoiseVar (c : KLJNCircuit) (b : Bool) : ℝ :=
  johnsonNoisePSD c.boltzmannK c.temperature (c.resistor b) * c.bandwidth

/-- Definitional unfolding of `KLJNCircuit.sourceNoiseVar`. -/
lemma sourceNoiseVar_def (c : KLJNCircuit) (b : Bool) :
    c.sourceNoiseVar b = 4 * c.boltzmannK * c.temperature * c.resistor b * c.bandwidth := rfl

/-- Positivity of single-branch thermal noise variance. -/
lemma sourceNoiseVar_pos (c : KLJNCircuit) (b : Bool) : 0 < c.sourceNoiseVar b := by
  rw [sourceNoiseVar_def]
  have hr := c.resistor_pos b
  have hk := c.boltzmannK_pos
  have hT := c.temperature_pos
  have hf := c.bandwidth_pos
  positivity

/-- Nonnegativity of single-branch thermal noise variance. -/
lemma sourceNoiseVar_nonneg (c : KLJNCircuit) (b : Bool) : 0 ≤ c.sourceNoiseVar b :=
  (c.sourceNoiseVar_pos b).le

/-- Nonnegative-real thermal noise variance of a single branch for bit `b`. -/
def sourceNoiseVarNN (c : KLJNCircuit) (b : Bool) : ℝ≥0 :=
  NNReal.mk (c.sourceNoiseVar b) (c.sourceNoiseVar_nonneg b)

/-- Coercion of `sourceNoiseVarNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_sourceNoiseVarNN (c : KLJNCircuit) (b : Bool) :
    (c.sourceNoiseVarNN b : ℝ) = c.sourceNoiseVar b := rfl

/-- Wire noise voltage power spectral density $S_v(f) = 4 k T \frac{R_A R_B}{R_A + R_B}$. -/
noncomputable def wireVoltagePSD (c : KLJNCircuit) (bA bB : Bool) : ℝ :=
  johnsonNoisePSD c.boltzmannK c.temperature
    (parallelResistance (c.resistor bA) (c.resistor bB))

/-- Definitional unfolding of `KLJNCircuit.wireVoltagePSD`. -/
lemma wireVoltagePSD_def (c : KLJNCircuit) (bA bB : Bool) :
    c.wireVoltagePSD bA bB =
      4 * c.boltzmannK * c.temperature *
        (c.resistor bA * c.resistor bB / (c.resistor bA + c.resistor bB)) := rfl

/-- Symmetry of the wire noise voltage PSD under exchanging Alice's and Bob's bits. -/
lemma wireVoltagePSD_comm (c : KLJNCircuit) (bA bB : Bool) :
    c.wireVoltagePSD bA bB = c.wireVoltagePSD bB bA := by
  simp only [wireVoltagePSD, parallelResistance_comm]

/-- Positivity of the wire noise voltage PSD. -/
lemma wireVoltagePSD_pos (c : KLJNCircuit) (bA bB : Bool) : 0 < c.wireVoltagePSD bA bB :=
  johnsonNoisePSD_pos c.boltzmannK_pos c.temperature_pos
    (parallelResistance_pos (c.resistor_pos bA) (c.resistor_pos bB))

/-- Wire noise voltage variance $\sigma_{b_A b_B}^2 = 4 k T \frac{R_A R_B}{R_A + R_B} \Delta f$. -/
noncomputable def wireVoltageVar (c : KLJNCircuit) (bA bB : Bool) : ℝ :=
  c.wireVoltagePSD bA bB * c.bandwidth

/-- Definitional unfolding of `KLJNCircuit.wireVoltageVar`. -/
lemma wireVoltageVar_def (c : KLJNCircuit) (bA bB : Bool) :
    c.wireVoltageVar bA bB =
      4 * c.boltzmannK * c.temperature *
        (c.resistor bA * c.resistor bB / (c.resistor bA + c.resistor bB)) * c.bandwidth := rfl

/-- Symmetry of wire noise voltage variance under exchanging Alice's and Bob's bits. -/
lemma wireVoltageVar_comm (c : KLJNCircuit) (bA bB : Bool) :
    c.wireVoltageVar bA bB = c.wireVoltageVar bB bA := by
  rw [wireVoltageVar, wireVoltageVar, wireVoltagePSD_comm]

/-- Positivity of wire noise voltage variance. -/
lemma wireVoltageVar_pos (c : KLJNCircuit) (bA bB : Bool) : 0 < c.wireVoltageVar bA bB :=
  mul_pos (c.wireVoltagePSD_pos bA bB) c.bandwidth_pos

/-- Nonnegativity of wire noise voltage variance. -/
lemma wireVoltageVar_nonneg (c : KLJNCircuit) (bA bB : Bool) : 0 ≤ c.wireVoltageVar bA bB :=
  (c.wireVoltageVar_pos bA bB).le

/-- Nonnegative-real wire noise voltage variance $\sigma_{b_A b_B}^2$. -/
noncomputable def wireVoltageVarNN (c : KLJNCircuit) (bA bB : Bool) : ℝ≥0 :=
  NNReal.mk (c.wireVoltageVar bA bB) (c.wireVoltageVar_nonneg bA bB)

/-- Coercion of `wireVoltageVarNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_wireVoltageVarNN (c : KLJNCircuit) (bA bB : Bool) :
    (c.wireVoltageVarNN bA bB : ℝ) = c.wireVoltageVar bA bB := rfl

/-- Wire noise loop current variance $\sigma_{i, b_A b_B}^2 = \frac{4 k T \Delta f}{R_A + R_B}$. -/
noncomputable def wireCurrentVar (c : KLJNCircuit) (bA bB : Bool) : ℝ :=
  4 * c.boltzmannK * c.temperature * c.bandwidth / (c.resistor bA + c.resistor bB)

/-- Definitional unfolding of `KLJNCircuit.wireCurrentVar`. -/
lemma wireCurrentVar_def (c : KLJNCircuit) (bA bB : Bool) :
    c.wireCurrentVar bA bB =
      4 * c.boltzmannK * c.temperature * c.bandwidth / (c.resistor bA + c.resistor bB) := rfl

/-- Symmetry of wire noise current variance under exchanging Alice's and Bob's bits. -/
lemma wireCurrentVar_comm (c : KLJNCircuit) (bA bB : Bool) :
    c.wireCurrentVar bA bB = c.wireCurrentVar bB bA := by
  simp only [wireCurrentVar_def, add_comm]

/-- Positivity of wire noise current variance. -/
lemma wireCurrentVar_pos (c : KLJNCircuit) (bA bB : Bool) : 0 < c.wireCurrentVar bA bB := by
  rw [wireCurrentVar_def]
  exact div_pos
    (mul_pos (mul_pos (mul_pos (by norm_num) c.boltzmannK_pos) c.temperature_pos) c.bandwidth_pos)
    (add_pos (c.resistor_pos bA) (c.resistor_pos bB))

/-- Nonnegativity of wire noise current variance. -/
lemma wireCurrentVar_nonneg (c : KLJNCircuit) (bA bB : Bool) : 0 ≤ c.wireCurrentVar bA bB :=
  (c.wireCurrentVar_pos bA bB).le

/-- Nonnegative-real wire noise loop current variance $\sigma_{i, b_A b_B}^2$. -/
noncomputable def wireCurrentVarNN (c : KLJNCircuit) (bA bB : Bool) : ℝ≥0 :=
  NNReal.mk (c.wireCurrentVar bA bB) (c.wireCurrentVar_nonneg bA bB)

/-- Coercion of `wireCurrentVarNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_wireCurrentVarNN (c : KLJNCircuit) (bA bB : Bool) :
    (c.wireCurrentVarNN bA bB : ℝ) = c.wireCurrentVar bA bB := rfl

end KLJNCircuit

end CircuitParameters

section VarianceIdentities

namespace KLJNCircuit

/-- Closed-form wire voltage variance for bit pair `00`:
$\sigma_{00}^2 = 4 k T \frac{R_L}{2} \Delta f$. -/
theorem wireVoltageVar_false_false (c : KLJNCircuit) :
    c.wireVoltageVar false false =
      4 * c.boltzmannK * c.temperature * (c.resLow / 2) * c.bandwidth := by
  rw [wireVoltageVar, wireVoltagePSD, resistor_false, parallelResistance_self, johnsonNoisePSD_def]

/-- Closed-form wire voltage variance for mixed bit pairs `01` and `10`:
$\sigma_{01}^2 = \sigma_{10}^2 = 4 k T R_L \frac{\alpha}{1 + \alpha} \Delta f$. -/
theorem wireVoltageVar_mixed (c : KLJNCircuit) :
    c.wireVoltageVar false true =
        4 * c.boltzmannK * c.temperature * c.resLow * (c.alpha / (1 + c.alpha)) * c.bandwidth ∧
      c.wireVoltageVar true false =
        4 * c.boltzmannK * c.temperature * c.resLow * (c.alpha / (1 + c.alpha)) * c.bandwidth := by
  have h01 : c.wireVoltageVar false true =
      4 * c.boltzmannK * c.temperature * c.resLow * (c.alpha / (1 + c.alpha)) * c.bandwidth := by
    rw [wireVoltageVar_def, resistor_false, resistor_true, alpha_def]
    have hrL : c.resLow ≠ 0 := c.resLow_pos.ne'
    have hsum : c.resLow + c.resHigh ≠ 0 := (add_pos c.resLow_pos c.resHigh_pos).ne'
    have h1a : 1 + c.resHigh / c.resLow ≠ 0 :=
      (add_pos zero_lt_one (div_pos c.resHigh_pos c.resLow_pos)).ne'
    field_simp
  exact ⟨h01, (c.wireVoltageVar_comm true false).trans h01⟩

/-- Closed-form wire voltage variance for bit pair `11`:
$\sigma_{11}^2 = 4 k T R_L \frac{\alpha}{2} \Delta f$. -/
theorem wireVoltageVar_true_true (c : KLJNCircuit) :
    c.wireVoltageVar true true =
      4 * c.boltzmannK * c.temperature * c.resLow * (c.alpha / 2) * c.bandwidth := by
  rw [wireVoltageVar_def, resistor_true, alpha_def]
  have hrL : c.resLow ≠ 0 := c.resLow_pos.ne'
  field_simp
  ring

/-- Strict variance ordering across bit combinations:
$\sigma_{00}^2 < \sigma_{01}^2 = \sigma_{10}^2 < \sigma_{11}^2$. -/
theorem wireVoltageVar_strict_order (c : KLJNCircuit) :
    c.wireVoltageVar false false < c.wireVoltageVar false true ∧
      c.wireVoltageVar false true = c.wireVoltageVar true false ∧
      c.wireVoltageVar true false < c.wireVoltageVar true true := by
  set scale := 4 * c.boltzmannK * c.temperature * c.resLow * c.bandwidth
  have hscale : 0 < scale := by
    have hk := c.boltzmannK_pos
    have hT := c.temperature_pos
    have hrL := c.resLow_pos
    have hf := c.bandwidth_pos
    positivity
  have hα : 1 < c.alpha := c.one_lt_alpha
  have hα_pos : 0 < c.alpha := c.alpha_pos
  have h00 : c.wireVoltageVar false false = scale * (1 / 2) := by
    rw [wireVoltageVar_false_false]
    ring
  have h01 : c.wireVoltageVar false true = scale * (c.alpha / (1 + c.alpha)) := by
    rw [(wireVoltageVar_mixed c).1]
    ring
  have h10 : c.wireVoltageVar true false = scale * (c.alpha / (1 + c.alpha)) := by
    rw [(wireVoltageVar_mixed c).2]
    ring
  have h11 : c.wireVoltageVar true true = scale * (c.alpha / 2) := by
    rw [wireVoltageVar_true_true]
    ring
  have h_low_mid : (1 : ℝ) / 2 < c.alpha / (1 + c.alpha) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h_mid_high : c.alpha / (1 + c.alpha) < c.alpha / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨?_, (wireVoltageVar_mixed c).1.trans (wireVoltageVar_mixed c).2.symm, ?_⟩
  · rw [h00, h01]
    exact mul_lt_mul_of_pos_left h_low_mid hscale
  · rw [h10, h11]
    exact mul_lt_mul_of_pos_left h_mid_high hscale

/-- Ratio of mixed-bit variance to low-bit variance:
$\sigma_{01}^2 / \sigma_{00}^2 = \frac{2 \alpha}{1 + \alpha}$. -/
theorem wireVoltageVar_ratio_mixed_eq (c : KLJNCircuit) :
    c.wireVoltageVar false true / c.wireVoltageVar false false =
      2 * c.alpha / (1 + c.alpha) := by
  rw [(wireVoltageVar_mixed c).1, wireVoltageVar_false_false]
  have hk : c.boltzmannK ≠ 0 := c.boltzmannK_pos.ne'
  have hT : c.temperature ≠ 0 := c.temperature_pos.ne'
  have hrL : c.resLow ≠ 0 := c.resLow_pos.ne'
  have hf : c.bandwidth ≠ 0 := c.bandwidth_pos.ne'
  have h1a : 1 + c.alpha ≠ 0 := (add_pos zero_lt_one c.alpha_pos).ne'
  field_simp

/-- Ratio of high-bit variance to low-bit variance:
$\sigma_{11}^2 / \sigma_{00}^2 = \alpha$. -/
theorem wireVoltageVar_ratio_high_eq (c : KLJNCircuit) :
    c.wireVoltageVar true true / c.wireVoltageVar false false = c.alpha := by
  rw [wireVoltageVar_true_true, wireVoltageVar_false_false]
  have hk : c.boltzmannK ≠ 0 := c.boltzmannK_pos.ne'
  have hT : c.temperature ≠ 0 := c.temperature_pos.ne'
  have hrL : c.resLow ≠ 0 := c.resLow_pos.ne'
  have hf : c.bandwidth ≠ 0 := c.bandwidth_pos.ne'
  field_simp

/-- Numerical benchmark at resistance ratio $\alpha = 10$: the mixed-bit variance ratio is
$20 / 11$ (within $2 \times 10^{-5}$ of $1.8182$) and the high-bit variance ratio is $10$. -/
theorem wireVoltageVar_alpha_ten_benchmark (c : KLJNCircuit) (hα : c.alpha = 10) :
    c.wireVoltageVar false true / c.wireVoltageVar false false = 20 / 11 ∧
      |c.wireVoltageVar false true / c.wireVoltageVar false false - 1.8182| <
        2 * (10 : ℝ) ^ (-5 : ℤ) ∧
      c.wireVoltageVar true true / c.wireVoltageVar false false = 10 := by
  rw [wireVoltageVar_ratio_mixed_eq, wireVoltageVar_ratio_high_eq, hα]
  norm_num

end KLJNCircuit

end VarianceIdentities

section KirchhoffLaws

/-- Loop current $I_{\mathrm{wire}}(\omega) = (v_A(\omega) - v_B(\omega)) / (R_A + R_B)$ driven by
Alice's and Bob's thermal noise voltage sources $v_A$ and $v_B$ across resistors $R_A$ and $R_B$. -/
noncomputable def kljnLoopCurrent {Ω : Type*} (rA rB : ℝ) (vA vB : Ω → ℝ) (ω : Ω) : ℝ :=
  (vA ω - vB ω) / (rA + rB)

/-- Definitional unfolding of `kljnLoopCurrent`. -/
lemma kljnLoopCurrent_def {Ω : Type*} (rA rB : ℝ) (vA vB : Ω → ℝ) (ω : Ω) :
    kljnLoopCurrent rA rB vA vB ω = (vA ω - vB ω) / (rA + rB) := rfl

/-- Equal source voltages produce zero loop current. -/
@[simp, grind =]
lemma kljnLoopCurrent_self {Ω : Type*} (rA rB : ℝ) (v : Ω → ℝ) (ω : Ω) :
    kljnLoopCurrent rA rB v v ω = 0 := by
  simp [kljnLoopCurrent_def]

/-- Wire node voltage
$V_{\mathrm{wire}}(\omega) = (R_B v_A(\omega) + R_A v_B(\omega)) / (R_A + R_B)$
determined by Kirchhoff's voltage and current laws in the two-resistor loop. -/
noncomputable def kljnWireVoltage {Ω : Type*} (rA rB : ℝ) (vA vB : Ω → ℝ) (ω : Ω) : ℝ :=
  (rB * vA ω + rA * vB ω) / (rA + rB)

/-- Definitional unfolding of `kljnWireVoltage`. -/
lemma kljnWireVoltage_def {Ω : Type*} (rA rB : ℝ) (vA vB : Ω → ℝ) (ω : Ω) :
    kljnWireVoltage rA rB vA vB ω = (rB * vA ω + rA * vB ω) / (rA + rB) := rfl

/-- Kirchhoff voltage drop relation $V_{\mathrm{wire}} = v_A - R_A I_{\mathrm{wire}}$. -/
lemma kljnWireVoltage_eq_sub_mul_loopCurrent {Ω : Type*} {rA rB : ℝ} (hr : rA + rB ≠ 0)
    (vA vB : Ω → ℝ) (ω : Ω) :
    kljnWireVoltage rA rB vA vB ω = vA ω - rA * kljnLoopCurrent rA rB vA vB ω := by
  rw [kljnWireVoltage_def, kljnLoopCurrent_def]
  field_simp
  ring

private noncomputable def kljnCombVarNN (c : KLJNCircuit) (bA bB : Bool) (u w : ℝ) : ℝ≥0 :=
  NNReal.mk (u ^ 2 * c.wireVoltageVar bA bB + w ^ 2 * c.wireCurrentVar bA bB)
    (add_nonneg (mul_nonneg (sq_nonneg u) (c.wireVoltageVar_nonneg bA bB))
      (mul_nonneg (sq_nonneg w) (c.wireCurrentVar_nonneg bA bB)))

private lemma hasLaw_kljnLinearComb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (bA bB : Bool) (u w : ℝ) {vA vB : Ω → ℝ} (hind : IndepFun vA vB P)
    (hvA : HasLaw vA (gaussianReal 0 (c.sourceNoiseVarNN bA)) P)
    (hvB : HasLaw vB (gaussianReal 0 (c.sourceNoiseVarNN bB)) P) :
    HasLaw (fun ω ↦ u * kljnWireVoltage (c.resistor bA) (c.resistor bB) vA vB ω +
        w * kljnLoopCurrent (c.resistor bA) (c.resistor bB) vA vB ω)
      (gaussianReal 0 (kljnCombVarNN c bA bB u w)) P := by
  set rA := c.resistor bA
  set rB := c.resistor bB
  set a₁ := (u * rB + w) / (rA + rB)
  set a₂ := (u * rA - w) / (rA + rB)
  have hfun : (fun ω ↦ u * kljnWireVoltage rA rB vA vB ω + w * kljnLoopCurrent rA rB vA vB ω) =
      (fun ω ↦ a₁ * vA ω) + (fun ω ↦ a₂ * vB ω) := by
    ext ω
    simp only [Pi.add_apply, kljnWireVoltage_def, kljnLoopCurrent_def, a₁, a₂]
    ring
  have hvA_mul := gaussianReal_const_mul hvA a₁
  have hvB_mul := gaussianReal_const_mul hvB a₂
  have hind_mul : IndepFun (fun ω ↦ a₁ * vA ω) (fun ω ↦ a₂ * vB ω) P :=
    hind.comp (measurable_const_mul a₁) (measurable_const_mul a₂)
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_mul hvA_mul hvB_mul
  have hvar : NNReal.mk (a₁ ^ 2) (sq_nonneg a₁) * c.sourceNoiseVarNN bA +
      NNReal.mk (a₂ ^ 2) (sq_nonneg a₂) * c.sourceNoiseVarNN bB =
      kljnCombVarNN c bA bB u w := by
    rw [← NNReal.coe_inj]
    change a₁ ^ 2 * c.sourceNoiseVar bA + a₂ ^ 2 * c.sourceNoiseVar bB =
      u ^ 2 * c.wireVoltageVar bA bB + w ^ 2 * c.wireCurrentVar bA bB
    rw [KLJNCircuit.sourceNoiseVar_def, KLJNCircuit.sourceNoiseVar_def,
      KLJNCircuit.wireVoltageVar_def, KLJNCircuit.wireCurrentVar_def]
    change ((u * rB + w) / (rA + rB)) ^ 2 * (4 * c.boltzmannK * c.temperature * rA * c.bandwidth) +
        ((u * rA - w) / (rA + rB)) ^ 2 * (4 * c.boltzmannK * c.temperature * rB * c.bandwidth) =
      u ^ 2 * (4 * c.boltzmannK * c.temperature * (rA * rB / (rA + rB)) * c.bandwidth) +
        w ^ 2 * (4 * c.boltzmannK * c.temperature * c.bandwidth / (rA + rB))
    have hsum : rA + rB ≠ 0 := (add_pos (c.resistor_pos bA) (c.resistor_pos bB)).ne'
    field_simp
    ring
  rw [hfun]
  refine ⟨hvA_mul.aemeasurable.add hvB_mul.aemeasurable, ?_⟩
  rw [hmap, hvar, mul_zero, mul_zero, add_zero]

/-- Exact Gaussian law of the KLJN wire voltage:
$V_{\mathrm{wire}} \sim \mathcal{N}(0, \sigma_{b_A b_B}^2)$. -/
theorem hasLaw_kljnWireVoltage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (bA bB : Bool) {vA vB : Ω → ℝ} (hind : IndepFun vA vB P)
    (hvA : HasLaw vA (gaussianReal 0 (c.sourceNoiseVarNN bA)) P)
    (hvB : HasLaw vB (gaussianReal 0 (c.sourceNoiseVarNN bB)) P) :
    HasLaw (kljnWireVoltage (c.resistor bA) (c.resistor bB) vA vB)
      (gaussianReal 0 (c.wireVoltageVarNN bA bB)) P := by
  have h := hasLaw_kljnLinearComb c bA bB 1 0 hind hvA hvB
  have hfun : (fun ω ↦ 1 * kljnWireVoltage (c.resistor bA) (c.resistor bB) vA vB ω +
      0 * kljnLoopCurrent (c.resistor bA) (c.resistor bB) vA vB ω) =
      kljnWireVoltage (c.resistor bA) (c.resistor bB) vA vB := by
    ext ω
    ring
  have hvar : kljnCombVarNN c bA bB 1 0 = c.wireVoltageVarNN bA bB := by
    rw [← NNReal.coe_inj]
    dsimp [kljnCombVarNN, KLJNCircuit.wireVoltageVarNN]
    simp
  rwa [hfun, hvar] at h

/-- Exact Gaussian law of the KLJN loop current:
$I_{\mathrm{wire}} \sim \mathcal{N}(0, \sigma_{i, b_A b_B}^2)$. -/
theorem hasLaw_kljnLoopCurrent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (bA bB : Bool) {vA vB : Ω → ℝ} (hind : IndepFun vA vB P)
    (hvA : HasLaw vA (gaussianReal 0 (c.sourceNoiseVarNN bA)) P)
    (hvB : HasLaw vB (gaussianReal 0 (c.sourceNoiseVarNN bB)) P) :
    HasLaw (kljnLoopCurrent (c.resistor bA) (c.resistor bB) vA vB)
      (gaussianReal 0 (c.wireCurrentVarNN bA bB)) P := by
  have h := hasLaw_kljnLinearComb c bA bB 0 1 hind hvA hvB
  have hfun : (fun ω ↦ 0 * kljnWireVoltage (c.resistor bA) (c.resistor bB) vA vB ω +
      1 * kljnLoopCurrent (c.resistor bA) (c.resistor bB) vA vB ω) =
      kljnLoopCurrent (c.resistor bA) (c.resistor bB) vA vB := by
    ext ω
    ring
  have hvar : kljnCombVarNN c bA bB 0 1 = c.wireCurrentVarNN bA bB := by
    rw [← NNReal.coe_inj]
    dsimp [kljnCombVarNN, KLJNCircuit.wireCurrentVarNN]
    simp
  rwa [hfun, hvar] at h

private lemma charFun_map_toLp_kljnWireVoltage_loopCurrent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (bA bB : Bool) {vA vB : Ω → ℝ} (hind : IndepFun vA vB P)
    (hvA : HasLaw vA (gaussianReal 0 (c.sourceNoiseVarNN bA)) P)
    (hvB : HasLaw vB (gaussianReal 0 (c.sourceNoiseVarNN bB)) P)
    (t : WithLp 2 (ℝ × ℝ)) :
    charFun ((P.map (fun ω ↦
        (kljnWireVoltage (c.resistor bA) (c.resistor bB) vA vB ω,
          kljnLoopCurrent (c.resistor bA) (c.resistor bB) vA vB ω))).map (WithLp.toLp 2)) t =
      Complex.exp (-(((WithLp.ofLp t).1 ^ 2 * c.wireVoltageVar bA bB +
        (WithLp.ofLp t).2 ^ 2 * c.wireCurrentVar bA bB) / 2)) := by
  set V := kljnWireVoltage (c.resistor bA) (c.resistor bB) vA vB
  set I := kljnLoopCurrent (c.resistor bA) (c.resistor bB) vA vB
  have hV := hasLaw_kljnWireVoltage c bA bB hind hvA hvB
  have hI := hasLaw_kljnLoopCurrent c bA bB hind hvA hvB
  have hVI : AEMeasurable (fun ω ↦ (V ω, I ω)) P := hV.aemeasurable.prodMk hI.aemeasurable
  have hY : AEMeasurable (fun ω ↦ WithLp.toLp 2 (V ω, I ω)) P :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable.comp_aemeasurable hVI
  have hmap_comp : (P.map (fun ω ↦ (V ω, I ω))).map (WithLp.toLp 2) =
      P.map (fun ω ↦ WithLp.toLp 2 (V ω, I ω)) := by
    rw [← MeasurableEquiv.coe_toLp, AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable.aemeasurable hVI]
    rfl
  rw [hmap_comp, charFun_map_eq_charFun_map_inner_one hY t]
  have hlin := hasLaw_kljnLinearComb c bA bB (WithLp.ofLp t).1 (WithLp.ofLp t).2 hind hvA hvB
  have hinner : (fun ω ↦ ⟪WithLp.toLp 2 (V ω, I ω), t⟫) =
      fun ω ↦ (WithLp.ofLp t).1 * V ω + (WithLp.ofLp t).2 * I ω := by
    ext ω
    simp only [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  have hcoe : (kljnCombVarNN c bA bB (WithLp.ofLp t).1 (WithLp.ofLp t).2 : ℝ) =
      (WithLp.ofLp t).1 ^ 2 * c.wireVoltageVar bA bB +
        (WithLp.ofLp t).2 ^ 2 * c.wireCurrentVar bA bB := rfl
  rw [hinner, hlin.map_eq, charFun_gaussianReal, hcoe]
  simp

/-- Exact product Gaussian distribution of `(V_wire, I_wire)`: the wire voltage and loop current
are independent zero-mean Gaussian random variables with variances $\sigma_{b_A b_B}^2$ and
$\sigma_{i, b_A b_B}^2$. -/
theorem map_kljnWireVoltage_loopCurrent_eq_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (bA bB : Bool) {vA vB : Ω → ℝ} (hind : IndepFun vA vB P)
    (hvA : HasLaw vA (gaussianReal 0 (c.sourceNoiseVarNN bA)) P)
    (hvB : HasLaw vB (gaussianReal 0 (c.sourceNoiseVarNN bB)) P) :
    P.map (fun ω ↦ (kljnWireVoltage (c.resistor bA) (c.resistor bB) vA vB ω,
        kljnLoopCurrent (c.resistor bA) (c.resistor bB) vA vB ω)) =
      (gaussianReal 0 (c.wireVoltageVarNN bA bB)).prod
        (gaussianReal 0 (c.wireCurrentVarNN bA bB)) := by
  have hV := hasLaw_kljnWireVoltage c bA bB hind hvA hvB
  have hI := hasLaw_kljnLoopCurrent c bA bB hind hvA hvB
  have : IsProbabilityMeasure P := hvA.isProbabilityMeasure
  have : IsFiniteMeasure (P.map (fun ω ↦
      (kljnWireVoltage (c.resistor bA) (c.resistor bB) vA vB ω,
        kljnLoopCurrent (c.resistor bA) (c.resistor bB) vA vB ω))) :=
    Measure.isFiniteMeasure_map _ _
  refine (charFun_eq_prod_iff (μ := gaussianReal 0 (c.wireVoltageVarNN bA bB))
    (ν := gaussianReal 0 (c.wireCurrentVarNN bA bB))).1 fun t ↦ ?_
  rw [charFun_map_toLp_kljnWireVoltage_loopCurrent c bA bB hind hvA hvB t,
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  simp only [KLJNCircuit.coe_wireVoltageVarNN, KLJNCircuit.coe_wireCurrentVarNN,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  congr 1
  ring

/-- Vanishing cross-covariance $\mathbb{E}[V_{\mathrm{wire}} \cdot I_{\mathrm{wire}}] = 0$ in
thermal equilibrium. -/
theorem integral_kljnWireVoltage_mul_loopCurrent_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (bA bB : Bool) {vA vB : Ω → ℝ} (hind : IndepFun vA vB P)
    (hvA : HasLaw vA (gaussianReal 0 (c.sourceNoiseVarNN bA)) P)
    (hvB : HasLaw vB (gaussianReal 0 (c.sourceNoiseVarNN bB)) P) :
    ∫ ω, kljnWireVoltage (c.resistor bA) (c.resistor bB) vA vB ω *
      kljnLoopCurrent (c.resistor bA) (c.resistor bB) vA vB ω ∂P = 0 := by
  set V := kljnWireVoltage (c.resistor bA) (c.resistor bB) vA vB
  set I := kljnLoopCurrent (c.resistor bA) (c.resistor bB) vA vB
  have hV := hasLaw_kljnWireVoltage c bA bB hind hvA hvB
  have hI := hasLaw_kljnLoopCurrent c bA bB hind hvA hvB
  have hVI : AEMeasurable (fun ω ↦ (V ω, I ω)) P := hV.aemeasurable.prodMk hI.aemeasurable
  have hmap : ∫ ω, V ω * I ω ∂P = ∫ z : ℝ × ℝ, z.1 * z.2 ∂(P.map (fun ω ↦ (V ω, I ω))) :=
    (integral_map hVI (continuous_fst.mul continuous_snd).aestronglyMeasurable).symm
  rw [hmap, map_kljnWireVoltage_loopCurrent_eq_prod c bA bB hind hvA hvB,
    integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]
  simp only [integral_id_gaussianReal, mul_zero]

/-- Full joint distribution symmetry on mixed-bit rounds: the pushforward measure of
`(V_wire, I_wire)` on `ℝ × ℝ` is strictly identical between `(false, true)` (`01`) and
`(true, false)` (`10`). -/
theorem map_kljnWireVoltage_loopCurrent_symm
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (c : KLJNCircuit)
    {vA01 vB01 : Ω₁ → ℝ} (hind01 : IndepFun vA01 vB01 P₁)
    (hvA01 : HasLaw vA01 (gaussianReal 0 (c.sourceNoiseVarNN false)) P₁)
    (hvB01 : HasLaw vB01 (gaussianReal 0 (c.sourceNoiseVarNN true)) P₁)
    {vA10 vB10 : Ω₂ → ℝ} (hind10 : IndepFun vA10 vB10 P₂)
    (hvA10 : HasLaw vA10 (gaussianReal 0 (c.sourceNoiseVarNN true)) P₂)
    (hvB10 : HasLaw vB10 (gaussianReal 0 (c.sourceNoiseVarNN false)) P₂) :
    P₁.map (fun ω ↦ (kljnWireVoltage c.resLow c.resHigh vA01 vB01 ω,
        kljnLoopCurrent c.resLow c.resHigh vA01 vB01 ω)) =
      P₂.map (fun ω ↦ (kljnWireVoltage c.resHigh c.resLow vA10 vB10 ω,
        kljnLoopCurrent c.resHigh c.resLow vA10 vB10 ω)) := by
  have : IsProbabilityMeasure P₁ := hvA01.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hvA10.isProbabilityMeasure
  let μ01 := P₁.map (fun ω ↦ (kljnWireVoltage c.resLow c.resHigh vA01 vB01 ω,
    kljnLoopCurrent c.resLow c.resHigh vA01 vB01 ω))
  let μ10 := P₂.map (fun ω ↦ (kljnWireVoltage c.resHigh c.resLow vA10 vB10 ω,
    kljnLoopCurrent c.resHigh c.resLow vA10 vB10 ω))
  have : IsFiniteMeasure (μ01.map (WithLp.toLp 2)) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (μ10.map (WithLp.toLp 2)) := Measure.isFiniteMeasure_map _ _
  refine (MeasurableEquiv.toLp 2 (ℝ × ℝ)).map_measurableEquiv_injective
    (Measure.ext_of_charFun (funext fun t ↦ ?_))
  rw [MeasurableEquiv.coe_toLp]
  have h01 := charFun_map_toLp_kljnWireVoltage_loopCurrent c false true hind01 hvA01 hvB01 t
  have h10 := charFun_map_toLp_kljnWireVoltage_loopCurrent c true false hind10 hvA10 hvB10 t
  simp only [KLJNCircuit.resistor_false, KLJNCircuit.resistor_true] at h01 h10
  rw [h01, h10, c.wireVoltageVar_comm false true, c.wireCurrentVar_comm false true]

end KirchhoffLaws

section SecrecyAndDecoding

namespace KLJNCircuit

/-- Legitimate partner-bit decoder from own bit `bA` and exact wire voltage variance `v`:
returns `false` when `v = c.wireVoltageVar bA false` and `true` otherwise. -/
noncomputable def kljnDecodePartnerBit (c : KLJNCircuit) (bA : Bool) (v : ℝ) : Bool :=
  if v = c.wireVoltageVar bA false then false else true

/-- Definitional unfolding of `KLJNCircuit.kljnDecodePartnerBit`. -/
lemma kljnDecodePartnerBit_def (c : KLJNCircuit) (bA : Bool) (v : ℝ) :
    c.kljnDecodePartnerBit bA v = if v = c.wireVoltageVar bA false then false else true := rfl

/-- Legitimate partner-bit recovery from exact wire voltage variance. -/
@[simp, grind =]
lemma kljnDecodePartnerBit_wireVoltageVar (c : KLJNCircuit) (bA bB : Bool) :
    c.kljnDecodePartnerBit bA (c.wireVoltageVar bA bB) = bB := by
  have hord := c.wireVoltageVar_strict_order
  rw [kljnDecodePartnerBit_def]
  cases bA <;> cases bB <;> simp [hord.1.ne', hord.2.2.ne']

/-- Knowing own bit `bA` and exact wire voltage variance `c.wireVoltageVar bA bB` uniquely
determines Bob's bit `bB`, and on mixed-bit rounds (`bA ≠ bB`), `bB = !bA`. -/
theorem kljn_partner_bit_from_var (c : KLJNCircuit) (bA bB : Bool) :
    (∃! bB' : Bool, c.wireVoltageVar bA bB' = c.wireVoltageVar bA bB) ∧
      (bA ≠ bB → bB = !bA) := by
  refine ⟨⟨bB, rfl, fun bB' hb ↦ ?_⟩, ?_⟩
  · have h := congrArg (c.kljnDecodePartnerBit bA) hb
    simpa using h
  · cases bA <;> cases bB <;> decide

end KLJNCircuit

/-- Single-sample joint distribution of `(V_wire, I_wire)` on `ℝ × ℝ` induced by Kirchhoff's laws
from independent thermal noise voltage sources `vA` and `vB` for bit pair `(bA, bB)`. -/
noncomputable def kljnWireLaw (c : KLJNCircuit) (bA bB : Bool) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 (c.sourceNoiseVarNN bA)).prod (gaussianReal 0 (c.sourceNoiseVarNN bB))).map
    (fun v ↦ (kljnWireVoltage (c.resistor bA) (c.resistor bB) Prod.fst Prod.snd v,
      kljnLoopCurrent (c.resistor bA) (c.resistor bB) Prod.fst Prod.snd v))

/-- Definitional unfolding of `kljnWireLaw`. -/
lemma kljnWireLaw_def (c : KLJNCircuit) (bA bB : Bool) :
    kljnWireLaw c bA bB =
      ((gaussianReal 0 (c.sourceNoiseVarNN bA)).prod (gaussianReal 0 (c.sourceNoiseVarNN bB))).map
        (fun v ↦ (kljnWireVoltage (c.resistor bA) (c.resistor bB) Prod.fst Prod.snd v,
          kljnLoopCurrent (c.resistor bA) (c.resistor bB) Prod.fst Prod.snd v)) := rfl

/-- Probability measure instance for the single-sample KLJN wire distribution `kljnWireLaw`. -/
instance instIsProbabilityMeasureKLJNWireLaw (c : KLJNCircuit) (bA bB : Bool) :
    IsProbabilityMeasure (kljnWireLaw c bA bB) :=
  ⟨by
    rw [kljnWireLaw_def, Measure.map_apply
      (by simp only [kljnWireVoltage_def, kljnLoopCurrent_def]; fun_prop) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Symmetry of the single-sample joint `(V_wire, I_wire)` law on mixed-bit rounds. -/
lemma kljnWireLaw_symm (c : KLJNCircuit) :
    kljnWireLaw c false true = kljnWireLaw c true false := by
  have hind : ∀ (b1 b2 : Bool),
      (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[(gaussianReal 0 (c.sourceNoiseVarNN b1)).prod
        (gaussianReal 0 (c.sourceNoiseVarNN b2))] Prod.snd := fun b1 b2 ↦
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).2 (by
        rw [show ((gaussianReal 0 (c.sourceNoiseVarNN b1)).prod
            (gaussianReal 0 (c.sourceNoiseVarNN b2))).map (fun x : ℝ × ℝ ↦ (x.1, x.2)) =
            (gaussianReal 0 (c.sourceNoiseVarNN b1)).prod
            (gaussianReal 0 (c.sourceNoiseVarNN b2)) from Measure.map_id,
          ← Measure.fst, ← Measure.snd, Measure.fst_prod, Measure.snd_prod])
  have hfst : ∀ (b1 b2 : Bool),
      HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 (c.sourceNoiseVarNN b1))
        ((gaussianReal 0 (c.sourceNoiseVarNN b1)).prod
          (gaussianReal 0 (c.sourceNoiseVarNN b2))) := fun b1 b2 ↦
    ⟨measurable_fst.aemeasurable, by rw [← Measure.fst, Measure.fst_prod]⟩
  have hsnd : ∀ (b1 b2 : Bool),
      HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 (c.sourceNoiseVarNN b2))
        ((gaussianReal 0 (c.sourceNoiseVarNN b1)).prod
          (gaussianReal 0 (c.sourceNoiseVarNN b2))) := fun b1 b2 ↦
    ⟨measurable_snd.aemeasurable, by rw [← Measure.snd, Measure.snd_prod]⟩
  exact map_kljnWireVoltage_loopCurrent_symm c
    (hind false true) (hfst false true) (hsnd false true)
    (hind true false) (hfst true false) (hsnd true false)

/-- Joint distribution of `N` independent Nyquist samples `(V^N, I^N)` on `Fin N → ℝ × ℝ`
conditioned on bit pair `(bA, bB)`. -/
noncomputable def kljnMultiSampleLaw (c : KLJNCircuit) (N : ℕ) (bA bB : Bool) :
    Measure (Fin N → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin N ↦ kljnWireLaw c bA bB)

/-- Definitional unfolding of `kljnMultiSampleLaw`. -/
lemma kljnMultiSampleLaw_def (c : KLJNCircuit) (N : ℕ) (bA bB : Bool) :
    kljnMultiSampleLaw c N bA bB = Measure.pi (fun _ : Fin N ↦ kljnWireLaw c bA bB) := rfl

/-- Probability measure instance for the `N`-sample KLJN wire distribution. -/
instance instIsProbabilityMeasureKLJNMultiSampleLaw (c : KLJNCircuit) (N : ℕ) (bA bB : Bool) :
    IsProbabilityMeasure (kljnMultiSampleLaw c N bA bB) := by
  rw [kljnMultiSampleLaw_def]
  infer_instance

/-- Exact equality of the `N`-sample joint `(V^N, I^N)` distributions between `01` and `10`. -/
lemma kljnMultiSampleLaw_symm (c : KLJNCircuit) (N : ℕ) :
    kljnMultiSampleLaw c N false true = kljnMultiSampleLaw c N true false := by
  rw [kljnMultiSampleLaw_def, kljnMultiSampleLaw_def, kljnWireLaw_symm]

/-- Markov kernel mapping Alice and Bob's bit pair `(bA, bB)` to the `N`-sample Kirchhoff
wire voltage and current distribution `kljnMultiSampleLaw c N bA bB`. -/
noncomputable def kljnSampleKernel (c : KLJNCircuit) (N : ℕ) :
    Kernel (Bool × Bool) (Fin N → ℝ × ℝ) where
  toFun ab := kljnMultiSampleLaw c N ab.1 ab.2
  measurable' := Measurable.of_discrete

/-- Evaluation of `kljnSampleKernel` on a bit pair `(bA, bB)`. -/
@[simp, grind =]
lemma kljnSampleKernel_apply (c : KLJNCircuit) (N : ℕ) (ab : Bool × Bool) :
    kljnSampleKernel c N ab = kljnMultiSampleLaw c N ab.1 ab.2 := rfl

/-- Markov kernel instance for `kljnSampleKernel`. -/
instance instIsMarkovKernelKLJNSampleKernel (c : KLJNCircuit) (N : ℕ) :
    IsMarkovKernel (kljnSampleKernel c N) :=
  ⟨fun ab ↦ by rw [kljnSampleKernel_apply]; infer_instance⟩

private lemma mixedEvent_measure_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : PMF (Bool × Bool)) (hp_symm : p (false, true) = p (true, false))
    {bA bB : Ω → Bool} (hPrior : HasLaw (fun ω ↦ (bA ω, bB ω)) p.toMeasure P) :
    P {ω | bA ω ≠ bB ω} = 2 * p (false, true) := by
  have hmeas : P {ω | bA ω ≠ bB ω} = p.toMeasure {ab : Bool × Bool | ab.1 ≠ ab.2} :=
    hPrior.measure_eq (p := fun ab : Bool × Bool ↦ ab.1 ≠ ab.2) MeasurableSet.of_discrete
  rw [hmeas, PMF.toMeasure_apply_fintype]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Set.indicator_apply, Set.mem_ofPred_eq,
    ne_self_iff_false, ↓reduceIte, zero_add, add_zero]
  simp [hp_symm, two_mul]

private lemma mixedEvent_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : PMF (Bool × Bool)) (hp_symm : p (false, true) = p (true, false))
    (hp_pos : 0 < p (false, true))
    {bA bB : Ω → Bool} (hPrior : HasLaw (fun ω ↦ (bA ω, bB ω)) p.toMeasure P) :
    P {ω | bA ω ≠ bB ω} ≠ 0 := by
  rw [mixedEvent_measure_eq p hp_symm hPrior]
  exact (ENNReal.mul_pos (by norm_num) hp_pos.ne').ne'

private lemma cond_mixedEvent_map_prod_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (p : PMF (Bool × Bool))
    (hp_symm : p (false, true) = p (true, false)) (hp_pos : 0 < p (false, true))
    (N : ℕ) {bA bB : Ω → Bool} {VI : Ω → Fin N → ℝ × ℝ}
    (hPrior : HasLaw (fun ω ↦ (bA ω, bB ω)) p.toMeasure P)
    (hCond : HasCondDistrib VI (fun ω ↦ (bA ω, bB ω)) (kljnSampleKernel c N) P) :
    let P_M := P[|{ω | bA ω ≠ bB ω}]
    P_M.map (fun ω ↦ (bA ω, VI ω)) = (P_M.map bA).prod (P_M.map VI) := by
  intro P_M
  let M : Set Ω := {ω | bA ω ≠ bB ω}
  have : IsProbabilityMeasure P := hPrior.isProbabilityMeasure
  have hM_ne : P M ≠ 0 := mixedEvent_ne_zero p hp_symm hp_pos hPrior
  have : IsProbabilityMeasure P_M := cond_isProbabilityMeasure hM_ne
  have hM_null : NullMeasurableSet M P :=
    hPrior.aemeasurable.nullMeasurable
      (MeasurableSet.of_discrete (s := {ab : Bool × Bool | ab.1 ≠ ab.2}))
  have hbA_ae : AEMeasurable bA P_M :=
    (measurable_fst.comp_aemeasurable hPrior.aemeasurable).mono_ac cond_absolutelyContinuous
  have hVI_ae : AEMeasurable VI P_M :=
    hCond.aemeasurable_snd.mono_ac cond_absolutelyContinuous
  have hkey : ∀ (s : Set Bool) (t : Set (Fin N → ℝ × ℝ)),
      MeasurableSet s → MeasurableSet t →
      P_M.map (fun ω ↦ (bA ω, VI ω)) (s ×ˢ t) =
        (P M)⁻¹ * (kljnMultiSampleLaw c N false true t *
          p.toMeasure {ab : Bool × Bool | ab.1 ≠ ab.2 ∧ ab.1 ∈ s}) := by
    intro s t hs ht
    rw [Measure.map_apply_of_aemeasurable (hbA_ae.prodMk hVI_ae) (hs.prod ht)]
    simp only [P_M, ProbabilityTheory.cond, smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply₀' hM_null]
    have hpre : (fun ω ↦ (bA ω, VI ω)) ⁻¹' (s ×ˢ t) ∩ M =
        (fun ω ↦ ((bA ω, bB ω), VI ω)) ⁻¹'
          ({ab : Bool × Bool | ab.1 ≠ ab.2 ∧ ab.1 ∈ s} ×ˢ t) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, M]
      tauto
    rw [hpre, ← Measure.map_apply_of_aemeasurable hCond.aemeasurable
      (MeasurableSet.of_discrete.prod ht), hCond.map_eq, hPrior.map_eq,
      Measure.compProd_apply_prod MeasurableSet.of_discrete ht]
    have hconst : ∀ ab ∈ ({ab : Bool × Bool | ab.1 ≠ ab.2 ∧ ab.1 ∈ s} : Set (Bool × Bool)),
        kljnSampleKernel c N ab t = kljnMultiSampleLaw c N false true t := by
      rintro ⟨a, b⟩ ⟨hab, _⟩
      cases a <;> cases b
      · exact False.elim (hab rfl)
      · rfl
      · dsimp [kljnSampleKernel]
        rw [kljnMultiSampleLaw_symm]
      · exact False.elim (hab rfl)
    rw [setLIntegral_congr_fun MeasurableSet.of_discrete hconst, lintegral_const,
      Measure.restrict_apply_univ]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [hkey s t hs ht]
  have hs_marg : (P_M.map bA) s =
      (P M)⁻¹ * p.toMeasure {ab : Bool × Bool | ab.1 ≠ ab.2 ∧ ab.1 ∈ s} := by
    rw [← Measure.fst_map_prodMk₀ hbA_ae hVI_ae, Measure.fst_apply hs, ← Set.prod_univ,
      hkey s Set.univ hs MeasurableSet.univ, measure_univ, one_mul]
  have ht_marg : (P_M.map VI) t = kljnMultiSampleLaw c N false true t := by
    rw [← Measure.snd_map_prodMk₀ hbA_ae hVI_ae, Measure.snd_apply ht, ← Set.univ_prod,
      hkey Set.univ t MeasurableSet.univ ht]
    have huniv : ({ab : Bool × Bool | ab.1 ≠ ab.2 ∧ ab.1 ∈ Set.univ} : Set (Bool × Bool)) =
        {ab : Bool × Bool | ab.1 ≠ ab.2} := by
      ext ab
      simp
    have hPM : p.toMeasure {ab : Bool × Bool | ab.1 ≠ ab.2} = P M :=
      (hPrior.measure_eq (p := fun ab : Bool × Bool ↦ ab.1 ≠ ab.2)
        MeasurableSet.of_discrete).symm
    rw [huniv, hPM, mul_left_comm, ENNReal.inv_mul_cancel hM_ne (measure_ne_top P M), mul_one]
  rw [hs_marg, ht_marg]
  ring

/-- **Unconditional secrecy of KLJN on mixed-bit rounds (statistical independence)**:
for any symmetric bit-pair prior `p` with `p (false, true) = p (true, false) > 0` and any
measurable observable / quantizer `q : (Fin N → ℝ × ℝ) → β` on `N` wire voltage-current samples,
Alice's bit `bA` and Eve's observation `q (V^N, I^N)` are statistically independent under
`P[|bA ≠ bB]`. -/
theorem kljnMixedRound_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (p : PMF (Bool × Bool))
    (hp_symm : p (false, true) = p (true, false)) (hp_pos : 0 < p (false, true))
    (N : ℕ) {bA bB : Ω → Bool} {VI : Ω → Fin N → ℝ × ℝ}
    (hPrior : HasLaw (fun ω ↦ (bA ω, bB ω)) p.toMeasure P)
    (hCond : HasCondDistrib VI (fun ω ↦ (bA ω, bB ω)) (kljnSampleKernel c N) P)
    {β : Type*} [MeasurableSpace β]
    {q : (Fin N → ℝ × ℝ) → β} (hq : Measurable q) :
    bA ⟂ᵢ[P[|{ω | bA ω ≠ bB ω}]] (q ∘ VI) := by
  have hbA_ae : AEMeasurable bA P[|{ω | bA ω ≠ bB ω}] :=
    (measurable_fst.comp_aemeasurable hPrior.aemeasurable).mono_ac cond_absolutelyContinuous
  have hVI_ae : AEMeasurable VI P[|{ω | bA ω ≠ bB ω}] :=
    hCond.aemeasurable_snd.mono_ac cond_absolutelyContinuous
  have hind_raw : bA ⟂ᵢ[P[|{ω | bA ω ≠ bB ω}]] VI :=
    (indepFun_iff_map_prod_eq_prod_map_map hbA_ae hVI_ae).2
      (cond_mixedEvent_map_prod_eq c p hp_symm hp_pos N hPrior hCond)
  exact hind_raw.comp measurable_id hq

/-- **Unconditional secrecy of KLJN on mixed-bit rounds (zero mutual information)**:
under `P[|bA ≠ bB]`, the mutual information $I(b_A; q(V^N, I^N))$ between Alice's bit and any
measurable observable `q` of `N` wire voltage-current samples vanishes identically. -/
theorem kljnMixedRound_toReal_mutualInfo_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (p : PMF (Bool × Bool))
    (hp_symm : p (false, true) = p (true, false)) (hp_pos : 0 < p (false, true))
    (N : ℕ) {bA bB : Ω → Bool} {VI : Ω → Fin N → ℝ × ℝ}
    (hPrior : HasLaw (fun ω ↦ (bA ω, bB ω)) p.toMeasure P)
    (hCond : HasCondDistrib VI (fun ω ↦ (bA ω, bB ω)) (kljnSampleKernel c N) P)
    {β : Type*} [MeasurableSpace β]
    {q : (Fin N → ℝ × ℝ) → β} (hq : Measurable q) :
    (InformationTheory.mutualInfoRV bA (q ∘ VI) P[|{ω | bA ω ≠ bB ω}]).toReal = 0 := by
  have : IsProbabilityMeasure P := hPrior.isProbabilityMeasure
  have : IsProbabilityMeasure P[|{ω | bA ω ≠ bB ω}] :=
    cond_isProbabilityMeasure (mixedEvent_ne_zero p hp_symm hp_pos hPrior)
  have hbA_ae : AEMeasurable bA P[|{ω | bA ω ≠ bB ω}] :=
    (measurable_fst.comp_aemeasurable hPrior.aemeasurable).mono_ac cond_absolutelyContinuous
  have hqVI_ae : AEMeasurable (q ∘ VI) P[|{ω | bA ω ≠ bB ω}] :=
    hq.comp_aemeasurable (hCond.aemeasurable_snd.mono_ac cond_absolutelyContinuous)
  have hmi : InformationTheory.mutualInfoRV bA (q ∘ VI) P[|{ω | bA ω ≠ bB ω}] = 0 :=
    (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hbA_ae hqVI_ae).2
      (kljnMixedRound_indepFun c p hp_symm hp_pos N hPrior hCond hq)
  simp [hmi]

/-- **Unconditional secrecy of KLJN on mixed-bit rounds (full conditional entropy)**:
under `P[|bA ≠ bB]`, conditioning Alice's bit `bA` on any finite observable `q (V^N, I^N)`
leaves Alice's conditional Shannon entropy unchanged:
$H(b_A \mid q(V^N, I^N)) = H(b_A)$. -/
theorem kljnMixedRound_condEntropy_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (p : PMF (Bool × Bool))
    (hp_symm : p (false, true) = p (true, false)) (hp_pos : 0 < p (false, true))
    (N : ℕ) {bA bB : Ω → Bool} {VI : Ω → Fin N → ℝ × ℝ}
    (hPrior : HasLaw (fun ω ↦ (bA ω, bB ω)) p.toMeasure P)
    (hCond : HasCondDistrib VI (fun ω ↦ (bA ω, bB ω)) (kljnSampleKernel c N) P)
    {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {q : (Fin N → ℝ × ℝ) → β} (hq : Measurable q) :
    InformationTheory.condEntropyRVReal bA (q ∘ VI) P[|{ω | bA ω ≠ bB ω}] =
      InformationTheory.shannonEntropyRVReal bA P[|{ω | bA ω ≠ bB ω}] := by
  have : IsProbabilityMeasure P := hPrior.isProbabilityMeasure
  have : IsProbabilityMeasure P[|{ω | bA ω ≠ bB ω}] :=
    cond_isProbabilityMeasure (mixedEvent_ne_zero p hp_symm hp_pos hPrior)
  have hbA_ae : AEMeasurable bA P[|{ω | bA ω ≠ bB ω}] :=
    (measurable_fst.comp_aemeasurable hPrior.aemeasurable).mono_ac cond_absolutelyContinuous
  have hqVI_ae : AEMeasurable (q ∘ VI) P[|{ω | bA ω ≠ bB ω}] :=
    hq.comp_aemeasurable (hCond.aemeasurable_snd.mono_ac cond_absolutelyContinuous)
  exact (InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff hbA_ae hqVI_ae).2
    (kljnMixedRound_indepFun c p hp_symm hp_pos N hPrior hCond hq)

/-- **Unconditional secrecy of KLJN on mixed-bit rounds (zero conditional mutual information)**:
conditioned on the mixed-round event $b_A \ne b_B$, the conditional mutual information
$I(b_A; q(V^N, I^N) \mid \mathbf{1}_{b_A \ne b_B})$ vanishes identically. -/
theorem kljnMixedRound_condMutualInfo_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (p : PMF (Bool × Bool))
    (hp_symm : p (false, true) = p (true, false)) (hp_pos : 0 < p (false, true))
    (N : ℕ) {bA bB : Ω → Bool} {VI : Ω → Fin N → ℝ × ℝ}
    (hPrior : HasLaw (fun ω ↦ (bA ω, bB ω)) p.toMeasure P)
    (hCond : HasCondDistrib VI (fun ω ↦ (bA ω, bB ω)) (kljnSampleKernel c N) P)
    {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {q : (Fin N → ℝ × ℝ) → β} (hq : Measurable q) :
    InformationTheory.condMutualInfoRVReal bA (q ∘ VI)
      (fun ω ↦ decide (bA ω ≠ bB ω)) P[|{ω | bA ω ≠ bB ω}] = 0 := by
  let P_M := P[|{ω | bA ω ≠ bB ω}]
  let M : Set Ω := {ω | bA ω ≠ bB ω}
  have : IsProbabilityMeasure P := hPrior.isProbabilityMeasure
  have hM_ne : P M ≠ 0 := mixedEvent_ne_zero p hp_symm hp_pos hPrior
  have : IsProbabilityMeasure P_M := cond_isProbabilityMeasure hM_ne
  have hM_null : NullMeasurableSet M P :=
    hPrior.aemeasurable.nullMeasurable
      (MeasurableSet.of_discrete (s := {ab : Bool × Bool | ab.1 ≠ ab.2}))
  have hnull : P_M Mᶜ = 0 := by
    simp only [P_M, ProbabilityTheory.cond, smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply₀' hM_null, Set.compl_inter_self, measure_empty, mul_zero]
  have hbA_ae : AEMeasurable bA P_M :=
    (measurable_fst.comp_aemeasurable hPrior.aemeasurable).mono_ac cond_absolutelyContinuous
  have hqVI_ae : AEMeasurable (q ∘ VI) P_M :=
    hq.comp_aemeasurable (hCond.aemeasurable_snd.mono_ac cond_absolutelyContinuous)
  have hW_ae : AEMeasurable (fun ω ↦ decide (bA ω ≠ bB ω)) P_M :=
    (Measurable.of_discrete (f := fun ab : Bool × Bool ↦ decide (ab.1 ≠ ab.2))).comp_aemeasurable
      (hPrior.aemeasurable.mono_ac cond_absolutelyContinuous)
  rw [InformationTheory.condMutualInfoRVReal_eq_zero_iff hbA_ae hqVI_ae hW_ae]
  intro x y w
  cases w
  · have hzero : ∀ s : Set Ω, P_M.real (s ∩ (fun ω ↦ decide (bA ω ≠ bB ω)) ⁻¹' {false}) = 0 := by
      intro s
      have hsub : s ∩ (fun ω ↦ decide (bA ω ≠ bB ω)) ⁻¹' {false} ⊆ Mᶜ := by
        intro ω ⟨_, hω⟩
        simpa [M] using hω
      exact measureReal_mono_null hsub (by simp [Measure.real, hnull])
    have hW0 : P_M.real ((fun ω ↦ decide (bA ω ≠ bB ω)) ⁻¹' {false}) = 0 := by
      simpa using hzero Set.univ
    rw [hW0, hzero (bA ⁻¹' {x}), mul_zero, zero_mul]
  · have hW_eq : ∀ s : Set Ω, P_M (s ∩ (fun ω ↦ decide (bA ω ≠ bB ω)) ⁻¹' {true}) = P_M s := by
      intro s
      refine le_antisymm (measure_mono Set.inter_subset_left) ?_
      have hdiff : s \ (s ∩ (fun ω ↦ decide (bA ω ≠ bB ω)) ⁻¹' {true}) ⊆ Mᶜ := by
        intro ω hω
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          decide_eq_true_eq, not_and] at hω
        exact hω.2 hω.1
      refine (measure_mono (fun ω hω ↦ ?_)).trans
        ((measure_union_le (s ∩ (fun ω ↦ decide (bA ω ≠ bB ω)) ⁻¹' {true})
          (s \ (s ∩ (fun ω ↦ decide (bA ω ≠ bB ω)) ⁻¹' {true}))).trans_eq ?_)
      · by_cases hT : ω ∈ (fun ω ↦ decide (bA ω ≠ bB ω)) ⁻¹' {true}
        · exact Or.inl ⟨hω, hT⟩
        · exact Or.inr ⟨hω, fun h ↦ hT h.2⟩
      · rw [measure_mono_null hdiff hnull, add_zero]
    have hW1 : P_M.real ((fun ω ↦ decide (bA ω ≠ bB ω)) ⁻¹' {true}) = 1 := by
      simp only [Measure.real]
      rw [← Set.univ_inter ((fun ω ↦ decide (bA ω ≠ bB ω)) ⁻¹' {true}), hW_eq,
        measure_univ, ENNReal.toReal_one]
    have h1 : P_M.real (bA ⁻¹' {x} ∩ ((q ∘ VI) ⁻¹' {y} ∩
        (fun ω ↦ decide (bA ω ≠ bB ω)) ⁻¹' {true})) =
        P_M.real (bA ⁻¹' {x} ∩ (q ∘ VI) ⁻¹' {y}) := by
      simp only [Measure.real]
      rw [← Set.inter_assoc, hW_eq]
    have h2 : P_M.real (bA ⁻¹' {x} ∩ (fun ω ↦ decide (bA ω ≠ bB ω)) ⁻¹' {true}) =
        P_M.real (bA ⁻¹' {x}) := by
      simp only [Measure.real]
      rw [hW_eq]
    have h3 : P_M.real ((q ∘ VI) ⁻¹' {y} ∩ (fun ω ↦ decide (bA ω ≠ bB ω)) ⁻¹' {true}) =
        P_M.real ((q ∘ VI) ⁻¹' {y}) := by
      simp only [Measure.real]
      rw [hW_eq]
    rw [h1, hW1, mul_one, h2, h3]
    have hind := (indepFun_iff_measure_inter_preimage_eq_mul.1
      (kljnMixedRound_indepFun c p hp_symm hp_pos N hPrior hCond hq))
      {x} {y} (measurableSet_singleton x) (measurableSet_singleton y)
    simp only [Measure.real]
    rw [hind, ENNReal.toReal_mul]

/-- Markov kernel generating `N` i.i.d. pairs of independent Gaussian thermal noise voltage
sources `(vA_k, vB_k)` on `Fin N → ℝ × ℝ` given Alice and Bob's bits `(bA, bB)`. -/
noncomputable def kljnSourceKernel (c : KLJNCircuit) (N : ℕ) :
    Kernel (Bool × Bool) (Fin N → ℝ × ℝ) where
  toFun ab := Measure.pi (fun _ : Fin N ↦
    (gaussianReal 0 (c.sourceNoiseVarNN ab.1)).prod (gaussianReal 0 (c.sourceNoiseVarNN ab.2)))
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `kljnSourceKernel`. -/
lemma kljnSourceKernel_def (c : KLJNCircuit) (N : ℕ) :
    kljnSourceKernel c N =
      { toFun := fun ab ↦ Measure.pi (fun _ : Fin N ↦
          (gaussianReal 0 (c.sourceNoiseVarNN ab.1)).prod
            (gaussianReal 0 (c.sourceNoiseVarNN ab.2)))
        measurable' := Measurable.of_discrete } := rfl

/-- Evaluation of `kljnSourceKernel` on a bit pair `(bA, bB)`. -/
@[simp, grind =]
lemma kljnSourceKernel_apply (c : KLJNCircuit) (N : ℕ) (ab : Bool × Bool) :
    kljnSourceKernel c N ab = Measure.pi (fun _ : Fin N ↦
      (gaussianReal 0 (c.sourceNoiseVarNN ab.1)).prod
        (gaussianReal 0 (c.sourceNoiseVarNN ab.2))) := rfl

/-- Markov kernel instance for `kljnSourceKernel`. -/
instance instIsMarkovKernelKLJNSourceKernel (c : KLJNCircuit) (N : ℕ) :
    IsMarkovKernel (kljnSourceKernel c N) :=
  ⟨fun ab ↦ by rw [kljnSourceKernel_apply]; infer_instance⟩

/-- Canonical KLJN thermal-noise circuit probability space `(Bool × Bool) × (Fin N → ℝ × ℝ)`
equipped with bit-pair prior `p` and independent Gaussian branch thermal noise sources. -/
noncomputable def kljnCanonicalMeasure (c : KLJNCircuit) (p : PMF (Bool × Bool)) (N : ℕ) :
    Measure ((Bool × Bool) × (Fin N → ℝ × ℝ)) :=
  p.toMeasure ⊗ₘ kljnSourceKernel c N

/-- Definitional unfolding of `kljnCanonicalMeasure`. -/
lemma kljnCanonicalMeasure_def (c : KLJNCircuit) (p : PMF (Bool × Bool)) (N : ℕ) :
    kljnCanonicalMeasure c p N = p.toMeasure ⊗ₘ kljnSourceKernel c N := rfl

/-- Probability measure instance for `kljnCanonicalMeasure`. -/
instance instIsProbabilityMeasureKLJNCanonicalMeasure
    (c : KLJNCircuit) (p : PMF (Bool × Bool)) (N : ℕ) :
    IsProbabilityMeasure (kljnCanonicalMeasure c p N) := by
  rw [kljnCanonicalMeasure_def]
  infer_instance

/-- Wire voltage and loop current waveforms `(V_k, I_k)` on the canonical KLJN thermal-noise
probability space computed directly from Kirchhoff's laws. -/
noncomputable def kljnCanonicalWaveforms (c : KLJNCircuit) {N : ℕ}
    (ω : (Bool × Bool) × (Fin N → ℝ × ℝ)) (k : Fin N) : ℝ × ℝ :=
  (kljnWireVoltage (c.resistor ω.1.1) (c.resistor ω.1.2)
      (fun j ↦ (ω.2 j).1) (fun j ↦ (ω.2 j).2) k,
    kljnLoopCurrent (c.resistor ω.1.1) (c.resistor ω.1.2)
      (fun j ↦ (ω.2 j).1) (fun j ↦ (ω.2 j).2) k)

/-- Definitional unfolding of `kljnCanonicalWaveforms`. -/
lemma kljnCanonicalWaveforms_def (c : KLJNCircuit) {N : ℕ}
    (ω : (Bool × Bool) × (Fin N → ℝ × ℝ)) (k : Fin N) :
    kljnCanonicalWaveforms c ω k =
      (kljnWireVoltage (c.resistor ω.1.1) (c.resistor ω.1.2)
          (fun j ↦ (ω.2 j).1) (fun j ↦ (ω.2 j).2) k,
        kljnLoopCurrent (c.resistor ω.1.1) (c.resistor ω.1.2)
          (fun j ↦ (ω.2 j).1) (fun j ↦ (ω.2 j).2) k) := rfl

/-- Unconditional secrecy on the canonical KLJN thermal-noise circuit space: on mixed-bit rounds,
Alice's bit and any finite observable of Eve's `N`-sample Kirchhoff waveforms are independent and
have zero mutual information. -/
theorem kljnCanonical_mixedRound_secrecy
    (c : KLJNCircuit) (p : PMF (Bool × Bool))
    (hp_symm : p (false, true) = p (true, false)) (hp_pos : 0 < p (false, true))
    (N : ℕ) {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {q : (Fin N → ℝ × ℝ) → β} (hq : Measurable q) :
    let P := kljnCanonicalMeasure c p N
    let bA : (Bool × Bool) × (Fin N → ℝ × ℝ) → Bool := fun ω ↦ ω.1.1
    let bB : (Bool × Bool) × (Fin N → ℝ × ℝ) → Bool := fun ω ↦ ω.1.2
    let VI := kljnCanonicalWaveforms c (N := N)
    bA ⟂ᵢ[P[|{ω | bA ω ≠ bB ω}]] (q ∘ VI) ∧
      (InformationTheory.mutualInfoRV bA (q ∘ VI) P[|{ω | bA ω ≠ bB ω}]).toReal = 0 ∧
      InformationTheory.condMutualInfoRVReal bA (q ∘ VI)
        (fun ω ↦ decide (bA ω ≠ bB ω)) P[|{ω | bA ω ≠ bB ω}] = 0 := by
  intro P bA bB VI
  have hPrior : HasLaw (fun ω ↦ (bA ω, bB ω)) p.toMeasure P :=
    ⟨measurable_fst.aemeasurable, by
      simp only [P, kljnCanonicalMeasure_def]
      rw [show (fun ω : (Bool × Bool) × (Fin N → ℝ × ℝ) ↦ (bA ω, bB ω)) = Prod.fst from rfl,
        ← Measure.fst, Measure.fst_compProd]⟩
  have hCond : HasCondDistrib VI (fun ω ↦ (bA ω, bB ω)) (kljnSampleKernel c N) P := by
    have hVI_meas : Measurable VI := by
      refine measurable_pi_iff.2 fun k ↦ ?_
      have h1 : Measurable (fun ω : (Bool × Bool) × (Fin N → ℝ × ℝ) ↦ ω.1.1) :=
        measurable_fst.comp measurable_fst
      have h2 : Measurable (fun ω : (Bool × Bool) × (Fin N → ℝ × ℝ) ↦ ω.1.2) :=
        measurable_snd.comp measurable_fst
      have hrA : Measurable (fun ω : (Bool × Bool) × (Fin N → ℝ × ℝ) ↦ c.resistor ω.1.1) :=
        (Measurable.of_discrete (f := c.resistor)).comp h1
      have hrB : Measurable (fun ω : (Bool × Bool) × (Fin N → ℝ × ℝ) ↦ c.resistor ω.1.2) :=
        (Measurable.of_discrete (f := c.resistor)).comp h2
      have hvA : Measurable (fun ω : (Bool × Bool) × (Fin N → ℝ × ℝ) ↦ (ω.2 k).1) :=
        measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)
      have hvB : Measurable (fun ω : (Bool × Bool) × (Fin N → ℝ × ℝ) ↦ (ω.2 k).2) :=
        measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd)
      simp only [VI, kljnCanonicalWaveforms_def, kljnWireVoltage_def, kljnLoopCurrent_def]
      exact (((hrB.mul hvA).add (hrA.mul hvB)).div (hrA.add hrB)).prodMk
        ((hvA.sub hvB).div (hrA.add hrB))
    have hΦ : Measurable (fun ω : (Bool × Bool) × (Fin N → ℝ × ℝ) ↦ (ω.1, VI ω)) :=
      measurable_fst.prodMk hVI_meas
    refine ⟨hΦ.aemeasurable, ?_⟩
    rw [hPrior.map_eq]
    ext S hS
    simp only [P, kljnCanonicalMeasure_def]
    rw [Measure.map_apply hΦ hS, Measure.compProd_apply (hΦ hS), Measure.compProd_apply hS]
    refine lintegral_congr fun ab ↦ ?_
    let f_ab : ℝ × ℝ → ℝ × ℝ := fun v ↦
      (kljnWireVoltage (c.resistor ab.1) (c.resistor ab.2) Prod.fst Prod.snd v,
        kljnLoopCurrent (c.resistor ab.1) (c.resistor ab.2) Prod.fst Prod.snd v)
    have hf_ab : Measurable f_ab := by
      simp only [f_ab, kljnWireVoltage_def, kljnLoopCurrent_def]
      fun_prop
    have hpi_meas : Measurable (fun (v : Fin N → ℝ × ℝ) (k : Fin N) ↦ f_ab (v k)) :=
      measurable_pi_iff.2 fun k ↦ hf_ab.comp (measurable_pi_apply k)
    have hpre : Prod.mk ab ⁻¹' ((fun ω ↦ (ω.1, VI ω)) ⁻¹' S) =
        (fun (v : Fin N → ℝ × ℝ) (k : Fin N) ↦ f_ab (v k)) ⁻¹' (Prod.mk ab ⁻¹' S) := by
      ext v
      rfl
    rw [hpre, ← Measure.map_apply hpi_meas (measurable_prodMk_left hS)]
    change ((kljnSourceKernel c N ab).map (fun (v : Fin N → ℝ × ℝ) (k : Fin N) ↦ f_ab (v k)))
        (Prod.mk ab ⁻¹' S) =
      (kljnMultiSampleLaw c N ab.1 ab.2) (Prod.mk ab ⁻¹' S)
    simp only [kljnSourceKernel_apply, kljnMultiSampleLaw_def, kljnWireLaw_def]
    rw [← Measure.pi_map_pi fun (_ : Fin N) ↦ hf_ab.aemeasurable]
  exact ⟨kljnMixedRound_indepFun c p hp_symm hp_pos N hPrior hCond hq,
    kljnMixedRound_toReal_mutualInfo_eq_zero c p hp_symm hp_pos N hPrior hCond hq,
    kljnMixedRound_condMutualInfo_eq_zero c p hp_symm hp_pos N hPrior hCond hq⟩

end SecrecyAndDecoding

section ConcreteWitness

/-- Room-temperature KLJN circuit benchmark: $k = 1.380649 \times 10^{-23}\ \mathrm{J/K}$,
$T = 300\ \mathrm{K}$, $\Delta f = 10^4\ \mathrm{Hz}$, $R_L = 1000\ \Omega$, and
$R_H = 10000\ \Omega$. -/
def roomTempKLJNCircuit : KLJNCircuit where
  boltzmannK := 1.380649e-23
  temperature := 300
  bandwidth := 10000
  resLow := 1000
  resHigh := 10000
  boltzmannK_pos := by norm_num
  temperature_pos := by norm_num
  bandwidth_pos := by norm_num
  resLow_pos := by norm_num
  resLow_lt_resHigh := by norm_num

/-- The room-temperature KLJN circuit has resistance ratio $\alpha = 10$. -/
lemma roomTempKLJNCircuit_alpha : roomTempKLJNCircuit.alpha = 10 := by
  rw [KLJNCircuit.alpha_def]
  norm_num [roomTempKLJNCircuit]

/-- Numerical variance ratios for `roomTempKLJNCircuit` at $\alpha = 10$. -/
theorem roomTempKLJNCircuit_benchmark :
    roomTempKLJNCircuit.wireVoltageVar false true /
        roomTempKLJNCircuit.wireVoltageVar false false = 20 / 11 ∧
      |roomTempKLJNCircuit.wireVoltageVar false true /
        roomTempKLJNCircuit.wireVoltageVar false false - 1.8182| <
        2 * (10 : ℝ) ^ (-5 : ℤ) ∧
      roomTempKLJNCircuit.wireVoltageVar true true /
        roomTempKLJNCircuit.wireVoltageVar false false = 10 :=
  roomTempKLJNCircuit.wireVoltageVar_alpha_ten_benchmark roomTempKLJNCircuit_alpha

/-- Indices of mixed-bit rounds (`bA ≠ bB`) in a synchronized KLJN transmission sequence. -/
def kljnMixedIndices (bitsA bitsB : List Bool) : List ℕ :=
  ((bitsA.zip bitsB).zipIdx.filter (fun p ↦ p.1.1 != p.1.2)).map Prod.snd

/-- Sifted key extracted by Alice on mixed-bit rounds (retaining her own bit). -/
def kljnSiftedKeyAlice (bitsA bitsB : List Bool) : List Bool :=
  ((bitsA.zip bitsB).filter (fun p ↦ p.1 != p.2)).map Prod.fst

/-- Sifted key extracted by Bob on mixed-bit rounds (inverting his own bit). -/
def kljnSiftedKeyBob (bitsA bitsB : List Bool) : List Bool :=
  ((bitsA.zip bitsB).filter (fun p ↦ p.1 != p.2)).map (fun p ↦ !p.2)

/-- Agreement of Alice's and Bob's sifted keys on all mixed-bit rounds. -/
theorem kljnSiftedKeyBob_eq_alice (bitsA bitsB : List Bool) :
    kljnSiftedKeyBob bitsA bitsB = kljnSiftedKeyAlice bitsA bitsB := by
  simp only [kljnSiftedKeyBob, kljnSiftedKeyAlice, List.map_inj_left, List.mem_filter,
    bne_iff_ne, ne_eq]
  rintro ⟨a, b⟩ ⟨_, hab⟩
  cases a <;> cases b <;> simp_all

/-- Alice's four-bit sequence `0110` in the KLJN key-exchange trace. -/
def fig1AliceBits : List Bool := [false, true, true, false]

/-- Bob's four-bit sequence `0011` in the KLJN key-exchange trace. -/
def fig1BobBits : List Bool := [false, false, true, true]

/-- Verification of the four-bit KLJN key-exchange trace: mixed-bit rounds occur at indices
`[1, 3]` and produce the shared secret key `[true, false]` (`10`). -/
theorem fig1_key_exchange_verified :
    kljnMixedIndices fig1AliceBits fig1BobBits = [1, 3] ∧
      kljnSiftedKeyAlice fig1AliceBits fig1BobBits = [true, false] ∧
      kljnSiftedKeyBob fig1AliceBits fig1BobBits = [true, false] :=
  ⟨rfl, rfl, rfl⟩

/-- Legitimate partner-bit decoding along the four-bit KLJN trace on `roomTempKLJNCircuit`. -/
theorem fig1_partner_decoding_verified :
    List.zipWith (fun bA v ↦ roomTempKLJNCircuit.kljnDecodePartnerBit bA v)
      fig1AliceBits
      [roomTempKLJNCircuit.wireVoltageVar false false,
       roomTempKLJNCircuit.wireVoltageVar true false,
       roomTempKLJNCircuit.wireVoltageVar true true,
       roomTempKLJNCircuit.wireVoltageVar false true] = fig1BobBits := by
  simp [fig1AliceBits, fig1BobBits]

end ConcreteWitness

end Papers.arxiv_2312_02042
