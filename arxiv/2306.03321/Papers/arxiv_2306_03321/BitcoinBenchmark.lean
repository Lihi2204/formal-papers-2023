module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Kearney, Carlos A Perez-Delgado,
   "Quantum Blockchain Miners Provide Massive Energy Savings", arXiv:2306.03321,
   https://arxiv.org/abs/2306.03321. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03321.EnergyComparison
public import Papers.arxiv_2306_03321.QuantumMining
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bitcoin / Antminer S19 XP Benchmark, Tables 1–2 Verification, and Formalization Notes

This module instantiates the general classical-vs-quantum mining energy model
(`MiningEnergyModel`) on the concrete Bitcoin / Bitmain Antminer S19 XP parameters from
`arXiv:2306.03321` (*Quantum Blockchain Miners Provide Massive Energy Savings*, Abstract
`main.tex:52`, Section 1 `main.tex:71`, Section 2 `main.tex:97-133`, Table `tab:TAB2`
`main.tex:110-124`, Section 3 `main.tex:149-226`, Table `tab:TAB1` `main.tex:168-182`, and
Section 4 `main.tex:231-233`), provides joint non-vacuity witnesses for all headline theorems on
non-degenerate intended-domain objects, and proves compiling standard-Lean-axioms witnesses for
each arithmetic discrepancy documented in `README.md` `## Formalization Notes`.

## Main definitions

- `bitcoinMiningModel`: concrete `MiningEnergyModel` for the Antminer S19 XP and Bitcoin
  parameters reported in Section 3 (`main.tex:152-225`).
- `bitcoinNonEccMinEnergy`, `bitcoinOneLayerMinEnergy`, `bitcoinTwoLayerMinEnergy`: exact
  Landauer minima using the paper's `2.8e-21` J/bit room-temperature constant (`main.tex:186,220`).

## Main results

- `bitcoinMiningModel_nonvacuous`: unconditional joint non-vacuity witness showing all hypotheses
  of `miner_hierarchy_minEnergy`, `miner_hierarchy_predictedEnergy`, and
  `miner_hierarchy_breakevenRatio` hold simultaneously on `bitcoinMiningModel`.
- `bitcoin_antminer_hash_share_and_cbeci_energy`: verifies the Antminer S19 XP 10-minute hash
  count (`84,000` TH), network hash share (`≈ 0.000070%`), CBECI block energy (`2258.69` J), and
  CBECI efficiency ratio (`≈ 1706`).
- `bitcoin_table_values_verified`: verifies Landauer minima, ratio-scaled energies, break-even
  ratios, and 2-layer relative advantage (`≈ 2.94e8`) for non-ECC, 1-layer ECC, and 2-layer ECC
  miners across Tables `tab:TAB2` and `tab:TAB1`.
- `bitcoin_annual_savings_exceeds_norway`: proves that transitioning the `126.7` TWh/yr Bitcoin
  network to even 2-layer ECC quantum miners saves over `126.699999` TWh/yr (exceeding Norway's
  `124.3` TWh/yr consumption, `main.tex:52,71,231`).
- `discrepancy_manufacturer_energy_per_block`, `discrepancy_classical_bits_erased`,
  `discrepancy_nonEcc_ratio1706_entry`, `discrepancy_oneLayer_table2_entry`, and
  `discrepancy_twoLayer_absolute_vs_relative_ratio`: compiling witnesses for the arithmetic
  discrepancies noted in `README.md` `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2306_03321

/-! ### Concrete Paper Constants (`main.tex:71,110-124,152-225`) -/

/-- Room-temperature single-bit Landauer energy `2.8e-21` J implied by the paper's quantum energy
calculations (`512 * 2.8e-21 = 1.4336e-18` J in `main.tex:186`). -/
@[expose] def paperBitEnergy : ℝ := 2.8e-21

/-- Paper's reported number of classical bits erased per 10-minute block (`4.72e20`,
`main.tex:163`). -/
@[expose] def paperClassicalBits : ℝ := 4.72e20

/-- Paper's reported classical Landauer minimum energy per block (`1.324` J, `main.tex:118,163`). -/
@[expose] def paperClassicalMinEnergy : ℝ := 1.324

/-- Paper's CBECI-derived classical actual energy per block (`2258.69` J, `main.tex:118,154`). -/
@[expose] def paperClassicalActualCBECI : ℝ := 2258.69

/-- Paper's reported manufacturer efficiency ratio (`379`, `main.tex:116,154`). -/
@[expose] def paperRatioMfr : ℝ := 379

/-- Paper's CBECI efficiency ratio (`1706`, `main.tex:117,154`). -/
@[expose] def paperRatioCBECI : ℝ := 1706

/-- Number of data qubits measured at completion (`q = 512`, `main.tex:186,217,243`). -/
@[expose] def paperQubits : ℝ := 512

/-- Reported total error-correction steps per block (`1.1159814903e10`, `main.tex:213`). -/
@[expose] def paperECSteps : ℝ := 1.1159814903e10

/-- Syndrome measurements per Shor error-correction step (`c = 12`, `main.tex:216-217`). -/
@[expose] def paperMeasurementsPerRound : ℝ := 12

/-- Bitcoin annual electricity consumption from CBECI (`126.7` TWh/yr, `main.tex:71,231`). -/
@[expose] def bitcoinAnnualTWh : ℝ := 126.7

/-- Concrete `MiningEnergyModel` instantiating the paper's Bitcoin / Antminer S19 XP parameters
at SI Boltzmann constant `k_B = 1.380649e-23` J/K and room temperature `T = 293.15` K
(`main.tex:152-225`). -/
@[expose] def bitcoinMiningModel : MiningEnergyModel where
  kB := 1.380649e-23
  temperature := 293.15
  classicalBits := paperClassicalBits
  classicalActualEnergy := paperClassicalActualCBECI
  quantumQubits := paperQubits
  quantumECSteps := paperECSteps
  measurementsPerRound := paperMeasurementsPerRound

/-- Exact Landauer minimum energy (in J) using `paperBitEnergy = 2.8e-21` J/bit for the non-ECC
NISQ miner (`main.tex:186`). -/
@[expose] def bitcoinNonEccMinEnergy : ℝ :=
  paperBitEnergy * erasedBits 0 paperMeasurementsPerRound 0 paperQubits

/-- Exact Landauer minimum energy (in J) using `paperBitEnergy = 2.8e-21` J/bit for the 1-layer
Shor ECC quantum miner (`main.tex:218-220`). -/
@[expose] def bitcoinOneLayerMinEnergy : ℝ :=
  paperBitEnergy * erasedBits paperECSteps paperMeasurementsPerRound 1 paperQubits

/-- Exact Landauer minimum energy (in J) using `paperBitEnergy = 2.8e-21` J/bit for the 2-layer
Shor ECC quantum miner (`main.tex:218,222`). -/
@[expose] def bitcoinTwoLayerMinEnergy : ℝ :=
  paperBitEnergy * erasedBits paperECSteps paperMeasurementsPerRound 2 paperQubits

/-! ### Joint Non-Vacuity Witnesses for Headline Theorems -/

/-- **Unconditional joint non-vacuity witness** for `MiningEnergyModel`: `bitcoinMiningModel`
simultaneously satisfies all standing positivity and overhead hypotheses of
`miner_hierarchy_minEnergy`, `miner_hierarchy_predictedEnergy`, and
`miner_hierarchy_breakevenRatio`, yielding the strict four-way energy hierarchy and reverse
break-even hierarchy on the real Bitcoin/Antminer benchmark. -/
theorem bitcoinMiningModel_nonvacuous :
    0 < bitcoinMiningModel.kB ∧
      0 < bitcoinMiningModel.temperature ∧
      0 < bitcoinMiningModel.quantumQubits ∧
      0 < bitcoinMiningModel.quantumECSteps ∧
      1 < bitcoinMiningModel.measurementsPerRound ∧
      0 < bitcoinMiningModel.classicalActualEnergy ∧
      erasedBits bitcoinMiningModel.quantumECSteps bitcoinMiningModel.measurementsPerRound 2
        bitcoinMiningModel.quantumQubits < bitcoinMiningModel.classicalBits ∧
      bitcoinMiningModel.nonEccMinEnergy < bitcoinMiningModel.eccMinEnergy 1 ∧
      bitcoinMiningModel.eccMinEnergy 1 < bitcoinMiningModel.eccMinEnergy 2 ∧
      bitcoinMiningModel.eccMinEnergy 2 < bitcoinMiningModel.classicalMinEnergy := by
  have hkB : 0 < bitcoinMiningModel.kB := by simp [bitcoinMiningModel]; norm_num
  have hT : 0 < bitcoinMiningModel.temperature := by simp [bitcoinMiningModel]; norm_num
  have hq : 0 < bitcoinMiningModel.quantumQubits := by
    simp [bitcoinMiningModel, paperQubits]
  have hS : 0 < bitcoinMiningModel.quantumECSteps := by
    simp [bitcoinMiningModel, paperECSteps]; norm_num
  have hc : 1 < bitcoinMiningModel.measurementsPerRound := by
    simp [bitcoinMiningModel, paperMeasurementsPerRound]
  have hAct : 0 < bitcoinMiningModel.classicalActualEnergy := by
    simp [bitcoinMiningModel, paperClassicalActualCBECI]; norm_num
  have h2lt : erasedBits bitcoinMiningModel.quantumECSteps
      bitcoinMiningModel.measurementsPerRound 2 bitcoinMiningModel.quantumQubits <
      bitcoinMiningModel.classicalBits := by
    rw [erasedBits_two_layers]
    simp only [bitcoinMiningModel, paperECSteps, paperMeasurementsPerRound,
      paperQubits, paperClassicalBits]
    norm_num
  obtain ⟨h01, h12, h2c⟩ :=
    bitcoinMiningModel.miner_hierarchy_minEnergy hkB hT hS hc h2lt
  exact ⟨hkB, hT, hq, hS, hc, hAct, h2lt, h01, h12, h2c⟩

/-- **Unconditional non-degenerate witness for Algorithm 1 (`prot:2`) Grover PoW search**:
on a non-trivial 4-qubit (`N = 16`) search space with `2` valid nonces (`weight = 2`),
`powGrover_near_certain_success` yields success probability `≥ 7 / 8` in `T = 2 < √8` iterations. -/
theorem powGrover_nonvacuous_witness :
    let x : Fin 16 → Bool := fun i ↦ decide (i.val < 2)
    Cslib.BitString.weight x = 2 ∧
      (7 / 8 : ℝ) ≤ powSuccessProb 16 x ⌊Real.pi / (4 * Cslib.Quantum.searchAngle 16 2)⌋₊ := by
  intro x
  have hweight : Cslib.BitString.weight x = 2 := by
    change (Finset.univ.filter fun i : Fin 16 ↦ decide (i.val < 2) = true).card = 2
    decide
  have hmain := powGrover_near_certain_success (N := 16) (by decide) x (by omega)
  refine ⟨hweight, ?_⟩
  have hprob : 1 - (Cslib.BitString.weight x : ℝ) / 16 ≤
      powSuccessProb 16 x ⌊Real.pi / (4 * Cslib.Quantum.searchAngle 16
        (Cslib.BitString.weight x))⌋₊ := hmain.1
  rw [hweight] at hprob
  norm_num at hprob ⊢
  exact hprob

/-! ### Verification of Classical, Quantum, and Table 1–2 Calculations (`main.tex:110-233`) -/

/-- **Antminer S19 XP baseline calculations** (`main.tex:152-154`):
140 TH/s over a 600 s block period gives `84,000` TH/block; against `201,000,000` TH/s network
hash rate (`120.6` billion TH/block), the hash share is `∈ (6.96e-7, 6.97e-7)` (`≈ 0.000070%`),
`7e-7` of `3.2267` GJ is `2258.69` J, and `2258.69 / 1.324 ∈ (1705.9, 1706.0)` (`≈ 1706`). -/
theorem bitcoin_antminer_hash_share_and_cbeci_energy :
    (140 : ℝ) * 600 = 84000 ∧
      (201e6 : ℝ) * 600 = 120.6e9 ∧
      (6.96e-7 : ℝ) < (140 : ℝ) / 201e6 ∧ (140 : ℝ) / 201e6 < 6.97e-7 ∧
      (3.2267e9 : ℝ) * 7e-7 = paperClassicalActualCBECI ∧
      (1705.9 : ℝ) < paperClassicalActualCBECI / paperClassicalMinEnergy ∧
      paperClassicalActualCBECI / paperClassicalMinEnergy < 1706.0 := by
  simp only [paperClassicalActualCBECI, paperClassicalMinEnergy]
  norm_num

/-- **Non-ECC NISQ miner verified energies and break-even ratio** (`main.tex:119,132,176,186`):
- Landauer minimum: `1.4336e-18` J exact (`Table 1: 1.43e-18`);
- At ratio `1:379`: `5.433344e-16` J exact (`Table 1: 5.43e-16`, text `5.4e-16`);
- At ratio `1:1706`: `2.4457216e-15` J exact (matching Section 2, `main.tex:132`);
- Break-even ratio: `∈ (1.575e21, 1.576e21)` (`Table 2: 1:1.58e21`, text `1.575753e21`). -/
theorem bitcoin_nonEcc_table_values :
    bitcoinNonEccMinEnergy = 1.4336e-18 ∧
      predictedQuantumEnergy paperRatioMfr bitcoinNonEccMinEnergy = 5.433344e-16 ∧
      predictedQuantumEnergy paperRatioCBECI bitcoinNonEccMinEnergy = 2.4457216e-15 ∧
      (1.575e21 : ℝ) < breakevenRatio paperClassicalActualCBECI bitcoinNonEccMinEnergy ∧
      breakevenRatio paperClassicalActualCBECI bitcoinNonEccMinEnergy < 1.576e21 := by
  simp only [bitcoinNonEccMinEnergy, predictedQuantumEnergy_eq_mul, breakevenRatio_eq_div,
    erasedBits_zero_steps, paperBitEnergy, paperQubits, paperRatioMfr, paperRatioCBECI,
    paperClassicalActualCBECI]
  norm_num

/-- **1-Layer Shor ECC quantum miner verified energies and break-even ratio**
(`main.tex:120,177,218-220`):
- Erased bits: `∈ (1.3391e11, 1.3392e11)` (`main.tex:218: 1.339e11`);
- Landauer min: `∈ (3.7496e-10, 3.7498e-10)` J (`Table 1: 3.75e-10`, `main.tex:220: 3.7497e-10`);
- At ratio `1:379`: `∈ (1.4211e-7, 1.4212e-7)` J (`Table 1: 1.42e-7`, `main.tex:220: 1.4211e-7`);
- At ratio `1:1706`: `∈ (6.3969e-7, 6.3970e-7)` J (`Table 1: 6.4e-7`, `main.tex:220: 6.39698e-7`);
- Break-even ratio: `∈ (6.02e12, 6.03e12)` (`Table 2: 1:6.02e12`). -/
theorem bitcoin_oneLayer_table_values :
    (1.3391e11 : ℝ) < erasedBits paperECSteps paperMeasurementsPerRound 1 paperQubits ∧
      erasedBits paperECSteps paperMeasurementsPerRound 1 paperQubits < 1.3392e11 ∧
      (3.7496e-10 : ℝ) < bitcoinOneLayerMinEnergy ∧
      bitcoinOneLayerMinEnergy < 3.7498e-10 ∧
      (1.4211e-7 : ℝ) < predictedQuantumEnergy paperRatioMfr bitcoinOneLayerMinEnergy ∧
      predictedQuantumEnergy paperRatioMfr bitcoinOneLayerMinEnergy < 1.4212e-7 ∧
      (6.3969e-7 : ℝ) < predictedQuantumEnergy paperRatioCBECI bitcoinOneLayerMinEnergy ∧
      predictedQuantumEnergy paperRatioCBECI bitcoinOneLayerMinEnergy < 6.3970e-7 ∧
      (6.02e12 : ℝ) < breakevenRatio paperClassicalActualCBECI bitcoinOneLayerMinEnergy ∧
      breakevenRatio paperClassicalActualCBECI bitcoinOneLayerMinEnergy < 6.03e12 := by
  simp only [bitcoinOneLayerMinEnergy, predictedQuantumEnergy_eq_mul, breakevenRatio_eq_div,
    erasedBits_one_layer, paperBitEnergy, paperECSteps, paperMeasurementsPerRound, paperQubits,
    paperRatioMfr, paperRatioCBECI, paperClassicalActualCBECI]
  norm_num

/-- **2-Layer Shor ECC quantum miner verified energies, advantage, and break-even ratio**
(`main.tex:121,126,130,178,218,222,225`):
- Erased bits: `∈ (1.6070e12, 1.6071e12)` (`main.tex:218: 1.607e12`);
- Landauer minimum: `∈ (4.4996e-9, 4.4997e-9)` J (`Table 1 & 2: 4.5e-9`, `main.tex:222: 4.4996e-9`);
- At ratio `1:379`: `∈ (1.705e-6, 1.706e-6)` J (`Table 1: 1.70e-6`);
- At ratio `1:1706`: `∈ (7.6763e-6, 7.6764e-6)` J (`Table 1: 7.68e-6`, `main.tex:222: 7.67638e-6`);
- Break-even ratio: `∈ (5.019e11, 5.020e11)` (`Table 2: 1:5.02e11`);
- Relative energy advantage: `∈ (2.942e8, 2.943e8)` (`main.tex:126: 2.94279275e8`). -/
theorem bitcoin_twoLayer_table_values :
    (1.6070e12 : ℝ) < erasedBits paperECSteps paperMeasurementsPerRound 2 paperQubits ∧
      erasedBits paperECSteps paperMeasurementsPerRound 2 paperQubits < 1.6071e12 ∧
      (4.4996e-9 : ℝ) < bitcoinTwoLayerMinEnergy ∧
      bitcoinTwoLayerMinEnergy < 4.4997e-9 ∧
      (1.705e-6 : ℝ) < predictedQuantumEnergy paperRatioMfr bitcoinTwoLayerMinEnergy ∧
      predictedQuantumEnergy paperRatioMfr bitcoinTwoLayerMinEnergy < 1.706e-6 ∧
      (7.6763e-6 : ℝ) < predictedQuantumEnergy paperRatioCBECI bitcoinTwoLayerMinEnergy ∧
      predictedQuantumEnergy paperRatioCBECI bitcoinTwoLayerMinEnergy < 7.6764e-6 ∧
      (5.019e11 : ℝ) < breakevenRatio paperClassicalActualCBECI bitcoinTwoLayerMinEnergy ∧
      breakevenRatio paperClassicalActualCBECI bitcoinTwoLayerMinEnergy < 5.020e11 ∧
      (2.942e8 : ℝ) < energyAdvantageFactor paperClassicalMinEnergy bitcoinTwoLayerMinEnergy ∧
      energyAdvantageFactor paperClassicalMinEnergy bitcoinTwoLayerMinEnergy < 2.943e8 := by
  simp only [bitcoinTwoLayerMinEnergy, predictedQuantumEnergy_eq_mul, breakevenRatio_eq_div,
    energyAdvantageFactor_eq_div, erasedBits_two_layers, paperBitEnergy, paperECSteps,
    paperMeasurementsPerRound, paperQubits, paperRatioMfr, paperRatioCBECI,
    paperClassicalActualCBECI, paperClassicalMinEnergy]
  norm_num

/-- **Annual Bitcoin network energy savings theorem** (`main.tex:52,71,231`):
under equal efficiency ratios, replacing classical Bitcoin miners (`126.7` TWh/yr) with even the
most conservative 2-layer Shor ECC quantum miner (`A > 2.942e8`) saves more than `126.699999`
TWh/yr — exceeding Norway's `124.3` TWh/yr annual electricity consumption (`main.tex:71`). -/
theorem bitcoin_annual_savings_exceeds_norway :
    (124.3 : ℝ) < networkAnnualSavings bitcoinAnnualTWh
        (energyAdvantageFactor paperClassicalMinEnergy bitcoinTwoLayerMinEnergy) ∧
      (126.699999 : ℝ) < networkAnnualSavings bitcoinAnnualTWh
        (energyAdvantageFactor paperClassicalMinEnergy bitcoinTwoLayerMinEnergy) := by
  have hA : (2.942e8 : ℝ) ≤
      energyAdvantageFactor paperClassicalMinEnergy bitcoinTwoLayerMinEnergy :=
    le_of_lt bitcoin_twoLayer_table_values.2.2.2.2.2.2.2.2.2.2.1
  have hmono := networkAnnualSavings_lower_bound (Enet := bitcoinAnnualTWh)
    (A₀ := 2.942e8) (by simp only [bitcoinAnnualTWh]; norm_num) (by norm_num) hA
  have hval : (126.699999 : ℝ) < networkAnnualSavings bitcoinAnnualTWh 2.942e8 := by
    simp only [networkAnnualSavings_eq_mul_sub, bitcoinAnnualTWh]
    norm_num
  exact ⟨by linarith, by linarith⟩

/-! ### Compiling Discrepancy Witnesses for `README.md` `## Formalization Notes` -/

/-- **Formalization note 1 (manufacturer energy per block, `main.tex:118,154`)**:
an Antminer S19 XP drawing `3010` W continuously over a 10-minute (`600` s) block period consumes
`3010 * 600 = 1,806,000` J (`1806` kJ), whereas `3010 / 6 ≈ 501.67` is the consumption in
*watt-hours* per block (`1 Wh = 3600 J`); hence the reported `502` J figure omits the factor of
`3600` seconds per hour, and the corresponding efficiency ratio at `1.324` J is `> 1.36e6`
rather than `379`. -/
theorem discrepancy_manufacturer_energy_per_block :
    (3010 : ℝ) * 600 = 1806000 ∧
      (501.6 : ℝ) < (3010 : ℝ) / 6 ∧ (3010 : ℝ) / 6 < 501.7 ∧
      (1806000 : ℝ) ≠ 502 ∧
      (1.36e6 : ℝ) < (1806000 : ℝ) / paperClassicalMinEnergy := by
  simp only [paperClassicalMinEnergy]
  norm_num

/-- **Formalization note 2 (classical erased bits per block, `main.tex:162-163`)**:
`8588` NAND gates at `0.625` bits/gate equals `5367.5` bits/hash (rounded to `5368`), so
`84,000` TH (`8.4e16` hashes/block) erases `4.5087e20` bits (unrounded) or `4.50912e20` bits
(rounded), both strictly below the `4.72e20` bits reported in `main.tex:163` (and yielding
`≈ 1.2625` J at `2.8e-21` J/bit rather than `1.324` J). -/
theorem discrepancy_classical_bits_erased :
    (8588 : ℝ) * 0.625 = 5367.5 ∧
      (8.4e16 : ℝ) * 5367.5 = 4.5087e20 ∧
      (8.4e16 : ℝ) * 5368 = 4.50912e20 ∧
      (4.50912e20 : ℝ) < paperClassicalBits ∧
      paperBitEnergy * 4.50912e20 < 1.263 := by
  simp only [paperClassicalBits, paperBitEnergy]
  norm_num

/-- **Formalization note 3 (non-ECC ratio `1:1706` entry, `main.tex:119,186` vs. `main.tex:132`)**:
multiplying `1.4336e-18` J by `1706` gives `2.4457216e-15` J (as reported in Section 2,
`main.tex:132`), whereas Table `tab:TAB2` (`main.tex:119`) lists `1.43e-15` J and Section 3
(`main.tex:186`) lists `1.4e-15` J (off by `1706 / 1000 = 1.706`). -/
theorem discrepancy_nonEcc_ratio1706_entry :
    predictedQuantumEnergy paperRatioCBECI bitcoinNonEccMinEnergy = 2.4457216e-15 ∧
      predictedQuantumEnergy paperRatioCBECI bitcoinNonEccMinEnergy ≠ 1.43e-15 ∧
      (1.7 : ℝ) * 1.43e-15 < predictedQuantumEnergy paperRatioCBECI bitcoinNonEccMinEnergy := by
  simp only [predictedQuantumEnergy_eq_mul, bitcoinNonEccMinEnergy, erasedBits_zero_steps,
    paperRatioCBECI, paperBitEnergy, paperQubits]
  norm_num

/-- **Formalization note 4 (1-Layer ECC column-2 entry in Table `tab:TAB1`, `main.tex:177` vs.
`main.tex:120,220`)**: the formula `2.8e-21 * (12 * ECSteps + 512)` yields `≈ 3.7497e-10` J
(matching Table `tab:TAB2` `main.tex:120` and text `main.tex:220` and giving break-even ratio
`≈ 6.02e12`), whereas Table `tab:TAB1` (`main.tex:177`) prints `2.5e-10` J, which would instead
imply a break-even ratio `> 9.03e12`. -/
theorem discrepancy_oneLayer_table2_entry :
    bitcoinOneLayerMinEnergy ≠ 2.5e-10 ∧
      (3.74e-10 : ℝ) < bitcoinOneLayerMinEnergy ∧
      (9.03e12 : ℝ) < breakevenRatio paperClassicalActualCBECI 2.5e-10 ∧
      breakevenRatio paperClassicalActualCBECI bitcoinOneLayerMinEnergy < 6.03e12 := by
  simp only [bitcoinOneLayerMinEnergy, breakevenRatio_eq_div, erasedBits_one_layer, paperBitEnergy,
    paperECSteps, paperMeasurementsPerRound, paperQubits, paperClassicalActualCBECI]
  norm_num

/-- **Formalization note 5 (2-Layer ECC absolute break-even ratio vs. relative inefficiency
factor, `main.tex:126,130,178,225`)**: `2258.69 / E₂_min ∈ (5.019e11, 5.020e11)` is the *absolute*
inefficiency ratio relative to the quantum miner's Landauer minimum (Table `tab:TAB1`,
`main.tex:178,225`), whereas relative to the classical miner's `1:1706` inefficiency ratio
(`main.tex:130`), the factor is `(2258.69 / E₂_min) / 1706 ∈ (2.942e8, 2.943e8)` (matching
`main.tex:126`). -/
theorem discrepancy_twoLayer_absolute_vs_relative_ratio :
    (5.019e11 : ℝ) < breakevenRatio paperClassicalActualCBECI bitcoinTwoLayerMinEnergy ∧
      (2.942e8 : ℝ) <
        breakevenRatio paperClassicalActualCBECI bitcoinTwoLayerMinEnergy / paperRatioCBECI ∧
      breakevenRatio paperClassicalActualCBECI bitcoinTwoLayerMinEnergy / paperRatioCBECI <
        2.943e8 := by
  simp only [breakevenRatio_eq_div, bitcoinTwoLayerMinEnergy, erasedBits_two_layers, paperBitEnergy,
    paperECSteps, paperMeasurementsPerRound, paperQubits, paperClassicalActualCBECI,
    paperRatioCBECI]
  norm_num

end Papers.arxiv_2306_03321
