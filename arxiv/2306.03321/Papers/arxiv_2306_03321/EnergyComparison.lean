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

public import Papers.arxiv_2306_03321.Landauer
public import Papers.arxiv_2306_03321.ErrorCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# General Classical vs. Quantum Mining Energy Comparison Model

This module formalizes the general parametrized energy-comparison framework of `arXiv:2306.03321`
(*Quantum Blockchain Miners Provide Massive Energy Savings*, Abstract `main.tex:52`, Section 1
`main.tex:83-86`, Section 2 `main.tex:97-138`, Section 3 `main.tex:149-226`, and Section 4
`main.tex:231-234`):

- **Classical and quantum Landauer minimum energies** for classical ASIC miners, non-ECC NISQ
  quantum miners, and `n`-layer concatenated ECC quantum miners.
- **Equal-inefficiency prediction** (`main.tex:83,128,165`): predicted actual quantum energy
  `E_q(η) = η * E_q_min` under a shared inefficiency factor `η` relative to the Landauer limit.
- **Break-even inefficiency threshold** (Table `tab:TAB1`, `main.tex:128-130,225`): exact
  characterization `η * E_q_min < E_cl_act ↔ η < E_cl_act / E_q_min` and exact factorization
  `breakevenRatio / η_cl = B_cl / B_q`, independent of Boltzmann's constant `k_B`, heat-sink
  temperature `T`, and the classical inefficiency ratio `η_cl`.
- **Strict architecture hierarchy**: under general positivity and overhead assumptions
  (`S > 0`, `c > 1`, `q > 0`, `S * c² + q < B_cl`),
  `E_nonECC < E_1ECC < E_2ECC < E_cl` for both Landauer minima and predicted actual energies, with
  the reverse strict ordering on break-even inefficiency ratios.
- **Network-wide annual energy savings** (`main.tex:52,71,231`): transitioning a PoW network
  consuming `E_net` per year to miners with energy-advantage factor `A > 1` saves
  `E_net * (1 - 1 / A)` annually.

## Main definitions

- `MiningEnergyModel`: parametrized classical-vs-quantum mining energy comparison model.
- `predictedQuantumEnergy`: scaled actual energy `η * E_min`.
- `breakevenRatio`: maximum inefficiency ratio `E_cl_act / E_q_min` preserving quantum advantage.
- `energyAdvantageFactor`: relative energy-reduction factor `E_cl / E_q`.
- `networkAnnualSavings`: annual network energy saved `E_net * (1 - 1 / A)`.

## Main results

- `energyAdvantage_matched_ratio_eq_bit_ratio`: matched-inefficiency energy advantage equals
  `B_cl / B_q`, independent of `k_B`, `T`, and `η_cl`.
- `breakeven_threshold_iff`: exact break-even threshold criterion for losing quantum advantage.
- `relative_inefficiency_margin_eq_advantage`: break-even ratio relative to classical inefficiency
  equals the bit-erasure ratio `B_cl / B_q`.
- `miner_hierarchy_minEnergy`, `miner_hierarchy_predictedEnergy`, and
  `miner_hierarchy_breakevenRatio`: strict four-way hierarchy across non-ECC, 1-layer ECC,
  2-layer ECC, and classical ASIC miners.
- `networkAnnualSavings_lower_bound`: monotone lower bound on annual network energy savings.
-/

public section

namespace Papers.arxiv_2306_03321

/-- Parametrized physical and architectural model comparing a classical ASIC miner against
non-ECC and `n`-layer concatenated ECC quantum miners at shared heat-sink temperature `T`
(`main.tex:149-226`). -/
@[ext] structure MiningEnergyModel where
  /-- Boltzmann's constant `k_B` (in J/K). -/
  kB : ℝ
  /-- Heat-sink temperature `T` (in K). -/
  temperature : ℝ
  /-- Classical bits erased per block period `B_cl` (`main.tex:163`). -/
  classicalBits : ℝ
  /-- Classical actual energy consumed per block period `E_cl_act` (in J, `main.tex:154`). -/
  classicalActualEnergy : ℝ
  /-- Number of data qubits measured at completion `q` (`main.tex:186,217`). -/
  quantumQubits : ℝ
  /-- Number of error-correction steps per block `ECSteps` (Eq. (2), `main.tex:209-213`). -/
  quantumECSteps : ℝ
  /-- Number of syndrome measurements per EC round `c` (`main.tex:216-217`). -/
  measurementsPerRound : ℝ

/-- Predicted actual energy `η * E_min` of a device operating at inefficiency ratio `η` above
its Landauer theoretical minimum `E_min` (`main.tex:83,165`). -/
@[expose] def predictedQuantumEnergy (eta minEnergy : ℝ) : ℝ :=
  eta * minEnergy

/-- Explicit product evaluation for `predictedQuantumEnergy`. -/
theorem predictedQuantumEnergy_eq_mul (eta minEnergy : ℝ) :
    predictedQuantumEnergy eta minEnergy = eta * minEnergy :=
  rfl

/-- Break-even inefficiency ratio `E_cl_act / E_q_min` at which a quantum miner equals the actual
energy consumption of the classical miner (Table `tab:TAB1`, `main.tex:128-130,225`). -/
@[expose] noncomputable def breakevenRatio (classicalActual quantumMin : ℝ) : ℝ :=
  classicalActual / quantumMin

/-- Explicit quotient evaluation for `breakevenRatio`. -/
theorem breakevenRatio_eq_div (classicalActual quantumMin : ℝ) :
    breakevenRatio classicalActual quantumMin = classicalActual / quantumMin :=
  rfl

/-- Energy-advantage factor `E_cl / E_q` of a quantum miner over a classical miner. -/
@[expose] noncomputable def energyAdvantageFactor (classicalEnergy quantumEnergy : ℝ) : ℝ :=
  classicalEnergy / quantumEnergy

/-- Explicit quotient evaluation for `energyAdvantageFactor`. -/
theorem energyAdvantageFactor_eq_div (classicalEnergy quantumEnergy : ℝ) :
    energyAdvantageFactor classicalEnergy quantumEnergy = classicalEnergy / quantumEnergy :=
  rfl

/-- Annual network-wide energy saved `E_net * (1 - 1 / A)` when replacing classical miners by
quantum miners achieving relative energy-advantage factor `A` (`main.tex:52,71,231`). -/
@[expose] noncomputable def networkAnnualSavings (networkAnnualEnergy advantageFactor : ℝ) : ℝ :=
  networkAnnualEnergy * (1 - 1 / advantageFactor)

/-- Explicit formula evaluation for `networkAnnualSavings`. -/
theorem networkAnnualSavings_eq_mul_sub (networkAnnualEnergy advantageFactor : ℝ) :
    networkAnnualSavings networkAnnualEnergy advantageFactor =
      networkAnnualEnergy * (1 - 1 / advantageFactor) :=
  rfl

namespace MiningEnergyModel

/-- Landauer theoretical minimum energy of the classical miner per block (`main.tex:163`). -/
@[expose] noncomputable def classicalMinEnergy (m : MiningEnergyModel) : ℝ :=
  landauerEnergy m.kB m.temperature m.classicalBits

/-- Classical inefficiency ratio `η_cl = E_cl_act / E_cl_min` (`main.tex:149,154`). -/
@[expose] noncomputable def classicalInefficiencyRatio (m : MiningEnergyModel) : ℝ :=
  m.classicalActualEnergy / m.classicalMinEnergy

/-- Landauer theoretical minimum energy of the non-ECC NISQ quantum miner (`main.tex:186`). -/
@[expose] noncomputable def nonEccMinEnergy (m : MiningEnergyModel) : ℝ :=
  landauerEnergy m.kB m.temperature (erasedBits 0 m.measurementsPerRound 0 m.quantumQubits)

/-- Landauer theoretical minimum energy of an `n`-layer concatenated ECC quantum miner
(`main.tex:216-222`). -/
@[expose] noncomputable def eccMinEnergy (m : MiningEnergyModel) (layers : ℕ) : ℝ :=
  landauerEnergy m.kB m.temperature
    (erasedBits m.quantumECSteps m.measurementsPerRound layers m.quantumQubits)

/-- The non-ECC Landauer minimum equals `landauerEnergy k_B T q`. -/
theorem nonEccMinEnergy_eq (m : MiningEnergyModel) :
    m.nonEccMinEnergy = landauerEnergy m.kB m.temperature m.quantumQubits := by
  simp [nonEccMinEnergy]

/-- The classical actual energy equals `η_cl * E_cl_min` whenever `E_cl_min ≠ 0`. -/
theorem classicalActualEnergy_eq_ratio_mul (m : MiningEnergyModel)
    (hmin : m.classicalMinEnergy ≠ 0) :
    m.classicalActualEnergy = m.classicalInefficiencyRatio * m.classicalMinEnergy := by
  simp only [classicalInefficiencyRatio]
  exact (div_mul_cancel₀ m.classicalActualEnergy hmin).symm

/-- **Matched-inefficiency energy advantage theorem** (`main.tex:83,126,165`): assuming a quantum
miner with `B_q > 0` erased bits has the same inefficiency ratio `η_cl` as the classical miner,
the actual energy-advantage factor equals the Landauer minimum ratio equals `B_cl / B_q`,
completely independent of `k_B`, `T`, and `η_cl`. -/
theorem energyAdvantage_matched_ratio_eq_bit_ratio (m : MiningEnergyModel)
    {Bq : ℝ} (hkB : 0 < m.kB) (hT : 0 < m.temperature)
    (hBcl : 0 < m.classicalBits) (hAct : 0 < m.classicalActualEnergy) (hBq : 0 < Bq) :
    energyAdvantageFactor m.classicalActualEnergy
      (predictedQuantumEnergy m.classicalInefficiencyRatio
        (landauerEnergy m.kB m.temperature Bq)) =
      m.classicalBits / Bq := by
  have hclMin : 0 < m.classicalMinEnergy := landauerEnergy_pos hkB hT hBcl
  have hqMin : 0 < landauerEnergy m.kB m.temperature Bq := landauerEnergy_pos hkB hT hBq
  have heta : 0 < m.classicalInefficiencyRatio := div_pos hAct hclMin
  rw [energyAdvantageFactor, predictedQuantumEnergy,
    m.classicalActualEnergy_eq_ratio_mul hclMin.ne',
    mul_div_mul_left _ _ heta.ne']
  exact landauerEnergy_div_landauerEnergy hkB hT

/-- **Break-even inefficiency threshold theorem** (Table `tab:TAB1`, `main.tex:128-130,225`):
for any positive quantum Landauer minimum `E_q_min`, the quantum miner uses strictly less actual
energy than the classical miner iff its inefficiency ratio `η` is strictly below
`breakevenRatio E_cl_act E_q_min`. -/
theorem breakeven_threshold_iff {classicalActual quantumMin eta : ℝ} (hq : 0 < quantumMin) :
    predictedQuantumEnergy eta quantumMin < classicalActual ↔
      eta < breakevenRatio classicalActual quantumMin := by
  simp only [predictedQuantumEnergy, breakevenRatio]
  exact (lt_div_iff₀ hq).symm

/-- **Exact break-even vs. relative-inefficiency identity** (`main.tex:126,130,225`):
dividing the absolute break-even inefficiency ratio `E_cl_act / E_q_min` by the classical
inefficiency ratio `η_cl = E_cl_act / E_cl_min` yields the relative inefficiency margin
`B_cl / B_q` (how many times less efficient than the classical device the quantum miner can be
before losing its energy advantage). -/
theorem relative_inefficiency_margin_eq_bit_ratio (m : MiningEnergyModel)
    {Bq : ℝ} (hkB : 0 < m.kB) (hT : 0 < m.temperature)
    (hBcl : 0 < m.classicalBits) (hAct : 0 < m.classicalActualEnergy) (hBq : 0 < Bq) :
    breakevenRatio m.classicalActualEnergy (landauerEnergy m.kB m.temperature Bq) /
        m.classicalInefficiencyRatio =
      m.classicalBits / Bq := by
  have hclMin : 0 < m.classicalMinEnergy := landauerEnergy_pos hkB hT hBcl
  have hqMin : 0 < landauerEnergy m.kB m.temperature Bq := landauerEnergy_pos hkB hT hBq
  have hratio : breakevenRatio m.classicalActualEnergy (landauerEnergy m.kB m.temperature Bq) /
      m.classicalInefficiencyRatio =
      m.classicalMinEnergy / landauerEnergy m.kB m.temperature Bq := by
    simp only [breakevenRatio, classicalInefficiencyRatio]
    field_simp [hAct.ne', hclMin.ne', hqMin.ne']
  rw [hratio]
  exact landauerEnergy_div_landauerEnergy hkB hT

/-- **Four-architecture Landauer minimum hierarchy** (Table `tab:TAB2`, `main.tex:110-124`):
whenever `k_B, T, q, ECSteps > 0`, `c > 1`, and the 2-layer ECC erased bits are strictly below
the classical erased bits,
`E_nonECC_min < E_1ECC_min < E_2ECC_min < E_cl_min`. -/
theorem miner_hierarchy_minEnergy (m : MiningEnergyModel)
    (hkB : 0 < m.kB) (hT : 0 < m.temperature)
    (hS : 0 < m.quantumECSteps) (hc : 1 < m.measurementsPerRound)
    (h2lt : erasedBits m.quantumECSteps m.measurementsPerRound 2 m.quantumQubits <
      m.classicalBits) :
    m.nonEccMinEnergy < m.eccMinEnergy 1 ∧
      m.eccMinEnergy 1 < m.eccMinEnergy 2 ∧
      m.eccMinEnergy 2 < m.classicalMinEnergy := by
  have h01 : m.quantumQubits <
      erasedBits m.quantumECSteps m.measurementsPerRound 1 m.quantumQubits := by
    rw [erasedBits_one_layer]
    have hpos : 0 < m.quantumECSteps * m.measurementsPerRound :=
      mul_pos hS (by linarith)
    linarith
  have h12 : erasedBits m.quantumECSteps m.measurementsPerRound 1 m.quantumQubits <
      erasedBits m.quantumECSteps m.measurementsPerRound 2 m.quantumQubits :=
    erasedBits_strictMono_layers hS hc (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [nonEccMinEnergy_eq]
    exact landauerEnergy_strictMono hkB hT h01
  · exact landauerEnergy_strictMono hkB hT h12
  · exact landauerEnergy_strictMono hkB hT h2lt

/-- **Four-architecture predicted actual energy hierarchy** (Table `tab:TAB2`, `main.tex:110-124`):
for any positive shared inefficiency ratio `η`, predicted actual energies satisfy the same strict
ordering `E_nonECC(η) < E_1ECC(η) < E_2ECC(η) < E_cl(η)`. -/
theorem miner_hierarchy_predictedEnergy (m : MiningEnergyModel) {eta : ℝ} (heta : 0 < eta)
    (hkB : 0 < m.kB) (hT : 0 < m.temperature)
    (hS : 0 < m.quantumECSteps) (hc : 1 < m.measurementsPerRound)
    (h2lt : erasedBits m.quantumECSteps m.measurementsPerRound 2 m.quantumQubits <
      m.classicalBits) :
    predictedQuantumEnergy eta m.nonEccMinEnergy <
        predictedQuantumEnergy eta (m.eccMinEnergy 1) ∧
      predictedQuantumEnergy eta (m.eccMinEnergy 1) <
        predictedQuantumEnergy eta (m.eccMinEnergy 2) ∧
      predictedQuantumEnergy eta (m.eccMinEnergy 2) <
        predictedQuantumEnergy eta m.classicalMinEnergy := by
  obtain ⟨h01, h12, h2c⟩ := m.miner_hierarchy_minEnergy hkB hT hS hc h2lt
  exact ⟨mul_lt_mul_of_pos_left h01 heta,
    mul_lt_mul_of_pos_left h12 heta,
    mul_lt_mul_of_pos_left h2c heta⟩

/-- **Reverse break-even ratio hierarchy** (Table `tab:TAB1`, `main.tex:168-182`):
the break-even inefficiency ratio to equal classical actual energy strictly increases as error
correction is removed:
`η_cl < breakeven(2-ECC) < breakeven(1-ECC) < breakeven(non-ECC)`. -/
theorem miner_hierarchy_breakevenRatio (m : MiningEnergyModel)
    (hkB : 0 < m.kB) (hT : 0 < m.temperature)
    (hq : 0 < m.quantumQubits) (hS : 0 < m.quantumECSteps) (hc : 1 < m.measurementsPerRound)
    (hAct : 0 < m.classicalActualEnergy)
    (h2lt : erasedBits m.quantumECSteps m.measurementsPerRound 2 m.quantumQubits <
      m.classicalBits) :
    m.classicalInefficiencyRatio < breakevenRatio m.classicalActualEnergy (m.eccMinEnergy 2) ∧
      breakevenRatio m.classicalActualEnergy (m.eccMinEnergy 2) <
        breakevenRatio m.classicalActualEnergy (m.eccMinEnergy 1) ∧
      breakevenRatio m.classicalActualEnergy (m.eccMinEnergy 1) <
        breakevenRatio m.classicalActualEnergy m.nonEccMinEnergy := by
  obtain ⟨h01, h12, h2c⟩ := m.miner_hierarchy_minEnergy hkB hT hS hc h2lt
  have h0pos : 0 < m.nonEccMinEnergy := by
    rw [nonEccMinEnergy_eq]
    exact landauerEnergy_pos hkB hT hq
  have h1pos : 0 < m.eccMinEnergy 1 := lt_trans h0pos h01
  have h2pos : 0 < m.eccMinEnergy 2 := lt_trans h1pos h12
  refine ⟨?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_left hAct h2pos h2c
  · exact div_lt_div_of_pos_left hAct h1pos h12
  · exact div_lt_div_of_pos_left hAct h0pos h01

end MiningEnergyModel

/-- **Network-wide annual energy savings lower bound** (`main.tex:52,71,231`):
if a PoW network consumes `E_net > 0` annually and transitions to quantum miners with relative
energy-advantage factor `A ≥ A₀ > 0`, annual energy savings are at least `E_net * (1 - 1 / A₀)`. -/
theorem networkAnnualSavings_lower_bound {Enet A A₀ : ℝ}
    (hE : 0 < Enet) (hA₀ : 0 < A₀) (hA : A₀ ≤ A) :
    networkAnnualSavings Enet A₀ ≤ networkAnnualSavings Enet A := by
  simp only [networkAnnualSavings]
  have hinv : 1 / A ≤ 1 / A₀ := one_div_le_one_div_of_le hA₀ hA
  exact mul_le_mul_of_nonneg_left (by linarith) hE.le

/-- Any energy-advantage factor `A > 1` yields strictly positive annual energy savings strictly
below the full network energy consumption `E_net`. -/
theorem networkAnnualSavings_bounds {Enet A : ℝ} (hE : 0 < Enet) (hA : 1 < A) :
    0 < networkAnnualSavings Enet A ∧ networkAnnualSavings Enet A < Enet := by
  simp only [networkAnnualSavings]
  have hpos : 0 < 1 / A := one_div_pos.mpr (by linarith)
  have hlt1 : 1 / A < 1 := by rw [div_lt_one (by linarith)]; exact hA
  exact ⟨mul_pos hE (by linarith), by nlinarith⟩

end Papers.arxiv_2306_03321
