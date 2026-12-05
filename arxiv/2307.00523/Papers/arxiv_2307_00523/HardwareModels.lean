module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torsten Hoefler, Thomas Haener, Matthias
   Troyer, "Disentangling Hype from Practicality: On Realistically Achieving Quantum Advantage",
   arXiv:2307.00523, https://arxiv.org/abs/2307.00523. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2307_00523.CrossoverModel

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical and Fault-Tolerant Quantum Hardware Performance Models

Formalizes the classical GPU/ASIC and fault-tolerant quantum hardware models underlying Table 1
and the *Methods* section of Hoefler, Häner, and Troyer (`arXiv:2307.00523`,
`main.tex:323-340, 380-427, 453-455`).

## Main definitions

- `Papers.arxiv_2307_00523.AsicSpec`: architectural parameters and throughput model for a
  special-purpose dataflow ASIC (`main.tex:392-407`).
- `Papers.arxiv_2307_00523.a100Fp16Throughput`, `a100Int32Throughput`,
  `a100BinaryThroughput`, `a100IOBandwidth`: NVIDIA A100 GPU peak rates (`main.tex:390`).
- `Papers.arxiv_2307_00523.asicFp16Spec`, `asicInt32Spec`, `asicBinarySpec`: concrete
  special-purpose ASIC specifications for fp16, int32, and binary operations (`main.tex:397-407`).
- `Papers.arxiv_2307_00523.gidneyMultiplierCCZ`, `gidneyMultiplierExactQubits`,
  `surfaceCodePhysPerLogical`, `logicalQubitsPerFactory`: fault-tolerant resource-cost formulas
  for Gidney's controlled-adder multiplier and Gidney–Fowler CCZ magic-state factories
  (`main.tex:410-416`).
- `Papers.arxiv_2307_00523.QuantumUnitSpec`, `quantumFp16Spec`, `quantumInt32Spec`,
  `quantumBinarySpec`: logical-qubit footprint and throughput models for the hypothetical
  10,000-logical-qubit quantum chip (`main.tex:420-426`).

## Main results

- `asicFp16Spec_throughput_bounds`, `asicInt32Spec_throughput_bounds`,
  `asicBinarySpec_throughput_bounds`: exact interval verification of the ASIC peak rates in
  Table 1 and `main.tex:403-407`.
- `gidney_fowler_factory_overhead`: `147904 / (2 * 31 ^ 2) ∈ (76.95, 77)` (`main.tex:416`).
- `quantumFp16Spec_throughput_eq`, `quantumInt32Spec_throughput_bounds`,
  `quantumBinarySpec_throughput_eq`, `quantum_parallelUnits_exact_invariance`: exact derivation
  of parallel unit counts (`21`, `17`, `23`) and peak quantum throughputs, together with
  invariance under exact `5N - 1` work qubits and unrounded factory overhead.
- `quantumChipIOBandwidth_eq`, `ioBandwidth_ratio_eq`, `io_bottleneck_paper_hardware`: exact
  `1 Gbit/s` quantum I/O bandwidth and `10,000x` classical-to-quantum I/O ratio
  (`main.tex:340, 454`).
- `toffoli_eval_ket`, `toffoli_computes_and`: verification of the 3-qubit, 0-ancilla Toffoli
  gate using upstream `Cslib.Quantum.Gate.toffoli` (`main.tex:424`).
-/

public section

namespace Papers.arxiv_2307_00523

/-- Specification of a special-purpose classical dataflow ASIC fabricated in the same silicon
process and transistor budget as the reference GPU (`main.tex:392-407`). -/
@[ext]
structure AsicSpec where
  /-- Total chip transistor budget. -/
  transistors : ℝ
  /-- Size of one functional execution unit in gate equivalents (GE). -/
  gateEquiv : ℝ
  /-- Number of transistors per gate equivalent. -/
  transistorPerGate : ℝ
  /-- Fraction of total chip area devoted to execution units (remainder is control/buffering). -/
  computeAreaFrac : ℝ
  /-- Clock cycle duration in seconds. -/
  cycleTime : ℝ

/-- Number of parallel execution units fitting on the ASIC chip (`main.tex:403, 405`). -/
noncomputable def AsicSpec.unitCount (s : AsicSpec) : ℝ :=
  s.computeAreaFrac * s.transistors / (s.gateEquiv * s.transistorPerGate)

/-- Peak operation throughput (operations per second) of the ASIC (`main.tex:407`). -/
noncomputable def AsicSpec.throughput (s : AsicSpec) : ℝ :=
  s.unitCount / s.cycleTime

/-- Positivity of `AsicSpec.unitCount` when all architectural parameters are positive. -/
theorem AsicSpec.unitCount_pos {s : AsicSpec} (ht : 0 < s.transistors) (hg : 0 < s.gateEquiv)
    (hr : 0 < s.transistorPerGate) (hf : 0 < s.computeAreaFrac) :
    0 < s.unitCount := by
  unfold AsicSpec.unitCount
  positivity

/-- Positivity of `AsicSpec.throughput` when all architectural parameters are positive. -/
theorem AsicSpec.throughput_pos {s : AsicSpec} (ht : 0 < s.transistors) (hg : 0 < s.gateEquiv)
    (hr : 0 < s.transistorPerGate) (hf : 0 < s.computeAreaFrac) (hc : 0 < s.cycleTime) :
    0 < s.throughput := by
  unfold AsicSpec.throughput
  exact div_pos (s.unitCount_pos ht hg hr hf) hc

section ClassicalHardware

/-- NVIDIA A100 peak fp16 throughput `(312 + 78) / 2 = 195` Top/s assuming a 50/50 mix of
additions and multiplications (`main.tex:390`, Table 1). -/
noncomputable def a100Fp16Throughput : ℝ :=
  (312 + 78) / 2 * 10 ^ 12

/-- NVIDIA A100 peak 32-bit integer throughput `19.5 / 2 = 9.75` Top/s assuming a 50/50 mix of
additions and multiplications (`main.tex:390`, Table 1). -/
noncomputable def a100Int32Throughput : ℝ :=
  (19.5 / 2) * 10 ^ 12

/-- NVIDIA A100 peak binary tensor-core throughput `4,992` Top/s (`main.tex:390`, Table 1). -/
def a100BinaryThroughput : ℝ :=
  4992 * 10 ^ 12

/-- NVIDIA A100 I/O bandwidth `10,000` Gbit/s (`10 ^ 13` bit/s, Table 1, `main.tex:328, 454`). -/
def a100IOBandwidth : ℝ :=
  10000 * 10 ^ 9

/-- Exact A100 fp16 peak throughput `195 * 10 ^ 12` op/s (`main.tex:390`). -/
theorem a100Fp16Throughput_eq : a100Fp16Throughput = 195 * 10 ^ 12 := by
  unfold a100Fp16Throughput
  norm_num

/-- Exact A100 int32 peak throughput `9.75 * 10 ^ 12` op/s (`main.tex:390`). -/
theorem a100Int32Throughput_eq : a100Int32Throughput = 9.75 * 10 ^ 12 := by
  unfold a100Int32Throughput
  norm_num

/-- Exact A100 binary peak throughput `4992 * 10 ^ 12` op/s (`main.tex:390`). -/
theorem a100BinaryThroughput_eq : a100BinaryThroughput = 4992 * 10 ^ 12 := by
  unfold a100BinaryThroughput
  rfl

/-- Exact A100 I/O bandwidth `10 ^ 13` bit/s (`main.tex:328`). -/
theorem a100IOBandwidth_eq : a100IOBandwidth = 10 ^ 13 := by
  unfold a100IOBandwidth
  norm_num

/-- Special-purpose ASIC specification for fp16 units (`7` kGE, `main.tex:397, 403`). -/
noncomputable def asicFp16Spec : AsicSpec where
  transistors := 54.2 * 10 ^ 9
  gateEquiv := 7000
  transistorPerGate := 10
  computeAreaFrac := 1 / 2
  cycleTime := 7 * 10 ^ (-10 : ℤ)

/-- Special-purpose ASIC specification for 32-bit integer units (`18` kGE, `main.tex:397, 405`). -/
noncomputable def asicInt32Spec : AsicSpec where
  transistors := 54.2 * 10 ^ 9
  gateEquiv := 18000
  transistorPerGate := 10
  computeAreaFrac := 1 / 2
  cycleTime := 7 * 10 ^ (-10 : ℤ)

/-- Special-purpose ASIC specification for binary logical units (`50` GE, `main.tex:397, 405`). -/
noncomputable def asicBinarySpec : AsicSpec where
  transistors := 54.2 * 10 ^ 9
  gateEquiv := 50
  transistorPerGate := 10
  computeAreaFrac := 1 / 2
  cycleTime := 7 * 10 ^ (-10 : ℤ)

/-- Rounded ASIC fp16 peak throughput printed in Table 1 (`550` Top/s, `main.tex:331`). -/
def table1AsicFp16Throughput : ℝ :=
  550 * 10 ^ 12

/-- Rounded ASIC int32 peak throughput printed in Table 1 (`215` Top/s, `main.tex:332`). -/
def table1AsicInt32Throughput : ℝ :=
  215 * 10 ^ 12

/-- Rounded ASIC binary peak throughput printed in Table 1 (`77,000` Top/s, `main.tex:333`). -/
def table1AsicBinaryThroughput : ℝ :=
  77000 * 10 ^ 12

/-- Exact value of `table1AsicFp16Throughput` (`550` Top/s). -/
theorem table1AsicFp16Throughput_eq : table1AsicFp16Throughput = 550 * 10 ^ 12 := by
  unfold table1AsicFp16Throughput; rfl

/-- Exact value of `table1AsicInt32Throughput` (`215` Top/s). -/
theorem table1AsicInt32Throughput_eq : table1AsicInt32Throughput = 215 * 10 ^ 12 := by
  unfold table1AsicInt32Throughput; rfl

/-- Exact value of `table1AsicBinaryThroughput` (`77,000` Top/s). -/
theorem table1AsicBinaryThroughput_eq : table1AsicBinaryThroughput = 77000 * 10 ^ 12 := by
  unfold table1AsicBinaryThroughput; rfl

/-- Exact fp16 ASIC unit count lies in `(387142, 387143)` (reported as `387k`, `main.tex:403`). -/
theorem asicFp16Spec_unitCount_bounds :
    387142 < asicFp16Spec.unitCount ∧ asicFp16Spec.unitCount < 387143 := by
  unfold AsicSpec.unitCount asicFp16Spec
  norm_num

/-- Exact int32 ASIC unit count lies in `(150555, 150556)` (reported as `151k`, `main.tex:405`). -/
theorem asicInt32Spec_unitCount_bounds :
    150555 < asicInt32Spec.unitCount ∧ asicInt32Spec.unitCount < 150556 := by
  unfold AsicSpec.unitCount asicInt32Spec
  norm_num

/-- Exact binary ASIC unit count equals `54,200,000` (`54.2M`, `main.tex:405`). -/
theorem asicBinarySpec_unitCount_eq : asicBinarySpec.unitCount = 54200000 := by
  unfold AsicSpec.unitCount asicBinarySpec
  norm_num

/-- Exact fp16 ASIC peak throughput lies in `(553, 554)` Top/s (`0.55` Pop/s, `main.tex:407`). -/
theorem asicFp16Spec_throughput_bounds :
    553 * 10 ^ 12 < asicFp16Spec.throughput ∧ asicFp16Spec.throughput < 554 * 10 ^ 12 := by
  unfold AsicSpec.throughput AsicSpec.unitCount asicFp16Spec
  norm_num

/-- Exact int32 ASIC peak throughput lies in `(215, 216)` Top/s (`215` Top/s in Table 1,
`0.22` Pop/s in `main.tex:407`). -/
theorem asicInt32Spec_throughput_bounds :
    215 * 10 ^ 12 < asicInt32Spec.throughput ∧ asicInt32Spec.throughput < 216 * 10 ^ 12 := by
  unfold AsicSpec.throughput AsicSpec.unitCount asicInt32Spec
  norm_num

/-- Exact binary ASIC peak throughput lies in `(77428, 77429)` Top/s (`77.4` Pop/s,
`main.tex:407`). -/
theorem asicBinarySpec_throughput_bounds :
    77428 * 10 ^ 12 < asicBinarySpec.throughput ∧ asicBinarySpec.throughput < 77429 * 10 ^ 12 := by
  unfold AsicSpec.throughput AsicSpec.unitCount asicBinarySpec
  norm_num

/-- Exact rational expression for `asicFp16Spec.throughput`. -/
theorem asicFp16Spec_throughput_eq :
    asicFp16Spec.throughput = (271 : ℝ) * 10 ^ 14 / 49 := by
  unfold AsicSpec.throughput AsicSpec.unitCount asicFp16Spec
  norm_num

/-- Exact rational expression for `asicInt32Spec.throughput`. -/
theorem asicInt32Spec_throughput_eq :
    asicInt32Spec.throughput = (271 : ℝ) * 10 ^ 14 / 126 := by
  unfold AsicSpec.throughput AsicSpec.unitCount asicInt32Spec
  norm_num

/-- Exact rational expression for `asicBinarySpec.throughput`. -/
theorem asicBinarySpec_throughput_eq :
    asicBinarySpec.throughput = (54200000 : ℝ) / 7 * 10 ^ 10 := by
  unfold AsicSpec.throughput AsicSpec.unitCount asicBinarySpec
  norm_num

/-- Positivity of the three concrete ASIC peak throughputs. -/
theorem asic_throughputs_pos :
    0 < asicFp16Spec.throughput ∧ 0 < asicInt32Spec.throughput ∧ 0 < asicBinarySpec.throughput := by
  refine ⟨?_, ?_, ?_⟩
  · linarith [asicFp16Spec_throughput_bounds.1]
  · linarith [asicInt32Spec_throughput_bounds.1]
  · linarith [asicBinarySpec_throughput_bounds.1]

/-- ASIC-over-GPU raw speedup bounds across all three datatypes (`main.tex:407`): fp16 is in
`(2.8, 2.9)`, binary is in `(15.5, 15.6)`, and int32 exceeds `22` (whereas `main.tex:407`
summarizes the range informally as "between roughly 2 and 15x"). -/
theorem asic_over_gpu_speedup_bounds :
    (2.8 < asicFp16Spec.throughput / a100Fp16Throughput ∧
      asicFp16Spec.throughput / a100Fp16Throughput < 2.9) ∧
    (15.5 < asicBinarySpec.throughput / a100BinaryThroughput ∧
      asicBinarySpec.throughput / a100BinaryThroughput < 15.6) ∧
    (22 < asicInt32Spec.throughput / a100Int32Throughput ∧
      asicInt32Spec.throughput / a100Int32Throughput < 22.1) := by
  rw [asicFp16Spec_throughput_eq, asicInt32Spec_throughput_eq, asicBinarySpec_throughput_eq,
    a100Fp16Throughput_eq, a100Int32Throughput_eq, a100BinaryThroughput_eq]
  norm_num

end ClassicalHardware

section QuantumHardware

/-- CCZ magic-state count and CCZ-depth `2 N ^ 2` for an `N`-bit sequential quantum multiplier
built from `N` single-bit controlled adders of cost `2 N` CCZ states each (`main.tex:410-412`). -/
def gidneyMultiplierCCZ (n : ℕ) : ℕ :=
  2 * n ^ 2

/-- Exact logical work-qubit count `5 N - 1` (`2N` input + `2N - 1` output + `N` ancilla) for
the sequential `N`-bit quantum multiplier (`main.tex:412`). -/
def gidneyMultiplierExactQubits (n : ℕ) : ℕ :=
  5 * n - 1

/-- Simplified logical work-qubit count `5 N` used in the fp16/int32 throughput calculations
(`main.tex:420, 422`). -/
def gidneyMultiplierApproxQubits (n : ℕ) : ℕ :=
  5 * n

/-- Physical qubits `2 d ^ 2` per logical qubit in a distance-`d` surface code (`main.tex:414`). -/
def surfaceCodePhysPerLogical (d : ℕ) : ℕ :=
  2 * d ^ 2

/-- Equivalent number of logical qubits occupied by a magic-state factory requiring
`physPerFactory` physical qubits at surface-code distance `d` (`main.tex:414-416`). -/
noncomputable def logicalQubitsPerFactory (physPerFactory d : ℕ) : ℝ :=
  (physPerFactory : ℝ) / (surfaceCodePhysPerLogical d : ℝ)

/-- Verification of Gidney and Fowler's CCZ magic-state factory logical-qubit overhead at code
distance `d = 31`: `2 * 31 ^ 2 = 1922` and `147904 / 1922 ∈ (76.95, 77)` (`main.tex:416`). -/
theorem gidney_fowler_factory_overhead :
    surfaceCodePhysPerLogical 31 = 1922 ∧
      76.95 < logicalQubitsPerFactory 147904 31 ∧ logicalQubitsPerFactory 147904 31 < 77 := by
  unfold logicalQubitsPerFactory surfaceCodePhysPerLogical
  norm_num

/-- Architectural specification of a pipelined fault-tolerant quantum functional unit on a
chip with `totalLogicalQubits` logical qubits (`main.tex:420-425`). -/
@[ext]
structure QuantumUnitSpec where
  /-- Total logical qubits available on the quantum chip. -/
  totalLogicalQubits : ℕ
  /-- Logical work qubits per functional unit. -/
  workQubits : ℕ
  /-- Number of pipelined CCZ factories assigned per functional unit. -/
  factoryCycles : ℝ
  /-- Logical-qubit footprint per CCZ factory. -/
  logicalQubitsPerFac : ℝ
  /-- Operation latency in logical clock cycles. -/
  latencyCycles : ℕ
  /-- Logical clock cycle duration in seconds. -/
  cycleTime : ℝ

/-- Total logical qubits (work qubits plus pipelined factories) consumed by one functional
unit (`main.tex:422`). -/
def QuantumUnitSpec.qubitsPerUnit (s : QuantumUnitSpec) : ℝ :=
  (s.workQubits : ℝ) + s.factoryCycles * s.logicalQubitsPerFac

/-- Integer number of parallel functional units fitting on the quantum chip (`main.tex:422`). -/
noncomputable def QuantumUnitSpec.parallelUnits (s : QuantumUnitSpec) : ℕ :=
  ⌊(s.totalLogicalQubits : ℝ) / s.qubitsPerUnit⌋₊

/-- Peak operation throughput (operations per second) of `s.parallelUnits` integer functional
units (`main.tex:422`). -/
noncomputable def QuantumUnitSpec.throughput (s : QuantumUnitSpec) : ℝ :=
  (s.parallelUnits : ℝ) / ((s.latencyCycles : ℝ) * s.cycleTime)

/-- Unfloored (fractional-unit) throughput upper bound for the same chip budget. -/
noncomputable def QuantumUnitSpec.fractionalThroughput (s : QuantumUnitSpec) : ℝ :=
  ((s.totalLogicalQubits : ℝ) / s.qubitsPerUnit) / ((s.latencyCycles : ℝ) * s.cycleTime)

/-- Integer-unit throughput never exceeds the fractional-unit throughput upper bound. -/
theorem QuantumUnitSpec.throughput_le_fractional {s : QuantumUnitSpec}
    (hq : 0 < s.qubitsPerUnit) (hL : 0 < s.latencyCycles) (hc : 0 < s.cycleTime) :
    s.throughput ≤ s.fractionalThroughput := by
  unfold QuantumUnitSpec.throughput QuantumUnitSpec.fractionalThroughput
    QuantumUnitSpec.parallelUnits
  have hden : 0 < (s.latencyCycles : ℝ) * s.cycleTime := mul_pos (Nat.cast_pos.mpr hL) hc
  have hfl : (⌊(s.totalLogicalQubits : ℝ) / s.qubitsPerUnit⌋₊ : ℝ) ≤
      (s.totalLogicalQubits : ℝ) / s.qubitsPerUnit :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hq.le)
  exact div_le_div_of_nonneg_right hfl hden.le

/-- Quantum fp16 mantissa multiplier specification (`N = 10`, `200` CCZ cycles, `50` work
qubits, `5.5` factories of `77` logical qubits each, `main.tex:420-422`). -/
noncomputable def quantumFp16Spec : QuantumUnitSpec where
  totalLogicalQubits := 10000
  workQubits := gidneyMultiplierApproxQubits 10
  factoryCycles := 5.5
  logicalQubitsPerFac := 77
  latencyCycles := gidneyMultiplierCCZ 10
  cycleTime := 10 ^ (-5 : ℤ)

/-- Quantum 32-bit integer multiplier specification (`N = 32`, `2048` CCZ cycles, `160` work
qubits, `5.5` factories of `77` logical qubits each, `main.tex:422`). -/
noncomputable def quantumInt32Spec : QuantumUnitSpec where
  totalLogicalQubits := 10000
  workQubits := gidneyMultiplierApproxQubits 32
  factoryCycles := 5.5
  logicalQubitsPerFac := 77
  latencyCycles := gidneyMultiplierCCZ 32
  cycleTime := 10 ^ (-5 : ℤ)

/-- Quantum binary logical (Toffoli) unit specification (`3` work qubits: 2 input + 1 output,
0 ancillas, `1` CCZ cycle, `5.5` factories of `77` logical qubits each, `main.tex:424`). -/
noncomputable def quantumBinarySpec : QuantumUnitSpec where
  totalLogicalQubits := 10000
  workQubits := 3
  factoryCycles := 5.5
  logicalQubitsPerFac := 77
  latencyCycles := 1
  cycleTime := 10 ^ (-5 : ℤ)

/-- Rounded quantum int32 throughput printed in Table 1 (`0.83` kop/s, `main.tex:332`). -/
def table1QuantumInt32Throughput : ℝ :=
  830

/-- Exact value of `table1QuantumInt32Throughput` (`830` op/s). -/
theorem table1QuantumInt32Throughput_eq : table1QuantumInt32Throughput = 830 := by
  unfold table1QuantumInt32Throughput; rfl

/-- Literal quantum binary throughput printed in Table 1 (`235` kop/s, `main.tex:333`), which is
a factor of `10` smaller than the Methods derivation (`2.3` Mop/s integer units / `2,350` kop/s
fractional) used to compute `main.tex:435` and Table 2. -/
def table1QuantumBinaryLiteralThroughput : ℝ :=
  235 * 10 ^ 3

/-- Exact value of `table1QuantumBinaryLiteralThroughput` (`235,000` op/s). -/
theorem table1QuantumBinaryLiteralThroughput_eq :
    table1QuantumBinaryLiteralThroughput = 235 * 10 ^ 3 := by
  unfold table1QuantumBinaryLiteralThroughput; rfl

/-- Exact fp16 quantum unit footprint (`473.5` qubits), unit count (`21`), and peak throughput
(`10,500` op/s = `10.5` kop/s, `main.tex:420-422`, Table 1). -/
theorem quantumFp16Spec_metrics :
    quantumFp16Spec.latencyCycles = 200 ∧
      quantumFp16Spec.qubitsPerUnit = 473.5 ∧
      quantumFp16Spec.parallelUnits = 21 ∧
      quantumFp16Spec.throughput = 10500 := by
  have hlat : quantumFp16Spec.latencyCycles = 200 := by
    unfold quantumFp16Spec gidneyMultiplierCCZ; norm_num
  have hq : quantumFp16Spec.qubitsPerUnit = 473.5 := by
    unfold QuantumUnitSpec.qubitsPerUnit quantumFp16Spec gidneyMultiplierApproxQubits; norm_num
  have hu : quantumFp16Spec.parallelUnits = 21 := by
    unfold QuantumUnitSpec.parallelUnits
    rw [hq]
    unfold quantumFp16Spec
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hth : quantumFp16Spec.throughput = 10500 := by
    unfold QuantumUnitSpec.throughput
    rw [hu, hlat]
    unfold quantumFp16Spec
    norm_num
  exact ⟨hlat, hq, hu, hth⟩

/-- Exact int32 quantum unit footprint (`583.5` qubits), unit count (`17`), and peak throughput
`17 * 10 ^ 5 / 2048 ∈ (830, 830.1)` op/s (reported as `0.83` kop/s in Table 1, `main.tex:422`). -/
theorem quantumInt32Spec_metrics :
    quantumInt32Spec.latencyCycles = 2048 ∧
      quantumInt32Spec.qubitsPerUnit = 583.5 ∧
      quantumInt32Spec.parallelUnits = 17 ∧
      quantumInt32Spec.throughput = (17 * 10 ^ 5 : ℝ) / 2048 ∧
      830 < quantumInt32Spec.throughput ∧ quantumInt32Spec.throughput < 830.1 := by
  have hlat : quantumInt32Spec.latencyCycles = 2048 := by
    unfold quantumInt32Spec gidneyMultiplierCCZ; norm_num
  have hq : quantumInt32Spec.qubitsPerUnit = 583.5 := by
    unfold QuantumUnitSpec.qubitsPerUnit quantumInt32Spec gidneyMultiplierApproxQubits; norm_num
  have hu : quantumInt32Spec.parallelUnits = 17 := by
    unfold QuantumUnitSpec.parallelUnits
    rw [hq]
    unfold quantumInt32Spec
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hth : quantumInt32Spec.throughput = (17 * 10 ^ 5 : ℝ) / 2048 := by
    unfold QuantumUnitSpec.throughput
    rw [hu, hlat]
    unfold quantumInt32Spec
    norm_num
  refine ⟨hlat, hq, hu, hth, ?_, ?_⟩
  · rw [hth]; norm_num
  · rw [hth]; norm_num

/-- Exact binary Toffoli unit footprint (`426.5` qubits), unit count (`23`), integer-unit
throughput (`2,300,000` op/s = `2.3` Mop/s), and fractional throughput in `(2344600, 2345000)`
op/s (`≈ 2,350` kop/s, `main.tex:424, 435`). -/
theorem quantumBinarySpec_metrics :
    quantumBinarySpec.qubitsPerUnit = 426.5 ∧
      quantumBinarySpec.parallelUnits = 23 ∧
      quantumBinarySpec.throughput = 2300000 ∧
      2344600 < quantumBinarySpec.fractionalThroughput ∧
      quantumBinarySpec.fractionalThroughput < 2345000 := by
  have hq : quantumBinarySpec.qubitsPerUnit = 426.5 := by
    unfold QuantumUnitSpec.qubitsPerUnit quantumBinarySpec; norm_num
  have hu : quantumBinarySpec.parallelUnits = 23 := by
    unfold QuantumUnitSpec.parallelUnits
    rw [hq]
    unfold quantumBinarySpec
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hth : quantumBinarySpec.throughput = 2300000 := by
    unfold QuantumUnitSpec.throughput
    rw [hu]
    unfold quantumBinarySpec
    norm_num
  have hfr : 2344600 < quantumBinarySpec.fractionalThroughput ∧
      quantumBinarySpec.fractionalThroughput < 2345000 := by
    unfold QuantumUnitSpec.fractionalThroughput
    rw [hq]
    unfold quantumBinarySpec
    norm_num
  exact ⟨hq, hu, hth, hfr.1, hfr.2⟩

/-- The Methods-derived binary quantum throughput (`2.3` Mop/s for `23` integer units) is nearly
ten times the literal `235` kop/s printed in Table 1 (`main.tex:333, 424`). -/
theorem quantumBinarySpec_throughput_vs_table1_literal :
    9 * table1QuantumBinaryLiteralThroughput < quantumBinarySpec.throughput ∧
      quantumBinarySpec.throughput ≠ table1QuantumBinaryLiteralThroughput := by
  rw [quantumBinarySpec_metrics.2.2.1]
  unfold table1QuantumBinaryLiteralThroughput
  norm_num

/-- **Unit-count invariance under exact qubit accounting**: replacing the rounded factory cost
`77` with exact `logicalQubitsPerFactory 147904 31 = 147904 / 1922` AND replacing `5 N` with
the exact multiplier width `5 N - 1` (`main.tex:412, 416`) leaves all three integer unit counts
(`21`, `17`, `23`) completely unchanged. -/
theorem quantum_parallelUnits_exact_invariance :
    ⌊(10000 : ℝ) / ((gidneyMultiplierExactQubits 10 : ℝ) +
        5.5 * logicalQubitsPerFactory 147904 31)⌋₊ = 21 ∧
    ⌊(10000 : ℝ) / ((gidneyMultiplierExactQubits 32 : ℝ) +
        5.5 * logicalQubitsPerFactory 147904 31)⌋₊ = 17 ∧
    ⌊(10000 : ℝ) / ((3 : ℝ) + 5.5 * logicalQubitsPerFactory 147904 31)⌋₊ = 23 := by
  unfold gidneyMultiplierExactQubits logicalQubitsPerFactory surfaceCodePhysPerLogical
  refine ⟨?_, ?_, ?_⟩ <;> rw [Nat.floor_eq_iff (by norm_num)] <;> norm_num

/-- Quantum chip I/O bandwidth `10,000 / 10 ^ (-5) = 1` Gbit/s (`main.tex:454`, Table 1). -/
noncomputable def quantumChipIOBandwidth : ℝ :=
  quantumIOBandwidth 10000 (10 ^ (-5 : ℤ))

/-- Exact evaluation of the quantum chip I/O bandwidth: `10 ^ 9` bit/s (`1` Gbit/s,
`main.tex:454`). -/
theorem quantumChipIOBandwidth_eq : quantumChipIOBandwidth = 10 ^ 9 := by
  have hτ : (10 ^ (-5 : ℤ) : ℝ) ≠ 0 := by norm_num
  have hmul := quantumIOBandwidth_mul (Q_tot := (10000 : ℝ)) hτ
  change quantumChipIOBandwidth * (10 ^ (-5 : ℤ) : ℝ) = 10000 at hmul
  rw [show (10 ^ (-5 : ℤ) : ℝ) = 1 / 100000 by norm_num] at hmul
  linarith

/-- Classical-to-quantum I/O bandwidth ratio equals exactly `10,000` (`main.tex:340`, Table 1). -/
theorem ioBandwidth_ratio_eq : a100IOBandwidth / quantumChipIOBandwidth = 10000 := by
  rw [a100IOBandwidth_eq, quantumChipIOBandwidth_eq]
  norm_num

/-- Paper-hardware instantiation of the I/O bottleneck (`main.tex:340`): for any positive data
volume `D > 0`, if the quantum execution spends at least `D / B_q` on I/O while a classical
chip finishes in time at most `γ * (D / B_c)` with `γ < 10,000`, the classical chip is strictly
faster. -/
theorem io_bottleneck_paper_hardware {D γ T_c T_q : ℝ} (hD : 0 < D) (hγ : γ < 10000)
    (hTc : T_c ≤ γ * ioTime D a100IOBandwidth)
    (hTq : ioTime D quantumChipIOBandwidth ≤ T_q) :
    T_c < T_q := by
  have hBc : 0 < a100IOBandwidth := by rw [a100IOBandwidth_eq]; positivity
  have hBq : 0 < quantumChipIOBandwidth := by rw [quantumChipIOBandwidth_eq]; positivity
  exact io_bottleneck_eliminates_speedup hD hBc hBq (by rwa [ioBandwidth_ratio_eq]) hTc hTq

end QuantumHardware

section ToffoliVerification

/-- 3-qubit placed Toffoli gate built from upstream `Cslib.Quantum.Gate.toffoli` (`Gate 3`,
two inputs + one output, zero ancillas, `main.tex:424`). -/
noncomputable def binaryToffoliGate : Cslib.Quantum.PlacedGate 3 :=
  ⟨3, Cslib.Quantum.Gate.toffoli, Function.Embedding.refl (Fin 3)⟩

/-- Action of the 3-qubit Toffoli gate on any computational basis state `|x⟩`: it preserves
input qubits `0` and `1` and XORs `x 0 && x 1` into output qubit `2` (`main.tex:424`). -/
theorem toffoli_eval_ket (x : Fin 3 → Bool) :
    binaryToffoliGate.eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
  unfold binaryToffoliGate Cslib.Quantum.Gate.toffoli Cslib.Quantum.Gate.ofInvolutive
  rw [Cslib.Quantum.PlacedGate.eval_ofPerm_ket]
  congr 1
  funext i
  rw [show i = Function.Embedding.refl (Fin 3) i from rfl,
    Cslib.Quantum.splitEquiv_symm_apply_wire]
  rfl

/-- Initializing the output qubit to `false`, the 3-qubit Toffoli gate computes binary AND
`a && b` reversibly on 3 qubits with zero ancillas (`main.tex:424`). -/
theorem toffoli_computes_and (a b : Bool) :
    binaryToffoliGate.eval (Cslib.Quantum.ket ![a, b, false]) =
      Cslib.Quantum.ket ![a, b, a && b] := by
  rw [toffoli_eval_ket]
  congr 1
  funext i
  fin_cases i <;> simp [Function.update]

end ToffoliVerification

end Papers.arxiv_2307_00523
