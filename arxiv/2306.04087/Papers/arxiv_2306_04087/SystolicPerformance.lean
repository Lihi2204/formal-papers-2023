module

/- Source paper attribution (adapted work):
Authors: Fumiya Kono, Naohito Nakasato, and Maho Nakata.
Title: Accelerating 128-bit Floating-Point Matrix Multiplication on FPGAs.
Source: arXiv:2306.04087v1 (https://arxiv.org/abs/2306.04087).
Copyright (c) 2023 Fumiya Kono, Naohito Nakasato, and Maho Nakata.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided as-is
without warranties (Section 5).
This Lean 4 formalization is an AI-generated adapted work derived from the source
preprint and does not imply endorsement by the original authors or licensors. -/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2306_04087.Binary128Gemm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-D Systolic Array Space-Time Model, Roofline Performance, and Memory Tile Analysis

Formalizes the 2-D $P_R \times P_C$ systolic array architecture, space-time wavefront schedule,
peak and measured performance equations, required memory bandwidth, on-chip memory tile buffering,
roofline performance upper bounds, and non-square utilization analysis from Sections 3 and 4 of:
Fumiya Kono, Naohito Nakasato, and Maho Nakata,
*"Accelerating 128-bit Floating-Point Matrix Multiplication on FPGAs"* (`arXiv:2306.04087v1`).

## Main Declarations

- **2-D $P_R \times P_C$ systolic array space-time model**: `systolicPeCount`, `peStepCycle`,
  `peStepCycle_shift_right`, `peStepCycle_shift_down`, `peStepCycle_strictMono_step`,
  `systolicPipelineCycles`, `peStepCycle_lt_pipelineCycles`, `peStepCycle_le_pipelineCycles`,
  `peStepCycle_last_succ_eq_pipelineCycles`, `peAccum`, `peAccum_eq_fpgaMatMul`.
- **Peak performance, measured performance, and memory bandwidth**: `peakGFlops`,
  `peakGFlops_eq_div_thousand`, `measuredGFlops`, `measuredGFlops_square`,
  `reqBandwidthGBps`, `reqBandwidthGBps_eq_div_thousand`, `reqBandwidthGBps_8x8_binary128`,
  `reqBandwidthGBps_8x8_binary128_200MHz`.
- **Roofline law, memory tile buffer, and FPGA benchmark verification**: `dramTrafficBytes`,
  `operationalIntensity`, `operationalIntensity_square`, `measuredGFlops_le_roofline`,
  `tiledReqBandwidthGBps`, `tiledReqBandwidthGBps_anti`, `peArrayUtilization`,
  `peArrayUtilization_le_col_ratio`, `arria10_2x2_compute_bound`,
  `arria10_4x4_compute_bound`, `arria10_8x8_bandwidth_bottleneck`,
  `agilex_8x16_peak_and_speedup`.

## Source Correspondence

- `rgemm_fccm23.tex` Fig. `\label{systolic}` (`systoric.png`, lines 153–166): 2-D $P_R \times P_C$
  systolic array wavefront forwarding and multiply-add accumulation -> `systolicPeCount`,
  `peStepCycle`, `systolicPipelineCycles`, `peAccum`, `peAccum_eq_fpgaMatMul`.
- `rgemm_fccm23.tex` Eq. `\label{peak}` (line 183):
  $F_{\mathrm{peak}} = \frac{2 \times P_R \times P_C \times f \times 10^6}{10^9}$ ->
  `peakGFlops`.
- `rgemm_fccm23.tex` Eq. `\label{flops}` (line 190):
  $F_{\mathrm{perf}} = \frac{2 m n k}{T_{\mathrm{exec}} \times 10^9}$ -> `measuredGFlops`.
- `rgemm_fccm23.tex` Eq. `\label{MBreq}` (line 202) & line 207:
  $B_{\mathrm{req}} = \frac{(P_R + P_C) \times f \times 10^6 \times N_{\mathrm{Byte}}}{10^9}$
  (`256 * f / 1000` GB/s and `51.2` GB/s at `200` MHz for `8 × 8`) ->
  `reqBandwidthGBps`, `reqBandwidthGBps_8x8_binary128`,
  `reqBandwidthGBps_8x8_binary128_200MHz`.
- `rgemm_fccm23.tex` Tables `\label{spec}`, `\label{a10synth}`, `\label{s10agi_synth}` and
  Figs. `\label{gemm_a10}`–`\label{gemm_s10agilex_rect}` (lines 217–451): roofline bounds,
  Arria10/Stratix10/Agilex synthesis & bandwidth regimes, `M_Tile` caching, and non-square
  utilization -> `measuredGFlops_le_roofline`, `tiledReqBandwidthGBps`, `peArrayUtilization`.
-/

@[expose] public section

namespace Papers.arxiv_2306_04087

/-! ### 2-D Systolic Array Space-Time Model and Accumulation -/

section SystolicArray

/-- Total number of processing elements `P_R * P_C` in a `P_R × P_C` 2-D systolic array
(Fig. `systolic`). -/
def systolicPeCount (pR pC : ℕ) : ℕ :=
  pR * pC

/-- Definitional expansion of `systolicPeCount`. -/
@[simp] theorem systolicPeCount_def (pR pC : ℕ) : systolicPeCount pR pC = pR * pC := rfl

/-- Space-time arrival cycle `i + j + t` at which processing element `PE(i, j)` executes the
`t`-th multiply-add step in the 2-D systolic wavefront (Fig. `systolic`). -/
def peStepCycle (i j t : ℕ) : ℕ :=
  i + j + t

/-- Definitional expansion of `peStepCycle`. -/
@[simp] theorem peStepCycle_def (i j t : ℕ) : peStepCycle i j t = i + j + t := rfl

/-- Horizontal forwarding law along row `i`: `PE(i, j + 1)` receives `A_{i,t}` one clock cycle
after `PE(i, j)`. -/
theorem peStepCycle_shift_right (i j t : ℕ) :
    peStepCycle i (j + 1) t = peStepCycle i j t + 1 := by
  rw [peStepCycle_def, peStepCycle_def]
  ring

/-- Vertical forwarding law along column `j`: `PE(i + 1, j)` receives `B_{t,j}` one clock cycle
after `PE(i, j)`. -/
theorem peStepCycle_shift_down (i j t : ℕ) :
    peStepCycle (i + 1) j t = peStepCycle i j t + 1 := by
  rw [peStepCycle_def, peStepCycle_def]
  ring

/-- Strict temporal ordering of inner-product steps within every processing element `PE(i, j)`:
distinct steps `t₁ < t₂` execute at strictly increasing cycles (hazard-free local
accumulation). -/
theorem peStepCycle_strictMono_step (i j : ℕ) : StrictMono (peStepCycle i j) := by
  intro t₁ t₂ ht
  rw [peStepCycle_def, peStepCycle_def]
  omega

/-- Wavefront anti-diagonal synchronization: any two PEs with equal Manhattan distance `i + j`
execute step `t` simultaneously. -/
theorem peStepCycle_wavefront_sync {i₁ j₁ i₂ j₂ : ℕ} (h : i₁ + j₁ = i₂ + j₂) (t : ℕ) :
    peStepCycle i₁ j₁ t = peStepCycle i₂ j₂ t := by
  rw [peStepCycle_def, peStepCycle_def, h]

/-- Total active compute span `P_R + P_C + k - 2` (in clock cycles) for a `P_R × P_C` array and
inner dimension `k`. -/
def systolicPipelineCycles (pR pC k : ℕ) : ℕ :=
  pR + pC + k - 2

/-- Definitional expansion of `systolicPipelineCycles`. -/
@[simp] theorem systolicPipelineCycles_def (pR pC k : ℕ) :
    systolicPipelineCycles pR pC k = pR + pC + k - 2 := rfl

/-- Every active step `(i, j, t)` in `Fin pR × Fin pC × Fin k` executes strictly before
`systolicPipelineCycles pR pC k = pR + pC + k - 2` cycles. -/
theorem peStepCycle_lt_pipelineCycles {pR pC k : ℕ}
    (i : Fin pR) (j : Fin pC) (t : Fin k) :
    peStepCycle i.1 j.1 t.1 < systolicPipelineCycles pR pC k := by
  rw [peStepCycle_def, systolicPipelineCycles_def]
  have hi : i.1 + 1 ≤ pR := i.2
  have hj : j.1 + 1 ≤ pC := j.2
  have ht : t.1 + 1 ≤ k := t.2
  omega

/-- Every active step `(i, j, t)` in `Fin pR × Fin pC × Fin k` completes within
`systolicPipelineCycles pR pC k` cycles. -/
theorem peStepCycle_le_pipelineCycles {pR pC k : ℕ}
    (i : Fin pR) (j : Fin pC) (t : Fin k) :
    peStepCycle i.1 j.1 t.1 ≤ systolicPipelineCycles pR pC k :=
  le_of_lt (peStepCycle_lt_pipelineCycles i j t)

/-- The bottom-right corner `PE(P_R - 1, P_C - 1)` begins its final inner-product step `k - 1`
at cycle `P_R + P_C + k - 3` and finishes one cycle later at `systolicPipelineCycles pR pC k`
whenever `0 < pR`, `0 < pC`, and `0 < k`. -/
theorem peStepCycle_last_succ_eq_pipelineCycles {pR pC k : ℕ}
    (hpR : 0 < pR) (hpC : 0 < pC) (hk : 0 < k) :
    peStepCycle (pR - 1) (pC - 1) (k - 1) + 1 = systolicPipelineCycles pR pC k := by
  rcases pR with _ | a
  · cases hpR
  · rcases pC with _ | b
    · cases hpC
    · rcases k with _ | c
      · cases hk
      · rw [peStepCycle_def, systolicPipelineCycles_def]
        have h : a + 1 + (b + 1) + (c + 1) = (a + b + c + 1) + 2 := by ring
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, h, Nat.add_sub_cancel]

/-- Recursive multiply-add accumulator state inside a processing element after `t` cycles for
output coordinate `(i, j)` of `fpgaMatMul A B`. -/
def peAccum {m n k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (i : Fin m) (j : Fin n) : ℕ → ℝ
  | 0 => 0
  | t + 1 => peAccum A B i j t + if h : t < k then A i ⟨t, h⟩ * B ⟨t, h⟩ j else 0

/-- Initial zero value of the processing-element accumulator. -/
@[simp] theorem peAccum_zero {m n k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    peAccum A B i j 0 = 0 := rfl

/-- Single multiply-add recurrence step inside `PE(i, j)` for `t < k`. -/
theorem peAccum_succ_of_lt {m n k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (i : Fin m) (j : Fin n) {t : ℕ} (ht : t < k) :
    peAccum A B i j (t + 1) = peAccum A B i j t + A i ⟨t, ht⟩ * B ⟨t, ht⟩ j := by
  simp [peAccum, ht]

/-- Prefix-sum invariant linking `peAccum A B i j t` to `∑ p : Fin t, A i p * B p j` for
all `t ≤ k`. -/
theorem peAccum_eq_sum_fin {m n k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    ∀ t (ht : t ≤ k), peAccum A B i j t =
      ∑ p : Fin t, A i ⟨p.1, lt_of_lt_of_le p.2 ht⟩ * B ⟨p.1, lt_of_lt_of_le p.2 ht⟩ j := by
  intro t
  induction t with
  | zero => intro _; simp [peAccum]
  | succ r ih =>
    intro hr
    have hrk : r < k := lt_of_lt_of_le (Nat.lt_succ_self r) hr
    rw [peAccum_succ_of_lt A B i j hrk, ih (Nat.le_of_succ_le hr), Fin.sum_univ_castSucc]
    rfl

/-- Functional correctness of the systolic array: after `k` multiply-add cycles, the accumulator
for `(i, j)` equals the exact matrix product entry `fpgaMatMul A B i j` (Eq. `mm`). -/
theorem peAccum_eq_fpgaMatMul {m n k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    peAccum A B i j k = fpgaMatMul A B i j := by
  rw [peAccum_eq_sum_fin A B i j k le_rfl, fpgaMatMul_apply]

end SystolicArray

/-! ### Peak Performance, Measured Performance, and Memory Bandwidth Models -/

section PerformanceEquations

/-- Peak performance `F_peak = (2 * P_R * P_C * f * 10^6) / 10^9` in GFlops for a `P_R × P_C`
systolic array operating at clock frequency `f` MHz (Eq. `peak`). -/
noncomputable def peakGFlops (pR pC : ℕ) (fMHz : ℝ) : ℝ :=
  (2 * (pR : ℝ) * (pC : ℝ) * fMHz * 10 ^ 6) / 10 ^ 9

/-- Definitional expansion of `peakGFlops`. -/
theorem peakGFlops_def (pR pC : ℕ) (fMHz : ℝ) :
    peakGFlops pR pC fMHz = (2 * (pR : ℝ) * (pC : ℝ) * fMHz * 10 ^ 6) / 10 ^ 9 := rfl

/-- Simplified formula `peakGFlops pR pC fMHz = 2 * pR * pC * fMHz / 1000`. -/
@[simp] theorem peakGFlops_eq_div_thousand (pR pC : ℕ) (fMHz : ℝ) :
    peakGFlops pR pC fMHz = 2 * (pR : ℝ) * (pC : ℝ) * fMHz / 1000 := by
  rw [peakGFlops_def]
  ring

/-- Nonnegativity of `peakGFlops` for `0 ≤ fMHz`. -/
theorem peakGFlops_nonneg {pR pC : ℕ} {fMHz : ℝ} (hf : 0 ≤ fMHz) :
    0 ≤ peakGFlops pR pC fMHz := by
  rw [peakGFlops_eq_div_thousand]
  positivity

/-- Strict positivity of `peakGFlops` whenever `0 < pR`, `0 < pC`, and `0 < fMHz`. -/
theorem peakGFlops_pos {pR pC : ℕ} (hpR : 0 < pR) (hpC : 0 < pC)
    {fMHz : ℝ} (hf : 0 < fMHz) : 0 < peakGFlops pR pC fMHz := by
  rw [peakGFlops_eq_div_thousand]
  positivity

/-- Measured GEMM performance `F_perf = (2 * m * n * k) / (T_exec * 10^9)` in GFlops
for matrix dimensions `m, n, k` and execution time `T_exec` in seconds (Eq. `flops`). -/
noncomputable def measuredGFlops (m n k : ℕ) (tExec : ℝ) : ℝ :=
  (2 * (m : ℝ) * (n : ℝ) * (k : ℝ)) / (tExec * 10 ^ 9)

/-- Definitional expansion of `measuredGFlops`. -/
theorem measuredGFlops_def (m n k : ℕ) (tExec : ℝ) :
    measuredGFlops m n k tExec = (2 * (m : ℝ) * (n : ℝ) * (k : ℝ)) / (tExec * 10 ^ 9) := rfl

/-- Square specialization `measuredGFlops n n n tExec = 2 * n^3 / (tExec * 10^9)` (Sec. 3.2.1). -/
theorem measuredGFlops_square (n : ℕ) (tExec : ℝ) :
    measuredGFlops n n n tExec = (2 * (n : ℝ) ^ 3) / (tExec * 10 ^ 9) := by
  rw [measuredGFlops_def]
  ring

/-- Nonnegativity of `measuredGFlops` for `0 ≤ tExec`. -/
theorem measuredGFlops_nonneg {m n k : ℕ} {tExec : ℝ} (ht : 0 ≤ tExec) :
    0 ≤ measuredGFlops m n k tExec := by
  rw [measuredGFlops_def]
  positivity

/-- Required DRAM memory bandwidth
`B_req = ((P_R + P_C) * f * 10^6 * N_Byte) / 10^9` in GB/s (Eq. `MBreq`). -/
noncomputable def reqBandwidthGBps (pR pC : ℕ) (fMHz : ℝ) (nBytes : ℕ) : ℝ :=
  (((pR : ℝ) + (pC : ℝ)) * fMHz * 10 ^ 6 * (nBytes : ℝ)) / 10 ^ 9

/-- Definitional expansion of `reqBandwidthGBps`. -/
theorem reqBandwidthGBps_def (pR pC : ℕ) (fMHz : ℝ) (nBytes : ℕ) :
    reqBandwidthGBps pR pC fMHz nBytes =
      (((pR : ℝ) + (pC : ℝ)) * fMHz * 10 ^ 6 * (nBytes : ℝ)) / 10 ^ 9 := rfl

/-- Simplified formula `reqBandwidthGBps pR pC fMHz nBytes = (pR + pC) * fMHz * nBytes / 1000`. -/
@[simp] theorem reqBandwidthGBps_eq_div_thousand (pR pC : ℕ) (fMHz : ℝ) (nBytes : ℕ) :
    reqBandwidthGBps pR pC fMHz nBytes = ((pR : ℝ) + (pC : ℝ)) * fMHz * (nBytes : ℝ) / 1000 := by
  rw [reqBandwidthGBps_def]
  ring

/-- Exact formula for an `8 × 8` `binary128` (`16`-byte word) systolic array (Sec. 3.2.2, line 207):
`B_req = 256 * f * 10^(-3)` GB/s. -/
theorem reqBandwidthGBps_8x8_binary128 (fMHz : ℝ) :
    reqBandwidthGBps 8 8 fMHz binary128WordBytes = 256 * fMHz / 1000 := by
  rw [reqBandwidthGBps_eq_div_thousand, binary128WordBytes_eq]
  ring

/-- Exact numerical evaluation at `f = 200` MHz (Sec. 3.2.2, line 207):
`B_req = 51.2` GB/s. -/
theorem reqBandwidthGBps_8x8_binary128_200MHz :
    reqBandwidthGBps 8 8 200 binary128WordBytes = 51.2 := by
  rw [reqBandwidthGBps_8x8_binary128]
  norm_num

end PerformanceEquations

/-! ### Roofline Bound, Memory Tile Caching, and Benchmark Regimes -/

section RooflineAndBenchmarks

/-- Minimum DRAM input traffic bytes `((m * k) + (k * n)) * N_Byte` for reading matrices
`A : m × k` and `B : k × n` with `N_Byte`-byte words. -/
def dramTrafficBytes (m n k nBytes : ℕ) : ℝ :=
  ((m : ℝ) * (k : ℝ) + (k : ℝ) * (n : ℝ)) * (nBytes : ℝ)

/-- Definitional expansion of `dramTrafficBytes`. -/
@[simp] theorem dramTrafficBytes_def (m n k nBytes : ℕ) :
    dramTrafficBytes m n k nBytes = ((m : ℝ) * (k : ℝ) + (k : ℝ) * (n : ℝ)) * (nBytes : ℝ) := rfl

/-- Operational (arithmetic) intensity `(2 * m * n * k) / ((m * k + k * n) * N_Byte)` in
Flops per byte. -/
noncomputable def operationalIntensity (m n k nBytes : ℕ) : ℝ :=
  (2 * (m : ℝ) * (n : ℝ) * (k : ℝ)) / dramTrafficBytes m n k nBytes

/-- Definitional expansion of `operationalIntensity`. -/
theorem operationalIntensity_def (m n k nBytes : ℕ) :
    operationalIntensity m n k nBytes =
      (2 * (m : ℝ) * (n : ℝ) * (k : ℝ)) / dramTrafficBytes m n k nBytes := rfl

/-- For square `n × n` matrices (`0 < n`), operational intensity reduces to `n / N_Byte`,
explaining why larger square matrices shift from memory-bound to compute-bound across
Figs. `gemm_a10` and `gemm_s10agilex`. -/
theorem operationalIntensity_square {n : ℕ} (hn : 0 < n) (nBytes : ℕ) :
    operationalIntensity n n n nBytes = (n : ℝ) / (nBytes : ℝ) := by
  rw [operationalIntensity_def, dramTrafficBytes_def]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

/-- Roofline performance upper bound: whenever execution time `T_exec` (`0 < T_exec`) is bounded
below by both the compute pipeline bound `(2 * m * n * k) / (F_peak * 10^9) ≤ T_exec` and the
board DRAM transfer bound `dramTrafficBytes m n k nBytes / (B_board * 10^9) ≤ T_exec`,
achieved performance satisfies `F_perf ≤ min F_peak (B_board * operationalIntensity)`. -/
theorem measuredGFlops_le_roofline {pR pC m n k nBytes : ℕ}
    {fMHz bBoardGBps tExec : ℝ}
    (ht : 0 < tExec) (hf : 0 < fMHz) (hpR : 0 < pR) (hpC : 0 < pC)
    (hb : 0 < bBoardGBps) (hkb : 0 < k) (hmn : 0 < m + n) (hby : 0 < nBytes)
    (hcomp : (2 * (m : ℝ) * (n : ℝ) * (k : ℝ)) / (peakGFlops pR pC fMHz * 10 ^ 9) ≤ tExec)
    (hmem : dramTrafficBytes m n k nBytes / (bBoardGBps * 10 ^ 9) ≤ tExec) :
    measuredGFlops m n k tExec ≤
      min (peakGFlops pR pC fMHz) (bBoardGBps * operationalIntensity m n k nBytes) := by
  refine le_min ?_ ?_
  · have hpk : 0 < peakGFlops pR pC fMHz := peakGFlops_pos hpR hpC hf
    rw [measuredGFlops_def]
    rw [div_le_iff₀ (by positivity)] at hcomp ⊢
    calc 2 * (m : ℝ) * (n : ℝ) * (k : ℝ)
        ≤ tExec * (peakGFlops pR pC fMHz * 10 ^ 9) := hcomp
      _ = peakGFlops pR pC fMHz * (tExec * 10 ^ 9) := by ring
  · have htraf : 0 < dramTrafficBytes m n k nBytes := by
      rw [dramTrafficBytes_def]
      have hsum : (0 : ℝ) < ((m : ℝ) * (k : ℝ) + (k : ℝ) * (n : ℝ)) := by
        have h1 : (m : ℝ) * (k : ℝ) + (k : ℝ) * (n : ℝ) = ((m + n : ℕ) : ℝ) * (k : ℝ) := by
          push_cast; ring
        rw [h1]
        positivity
      exact mul_pos hsum (Nat.cast_pos.mpr hby)
    rw [measuredGFlops_def, operationalIntensity_def]
    rw [div_le_iff₀ (by positivity)] at hmem ⊢
    calc 2 * (m : ℝ) * (n : ℝ) * (k : ℝ)
        = ((2 * (m : ℝ) * (n : ℝ) * (k : ℝ)) / dramTrafficBytes m n k nBytes) *
            dramTrafficBytes m n k nBytes := by field_simp
      _ ≤ ((2 * (m : ℝ) * (n : ℝ) * (k : ℝ)) / dramTrafficBytes m n k nBytes) *
            (tExec * (bBoardGBps * 10 ^ 9)) := by gcongr
      _ = (bBoardGBps * ((2 * (m : ℝ) * (n : ℝ) * (k : ℝ)) / dramTrafficBytes m n k nBytes)) *
            (tExec * 10 ^ 9) := by ring

/-- Effective DRAM bandwidth requirement `((pR / mTile) + pC) * f * nBytes / 1000` (GB/s)
when an on-chip `memory tile` buffer of depth `mTile` reuses `A` rows `mTile` times
(Sec. 4.2.2, Fig. `gemm_a10tile`). -/
noncomputable def tiledReqBandwidthGBps (pR pC mTile : ℕ) (fMHz : ℝ) (nBytes : ℕ) : ℝ :=
  (((pR : ℝ) / (mTile : ℝ) + (pC : ℝ)) * fMHz * (nBytes : ℝ)) / 1000

/-- Definitional expansion of `tiledReqBandwidthGBps`. -/
theorem tiledReqBandwidthGBps_def (pR pC mTile : ℕ) (fMHz : ℝ) (nBytes : ℕ) :
    tiledReqBandwidthGBps pR pC mTile fMHz nBytes =
      (((pR : ℝ) / (mTile : ℝ) + (pC : ℝ)) * fMHz * (nBytes : ℝ)) / 1000 := rfl

/-- Increasing the memory tile depth `1 ≤ m₁ ≤ m₂` monotonically reduces DRAM bandwidth
pressure `tiledReqBandwidthGBps` (Sec. 4.2.2, lines 368–382). -/
theorem tiledReqBandwidthGBps_anti {pR pC m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm : m₁ ≤ m₂)
    {fMHz : ℝ} (hf : 0 ≤ fMHz) (nBytes : ℕ) :
    tiledReqBandwidthGBps pR pC m₂ fMHz nBytes ≤
      tiledReqBandwidthGBps pR pC m₁ fMHz nBytes := by
  rw [tiledReqBandwidthGBps_def, tiledReqBandwidthGBps_def]
  have h1 : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have h2 : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
  have hdiv : (pR : ℝ) / (m₂ : ℝ) ≤ (pR : ℝ) / (m₁ : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg pR) h1 h2
  gcongr

/-- Fraction of active processing elements `((min m pR) * (min n pC)) / (pR * pC)` in a
`P_R × P_C` systolic array multiplying `(m × k) × (k × n)` matrices (Sec. 4.2.3). -/
noncomputable def peArrayUtilization (pR pC m n : ℕ) : ℝ :=
  (((min m pR : ℕ) : ℝ) * ((min n pC : ℕ) : ℝ)) / ((pR : ℝ) * (pC : ℝ))

/-- Definitional expansion of `peArrayUtilization`. -/
theorem peArrayUtilization_def (pR pC m n : ℕ) :
    peArrayUtilization pR pC m n =
      (((min m pR : ℕ) : ℝ) * ((min n pC : ℕ) : ℝ)) / ((pR : ℝ) * (pC : ℝ)) := rfl

/-- For tall-skinny matrices with `n < pC`, PE utilization is strictly bounded above by `n / pC`,
explaining why large PE arrays (`8 × 8` and `8 × 16`) degrade on narrow `n` while small arrays
(`2 × 2`) remain saturated (Fig. `gemm_a10r`). -/
theorem peArrayUtilization_le_col_ratio {pR pC m n : ℕ} (hpR : 0 < pR) (hpC : 0 < pC) :
    peArrayUtilization pR pC m n ≤ (n : ℝ) / (pC : ℝ) := by
  rw [peArrayUtilization_def]
  have hm : ((min m pR : ℕ) : ℝ) ≤ (pR : ℝ) := Nat.cast_le.mpr (min_le_right m pR)
  have hn : ((min n pC : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (min_le_left n pC)
  have hpRr : (0 : ℝ) < (pR : ℝ) := Nat.cast_pos.mpr hpR
  have hpCr : (0 : ℝ) < (pC : ℝ) := Nat.cast_pos.mpr hpC
  have hnum : ((min m pR : ℕ) : ℝ) * ((min n pC : ℕ) : ℝ) ≤ (pR : ℝ) * (n : ℝ) :=
    mul_le_mul hm hn (Nat.cast_nonneg _) hpRr.le
  calc (((min m pR : ℕ) : ℝ) * ((min n pC : ℕ) : ℝ)) / ((pR : ℝ) * (pC : ℝ))
      ≤ ((pR : ℝ) * (n : ℝ)) / ((pR : ℝ) * (pC : ℝ)) :=
        div_le_div_of_nonneg_right hnum (mul_pos hpRr hpCr).le
    _ = (n : ℝ) / (pC : ℝ) := mul_div_mul_left _ _ hpRr.ne'

/-- Arria10 `2 × 2` synthesis verification (Table `a10synth`, line 357): at `Fmax = 236.29` MHz,
peak performance exceeds `1.89` GFlops and required bandwidth `15.12` GB/s is well within
the board's `34.2` GB/s DDR3 memory bandwidth. -/
theorem arria10_2x2_compute_bound :
    1.89 < peakGFlops 2 2 236.29 ∧
      reqBandwidthGBps 2 2 236.29 binary128WordBytes < 34.2 := by
  rw [peakGFlops_eq_div_thousand, reqBandwidthGBps_eq_div_thousand, binary128WordBytes_eq]
  norm_num

/-- Arria10 `4 × 4` synthesis verification (Table `a10synth`, line 357): at `Fmax = 228.15` MHz,
peak performance exceeds `7.30` GFlops and required bandwidth `29.20` GB/s fits within
the board's `34.2` GB/s DDR3 memory bandwidth. -/
theorem arria10_4x4_compute_bound :
    7.30 < peakGFlops 4 4 228.15 ∧
      reqBandwidthGBps 4 4 228.15 binary128WordBytes < 34.2 := by
  rw [peakGFlops_eq_div_thousand, reqBandwidthGBps_eq_div_thousand, binary128WordBytes_eq]
  norm_num

/-- Arria10 `8 × 8` memory-bandwidth bottleneck verification (Table `a10synth`, lines 357–360):
at `Fmax = 201.28` MHz, peak performance exceeds `25.76` GFlops while required bandwidth
exceeds `1.5×` the board's `34.2` GB/s memory bandwidth. -/
theorem arria10_8x8_bandwidth_bottleneck :
    25.76 < peakGFlops 8 8 201.28 ∧
      1.5 * 34.2 < reqBandwidthGBps 8 8 201.28 binary128WordBytes := by
  rw [peakGFlops_eq_div_thousand, reqBandwidthGBps_eq_div_thousand, binary128WordBytes_eq]
  norm_num

/-- Agilex `8 × 16` synthesis and speedup verification (Table `s10agi_synth`, lines 429–439):
at `Fmax = 388.95` MHz, peak performance exceeds `99.57` GFlops, measured `90.9` GFlops reaches
over `91%` of peak, and achieves over `139×` speedup over the 20-thread CPU baseline
(`0.65` GFlops = `650` MFlops). -/
theorem agilex_8x16_peak_and_speedup :
    99.57 < peakGFlops 8 16 388.95 ∧
      0.91 * peakGFlops 8 16 388.95 < 90.9 ∧
      139 < (90.9 : ℝ) / 0.65 := by
  rw [peakGFlops_eq_div_thousand]
  norm_num

end RooflineAndBenchmarks

end Papers.arxiv_2306_04087
