module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangxin Qian, Jun Zhao, "User Association
   and Resource Allocation in Large Language Model Based Mobile Edge Computing System over 6G
   Wireless Communications", arXiv:2310.17872 (v3), https://arxiv.org/abs/2310.17872v3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17872.AoPart1Qcqp
public import Papers.arxiv_2310_17872.AoPart1Sdr
public import Papers.arxiv_2310_17872.AoPart2Concavity
public import Papers.arxiv_2310_17872.AoPart2Fractional
public import Papers.arxiv_2310_17872.DashfAlgorithm
public import Papers.arxiv_2310_17872.SystemModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section IV Complexity Counts, Joint Network Witness, and Source Discrepancy Counterexamples

This module formalizes Section IV and Section V-A
(`Default settings`) of `arXiv:2310.17872v3` (Qian and Zhao, 2023):

1. Explicit finite index types (`AoPart1VarIdx`, `AoPart1ConstrIdx`, `AoPart2VarIdx`,
   `AoPart2ConstrIdx`) whose `Fintype.card` cardinalities equal the Section IV variable and
   constraint counts `a_1 = N(M+1)+1`, `b_1 = N(2M+2)+3M`, `a_2 = N(3M+2)+1`, and
   `b_2 = N(M+2)+3M`, together with the Section IV interior-point and Hungarian complexity
   expressions.
2. A concrete `N = 2, M = 2` network witness (`witnessParams`, `witnessAlloc`,
   `witnessAllocStrict`) verifying joint non-vacuity across all standing assumptions and
   subproblems (`IsFeasiblePositiveRates`, `IsFeasibleP1`, `IsFeasibleP2`, `IsFeasibleP3`,
   `IsFeasibleAoPart2`, `dashfInitAlloc`, repaired active-pair surrogate tightness, strict
   positivity of SCR, Hungarian-to-QCQP feasibility `exists_hungarian_feasibleP2`, strict
   single-step DASHF ascent `dashf_full_ao_scr_strict_step`, and the Dinkelbach global optimality
   characterization `isMaxOn_scr_iff_dinkelbachObjective_eq_zero`).
3. Concrete standard-Lean-axioms counterexamples on `(witnessParams, witnessAlloc)` witnessing all
   three source discrepancies documented in `Papers/arxiv_2310_17872/README.md`.

## Main declarations

- `Papers.arxiv_2310_17872.AoPart1VarIdx`, `Papers.arxiv_2310_17872.AoPart1ConstrIdx`,
  `Papers.arxiv_2310_17872.AoPart2VarIdx`, `Papers.arxiv_2310_17872.AoPart2ConstrIdx`,
  `Papers.arxiv_2310_17872.aoPart1VarCount`, `Papers.arxiv_2310_17872.aoPart1ConstrCount`,
  `Papers.arxiv_2310_17872.aoPart2VarCount`, `Papers.arxiv_2310_17872.aoPart2ConstrCount`,
  `Papers.arxiv_2310_17872.card_aoPart1VarIdx`, `Papers.arxiv_2310_17872.card_aoPart1ConstrIdx`,
  `Papers.arxiv_2310_17872.card_aoPart2VarIdx`, `Papers.arxiv_2310_17872.card_aoPart2ConstrIdx`,
  `Papers.arxiv_2310_17872.hungarianComplexity`, `Papers.arxiv_2310_17872.aoPart1Complexity`,
  `Papers.arxiv_2310_17872.aoPart2Complexity`, `Papers.arxiv_2310_17872.dashfTotalComplexity`.
- `Papers.arxiv_2310_17872.witnessParams`, `Papers.arxiv_2310_17872.witnessAlloc`,
  `Papers.arxiv_2310_17872.witnessAllocStrict`,
  `Papers.arxiv_2310_17872.witnessParams_valid`, `Papers.arxiv_2310_17872.witness_feasible`,
  `Papers.arxiv_2310_17872.witnessAllocStrict_feasible`,
  `Papers.arxiv_2310_17872.witness_isFeasibleP1`,
  `Papers.arxiv_2310_17872.witness_isFeasibleP2`,
  `Papers.arxiv_2310_17872.witness_isFeasibleP3`,
  `Papers.arxiv_2310_17872.witness_mem_isFeasibleAoPart2`,
  `Papers.arxiv_2310_17872.witness_dashfInit_feasible`,
  `Papers.arxiv_2310_17872.witness_convex_isFeasibleP1_fixedAssoc`,
  `Papers.arxiv_2310_17872.witness_convex_isFeasibleP3`,
  `Papers.arxiv_2310_17872.witness_dashf_full_ao_scr_monotone_step`,
  `Papers.arxiv_2310_17872.witness_dashf_full_ao_scr_strict_step`,
  `Papers.arxiv_2310_17872.witness_isMaxOn_scr_iff`,
  `Papers.arxiv_2310_17872.witness_exists_hungarian_feasibleP2`,
  `Papers.arxiv_2310_17872.witness_dashfIterate_monotone`,
  `Papers.arxiv_2310_17872.witness_not_exists_bipartiteMatching_rowSum_eq_one`,
  `Papers.arxiv_2310_17872.witness_serviceCostRatio_pos`.
- `Papers.arxiv_2310_17872.witness_totalEnergyAssigned_lt_totalEnergyLiteral`,
  `Papers.arxiv_2310_17872.witness_aoPart2SurrogateObj_lt_aoPart2Objective`,
  `Papers.arxiv_2310_17872.witness_serviceCostRatio_lt_algorithm1LiteralY`,
  `Papers.arxiv_2310_17872.witness_dinkelbachObjective_algorithm1LiteralY_neg`.

## Source correspondence

- Section IV (`\label{section.Complexity Analysis}`, `main.tex` lines 386–387) and Section V-A
  (`Default settings`, `main.tex` lines 390–392) in `main.tex`
  (`arXiv:2310.17872v3`).
-/

public section

namespace Papers.arxiv_2310_17872

/-! ### Section IV Variable/Constraint Index Types and Complexity Expressions -/

/-- Exact index type of the scalar decision variables `(φ, x, T)` in AO Part 1:
`N` offloading ratios `φ_n`, `NM` association indicators `x_{n,m}`, and `1` delay epigraph `T`. -/
abbrev AoPart1VarIdx (N M : ℕ) :=
  Ao1Idx N M ⊕ Unit

/-- Exact index type of the scalar constraints in AO Part 1 (`\mathbf{P}_2`–`\mathbf{P}_8`):
`NM` binary (`\mathbf{P}_2`), `N` row-sum (`\mathbf{P}_3`), `N` offload box (`\mathbf{P}_4`), `M`
bandwidth (`\mathbf{P}_5`), `M` server power (`\mathbf{P}_6`), `M` server GPU speed
(`\mathbf{P}_7`), and `NM` pair delay (`\mathbf{P}_8`). -/
abbrev AoPart1ConstrIdx (N M : ℕ) :=
  (Fin N × Fin M) ⊕ Fin N ⊕ Fin N ⊕ Fin M ⊕ Fin M ⊕ Fin M ⊕ (Fin N × Fin M)

/-- Exact index type of the scalar decision variables `(b, p_u, p_s, f_u, f_s, T)` in AO Part 2:
`NM` bandwidths `b_{n,m}`, `N` user powers `p_n`, `NM` server powers `p_{n,m}`, `N` user
frequencies `F_n`, `NM` server frequencies `F_{n,m}`, and `1` delay epigraph `T`. -/
abbrev AoPart2VarIdx (N M : ℕ) :=
  (Fin N × Fin M) ⊕ Fin N ⊕ (Fin N × Fin M) ⊕ Fin N ⊕ (Fin N × Fin M) ⊕ Unit

/-- Exact index type of the functional constraints in AO Part 2 (excluding the nonnegative box):
`M` bandwidth (`\ref{x_b_constr}`), `N` user power (`\ref{pu_constr}`), `M` server power
(`\ref{x_ps_constr}`), `N` user frequency (`\ref{fu_constr}`), `M` server frequency
(`\ref{x_fs_constr}`), and `NM` pair delay (`\ref{T_constr}`). -/
abbrev AoPart2ConstrIdx (N M : ℕ) :=
  Fin M ⊕ Fin N ⊕ Fin M ⊕ Fin N ⊕ Fin M ⊕ (Fin N × Fin M)

/-- Number of scalar variables `a_1 = N(M + 1) + 1` in AO Part 1 (`main.tex` line 387). -/
def aoPart1VarCount (N M : ℕ) : ℕ :=
  N * (M + 1) + 1

lemma aoPart1VarCount_def (N M : ℕ) : aoPart1VarCount N M = N * (M + 1) + 1 := by rfl

@[simp] lemma aoPart1VarCount_apply (N M : ℕ) : aoPart1VarCount N M = N * (M + 1) + 1 := by rfl

/-- Number of constraints `b_1 = N(2M + 2) + 3M` in AO Part 1 (`main.tex` line 387). -/
def aoPart1ConstrCount (N M : ℕ) : ℕ :=
  N * (2 * M + 2) + 3 * M

lemma aoPart1ConstrCount_def (N M : ℕ) :
    aoPart1ConstrCount N M = N * (2 * M + 2) + 3 * M := by rfl

@[simp] lemma aoPart1ConstrCount_apply (N M : ℕ) :
    aoPart1ConstrCount N M = N * (2 * M + 2) + 3 * M := by rfl

/-- Number of scalar variables `a_2 = N(3M + 2) + 1` in AO Part 2 (`main.tex` line 387). -/
def aoPart2VarCount (N M : ℕ) : ℕ :=
  N * (3 * M + 2) + 1

lemma aoPart2VarCount_def (N M : ℕ) : aoPart2VarCount N M = N * (3 * M + 2) + 1 := by rfl

@[simp] lemma aoPart2VarCount_apply (N M : ℕ) :
    aoPart2VarCount N M = N * (3 * M + 2) + 1 := by rfl

/-- Number of constraints `b_2 = N(M + 2) + 3M` in AO Part 2 (`main.tex` line 387). -/
def aoPart2ConstrCount (N M : ℕ) : ℕ :=
  N * (M + 2) + 3 * M

lemma aoPart2ConstrCount_def (N M : ℕ) :
    aoPart2ConstrCount N M = N * (M + 2) + 3 * M := by rfl

@[simp] lemma aoPart2ConstrCount_apply (N M : ℕ) :
    aoPart2ConstrCount N M = N * (M + 2) + 3 * M := by rfl

/-- Exact `Fintype.card` verification of `a_1 = N(M + 1) + 1`. -/
theorem card_aoPart1VarIdx (N M : ℕ) :
    Fintype.card (AoPart1VarIdx N M) = aoPart1VarCount N M := by
  change Fintype.card ((Fin N ⊕ (Fin N × Fin M)) ⊕ Unit) = aoPart1VarCount N M
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    aoPart1VarCount_apply]
  ring

/-- Exact `Fintype.card` verification of `b_1 = N(2M + 2) + 3M`. -/
theorem card_aoPart1ConstrIdx (N M : ℕ) :
    Fintype.card (AoPart1ConstrIdx N M) = aoPart1ConstrCount N M := by
  simp only [AoPart1ConstrIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    aoPart1ConstrCount_apply]
  ring

/-- Exact `Fintype.card` verification of `a_2 = N(3M + 2) + 1`. -/
theorem card_aoPart2VarIdx (N M : ℕ) :
    Fintype.card (AoPart2VarIdx N M) = aoPart2VarCount N M := by
  simp only [AoPart2VarIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, aoPart2VarCount_apply]
  ring

/-- Exact `Fintype.card` verification of `b_2 = N(M + 2) + 3M`. -/
theorem card_aoPart2ConstrIdx (N M : ℕ) :
    Fintype.card (AoPart2ConstrIdx N M) = aoPart2ConstrCount N M := by
  simp only [AoPart2ConstrIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    aoPart2ConstrCount_apply]
  ring

/-- AO Part 1 variable count `a_1` is strictly positive for all `N, M`. -/
theorem aoPart1VarCount_pos (N M : ℕ) : 0 < aoPart1VarCount N M := by
  simp [aoPart1VarCount_apply]

/-- AO Part 2 variable count `a_2` is strictly positive for all `N, M`. -/
theorem aoPart2VarCount_pos (N M : ℕ) : 0 < aoPart2VarCount N M := by
  simp [aoPart2VarCount_apply]

/-- AO Part 1 constraint count `b_1` is strictly positive whenever `N ≥ 1`. -/
theorem aoPart1ConstrCount_pos {N M : ℕ} [NeZero N] : 0 < aoPart1ConstrCount N M := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hmul : 0 < N * (2 * M + 2) := Nat.mul_pos hN (by omega)
  simp only [aoPart1ConstrCount_apply]
  omega

/-- AO Part 2 constraint count `b_2` is strictly positive whenever `N ≥ 1`. -/
theorem aoPart2ConstrCount_pos {N M : ℕ} [NeZero N] : 0 < aoPart2ConstrCount N M := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hmul : 0 < N * (M + 2) := Nat.mul_pos hN (by omega)
  simp only [aoPart2ConstrCount_apply]
  omega

/-- AO Part 2 has at least as many decision variables as AO Part 1 (`a_1 ≤ a_2`). -/
theorem aoPart1VarCount_le_aoPart2VarCount (N M : ℕ) :
    aoPart1VarCount N M ≤ aoPart2VarCount N M := by
  simp only [aoPart1VarCount_apply, aoPart2VarCount_apply]
  have hmul : N * (M + 1) ≤ N * (3 * M + 2) := Nat.mul_le_mul_left N (by omega)
  omega

/-- AO Part 1 has at least as many constraints as AO Part 2 (`b_2 ≤ b_1`). -/
theorem aoPart2ConstrCount_le_aoPart1ConstrCount (N M : ℕ) :
    aoPart2ConstrCount N M ≤ aoPart1ConstrCount N M := by
  simp only [aoPart2ConstrCount_apply, aoPart1ConstrCount_apply]
  have hmul : N * (M + 2) ≤ N * (2 * M + 2) := Nat.mul_le_mul_left N (by omega)
  omega

/-- Asymptotic complexity term `N^3` of the Hungarian algorithm (`main.tex` line 387). -/
def hungarianComplexity (N : ℕ) : ℝ :=
  (N : ℝ) ^ 3

lemma hungarianComplexity_def (N : ℕ) : hungarianComplexity N = (N : ℝ) ^ 3 := by rfl

@[simp] lemma hungarianComplexity_apply (N : ℕ) : hungarianComplexity N = (N : ℝ) ^ 3 := by rfl

/-- Worst-case per-iteration complexity bound
`N^3 + (a_1^2 b_1 + a_1^3) b_1^{1/2} \log(1 / ε_1)` of AO Part 1 (`main.tex` line 387). -/
noncomputable def aoPart1Complexity (N M : ℕ) (ε₁ : ℝ) : ℝ :=
  hungarianComplexity N +
    ((aoPart1VarCount N M : ℝ) ^ 2 * (aoPart1ConstrCount N M : ℝ) +
      (aoPart1VarCount N M : ℝ) ^ 3) *
      (aoPart1ConstrCount N M : ℝ) ^ ((1 : ℝ) / 2) * Real.log (1 / ε₁)

lemma aoPart1Complexity_def (N M : ℕ) (ε₁ : ℝ) :
    aoPart1Complexity N M ε₁ = hungarianComplexity N +
      ((aoPart1VarCount N M : ℝ) ^ 2 * (aoPart1ConstrCount N M : ℝ) +
        (aoPart1VarCount N M : ℝ) ^ 3) *
        (aoPart1ConstrCount N M : ℝ) ^ ((1 : ℝ) / 2) * Real.log (1 / ε₁) := by rfl

@[simp] lemma aoPart1Complexity_apply (N M : ℕ) (ε₁ : ℝ) :
    aoPart1Complexity N M ε₁ = hungarianComplexity N +
      ((aoPart1VarCount N M : ℝ) ^ 2 * (aoPart1ConstrCount N M : ℝ) +
        (aoPart1VarCount N M : ℝ) ^ 3) *
        (aoPart1ConstrCount N M : ℝ) ^ ((1 : ℝ) / 2) * Real.log (1 / ε₁) := by rfl

/-- Worst-case per-iteration complexity bound
`(a_2^2 b_2 + a_2^3) b_2^{1/2} \log(1 / ε_2)` of AO Part 2 (`main.tex` line 387). -/
noncomputable def aoPart2Complexity (N M : ℕ) (ε₂ : ℝ) : ℝ :=
  ((aoPart2VarCount N M : ℝ) ^ 2 * (aoPart2ConstrCount N M : ℝ) +
    (aoPart2VarCount N M : ℝ) ^ 3) *
    (aoPart2ConstrCount N M : ℝ) ^ ((1 : ℝ) / 2) * Real.log (1 / ε₂)

lemma aoPart2Complexity_def (N M : ℕ) (ε₂ : ℝ) :
    aoPart2Complexity N M ε₂ =
      ((aoPart2VarCount N M : ℝ) ^ 2 * (aoPart2ConstrCount N M : ℝ) +
        (aoPart2VarCount N M : ℝ) ^ 3) *
        (aoPart2ConstrCount N M : ℝ) ^ ((1 : ℝ) / 2) * Real.log (1 / ε₂) := by rfl

@[simp] lemma aoPart2Complexity_apply (N M : ℕ) (ε₂ : ℝ) :
    aoPart2Complexity N M ε₂ =
      ((aoPart2VarCount N M : ℝ) ^ 2 * (aoPart2ConstrCount N M : ℝ) +
        (aoPart2VarCount N M : ℝ) ^ 3) *
        (aoPart2ConstrCount N M : ℝ) ^ ((1 : ℝ) / 2) * Real.log (1 / ε₂) := by rfl

/-- Total worst-case complexity bound over `I` outer iterations of Algorithm 1
(`main.tex` line 387). -/
noncomputable def dashfTotalComplexity (I N M : ℕ) (ε₁ ε₂ : ℝ) : ℝ :=
  (I : ℝ) * (aoPart1Complexity N M ε₁ + aoPart2Complexity N M ε₂)

lemma dashfTotalComplexity_def (I N M : ℕ) (ε₁ ε₂ : ℝ) :
    dashfTotalComplexity I N M ε₁ ε₂ =
      (I : ℝ) * (aoPart1Complexity N M ε₁ + aoPart2Complexity N M ε₂) := by rfl

@[simp] lemma dashfTotalComplexity_apply (I N M : ℕ) (ε₁ ε₂ : ℝ) :
    dashfTotalComplexity I N M ε₁ ε₂ =
      (I : ℝ) * (aoPart1Complexity N M ε₁ + aoPart2Complexity N M ε₂) := by rfl

/-- Strict positivity of `aoPart1Complexity` for `N ≥ 1` and accuracy `0 < ε₁ < 1`. -/
theorem aoPart1Complexity_pos {N M : ℕ} [NeZero N] {ε₁ : ℝ} (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) :
    0 < aoPart1Complexity N M ε₁ := by
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha1 : (0 : ℝ) < (aoPart1VarCount N M : ℝ) := by exact_mod_cast aoPart1VarCount_pos N M
  have hb1 : (0 : ℝ) < (aoPart1ConstrCount N M : ℝ) := by
    exact_mod_cast aoPart1ConstrCount_pos (N := N) (M := M)
  have hlog : 0 < Real.log (1 / ε₁) := Real.log_pos (by rwa [one_lt_div hε0])
  rw [aoPart1Complexity_apply, hungarianComplexity_apply]
  positivity

/-- Strict positivity of `aoPart2Complexity` for `N ≥ 1` and accuracy `0 < ε₂ < 1`. -/
theorem aoPart2Complexity_pos {N M : ℕ} [NeZero N] {ε₂ : ℝ} (hε0 : 0 < ε₂) (hε1 : ε₂ < 1) :
    0 < aoPart2Complexity N M ε₂ := by
  have ha2 : (0 : ℝ) < (aoPart2VarCount N M : ℝ) := by exact_mod_cast aoPart2VarCount_pos N M
  have hb2 : (0 : ℝ) < (aoPart2ConstrCount N M : ℝ) := by
    exact_mod_cast aoPart2ConstrCount_pos (N := N) (M := M)
  have hlog : 0 < Real.log (1 / ε₂) := Real.log_pos (by rwa [one_lt_div hε0])
  rw [aoPart2Complexity_apply]
  positivity

/-- Strict positivity of `dashfTotalComplexity` for `I ≥ 1`, `N ≥ 1`, and `0 < ε₁, ε₂ < 1`. -/
theorem dashfTotalComplexity_pos {I N M : ℕ} [NeZero I] [NeZero N] {ε₁ ε₂ : ℝ}
    (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1) (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1) :
    0 < dashfTotalComplexity I N M ε₁ ε₂ := by
  have hI : (0 : ℝ) < (I : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne I)
  have h1 := aoPart1Complexity_pos (N := N) (M := M) hε₁0 hε₁1
  have h2 := aoPart2Complexity_pos (N := N) (M := M) hε₂0 hε₂1
  rw [dashfTotalComplexity_apply]
  positivity

/-! ### Concrete Jointly-Inhabited Network Witness (Section V-A) -/

/-- Concrete 2-user, 2-server network parameters inspired by the default settings in Section V-A
(`main.tex` lines 390–392), with `b_max = 10^7`, `p_max^(n) = 0.2`, `p_max^(m) = 10`,
`ω_t = 0.5`, `ω_e = 0.005`, `ω_b = 32`, and `e_n = e_m = 1`. -/
@[expose] noncomputable def witnessParams : SystemParams 2 2 where
  noiseDensity := 1
  maxBandwidth := 10 ^ 7
  userMaxPower := fun _ ↦ 1 / 5
  serverMaxPower := fun _ ↦ 10
  userMaxFreq := fun _ ↦ 20
  serverMaxFreq := fun _ ↦ 1000
  channelGain := fun _ _ ↦ 1
  adapterSize := fun _ ↦ 2 * 10 ^ 6
  flopsPerParam := fun _ ↦ 10 ^ 7
  userEpochs := fun _ ↦ 1
  serverEpochs := fun _ ↦ 1
  userGpus := fun _ ↦ 4
  serverGpus := fun _ ↦ 8
  userCap := fun _ ↦ 10 ^ (-38 : ℝ)
  serverCap := fun _ ↦ 10 ^ (-38 : ℝ)
  bitWidth := 32
  scoreScale := 10000
  scoreNorm := 1 / 3
  delayWeight := 1 / 2
  energyWeight := 1 / 200

/-- Concrete feasible allocation for `witnessParams` associating user `0` to server `0`
(`x_{0,0} = 1`) and user `1` to server `1` (`x_{1,1} = 1`), with `φ_n = 0.5` and strictly
positive bandwidth, power, and frequency allocations. -/
@[expose] noncomputable def witnessAlloc : Allocation 2 2 where
  assoc := fun n m ↦ if n = m then 1 else 0
  offload := fun _ ↦ 1 / 2
  bandwidth := fun _ _ ↦ 5 * 10 ^ 6
  userPower := fun _ ↦ 1 / 5
  serverPower := fun _ _ ↦ 5
  userFreq := fun _ ↦ 20
  serverFreq := fun _ _ ↦ 500
  delayAux := totalDelay witnessParams
    { assoc := fun n m ↦ if n = m then 1 else 0
      offload := fun _ ↦ 1 / 2
      bandwidth := fun _ _ ↦ 5 * 10 ^ 6
      userPower := fun _ ↦ 1 / 5
      serverPower := fun _ _ ↦ 5
      userFreq := fun _ ↦ 20
      serverFreq := fun _ _ ↦ 500
      delayAux := 0 }

/-- `witnessParams` satisfies all 20 strict positivity requirements of `SystemParams.Valid`. -/
theorem witnessParams_valid : witnessParams.Valid := by
  rw [SystemParams.valid_iff]
  dsimp [witnessParams]
  refine ⟨by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by positivity, fun _ ↦ by positivity,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `witnessAlloc` satisfies `IsFeasiblePositiveRates witnessParams witnessAlloc`. -/
theorem witness_feasible : IsFeasiblePositiveRates witnessParams witnessAlloc := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n m
    fin_cases n <;> fin_cases m <;> simp [witnessAlloc]
  · intro n
    fin_cases n <;> simp [witnessAlloc]
  · intro _
    dsimp [witnessAlloc]; constructor <;> norm_num
  · intro m
    fin_cases m <;> simp [witnessParams, witnessAlloc] <;> norm_num
  · intro _; dsimp [witnessParams, witnessAlloc]; norm_num
  · intro m
    fin_cases m <;> simp [witnessParams, witnessAlloc] <;> norm_num
  · intro _; dsimp [witnessParams, witnessAlloc]; norm_num
  · intro m
    fin_cases m <;> simp [witnessParams, witnessAlloc] <;> norm_num
  · intro _ _; dsimp [witnessAlloc]; norm_num
  · intro _; dsimp [witnessAlloc]; norm_num
  · intro _ _; dsimp [witnessAlloc]; norm_num
  · intro _; dsimp [witnessAlloc]; norm_num
  · intro _ _; dsimp [witnessAlloc]; norm_num
  · intro n m
    exact pairDelay_le_totalDelay _ _ n m
  · intro _ _; dsimp [witnessAlloc]; norm_num
  · intro _; dsimp [witnessAlloc]; norm_num
  · intro _ _; dsimp [witnessAlloc]; norm_num
  · intro _; dsimp [witnessAlloc]; norm_num
  · intro _ _; dsimp [witnessAlloc]; norm_num

/-- The weighted delay-energy cost of `witnessAlloc` is strictly positive. -/
theorem witness_weightedCost_pos : 0 < weightedCost witnessParams witnessAlloc :=
  weightedCost_pos witnessParams_valid witness_feasible

/-- The total user service score of `witnessAlloc` is strictly positive. -/
theorem witness_totalServiceScore_pos : 0 < totalServiceScore witnessParams witnessAlloc :=
  totalServiceScore_pos witnessParams_valid witness_feasible

/-- The user service-cost ratio `serviceCostRatio witnessParams witnessAlloc` is strictly
positive, establishing non-vacuity and positive SCR attainment of Problem (`\ref{prob1}`). -/
theorem witness_serviceCostRatio_pos : 0 < serviceCostRatio witnessParams witnessAlloc :=
  serviceCostRatio_pos witnessParams_valid witness_feasible

/-- Joint non-vacuity of AO Part 1 Problem `\mathcal{P}_1`: `witnessAlloc` is feasible. -/
theorem witness_isFeasibleP1 : IsFeasibleP1 witnessParams witnessAlloc := by
  have ha1 := witness_feasible.1
  rw [isFeasibleP1_iff]
  refine ⟨fun n m ↦ (binary_iff_mul_sub_one_eq_zero _).mp (ha1.1 n m), ha1.2.1,
    fun n ↦ (ha1.2.2.1 n).2, fun n ↦ (ha1.2.2.1 n).1, ?_, ?_, ?_, ha1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro m; simpa only [mul_comm (witnessAlloc.bandwidth _ m)] using ha1.2.2.2.1 m
  · intro m; simpa only [mul_comm (witnessAlloc.serverPower _ m)] using ha1.2.2.2.2.2.1 m
  · intro m; simpa only [mul_comm (witnessAlloc.serverFreq _ m)] using ha1.2.2.2.2.2.2.2.1 m

/-- Joint non-vacuity of QCQP Problem `\mathcal{P}_2` (Theorem 1). -/
theorem witness_isFeasibleP2 :
    IsFeasibleP2 witnessParams witnessAlloc
      (packAo1Vec witnessAlloc.offload witnessAlloc.assoc) witnessAlloc.delayAux :=
  (theorem1_qcqp_reformulation witnessParams 0 witnessAlloc).2.mp witness_isFeasibleP1

/-- Joint non-vacuity of SDR Problem `\mathcal{P}_3` (Theorem 2). -/
theorem witness_isFeasibleP3 :
    IsFeasibleP3 witnessParams witnessAlloc
      (Optimization.homogenizeGram (packAo1Vec witnessAlloc.offload witnessAlloc.assoc))
      witnessAlloc.delayAux :=
  (theorem2_sdr_lifting_and_rank1_iff witnessParams 0 witnessAlloc
    (packAo1Vec witnessAlloc.offload witnessAlloc.assoc) witnessAlloc.delayAux).2.mpr
    witness_isFeasibleP2

/-- Joint non-vacuity of AO Part 2's convex feasible domain `IsFeasibleAoPart2`. -/
theorem witness_mem_isFeasibleAoPart2 :
    resourceVarsOf witnessAlloc ∈
      IsFeasibleAoPart2 witnessParams witnessAlloc.assoc witnessAlloc.offload :=
  mem_isFeasibleAoPart2_of_isFeasiblePositiveRates witness_feasible

/-- Joint non-vacuity of Algorithm 1's initialization `dashfInitAlloc witnessParams`. -/
theorem witness_dashfInit_feasible :
    IsFeasiblePositiveRates witnessParams (dashfInitAlloc witnessParams) :=
  dashfInitAlloc_isFeasiblePositiveRates witnessParams_valid

/-- Exact tightness of the repaired active-pair surrogate on `(witnessParams, witnessAlloc)`. -/
theorem witness_aoPart2ActiveSurrogate_tight :
    aoPart2ActiveSurrogateObj witnessParams (serviceCostRatio witnessParams witnessAlloc)
        (fpOptWeight1 witnessParams witnessAlloc) (fpOptWeight2 witnessParams witnessAlloc)
        witnessAlloc =
      aoPart2Objective witnessParams (serviceCostRatio witnessParams witnessAlloc) witnessAlloc :=
  aoPart2ActiveSurrogateObj_eq_aoPart2Objective_opt witnessParams_valid
    (serviceCostRatio witnessParams witnessAlloc) witness_feasible

/-- Joint non-vacuity of the fixed-association convex feasible set in `(φ, T)`
(`convex_isFeasibleP1_fixedAssoc`, `convexOn_problemP1Objective_fixedAssoc`). -/
theorem witness_convex_isFeasibleP1_fixedAssoc :
    (witnessAlloc.offload, witnessAlloc.delayAux) ∈
      { p : (Fin 2 → ℝ) × ℝ |
        IsFeasibleP1 witnessParams (withAo1Vars witnessAlloc p.1 witnessAlloc.assoc p.2) } := by
  simpa using witness_isFeasibleP1

/-- Joint non-vacuity of the convex SDR feasible set (`convex_isFeasibleP3`, `convexOn_sdrObj`). -/
theorem witness_convex_isFeasibleP3 :
    (Optimization.homogenizeGram (packAo1Vec witnessAlloc.offload witnessAlloc.assoc),
      witnessAlloc.delayAux) ∈
      { p : Matrix (Ao1Idx 2 2 ⊕ Unit) (Ao1Idx 2 2 ⊕ Unit) ℝ × ℝ |
        IsFeasibleP3 witnessParams witnessAlloc p.1 p.2 } :=
  witness_isFeasibleP3

/-- Joint non-vacuity of all hypotheses of `dashf_full_ao_scr_monotone_step` on
`(witnessParams, witnessAlloc)`. -/
theorem witness_dashf_full_ao_scr_monotone_step :
    let Q₁ := packAo1Vec witnessAlloc.offload witnessAlloc.assoc
    let v₁ := resourceVarsOf witnessAlloc
    let a₁_raw := mkAllocation (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁) v₁
    serviceCostRatio witnessParams witnessAlloc ≤
      serviceCostRatio witnessParams
        { a₁_raw with delayAux := totalDelay witnessParams a₁_raw } := by
  have hv₁ : resourceVarsOf witnessAlloc ∈
      IsFeasibleAoPart2 witnessParams
        (unpackAo1Assoc (packAo1Vec witnessAlloc.offload witnessAlloc.assoc))
        (unpackAo1Offload (packAo1Vec witnessAlloc.offload witnessAlloc.assoc)) := by
    simpa using witness_mem_isFeasibleAoPart2
  exact dashf_full_ao_scr_monotone_step witnessParams_valid witness_feasible
    witness_isFeasibleP2 le_rfl hv₁ (le_of_eq (by congr 1; ext <;> simp [witnessAlloc]))

/-- Joint non-vacuity of multi-iteration DASHF monotone ascent `dashf_scr_monotone_iterate`
initialized at `dashfInitState witnessParams`. -/
theorem witness_dashfIterate_monotone {j k : ℕ} (hjk : j ≤ k) :
    let step : ℝ → Allocation 2 2 → Allocation 2 2 :=
      fun _ a ↦ { a with delayAux := totalDelay witnessParams a }
    (dashfIterate witnessParams step (dashfInitState witnessParams) j).paramY ≤
      (dashfIterate witnessParams step (dashfInitState witnessParams) k).paramY := by
  intro step
  exact dashf_scr_monotone_iterate witnessParams_valid
    (by simpa using witness_dashfInit_feasible) (by simp)
    (fun y _ ha ↦ DashfStepValid.refl y ha) hjk

/-- Concrete `N = 3, M = 2` witness of `not_exists_bipartiteMatching_rowSum_eq_one_of_gt`:
no 1-to-1 bipartite matching between 3 users and 2 servers can assign every user. -/
theorem witness_not_exists_bipartiteMatching_rowSum_eq_one :
    ¬ ∃ ρ : Fin 3 → Fin 2 → ℝ,
      Optimization.IsBipartiteMatching ρ ∧ ∀ n, ∑ m, ρ n m = 1 :=
  not_exists_bipartiteMatching_rowSum_eq_one_of_gt (by decide)

private lemma logb_rate_lt_double_bw {c b p : ℝ} (hc : 0 < c) (hb : 0 < b) (hp : 0 < p) :
    b * Real.logb 2 (1 + c * p / b) < (2 * b) * Real.logb 2 (1 + c * p / (2 * b)) := by
  let u := c * p / (2 * b)
  have hu : 0 < u := by positivity
  have h2u : c * p / b = 2 * u := by simp only [u]; ring
  rw [h2u]
  have hpow : (2 : ℝ) * Real.logb 2 (1 + u) = Real.logb 2 ((1 + u) ^ 2) := by
    simpa using (Real.logb_pow 2 (1 + u) 2).symm
  have hlog : Real.logb 2 (1 + 2 * u) < Real.logb 2 ((1 + u) ^ 2) :=
    Real.logb_lt_logb (by norm_num) (by linarith) (by nlinarith [sq_pos_of_pos hu])
  calc b * Real.logb 2 (1 + 2 * u)
      < b * Real.logb 2 ((1 + u) ^ 2) := mul_lt_mul_of_pos_left hlog hb
    _ = (2 * b) * Real.logb 2 (1 + u) := by rw [← hpow]; ring

/-- Concrete strict-ascent feasible allocation starting from `dashfInitAlloc witnessParams` by
allocating the full server bandwidth `10^7` (`fun _ _ ↦ 10 ^ 7`) while keeping `assoc`, `offload`,
`userPower`, `serverPower`, `userFreq`, and `serverFreq` unchanged and tightening `delayAux` to
`totalDelay`. -/
noncomputable def witnessAllocStrict : Allocation 2 2 :=
  let base : Allocation 2 2 :=
    { dashfInitAlloc witnessParams with bandwidth := fun _ _ ↦ 10 ^ 7 }
  { base with delayAux := totalDelay witnessParams base }

/-- Unapplied definitional equation for `witnessAllocStrict`. -/
lemma witnessAllocStrict_def :
    witnessAllocStrict =
      let base : Allocation 2 2 :=
        { dashfInitAlloc witnessParams with bandwidth := fun _ _ ↦ 10 ^ 7 }
      { base with delayAux := totalDelay witnessParams base } := by rfl

@[simp] lemma witnessAllocStrict_assoc :
    witnessAllocStrict.assoc = (dashfInitAlloc witnessParams).assoc := by rfl

@[simp] lemma witnessAllocStrict_offload :
    witnessAllocStrict.offload = (dashfInitAlloc witnessParams).offload := by rfl

@[simp] lemma witnessAllocStrict_bandwidth :
    witnessAllocStrict.bandwidth = fun _ _ ↦ (10 ^ 7 : ℝ) := by rfl

@[simp] lemma witnessAllocStrict_userPower :
    witnessAllocStrict.userPower = (dashfInitAlloc witnessParams).userPower := by rfl

@[simp] lemma witnessAllocStrict_serverPower :
    witnessAllocStrict.serverPower = (dashfInitAlloc witnessParams).serverPower := by rfl

@[simp] lemma witnessAllocStrict_userFreq :
    witnessAllocStrict.userFreq = (dashfInitAlloc witnessParams).userFreq := by rfl

@[simp] lemma witnessAllocStrict_serverFreq :
    witnessAllocStrict.serverFreq = (dashfInitAlloc witnessParams).serverFreq := by rfl

@[simp] lemma witnessAllocStrict_delayAux :
    witnessAllocStrict.delayAux = totalDelay witnessParams witnessAllocStrict := by rfl

/-- `witnessAllocStrict` satisfies `IsFeasiblePositiveRates witnessParams witnessAllocStrict`. -/
theorem witnessAllocStrict_feasible :
    IsFeasiblePositiveRates witnessParams witnessAllocStrict := by
  have ha₀ := witness_dashfInit_feasible
  rcases ha₀ with ⟨⟨hx01, hxsum, hφ, _, hpu_le, hps_le, hfu_le, hfs_le,
    _, hpu_nn, hps_nn, hfu_nn, hfs_nn, _⟩, _, hpu_pos, hps_pos, hfu_pos, hfs_pos⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [witnessAllocStrict_assoc] using hx01
  · simpa only [witnessAllocStrict_assoc] using hxsum
  · simpa only [witnessAllocStrict_offload] using hφ
  · intro m
    fin_cases m <;>
      simp [Fin.sum_univ_two, witnessAllocStrict_assoc, witnessAllocStrict_bandwidth,
        dashfInitAssoc_apply, witnessParams]
  · simpa only [witnessAllocStrict_userPower] using hpu_le
  · simpa only [witnessAllocStrict_assoc, witnessAllocStrict_serverPower] using hps_le
  · simpa only [witnessAllocStrict_userFreq] using hfu_le
  · simpa only [witnessAllocStrict_assoc, witnessAllocStrict_serverFreq] using hfs_le
  · intro _ _; rw [witnessAllocStrict_bandwidth]; norm_num
  · simpa only [witnessAllocStrict_userPower] using hpu_nn
  · simpa only [witnessAllocStrict_serverPower] using hps_nn
  · simpa only [witnessAllocStrict_userFreq] using hfu_nn
  · simpa only [witnessAllocStrict_serverFreq] using hfs_nn
  · intro n m; rw [witnessAllocStrict_delayAux]; exact pairDelay_le_totalDelay _ _ n m
  · intro _ _; rw [witnessAllocStrict_bandwidth]; norm_num
  · simpa only [witnessAllocStrict_userPower] using hpu_pos
  · simpa only [witnessAllocStrict_serverPower] using hps_pos
  · simpa only [witnessAllocStrict_userFreq] using hfu_pos
  · simpa only [witnessAllocStrict_serverFreq] using hfs_pos

/-- Joint non-vacuity of `dashf_full_ao_scr_strict_step`: allocating the full server bandwidth
`10^7` from `dashfInitAlloc witnessParams` strictly increases the service-cost ratio. -/
theorem witness_dashf_full_ao_scr_strict_step :
    serviceCostRatio witnessParams (dashfInitAlloc witnessParams) <
      serviceCostRatio witnessParams witnessAllocStrict := by
  classical
  let a₀ := dashfInitAlloc witnessParams
  let a₁ := witnessAllocStrict
  let y := serviceCostRatio witnessParams a₀
  let Q₁ := packAo1Vec a₀.offload a₀.assoc
  let T₁ := a₀.delayAux
  let v₁ := resourceVarsOf a₁
  obtain ⟨hσ, hbmax, _, hpsmax, _, hfsmax, hg, hd, _, _, _, _, _, _, _, hωb, hϖ₁, hϖ₂,
    hωt, hωe⟩ := witnessParams_valid
  have hy_pos : 0 < y := serviceCostRatio_pos witnessParams_valid witness_dashfInit_feasible
  have ha₀_1 := witness_dashfInit_feasible.1
  have ha₀_p1 : IsFeasibleP1 witnessParams a₀ := by
    rw [isFeasibleP1_iff]
    refine ⟨fun n m ↦ (binary_iff_mul_sub_one_eq_zero _).mp (ha₀_1.1 n m), ha₀_1.2.1,
      fun n ↦ (ha₀_1.2.2.1 n).2, fun n ↦ (ha₀_1.2.2.1 n).1, ?_, ?_, ?_,
      ha₀_1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · intro m; simpa only [mul_comm (a₀.bandwidth _ m)] using ha₀_1.2.2.2.1 m
    · intro m; simpa only [mul_comm (a₀.serverPower _ m)] using ha₀_1.2.2.2.2.2.1 m
    · intro m; simpa only [mul_comm (a₀.serverFreq _ m)] using ha₀_1.2.2.2.2.2.2.2.1 m
  have h2 : IsFeasibleP2 witnessParams a₀ Q₁ T₁ :=
    (theorem1_qcqp_reformulation witnessParams 0 a₀).2.mp ha₀_p1
  have hobj1 : qcqpObjValue witnessParams y a₀ Q₁ T₁ ≤
      qcqpObjValue witnessParams y a₀ (packAo1Vec a₀.offload a₀.assoc)
        (totalDelay witnessParams a₀) := by
    have hT₁ : T₁ = totalDelay witnessParams a₀ := dashfInitAlloc_delayAux witnessParams
    rw [hT₁]
  have hv₁ : v₁ ∈ IsFeasibleAoPart2 witnessParams (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁) := by
    have hmem := mem_isFeasibleAoPart2_of_isFeasiblePositiveRates witnessAllocStrict_feasible
    rw [witnessAllocStrict_assoc, witnessAllocStrict_offload] at hmem
    simpa only [Q₁, unpackAo1Assoc_packAo1Vec, unpackAo1Offload_packAo1Vec] using hmem
  have hb_val : ∀ n m, a₀.bandwidth n m = 5 * 10 ^ 6 := by
    intro n m; rw [dashfInitAlloc_bandwidth]; dsimp [witnessParams]; norm_num
  have hb_twice : ∀ n m, a₁.bandwidth n m = 2 * a₀.bandwidth n m := by
    intro n m; rw [witnessAllocStrict_bandwidth, hb_val]; norm_num
  have hb_lt : ∀ n m, a₀.bandwidth n m < a₁.bandwidth n m := by
    intro n m; rw [hb_val, witnessAllocStrict_bandwidth]; norm_num
  have hr_up_lt : ∀ n m, uplinkRate witnessParams a₀ n m < uplinkRate witnessParams a₁ n m := by
    intro n m
    have hc : 0 < witnessParams.channelGain n m / witnessParams.noiseDensity :=
      div_pos (hg n m) hσ
    have hlt := logb_rate_lt_double_bw hc (witness_dashfInit_feasible.2.1 n m)
      (witness_dashfInit_feasible.2.2.1 n)
    have heq0 : witnessParams.channelGain n m * a₀.userPower n /
        (witnessParams.noiseDensity * a₀.bandwidth n m) =
        (witnessParams.channelGain n m / witnessParams.noiseDensity) * a₀.userPower n /
          a₀.bandwidth n m := by ring
    have heq1 : witnessParams.channelGain n m * a₁.userPower n /
        (witnessParams.noiseDensity * a₁.bandwidth n m) =
        (witnessParams.channelGain n m / witnessParams.noiseDensity) * a₀.userPower n /
          (2 * a₀.bandwidth n m) := by
      rw [witnessAllocStrict_userPower, hb_twice n m]; ring
    rw [uplinkRate_apply, uplinkRate_apply, heq0, heq1, hb_twice n m]
    exact hlt
  have hr_dn_lt :
      ∀ n m, downlinkRate witnessParams a₀ n m < downlinkRate witnessParams a₁ n m := by
    intro n m
    have hc : 0 < witnessParams.channelGain n m / witnessParams.noiseDensity :=
      div_pos (hg n m) hσ
    have hlt := logb_rate_lt_double_bw hc (witness_dashfInit_feasible.2.1 n m)
      (witness_dashfInit_feasible.2.2.2.1 n m)
    have heq0 : witnessParams.channelGain n m * a₀.serverPower n m /
        (witnessParams.noiseDensity * a₀.bandwidth n m) =
        (witnessParams.channelGain n m / witnessParams.noiseDensity) * a₀.serverPower n m /
          a₀.bandwidth n m := by ring
    have heq1 : witnessParams.channelGain n m * a₁.serverPower n m /
        (witnessParams.noiseDensity * a₁.bandwidth n m) =
        (witnessParams.channelGain n m / witnessParams.noiseDensity) * a₀.serverPower n m /
          (2 * a₀.bandwidth n m) := by
      rw [witnessAllocStrict_serverPower, hb_twice n m]; ring
    rw [downlinkRate_apply, downlinkRate_apply, heq0, heq1, hb_twice n m]
    exact hlt
  have hscore_lt :
      ∀ n m, serviceScore witnessParams a₀ n m < serviceScore witnessParams a₁ n m := by
    intro n m
    have hps0 := witness_dashfInit_feasible.2.2.2.1 n m
    have hfs0 := witness_dashfInit_feasible.2.2.2.2.2 n m
    have hbw0 := witness_dashfInit_feasible.2.1 n m
    have hps_m := hpsmax m
    have hfs_m := hfsmax m
    have harg_pos : 0 < 1 + witnessParams.scoreNorm *
        (a₀.serverPower n m / witnessParams.serverMaxPower m +
          a₀.serverFreq n m / witnessParams.serverMaxFreq m +
          a₀.bandwidth n m / witnessParams.maxBandwidth) := by positivity
    have harg_lt :
        1 + witnessParams.scoreNorm *
          (a₀.serverPower n m / witnessParams.serverMaxPower m +
            a₀.serverFreq n m / witnessParams.serverMaxFreq m +
            a₀.bandwidth n m / witnessParams.maxBandwidth) <
        1 + witnessParams.scoreNorm *
          (a₁.serverPower n m / witnessParams.serverMaxPower m +
            a₁.serverFreq n m / witnessParams.serverMaxFreq m +
            a₁.bandwidth n m / witnessParams.maxBandwidth) := by
      rw [witnessAllocStrict_serverPower, witnessAllocStrict_serverFreq]
      have hb_div := div_lt_div_of_pos_right (hb_lt n m) hbmax
      nlinarith
    rw [serviceScore_apply, serviceScore_apply]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log harg_pos harg_lt) hϖ₁
  have hscore_sum_lt :
      (∑ n : Fin 2, ∑ m : Fin 2, a₀.assoc n m * serviceScore witnessParams a₀ n m) <
      (∑ n : Fin 2, ∑ m : Fin 2, a₁.assoc n m * serviceScore witnessParams a₁ n m) := by
    have hle : ∀ n m, a₀.assoc n m * serviceScore witnessParams a₀ n m ≤
        a₁.assoc n m * serviceScore witnessParams a₁ n m := by
      intro n m
      rw [witnessAllocStrict_assoc]
      have hxnn : 0 ≤ a₀.assoc n m := by rcases ha₀_1.1 n m with h0 | h1 <;> linarith
      exact mul_le_mul_of_nonneg_left (le_of_lt (hscore_lt n m)) hxnn
    have h00 : a₀.assoc 0 0 * serviceScore witnessParams a₀ 0 0 <
        a₁.assoc 0 0 * serviceScore witnessParams a₁ 0 0 := by
      have hx00 : a₀.assoc 0 0 = 1 := by simp [a₀, dashfInitAlloc_assoc, dashfInitAssoc_apply]
      rw [witnessAllocStrict_assoc, hx00, one_mul, one_mul]
      exact hscore_lt 0 0
    have hrow0 := Finset.sum_lt_sum (fun m _ ↦ hle 0 m) ⟨0, Finset.mem_univ 0, h00⟩
    exact Finset.sum_lt_sum (fun n _ ↦ Finset.sum_le_sum fun m _ ↦ hle n m)
      ⟨0, Finset.mem_univ 0, hrow0⟩
  have hdel_le : a₁.delayAux ≤ a₀.delayAux := by
    rw [witnessAllocStrict_delayAux, dashfInitAlloc_delayAux, totalDelay_le_iff]
    intro n m
    have hpair : pairDelay witnessParams a₁ n m ≤ pairDelay witnessParams a₀ n m := by
      have hφ0 := (ha₀_1.2.2.1 n).1
      have hφ1 : 0 ≤ 1 - a₀.offload n := by linarith [(ha₀_1.2.2.1 n).2]
      have hxnn : 0 ≤ a₀.assoc n m := by rcases ha₀_1.1 n m with h0 | h1 <;> linarith
      have hd_n := hd n
      have hr_up0 := uplinkRate_pos (hg n m) hσ (witness_dashfInit_feasible.2.1 n m)
        (witness_dashfInit_feasible.2.2.1 n)
      have hr_dn0 := downlinkRate_pos (hg n m) hσ (witness_dashfInit_feasible.2.1 n m)
        (witness_dashfInit_feasible.2.2.2.1 n m)
      have hT1 : timeT1 witnessParams a₁ n = timeT1 witnessParams a₀ n := rfl
      have hT3 : timeT3 witnessParams a₁ n m = timeT3 witnessParams a₀ n m := rfl
      have hT2 : timeT2 witnessParams a₁ n m ≤ timeT2 witnessParams a₀ n m := by
        rw [timeT2_apply, timeT2_apply, witnessAllocStrict_assoc, witnessAllocStrict_offload]
        exact div_le_div_of_nonneg_left (by positivity) hr_up0 (le_of_lt (hr_up_lt n m))
      have hT4 : timeT4 witnessParams a₁ n m ≤ timeT4 witnessParams a₀ n m := by
        rw [timeT4_apply, timeT4_apply, witnessAllocStrict_assoc, witnessAllocStrict_offload]
        exact div_le_div_of_nonneg_left (by positivity) hr_dn0 (le_of_lt (hr_dn_lt n m))
      simp only [pairDelay_apply, serverTime_apply, userTime_apply]
      linarith
    exact le_trans hpair (pairDelay_le_totalDelay witnessParams a₀ n m)
  have he1_eq : (∑ n : Fin 2, energyT1 witnessParams a₁ n) =
      (∑ n : Fin 2, energyT1 witnessParams a₀ n) := rfl
  have he3_eq : (∑ n : Fin 2, ∑ m : Fin 2, energyT3 witnessParams a₁ n m) =
      (∑ n : Fin 2, ∑ m : Fin 2, energyT3 witnessParams a₀ n m) := rfl
  have hqsum_le :
      (∑ n : Fin 2, ∑ m : Fin 2,
        ((if a₁.assoc n m * a₁.offload n = 0 then 0
          else Optimization.quadraticTransformTerm (fpNumerator1 witnessParams a₁ n m)
            (uplinkRate witnessParams a₁ n m) (fpOptWeight1 witnessParams a₀ n m)) +
         (if a₁.assoc n m * (1 - a₁.offload n) = 0 then 0
          else Optimization.quadraticTransformTerm (fpNumerator2 witnessParams a₁ n m)
            (downlinkRate witnessParams a₁ n m) (fpOptWeight2 witnessParams a₀ n m)))) ≤
      (∑ n : Fin 2, ∑ m : Fin 2,
        ((if a₀.assoc n m * a₀.offload n = 0 then 0
          else Optimization.quadraticTransformTerm (fpNumerator1 witnessParams a₀ n m)
            (uplinkRate witnessParams a₀ n m) (fpOptWeight1 witnessParams a₀ n m)) +
         (if a₀.assoc n m * (1 - a₀.offload n) = 0 then 0
          else Optimization.quadraticTransformTerm (fpNumerator2 witnessParams a₀ n m)
            (downlinkRate witnessParams a₀ n m) (fpOptWeight2 witnessParams a₀ n m)))) := by
    refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun m _ ↦ add_le_add ?_ ?_
    · rw [witnessAllocStrict_assoc, witnessAllocStrict_offload]
      split_ifs with hact
      · exact le_rfl
      · have hnum_eq : fpNumerator1 witnessParams a₁ n m = fpNumerator1 witnessParams a₀ n m := by
          rw [fpNumerator1_apply, fpNumerator1_apply]; rfl
        have hnum_pos : 0 < fpNumerator1 witnessParams a₀ n m := by
          have hx_nn : 0 ≤ a₀.assoc n m := by rcases ha₀_1.1 n m with h0 | h1 <;> linarith
          have hprod : 0 < a₀.assoc n m * a₀.offload n :=
            lt_of_le_of_ne (mul_nonneg hx_nn (ha₀_1.2.2.1 n).1) (Ne.symm hact)
          have hpu0 := witness_dashfInit_feasible.2.2.1 n
          have hd0 := hd n
          rw [fpNumerator1_apply]
          rw [show a₀.userPower n * a₀.assoc n m * a₀.offload n *
            witnessParams.adapterSize n * witnessParams.bitWidth =
            a₀.userPower n * (a₀.assoc n m * a₀.offload n) *
              witnessParams.adapterSize n * witnessParams.bitWidth by ring]
          positivity
        have hr0_pos : 0 < uplinkRate witnessParams a₀ n m :=
          uplinkRate_pos (hg n m) hσ (witness_dashfInit_feasible.2.1 n m)
            (witness_dashfInit_feasible.2.2.1 n)
        have hr1_pos : 0 < uplinkRate witnessParams a₁ n m := lt_trans hr0_pos (hr_up_lt n m)
        have hz_pos : 0 < fpOptWeight1 witnessParams a₀ n m := fpOptWeight1_pos hnum_pos hr0_pos
        have hanti := Optimization.antitoneOn_inv_sq_mul hz_pos hr0_pos hr1_pos
          (le_of_lt (hr_up_lt n m))
        simp only [Optimization.quadraticTransformTerm_apply, hnum_eq]
        linarith
    · rw [witnessAllocStrict_assoc, witnessAllocStrict_offload]
      split_ifs with hact
      · exact le_rfl
      · have hnum_eq : fpNumerator2 witnessParams a₁ n m = fpNumerator2 witnessParams a₀ n m := by
          rw [fpNumerator2_apply, fpNumerator2_apply]; rfl
        have hnum_pos : 0 < fpNumerator2 witnessParams a₀ n m := by
          have hx_nn : 0 ≤ a₀.assoc n m := by rcases ha₀_1.1 n m with h0 | h1 <;> linarith
          have hφ1_nn : 0 ≤ 1 - a₀.offload n := by linarith [(ha₀_1.2.2.1 n).2]
          have hprod : 0 < a₀.assoc n m * (1 - a₀.offload n) :=
            lt_of_le_of_ne (mul_nonneg hx_nn hφ1_nn) (Ne.symm hact)
          have hps0 := witness_dashfInit_feasible.2.2.2.1 n m
          have hd0 := hd n
          rw [fpNumerator2_apply]
          rw [show a₀.serverPower n m * a₀.assoc n m * (1 - a₀.offload n) *
            witnessParams.adapterSize n * witnessParams.bitWidth =
            a₀.serverPower n m * (a₀.assoc n m * (1 - a₀.offload n)) *
              witnessParams.adapterSize n * witnessParams.bitWidth by ring]
          positivity
        have hr0_pos : 0 < downlinkRate witnessParams a₀ n m :=
          downlinkRate_pos (hg n m) hσ (witness_dashfInit_feasible.2.1 n m)
            (witness_dashfInit_feasible.2.2.2.1 n m)
        have hr1_pos : 0 < downlinkRate witnessParams a₁ n m := lt_trans hr0_pos (hr_dn_lt n m)
        have hz_pos : 0 < fpOptWeight2 witnessParams a₀ n m := fpOptWeight2_pos hnum_pos hr0_pos
        have hanti := Optimization.antitoneOn_inv_sq_mul hz_pos hr0_pos hr1_pos
          (le_of_lt (hr_dn_lt n m))
        simp only [Optimization.quadraticTransformTerm_apply, hnum_eq]
        linarith
  have hlt_surr :
      aoPart2ActiveSurrogateObj witnessParams y
          (fpOptWeight1 witnessParams a₀) (fpOptWeight2 witnessParams a₀) a₀ <
        aoPart2ActiveSurrogateObj witnessParams y
          (fpOptWeight1 witnessParams a₀) (fpOptWeight2 witnessParams a₀) a₁ := by
    rw [aoPart2ActiveSurrogateObj_apply, aoPart2ActiveSurrogateObj_apply,
      aoPart2ConcavePart_apply, aoPart2ConcavePart_apply, he1_eq, he3_eq]
    have hyt : 0 ≤ y * witnessParams.delayWeight := by positivity
    have hye : 0 ≤ y * witnessParams.energyWeight := by positivity
    nlinarith
  have ha_mid_raw_eq :
      withAo1Vars a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁ = a₀ := by
    refine Allocation.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [withAo1Vars_assoc, unpackAo1Assoc_packAo1Vec]
    · rw [withAo1Vars_offload, unpackAo1Offload_packAo1Vec]
    · rw [withAo1Vars_bandwidth]
    · rw [withAo1Vars_userPower]
    · rw [withAo1Vars_serverPower]
    · rw [withAo1Vars_userFreq]
    · rw [withAo1Vars_serverFreq]
    · rw [withAo1Vars_delayAux]
  have ha_mid_eq :
      let a_mid_raw := withAo1Vars a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
      ({ a_mid_raw with delayAux := totalDelay witnessParams a_mid_raw } : Allocation 2 2) =
        a₀ := by
    dsimp only
    rw [ha_mid_raw_eq]
    exact Allocation.ext rfl rfl rfl rfl rfl rfl rfl (dashfInitAlloc_delayAux witnessParams).symm
  have ha1_eq : mkAllocation (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁) v₁ = a₁ := by
    have hassoc : unpackAo1Assoc Q₁ = a₁.assoc := by
      dsimp only [Q₁, a₁, a₀]
      rw [unpackAo1Assoc_packAo1Vec, witnessAllocStrict_assoc]
    have hoff : unpackAo1Offload Q₁ = a₁.offload := by
      dsimp only [Q₁, a₁, a₀]
      rw [unpackAo1Offload_packAo1Vec, witnessAllocStrict_offload]
    dsimp only [v₁]
    rw [hassoc, hoff, mkAllocation_resourceVarsOf]
  have ha1_tight_eq :
      { mkAllocation (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁) v₁ with
        delayAux := totalDelay witnessParams
          (mkAllocation (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁) v₁) } = a₁ := by
    rw [ha1_eq]
    exact Allocation.ext rfl rfl rfl rfl rfl rfl rfl witnessAllocStrict_delayAux.symm
  have hobj2 :
      let a_mid_raw := withAo1Vars a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
      let a_mid := { a_mid_raw with delayAux := totalDelay witnessParams a_mid_raw }
      aoPart2ActiveSurrogateObj witnessParams y (fpOptWeight1 witnessParams a_mid)
          (fpOptWeight2 witnessParams a_mid) a_mid ≤
        aoPart2ActiveSurrogateObj witnessParams y (fpOptWeight1 witnessParams a_mid)
          (fpOptWeight2 witnessParams a_mid)
          (mkAllocation (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁) v₁) := by
    dsimp only
    rw [ha_mid_eq, ha1_eq]
    exact le_of_lt hlt_surr
  have hstrict :
      let a_mid_raw := withAo1Vars a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
      let a_mid := { a_mid_raw with delayAux := totalDelay witnessParams a_mid_raw }
      qcqpObjValue witnessParams y a₀ Q₁ T₁ <
          qcqpObjValue witnessParams y a₀ (packAo1Vec a₀.offload a₀.assoc)
            (totalDelay witnessParams a₀) ∨
        aoPart2ActiveSurrogateObj witnessParams y (fpOptWeight1 witnessParams a_mid)
            (fpOptWeight2 witnessParams a_mid) a_mid <
          aoPart2ActiveSurrogateObj witnessParams y (fpOptWeight1 witnessParams a_mid)
            (fpOptWeight2 witnessParams a_mid)
            (mkAllocation (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁) v₁) := by
    right
    rw [ha_mid_eq, ha1_eq]
    exact hlt_surr
  simpa only [ha1_tight_eq] using
    dashf_full_ao_scr_strict_step witnessParams_valid witness_dashfInit_feasible h2 hobj1 hv₁
      hobj2 hstrict

/-- Joint non-vacuity of the Dinkelbach global optimality characterization
`isMaxOn_scr_iff_dinkelbachObjective_eq_zero` on `{ a | IsFeasiblePositiveRates witnessParams a }`
at `witnessAlloc`. -/
theorem witness_isMaxOn_scr_iff :
    IsMaxOn (serviceCostRatio witnessParams)
      { a : Allocation 2 2 | IsFeasiblePositiveRates witnessParams a } witnessAlloc ↔
      (∀ a ∈ { a : Allocation 2 2 | IsFeasiblePositiveRates witnessParams a },
        dinkelbachObjective witnessParams (serviceCostRatio witnessParams witnessAlloc)
          { a with delayAux := totalDelay witnessParams a } ≤ 0) ∧
      dinkelbachObjective witnessParams (serviceCostRatio witnessParams witnessAlloc)
        witnessAlloc = 0 :=
  isMaxOn_scr_iff_dinkelbachObjective_eq_zero witnessParams_valid (fun _ ha ↦ ha)
    witness_feasible rfl

/-- Joint non-vacuity of Hungarian-to-QCQP feasibility `exists_hungarian_feasibleP2` on
`(witnessParams, witnessAlloc)` for arbitrary user-server assignment weights `w`. -/
theorem witness_exists_hungarian_feasibleP2 (w : Fin 2 → Fin 2 → ℝ) :
    ∃ xSharp : Fin 2 → Fin 2 → ℝ,
      Optimization.IsFullAssignment xSharp ∧
      IsFeasibleP1 witnessParams
        (withAo1Vars witnessAlloc witnessAlloc.offload xSharp
          (totalDelay witnessParams (withAo1Vars witnessAlloc witnessAlloc.offload xSharp 0))) ∧
      IsFeasibleP2 witnessParams witnessAlloc (packAo1Vec witnessAlloc.offload xSharp)
        (totalDelay witnessParams (withAo1Vars witnessAlloc witnessAlloc.offload xSharp 0)) ∧
      ∀ ρ : Fin 2 → Fin 2 → ℝ, Optimization.IsFullAssignment ρ →
        ∑ n, ∑ m, ρ n m * w n m ≤ ∑ n, ∑ m, xSharp n m * w n m :=
  exists_hungarian_feasibleP2 (le_refl 2) w witness_feasible.1.2.2.1
    (le_of_lt witnessParams_valid.2.1)
    (fun m ↦ le_of_lt (witnessParams_valid.2.2.2.1 m))
    (fun m ↦ le_of_lt (witnessParams_valid.2.2.2.2.2.1 m))
    (fun _ _ ↦ by dsimp [witnessParams, witnessAlloc]; norm_num)
    (fun _ _ ↦ by dsimp [witnessParams, witnessAlloc]; norm_num)
    (fun _ _ ↦ by dsimp [witnessParams, witnessAlloc]; norm_num)

/-! ### Concrete Counterexamples for Source Discrepancies #1–#3 (Standard Lean Axioms) -/

/-- **Discrepancy #1 counterexample** (`main.tex` line 223 vs. lines 281 and 328): on the valid
`N = 2, M = 2` feasible instance `(witnessParams, witnessAlloc)`, `totalEnergyAssigned` is
strictly less than `totalEnergyLiteral`. -/
theorem witness_totalEnergyAssigned_lt_totalEnergyLiteral :
    totalEnergyAssigned witnessParams witnessAlloc <
      totalEnergyLiteral witnessParams witnessAlloc := by
  have hdiff := totalEnergyLiteral_sub_totalEnergyAssigned witnessParams witnessAlloc
    witness_feasible.1.2.1
  have he1 : 0 < ∑ n : Fin 2, energyT1 witnessParams witnessAlloc n := by
    rw [Fin.sum_univ_two]
    have h0 : 0 < energyT1 witnessParams witnessAlloc 0 := by
      rw [energyT1_apply]; dsimp [witnessParams, witnessAlloc]; positivity
    have h1 : 0 < energyT1 witnessParams witnessAlloc 1 := by
      rw [energyT1_apply]; dsimp [witnessParams, witnessAlloc]; positivity
    linarith
  have h2 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [h2, one_mul] at hdiff
  linarith

/-- **Discrepancy #2 counterexample** (`main.tex` lines 336–346, eq. (`\ref{fp_trans_prob}`) /
Problem (`\ref{prob9}`)): on the valid `N = 2, M = 2` feasible instance
`(witnessParams, witnessAlloc)` at `y = serviceCostRatio witnessParams witnessAlloc > 0`, the
literal quadratic-transform surrogate `aoPart2SurrogateObj` is strictly below `aoPart2Objective`
for every choice of positive auxiliary weights `z1, z2`. -/
theorem witness_aoPart2SurrogateObj_lt_aoPart2Objective
    {z1 z2 : Fin 2 → Fin 2 → ℝ} (hz1 : ∀ n m, 0 < z1 n m) (hz2 : ∀ n m, 0 < z2 n m) :
    aoPart2SurrogateObj witnessParams (serviceCostRatio witnessParams witnessAlloc) z1 z2
        witnessAlloc <
      aoPart2Objective witnessParams (serviceCostRatio witnessParams witnessAlloc) witnessAlloc :=
  aoPart2SurrogateObj_lt_aoPart2Objective_of_two_servers (le_refl 2) witnessParams_valid
    witness_serviceCostRatio_pos witness_feasible hz1 hz2

/-- **Discrepancy #3 counterexample** (`main.tex` lines 353 and 363, Algorithm 1): on the valid
`N = 2, M = 2` feasible instance `(witnessParams, witnessAlloc)`, the literal sum-of-ratios
`algorithm1LiteralY` strictly exceeds the true global `serviceCostRatio`. -/
theorem witness_serviceCostRatio_lt_algorithm1LiteralY :
    serviceCostRatio witnessParams witnessAlloc <
      algorithm1LiteralY witnessParams witnessAlloc :=
  serviceCostRatio_lt_algorithm1LiteralY (le_refl 2) witnessParams_valid witness_feasible rfl

/-- **Discrepancy #3 Dinkelbach zero-crossing failure**: evaluating `dinkelbachObjective` at
Algorithm 1's literal `algorithm1LiteralY` on `(witnessParams, witnessAlloc)` is strictly
negative. -/
theorem witness_dinkelbachObjective_algorithm1LiteralY_neg :
    dinkelbachObjective witnessParams (algorithm1LiteralY witnessParams witnessAlloc) witnessAlloc <
      0 :=
  dinkelbachObjective_algorithm1LiteralY_neg (le_refl 2) witnessParams_valid witness_feasible rfl

end Papers.arxiv_2310_17872
