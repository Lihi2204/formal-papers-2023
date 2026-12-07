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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2310_17872.SystemModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AO Part 1: Bilinear Reformulation, QCQP Form (Theorem 1), and Fixed-Association LP Convexity

This module formalizes the bilinear mixed-integer reformulation (Problems (4)–(6)), the standard
QCQP reformulation (Problem `\mathcal{P}_2`, Theorem 1), and fixed-association LP convexity in
`(φ, T)` from Section III-A of `arXiv:2310.17872v3` (Qian and Zhao,
2023). All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_17872.binary_iff_mul_sub_one_eq_zero`,
  `Papers.arxiv_2310_17872.aoPart1CoeffA`, `Papers.arxiv_2310_17872.aoPart1CoeffB`,
  `Papers.arxiv_2310_17872.aoPart1CoeffG`, `Papers.arxiv_2310_17872.problemP1Objective`,
  `Papers.arxiv_2310_17872.problemP1Objective_eq_neg_dinkelbachObjective`,
  `Papers.arxiv_2310_17872.IsFeasibleP1`, `Papers.arxiv_2310_17872.withAo1Vars`,
  `Papers.arxiv_2310_17872.isFeasibleProb1_withAo1Vars_iff_isFeasibleP1`.
- `Papers.arxiv_2310_17872.Ao1Idx`, `Papers.arxiv_2310_17872.packAo1Vec`,
  `Papers.arxiv_2310_17872.unpackAo1Offload`, `Papers.arxiv_2310_17872.unpackAo1Assoc`,
  `Papers.arxiv_2310_17872.ao1VecEquiv`, `Papers.arxiv_2310_17872.selOffloadMat`,
  `Papers.arxiv_2310_17872.selAssocMat`, `Papers.arxiv_2310_17872.rowSumMat`,
  `Papers.arxiv_2310_17872.serverColVec`, `Papers.arxiv_2310_17872.qcqpObjMatP0`,
  `Papers.arxiv_2310_17872.qcqpObjVecW0`, `Papers.arxiv_2310_17872.qcqpObjVecW1`,
  `Papers.arxiv_2310_17872.qcqpObjValue`, `Papers.arxiv_2310_17872.qcqpDelayMatT1`,
  `Papers.arxiv_2310_17872.qcqpDelayVecT2`, `Papers.arxiv_2310_17872.qcqpDelayVecT3`,
  `Papers.arxiv_2310_17872.qcqpObjMatP0_isSymm`,
  `Papers.arxiv_2310_17872.qcqpDelayMatT1_isSymm`,
  `Papers.arxiv_2310_17872.qcqpDelayExpr_eq_pairDelay`,
  `Papers.arxiv_2310_17872.IsFeasibleP2`, `Papers.arxiv_2310_17872.isFeasibleP2_diag_iff`,
  `Papers.arxiv_2310_17872.theorem1_qcqp_reformulation`,
  `Papers.arxiv_2310_17872.theorem1_qcqp_bijection`.
- `Papers.arxiv_2310_17872.convexOn_problemP1Objective_fixedAssoc`,
  `Papers.arxiv_2310_17872.convex_isFeasibleP1_fixedAssoc`,
  `Papers.arxiv_2310_17872.convexOn_qcqpObjValue_fixedAssoc`,
  `Papers.arxiv_2310_17872.convex_isFeasibleP2_fixedAssoc`.

## Source correspondence

- Section III-A, Problems,,, Theorem 1 (`\label{prob6}`, constraints
  `\ref{x_constr1_qcqp}`–`\ref{T_constr_qcqp}`), and fixed-association substitution for `φ`
  (`main.tex` lines 262–300, 323 of `arXiv:2310.17872v3`).
-/

public section

namespace Papers.arxiv_2310_17872

open scoped Matrix

variable {N M : ℕ}

/-! ### Bilinear Mixed-Integer Reformulation (Problems (4)–(6)) -/

/-- Binary constraint equivalence `x ∈ {0, 1} ↔ x (x - 1) = 0`. -/
theorem binary_iff_mul_sub_one_eq_zero (x : ℝ) :
    (x = 0 ∨ x = 1) ↔ x * (x - 1) = 0 := by
  constructor
  · rintro (rfl | rfl) <;> ring
  · intro h
    rcases mul_eq_zero.mp h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)

/-- Coefficient `A_n = y ω_e (e_n κ_n d_n t_n F_n^2)` in the bilinear subproblem objective. -/
noncomputable def aoPart1CoeffA (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (n : Fin N) : ℝ :=
  y * P.energyWeight * (P.userEpochs n * P.userCap n * P.adapterSize n * P.flopsPerParam n *
    a.userFreq n ^ 2)

lemma aoPart1CoeffA_def (P : SystemParams N M) (y : ℝ) (a : Allocation N M) :
    aoPart1CoeffA P y a = fun n ↦ y * P.energyWeight * (P.userEpochs n * P.userCap n *
      P.adapterSize n * P.flopsPerParam n * a.userFreq n ^ 2) := by rfl

@[simp] lemma aoPart1CoeffA_apply (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (n : Fin N) :
    aoPart1CoeffA P y a n = y * P.energyWeight * (P.userEpochs n * P.userCap n *
      P.adapterSize n * P.flopsPerParam n * a.userFreq n ^ 2) := by rfl

/-- Coefficient `B_{n,m} = y ω_e (p_{n,m} d_n ω_b / r_{m,n} + e_m κ_m d_n t_n F_{n,m}^2) - v_{n,m}`
in the bilinear subproblem objective. -/
noncomputable def aoPart1CoeffB (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  y * P.energyWeight * (a.serverPower n m * P.adapterSize n * P.bitWidth / downlinkRate P a n m +
    P.serverEpochs m * P.serverCap m * P.adapterSize n * P.flopsPerParam n *
      a.serverFreq n m ^ 2) - serviceScore P a n m

lemma aoPart1CoeffB_def (P : SystemParams N M) (y : ℝ) (a : Allocation N M) :
    aoPart1CoeffB P y a = fun n m ↦ y * P.energyWeight *
      (a.serverPower n m * P.adapterSize n * P.bitWidth / downlinkRate P a n m +
        P.serverEpochs m * P.serverCap m * P.adapterSize n * P.flopsPerParam n *
          a.serverFreq n m ^ 2) - serviceScore P a n m := by rfl

@[simp] lemma aoPart1CoeffB_apply (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    aoPart1CoeffB P y a n m = y * P.energyWeight *
      (a.serverPower n m * P.adapterSize n * P.bitWidth / downlinkRate P a n m +
        P.serverEpochs m * P.serverCap m * P.adapterSize n * P.flopsPerParam n *
          a.serverFreq n m ^ 2) - serviceScore P a n m := by rfl

/-- Coefficient
`G_{n,m} = y ω_e (p_n d_n ω_b / r_{n,m} - p_{n,m} d_n ω_b / r_{m,n} - e_m κ_m d_n t_n F_{n,m}^2)`
in the bilinear subproblem objective. -/
noncomputable def aoPart1CoeffG (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  y * P.energyWeight * (a.userPower n * P.adapterSize n * P.bitWidth / uplinkRate P a n m -
    a.serverPower n m * P.adapterSize n * P.bitWidth / downlinkRate P a n m -
    P.serverEpochs m * P.serverCap m * P.adapterSize n * P.flopsPerParam n *
      a.serverFreq n m ^ 2)

lemma aoPart1CoeffG_def (P : SystemParams N M) (y : ℝ) (a : Allocation N M) :
    aoPart1CoeffG P y a = fun n m ↦ y * P.energyWeight *
      (a.userPower n * P.adapterSize n * P.bitWidth / uplinkRate P a n m -
        a.serverPower n m * P.adapterSize n * P.bitWidth / downlinkRate P a n m -
        P.serverEpochs m * P.serverCap m * P.adapterSize n * P.flopsPerParam n *
          a.serverFreq n m ^ 2) := by rfl

@[simp] lemma aoPart1CoeffG_apply (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    aoPart1CoeffG P y a n m = y * P.energyWeight *
      (a.userPower n * P.adapterSize n * P.bitWidth / uplinkRate P a n m -
        a.serverPower n m * P.adapterSize n * P.bitWidth / downlinkRate P a n m -
        P.serverEpochs m * P.serverCap m * P.adapterSize n * P.flopsPerParam n *
          a.serverFreq n m ^ 2) := by rfl

/-- Objective function of Problem `\mathcal{P}_1`:
`y ω_t T + \sum_n A_n φ_n + \sum_{n,m} (B_{n,m} x_{n,m} + G_{n,m} x_{n,m} φ_n)`. -/
noncomputable def problemP1Objective (P : SystemParams N M) (y : ℝ) (a : Allocation N M) : ℝ :=
  y * P.delayWeight * a.delayAux + ∑ n, aoPart1CoeffA P y a n * a.offload n +
    ∑ n, ∑ m, (aoPart1CoeffB P y a n m * a.assoc n m +
      aoPart1CoeffG P y a n m * a.assoc n m * a.offload n)

lemma problemP1Objective_def (P : SystemParams N M) (y : ℝ) :
    problemP1Objective P y = fun a ↦ y * P.delayWeight * a.delayAux +
      ∑ n, aoPart1CoeffA P y a n * a.offload n +
      ∑ n, ∑ m, (aoPart1CoeffB P y a n m * a.assoc n m +
        aoPart1CoeffG P y a n m * a.assoc n m * a.offload n) := by rfl

@[simp] lemma problemP1Objective_apply (P : SystemParams N M) (y : ℝ) (a : Allocation N M) :
    problemP1Objective P y a = y * P.delayWeight * a.delayAux +
      ∑ n, aoPart1CoeffA P y a n * a.offload n +
      ∑ n, ∑ m, (aoPart1CoeffB P y a n m * a.assoc n m +
        aoPart1CoeffG P y a n m * a.assoc n m * a.offload n) := by rfl

/-- Exact algebraic equivalence between minimizing `problemP1Objective` and maximizing
`dinkelbachObjective` whenever `\sum_m x_{n,m} = 1` for every user `n`. -/
theorem problemP1Objective_eq_neg_dinkelbachObjective (P : SystemParams N M) (y : ℝ)
    (a : Allocation N M) (hsum : ∀ n, ∑ m, a.assoc n m = 1) :
    problemP1Objective P y a = -dinkelbachObjective P y a := by
  simp only [problemP1Objective_apply, dinkelbachObjective_apply, userEnergyAssigned_apply,
    serverEnergy_apply, energyT1_apply, energyT2_apply, energyT3_apply, energyT4_apply,
    timeT2_apply, timeT4_apply]
  have hrow : ∀ n : Fin N,
      aoPart1CoeffA P y a n * a.offload n +
        ∑ m : Fin M, (aoPart1CoeffB P y a n m * a.assoc n m +
          aoPart1CoeffG P y a n m * a.assoc n m * a.offload n) =
      -∑ m : Fin M, (a.assoc n m * serviceScore P a n m -
        y * P.energyWeight * (a.assoc n m * (P.userEpochs n * P.userCap n * a.offload n *
          P.adapterSize n * P.flopsPerParam n * a.userFreq n ^ 2) +
          a.userPower n * (a.assoc n m * a.offload n * P.adapterSize n * P.bitWidth /
            uplinkRate P a n m) +
          (P.serverEpochs m * P.serverCap m * a.assoc n m * (1 - a.offload n) * P.adapterSize n *
            P.flopsPerParam n * a.serverFreq n m ^ 2 +
            a.serverPower n m * (a.assoc n m * (1 - a.offload n) * P.adapterSize n * P.bitWidth /
              downlinkRate P a n m)))) := by
    intro n
    have h1 : aoPart1CoeffA P y a n * a.offload n =
        ∑ m : Fin M, a.assoc n m * (aoPart1CoeffA P y a n * a.offload n) := by
      rw [← Finset.sum_mul, hsum n, one_mul]
    rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [aoPart1CoeffA_apply, aoPart1CoeffB_apply, aoPart1CoeffG_apply]
    ring
  have htot : (∑ n, aoPart1CoeffA P y a n * a.offload n) +
      ∑ n, ∑ m, (aoPart1CoeffB P y a n m * a.assoc n m +
        aoPart1CoeffG P y a n m * a.assoc n m * a.offload n) =
      -∑ n, ∑ m, (a.assoc n m * serviceScore P a n m -
        y * P.energyWeight * (a.assoc n m * (P.userEpochs n * P.userCap n * a.offload n *
          P.adapterSize n * P.flopsPerParam n * a.userFreq n ^ 2) +
          a.userPower n * (a.assoc n m * a.offload n * P.adapterSize n * P.bitWidth /
            uplinkRate P a n m) +
          (P.serverEpochs m * P.serverCap m * a.assoc n m * (1 - a.offload n) * P.adapterSize n *
            P.flopsPerParam n * a.serverFreq n m ^ 2 +
            a.serverPower n m * (a.assoc n m * (1 - a.offload n) * P.adapterSize n * P.bitWidth /
              downlinkRate P a n m)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ hrow n
  linarith

/-- Feasibility predicate of the bilinear subproblem `\mathcal{P}_1`. -/
def IsFeasibleP1 (P : SystemParams N M) (a : Allocation N M) : Prop :=
  (∀ n m, a.assoc n m * (a.assoc n m - 1) = 0) ∧
  (∀ n, ∑ m, a.assoc n m = 1) ∧
  (∀ n, a.offload n ≤ 1) ∧
  (∀ n, 0 ≤ a.offload n) ∧
  (∀ m, ∑ n, a.bandwidth n m * a.assoc n m ≤ P.maxBandwidth) ∧
  (∀ m, ∑ n, a.serverPower n m * a.assoc n m ≤ P.serverMaxPower m) ∧
  (∀ m, ∑ n, a.serverFreq n m * a.assoc n m ≤ P.serverMaxFreq m) ∧
  (∀ n m, pairDelay P a n m ≤ a.delayAux)

lemma isFeasibleP1_iff (P : SystemParams N M) (a : Allocation N M) :
    IsFeasibleP1 P a ↔
      (∀ n m, a.assoc n m * (a.assoc n m - 1) = 0) ∧
      (∀ n, ∑ m, a.assoc n m = 1) ∧
      (∀ n, a.offload n ≤ 1) ∧
      (∀ n, 0 ≤ a.offload n) ∧
      (∀ m, ∑ n, a.bandwidth n m * a.assoc n m ≤ P.maxBandwidth) ∧
      (∀ m, ∑ n, a.serverPower n m * a.assoc n m ≤ P.serverMaxPower m) ∧
      (∀ m, ∑ n, a.serverFreq n m * a.assoc n m ≤ P.serverMaxFreq m) ∧
      (∀ n m, pairDelay P a n m ≤ a.delayAux) := by rfl

/-- Update only the AO Part 1 decision variables `(φ, x, T)` of an `Allocation`, holding all
continuous resource allocations fixed. -/
def withAo1Vars (a : Allocation N M) (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ) (T : ℝ) :
    Allocation N M :=
  { a with assoc := x, offload := φ, delayAux := T }

@[simp] lemma withAo1Vars_assoc (a : Allocation N M) (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ)
    (T : ℝ) : (withAo1Vars a φ x T).assoc = x := by rfl
@[simp] lemma withAo1Vars_offload (a : Allocation N M) (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ)
    (T : ℝ) : (withAo1Vars a φ x T).offload = φ := by rfl
@[simp] lemma withAo1Vars_delayAux (a : Allocation N M) (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ)
    (T : ℝ) : (withAo1Vars a φ x T).delayAux = T := by rfl
@[simp] lemma withAo1Vars_bandwidth (a : Allocation N M) (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ)
    (T : ℝ) : (withAo1Vars a φ x T).bandwidth = a.bandwidth := by rfl
@[simp] lemma withAo1Vars_userPower (a : Allocation N M) (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ)
    (T : ℝ) : (withAo1Vars a φ x T).userPower = a.userPower := by rfl
@[simp] lemma withAo1Vars_serverPower (a : Allocation N M) (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ)
    (T : ℝ) : (withAo1Vars a φ x T).serverPower = a.serverPower := by rfl
@[simp] lemma withAo1Vars_userFreq (a : Allocation N M) (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ)
    (T : ℝ) : (withAo1Vars a φ x T).userFreq = a.userFreq := by rfl
@[simp] lemma withAo1Vars_serverFreq (a : Allocation N M) (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ)
    (T : ℝ) : (withAo1Vars a φ x T).serverFreq = a.serverFreq := by rfl
@[simp] lemma withAo1Vars_self (a : Allocation N M) :
    withAo1Vars a a.offload a.assoc a.delayAux = a := by rfl
lemma uplinkRate_withAo1Vars (P : SystemParams N M) (a : Allocation N M) (φ : Fin N → ℝ)
    (x : Fin N → Fin M → ℝ) (T : ℝ) (n : Fin N) (m : Fin M) :
    uplinkRate P (withAo1Vars a φ x T) n m = uplinkRate P a n m := by rfl
lemma downlinkRate_withAo1Vars (P : SystemParams N M) (a : Allocation N M) (φ : Fin N → ℝ)
    (x : Fin N → Fin M → ℝ) (T : ℝ) (n : Fin N) (m : Fin M) :
    downlinkRate P (withAo1Vars a φ x T) n m = downlinkRate P a n m := by rfl
lemma aoPart1CoeffA_withAo1Vars (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ) (T : ℝ) (n : Fin N) :
    aoPart1CoeffA P y (withAo1Vars a φ x T) n = aoPart1CoeffA P y a n := by rfl
lemma aoPart1CoeffB_withAo1Vars (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ) (T : ℝ) (n : Fin N) (m : Fin M) :
    aoPart1CoeffB P y (withAo1Vars a φ x T) n m = aoPart1CoeffB P y a n m := by rfl
lemma aoPart1CoeffG_withAo1Vars (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ) (T : ℝ) (n : Fin N) (m : Fin M) :
    aoPart1CoeffG P y (withAo1Vars a φ x T) n m = aoPart1CoeffG P y a n m := by rfl

/-- For fixed continuous resources `a` satisfying the box and user-resource bounds,
feasibility of `(φ, x, T)` for the original mixed-integer problem (`IsFeasibleProb1`) is
equivalent to feasibility for the bilinear reformulation `\mathcal{P}_1` (`IsFeasibleP1`). -/
theorem isFeasibleProb1_withAo1Vars_iff_isFeasibleP1 (P : SystemParams N M) (a : Allocation N M)
    (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ) (T : ℝ)
    (hpumax : ∀ n, a.userPower n ≤ P.userMaxPower n)
    (hfumax : ∀ n, a.userFreq n ≤ P.userMaxFreq n)
    (hbw0 : ∀ n m, 0 ≤ a.bandwidth n m)
    (hpu0 : ∀ n, 0 ≤ a.userPower n)
    (hps0 : ∀ n m, 0 ≤ a.serverPower n m)
    (hfu0 : ∀ n, 0 ≤ a.userFreq n)
    (hfs0 : ∀ n m, 0 ≤ a.serverFreq n m) :
    IsFeasibleProb1 P (withAo1Vars a φ x T) ↔ IsFeasibleP1 P (withAo1Vars a φ x T) := by
  simp only [isFeasibleProb1_iff, isFeasibleP1_iff, withAo1Vars_assoc, withAo1Vars_offload,
    withAo1Vars_delayAux, withAo1Vars_bandwidth, withAo1Vars_userPower, withAo1Vars_serverPower,
    withAo1Vars_userFreq, withAo1Vars_serverFreq]
  constructor
  · rintro ⟨hbin, hrow, hφ, hbw, _, hps, _, hfs, _, _, _, _, _, hdel⟩
    refine ⟨fun n m ↦ (binary_iff_mul_sub_one_eq_zero _).mp (hbin n m), hrow,
      fun n ↦ (hφ n).2, fun n ↦ (hφ n).1, ?_, ?_, ?_, hdel⟩
    · intro m; simpa only [mul_comm (a.bandwidth _ m)] using hbw m
    · intro m; simpa only [mul_comm (a.serverPower _ m)] using hps m
    · intro m; simpa only [mul_comm (a.serverFreq _ m)] using hfs m
  · rintro ⟨hbin, hrow, hφle, hφge, hbw, hps, hfs, hdel⟩
    refine ⟨fun n m ↦ (binary_iff_mul_sub_one_eq_zero _).mpr (hbin n m), hrow,
      fun n ↦ ⟨hφge n, hφle n⟩, ?_, hpumax, ?_, hfumax, ?_, hbw0, hpu0, hps0, hfu0, hfs0, hdel⟩
    · intro m; simpa only [mul_comm (x _ m)] using hbw m
    · intro m; simpa only [mul_comm (x _ m)] using hps m
    · intro m; simpa only [mul_comm (x _ m)] using hfs m

/-! ### Standard QCQP Form (Problem `\mathcal{P}_2`, Theorem 1) -/

/-- Stacked coordinate index `Fin N ⊕ (Fin N × Fin M)` of dimension `N + N * M` for
`\mathbf{Q} = (\boldsymbol{\varphi}^\top, \boldsymbol{x}^\top)^\top`. -/
abbrev Ao1Idx (N M : ℕ) :=
  Fin N ⊕ (Fin N × Fin M)

/-- Pack offloading vector `φ` and association matrix `x` into `\mathbf{Q} ∈ \mathbb{R}^{N+NM}`. -/
def packAo1Vec (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ) : Ao1Idx N M → ℝ :=
  Sum.elim φ (fun p ↦ x p.1 p.2)

/-- Extract the offloading vector `φ` from a stacked vector `Q`. -/
def unpackAo1Offload (Q : Ao1Idx N M → ℝ) : Fin N → ℝ :=
  fun n ↦ Q (Sum.inl n)

/-- Extract the association matrix `x` from a stacked vector `Q`. -/
def unpackAo1Assoc (Q : Ao1Idx N M → ℝ) : Fin N → Fin M → ℝ :=
  fun n m ↦ Q (Sum.inr (n, m))

@[simp] lemma packAo1Vec_inl (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ) (n : Fin N) :
    packAo1Vec φ x (Sum.inl n) = φ n := by rfl
@[simp] lemma packAo1Vec_inr (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ) (n : Fin N) (m : Fin M) :
    packAo1Vec φ x (Sum.inr (n, m)) = x n m := by rfl
@[simp] lemma unpackAo1Offload_apply (Q : Ao1Idx N M → ℝ) (n : Fin N) :
    unpackAo1Offload Q n = Q (Sum.inl n) := by rfl
@[simp] lemma unpackAo1Assoc_apply (Q : Ao1Idx N M → ℝ) (n : Fin N) (m : Fin M) :
    unpackAo1Assoc Q n m = Q (Sum.inr (n, m)) := by rfl
@[simp] lemma unpackAo1Offload_packAo1Vec (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ) :
    unpackAo1Offload (packAo1Vec φ x) = φ := by rfl
@[simp] lemma unpackAo1Assoc_packAo1Vec (φ : Fin N → ℝ) (x : Fin N → Fin M → ℝ) :
    unpackAo1Assoc (packAo1Vec φ x) = x := by rfl
@[simp] lemma packAo1Vec_unpack (Q : Ao1Idx N M → ℝ) :
    packAo1Vec (unpackAo1Offload Q) (unpackAo1Assoc Q) = Q := by
  funext i; cases i <;> rfl

/-- Bundled bijection between variable pairs `(φ, x)` and stacked QCQP vectors `Q`. -/
def ao1VecEquiv (N M : ℕ) : (Fin N → ℝ) × (Fin N → Fin M → ℝ) ≃ (Ao1Idx N M → ℝ) where
  toFun p := packAo1Vec p.1 p.2
  invFun Q := (unpackAo1Offload Q, unpackAo1Assoc Q)
  left_inv p := by rcases p with ⟨φ, x⟩; rfl
  right_inv Q := packAo1Vec_unpack Q

@[simp] lemma ao1VecEquiv_apply (p : (Fin N → ℝ) × (Fin N → Fin M → ℝ)) :
    ao1VecEquiv N M p = packAo1Vec p.1 p.2 := by rfl
@[simp] lemma ao1VecEquiv_symm_apply (Q : Ao1Idx N M → ℝ) :
    (ao1VecEquiv N M).symm Q = (unpackAo1Offload Q, unpackAo1Assoc Q) := by rfl

/-- Selector matrix `\boldsymbol{e}_{1,N}` extracting `\boldsymbol{\varphi}` from `\mathbf{Q}`. -/
def selOffloadMat (N M : ℕ) : Matrix (Ao1Idx N M) (Fin N) ℝ :=
  Matrix.of fun i n ↦ match i with
    | Sum.inl n' => if n' = n then 1 else 0
    | Sum.inr _ => 0

/-- Selector matrix `\boldsymbol{e}_{N+1, NM+N}` extracting `\boldsymbol{x}` from `\mathbf{Q}`. -/
def selAssocMat (N M : ℕ) : Matrix (Ao1Idx N M) (Fin N × Fin M) ℝ :=
  Matrix.of fun i p ↦ match i with
    | Sum.inl _ => 0
    | Sum.inr p' => if p' = p then 1 else 0

/-- Block-summing matrix `\boldsymbol{e}_{\overline{1},\overline{M}}` summing over `m ∈ Fin M`
for each user `n ∈ Fin N`. -/
def rowSumMat (N M : ℕ) : Matrix (Fin N × Fin M) (Fin N) ℝ :=
  Matrix.of fun p n ↦ if p.1 = n then 1 else 0

@[simp] lemma selOffloadMat_transpose_mulVec (Q : Ao1Idx N M → ℝ) (n : Fin N) :
    ((selOffloadMat N M)ᵀ *ᵥ Q) n = Q (Sum.inl n) := by
  simp [selOffloadMat, Matrix.mulVec, dotProduct]

@[simp] lemma selAssocMat_transpose_mulVec (Q : Ao1Idx N M → ℝ) (p : Fin N × Fin M) :
    ((selAssocMat N M)ᵀ *ᵥ Q) p = Q (Sum.inr p) := by
  simp [selAssocMat, Matrix.mulVec, dotProduct]

@[simp] lemma rowSumMat_transpose_mulVec (x : Fin N × Fin M → ℝ) (n : Fin N) :
    ((rowSumMat N M)ᵀ *ᵥ x) n = ∑ m : Fin M, x (n, m) := by
  simp only [rowSumMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ by simp

/-- Server-specific resource column vector selecting entries for server `m`. -/
def serverColVec (v : Fin N → Fin M → ℝ) (m : Fin M) : Fin N × Fin M → ℝ :=
  fun p ↦ if p.2 = m then v p.1 m else 0

@[simp] lemma serverColVec_apply (v : Fin N → Fin M → ℝ) (m : Fin M) (p : Fin N × Fin M) :
    serverColVec v m p = if p.2 = m then v p.1 m else 0 := by rfl

@[simp] lemma serverColVec_dotProduct_selAssoc (v : Fin N → Fin M → ℝ) (m : Fin M)
    (Q : Ao1Idx N M → ℝ) :
    serverColVec v m ⬝ᵥ ((selAssocMat N M)ᵀ *ᵥ Q) = ∑ n : Fin N, v n m * Q (Sum.inr (n, m)) := by
  simp [dotProduct, serverColVec, Fintype.sum_prod_type]

private noncomputable def bilinearPairMat (w : Fin N → Fin M → ℝ) :
    Matrix (Ao1Idx N M) (Ao1Idx N M) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl n, Sum.inr (n', m) => if n = n' then (1 / 2 : ℝ) * w n m else 0
    | Sum.inr (n', m), Sum.inl n => if n = n' then (1 / 2 : ℝ) * w n m else 0
    | _, _ => 0

private lemma bilinearPairMat_isSymm (w : Fin N → Fin M → ℝ) :
    (bilinearPairMat w).IsSymm := by
  ext i j; cases i <;> cases j <;> simp [bilinearPairMat]

private lemma bilinearPairMat_quadForm (w : Fin N → Fin M → ℝ) (Q : Ao1Idx N M → ℝ) :
    (Q ⬝ᵥ (bilinearPairMat w *ᵥ Q)) =
      ∑ n : Fin N, ∑ m : Fin M, w n m * Q (Sum.inr (n, m)) * Q (Sum.inl n) := by
  simp only [bilinearPairMat, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Matrix.of_apply]
  have hleft :
      ∑ n : Fin N, Q (Sum.inl n) *
        ((∑ n' : Fin N, (0 : ℝ) * Q (Sum.inl n')) +
          ∑ n' : Fin N, ∑ m : Fin M,
            (if n = n' then (1 / 2 : ℝ) * w n m else 0) * Q (Sum.inr (n', m))) =
      ∑ n : Fin N, ∑ m : Fin M, (1 / 2 : ℝ) * w n m * Q (Sum.inr (n, m)) * Q (Sum.inl n) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [zero_mul, Finset.sum_const_zero, zero_add]
    have hinner :
        (∑ n' : Fin N, ∑ m : Fin M,
          (if n = n' then (1 / 2 : ℝ) * w n m else 0) * Q (Sum.inr (n', m))) =
        ∑ m : Fin M, (1 / 2 : ℝ) * w n m * Q (Sum.inr (n, m)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ by simp
    rw [hinner, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hright :
      (∑ n' : Fin N, ∑ m : Fin M, Q (Sum.inr (n', m)) *
        ((∑ n : Fin N, (if n = n' then (1 / 2 : ℝ) * w n m else 0) * Q (Sum.inl n)) +
          ∑ n'' : Fin N, ∑ m' : Fin M, (0 : ℝ) * Q (Sum.inr (n'', m')))) =
      ∑ n : Fin N, ∑ m : Fin M, (1 / 2 : ℝ) * w n m * Q (Sum.inr (n, m)) * Q (Sum.inl n) := by
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    have hinner :
        (∑ n₁ : Fin N, (if n₁ = n then (1 / 2 : ℝ) * w n₁ m else 0) * Q (Sum.inl n₁)) =
        (1 / 2 : ℝ) * w n m * Q (Sum.inl n) := by simp
    rw [hinner]; ring
  rw [hleft, hright, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Symmetric bilinear matrix `\mathbf{P}_0` encoding `\sum_{n,m} G_{n,m} x_{n,m} φ_n`. -/
noncomputable def qcqpObjMatP0 (P : SystemParams N M) (y : ℝ) (a : Allocation N M) :
    Matrix (Ao1Idx N M) (Ao1Idx N M) ℝ :=
  bilinearPairMat (aoPart1CoeffG P y a)

/-- Linear vector `\mathbf{W}_0` encoding `\sum_n A_n φ_n`. -/
noncomputable def qcqpObjVecW0 (P : SystemParams N M) (y : ℝ) (a : Allocation N M) :
    Ao1Idx N M → ℝ :=
  Sum.elim (aoPart1CoeffA P y a) (fun _ ↦ 0)

/-- Linear vector `\mathbf{W}_1` encoding `\sum_{n,m} B_{n,m} x_{n,m}`. -/
noncomputable def qcqpObjVecW1 (P : SystemParams N M) (y : ℝ) (a : Allocation N M) :
    Ao1Idx N M → ℝ :=
  Sum.elim (fun _ ↦ 0) (fun p ↦ aoPart1CoeffB P y a p.1 p.2)

/-- Objective function of QCQP Problem `\mathcal{P}_2`. -/
noncomputable def qcqpObjValue (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (Q : Ao1Idx N M → ℝ) (T : ℝ) : ℝ :=
  (Q ⬝ᵥ (qcqpObjMatP0 P y a *ᵥ Q)) + (qcqpObjVecW0 P y a ⬝ᵥ Q) +
    (qcqpObjVecW1 P y a ⬝ᵥ Q) + y * P.delayWeight * T

lemma qcqpObjValue_apply (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (Q : Ao1Idx N M → ℝ) (T : ℝ) :
    qcqpObjValue P y a Q T =
      (Q ⬝ᵥ (qcqpObjMatP0 P y a *ᵥ Q)) + (qcqpObjVecW0 P y a ⬝ᵥ Q) +
        (qcqpObjVecW1 P y a ⬝ᵥ Q) + y * P.delayWeight * T := by rfl

/-- Quadratic matrix `\mathbf{P}^{(\mathrm{T1})}_{n,m}` for the bilinear delay term in the
QCQP delay constraint. -/
noncomputable def qcqpDelayMatT1 (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : Matrix (Ao1Idx N M) (Ao1Idx N M) ℝ :=
  let coeff := P.adapterSize n * P.bitWidth / uplinkRate P a n m -
    P.flopsPerParam n * P.adapterSize n * P.serverEpochs m / (P.serverGpus m * a.serverFreq n m) -
    P.adapterSize n * P.bitWidth / downlinkRate P a n m
  bilinearPairMat (fun n' m' ↦ if n' = n ∧ m' = m then coeff else 0)

/-- Linear vector `\mathbf{P}^{(\mathrm{T2})}_{n,m}` for the user-local training delay term in
the QCQP delay constraint. -/
noncomputable def qcqpDelayVecT2 (P : SystemParams N M) (a : Allocation N M) (n : Fin N) :
    Ao1Idx N M → ℝ :=
  Sum.elim
    (fun n' ↦ if n' = n then
      P.flopsPerParam n * P.adapterSize n * P.userEpochs n / (P.userGpus n * a.userFreq n)
    else 0)
    (fun _ ↦ 0)

/-- Linear vector `\mathbf{P}^{(\mathrm{T3})}_{n,m}` for the server-side `x_{n,m}` delay term in
the QCQP delay constraint. -/
noncomputable def qcqpDelayVecT3 (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : Ao1Idx N M → ℝ :=
  Sum.elim (fun _ ↦ 0) (fun p ↦ if p = (n, m) then
    P.flopsPerParam n * P.adapterSize n * P.serverEpochs m / (P.serverGpus m * a.serverFreq n m) +
      P.adapterSize n * P.bitWidth / downlinkRate P a n m
  else 0)

/-- The quadratic objective matrix `qcqpObjMatP0` is symmetric. -/
theorem qcqpObjMatP0_isSymm (P : SystemParams N M) (y : ℝ) (a : Allocation N M) :
    (qcqpObjMatP0 P y a).IsSymm :=
  bilinearPairMat_isSymm _

/-- Each quadratic delay matrix `qcqpDelayMatT1` is symmetric. -/
theorem qcqpDelayMatT1_isSymm (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    (qcqpDelayMatT1 P a n m).IsSymm :=
  bilinearPairMat_isSymm _

/-- Exact delay decomposition identity:
`Qᵀ P^{(T1)}_{n,m} Q + (P^{(T2)}_{n,m})ᵀ Q + (P^{(T3)}_{n,m})ᵀ Q = pairDelay P a n m`
when `Q = packAo1Vec a.offload a.assoc`. -/
theorem qcqpDelayExpr_eq_pairDelay (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    let Q := packAo1Vec a.offload a.assoc
    (Q ⬝ᵥ (qcqpDelayMatT1 P a n m *ᵥ Q)) + (qcqpDelayVecT2 P a n ⬝ᵥ Q) +
      (qcqpDelayVecT3 P a n m ⬝ᵥ Q) = pairDelay P a n m := by
  intro Q
  have h1 : (Q ⬝ᵥ (qcqpDelayMatT1 P a n m *ᵥ Q)) =
      (P.adapterSize n * P.bitWidth / uplinkRate P a n m -
        P.flopsPerParam n * P.adapterSize n * P.serverEpochs m /
          (P.serverGpus m * a.serverFreq n m) -
        P.adapterSize n * P.bitWidth / downlinkRate P a n m) *
      a.assoc n m * a.offload n := by
    rw [qcqpDelayMatT1, bilinearPairMat_quadForm]
    simp [Q, ite_and]
  have h2 : qcqpDelayVecT2 P a n ⬝ᵥ Q = timeT1 P a n := by
    simp only [qcqpDelayVecT2, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      zero_mul, Finset.sum_const_zero, add_zero, Q, packAo1Vec_inl, timeT1_apply, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have h3 : qcqpDelayVecT3 P a n m ⬝ᵥ Q =
      (P.flopsPerParam n * P.adapterSize n * P.serverEpochs m /
        (P.serverGpus m * a.serverFreq n m) +
        P.adapterSize n * P.bitWidth / downlinkRate P a n m) * a.assoc n m := by
    simp [qcqpDelayVecT3, dotProduct, Fintype.sum_sum_type, Q]
  rw [h1, h2, h3]
  simp only [pairDelay_apply, serverTime_apply, userTime_apply, timeT1_apply, timeT2_apply,
    timeT3_apply, timeT4_apply]
  ring

/-- Feasibility predicate of QCQP Problem `\mathcal{P}_2`. -/
def IsFeasibleP2 (P : SystemParams N M) (a : Allocation N M) (Q : Ao1Idx N M → ℝ) (T : ℝ) :
    Prop :=
  (∀ p : Fin N × Fin M,
    ((selAssocMat N M)ᵀ *ᵥ Q) p * (((selAssocMat N M)ᵀ *ᵥ Q) p - 1) = 0) ∧
  (∀ n : Fin N, ((rowSumMat N M)ᵀ *ᵥ ((selAssocMat N M)ᵀ *ᵥ Q)) n = 1) ∧
  (∀ n : Fin N, ((selOffloadMat N M)ᵀ *ᵥ Q) n ≤ 1) ∧
  (∀ n : Fin N, ((selOffloadMat N M)ᵀ *ᵥ Q) n ≥ 0) ∧
  (∀ m : Fin M, serverColVec a.bandwidth m ⬝ᵥ ((selAssocMat N M)ᵀ *ᵥ Q) - P.maxBandwidth ≤ 0) ∧
  (∀ m : Fin M,
    serverColVec a.serverPower m ⬝ᵥ ((selAssocMat N M)ᵀ *ᵥ Q) - P.serverMaxPower m ≤ 0) ∧
  (∀ m : Fin M,
    serverColVec a.serverFreq m ⬝ᵥ ((selAssocMat N M)ᵀ *ᵥ Q) - P.serverMaxFreq m ≤ 0) ∧
  (∀ n : Fin N, ∀ m : Fin M,
    (Q ⬝ᵥ (qcqpDelayMatT1 P a n m *ᵥ Q)) + (qcqpDelayVecT2 P a n ⬝ᵥ Q) +
      (qcqpDelayVecT3 P a n m ⬝ᵥ Q) ≤ T)

lemma isFeasibleP2_iff (P : SystemParams N M) (a : Allocation N M) (Q : Ao1Idx N M → ℝ) (T : ℝ) :
    IsFeasibleP2 P a Q T ↔
      (∀ p : Fin N × Fin M,
        ((selAssocMat N M)ᵀ *ᵥ Q) p * (((selAssocMat N M)ᵀ *ᵥ Q) p - 1) = 0) ∧
      (∀ n : Fin N, ((rowSumMat N M)ᵀ *ᵥ ((selAssocMat N M)ᵀ *ᵥ Q)) n = 1) ∧
      (∀ n : Fin N, ((selOffloadMat N M)ᵀ *ᵥ Q) n ≤ 1) ∧
      (∀ n : Fin N, ((selOffloadMat N M)ᵀ *ᵥ Q) n ≥ 0) ∧
      (∀ m : Fin M,
        serverColVec a.bandwidth m ⬝ᵥ ((selAssocMat N M)ᵀ *ᵥ Q) - P.maxBandwidth ≤ 0) ∧
      (∀ m : Fin M,
        serverColVec a.serverPower m ⬝ᵥ ((selAssocMat N M)ᵀ *ᵥ Q) - P.serverMaxPower m ≤ 0) ∧
      (∀ m : Fin M,
        serverColVec a.serverFreq m ⬝ᵥ ((selAssocMat N M)ᵀ *ᵥ Q) - P.serverMaxFreq m ≤ 0) ∧
      (∀ n : Fin N, ∀ m : Fin M,
        (Q ⬝ᵥ (qcqpDelayMatT1 P a n m *ᵥ Q)) + (qcqpDelayVecT2 P a n ⬝ᵥ Q) +
          (qcqpDelayVecT3 P a n m ⬝ᵥ Q) ≤ T) := by rfl

private lemma diag_mul_sub_one_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    Matrix.diagonal d * (Matrix.diagonal d - 1) = 0 ↔ ∀ i, d i * (d i - 1) = 0 := by
  have hmul : Matrix.diagonal d * (Matrix.diagonal d - 1) =
      Matrix.diagonal (fun i ↦ d i * (d i - 1)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hmul]
  constructor
  · intro h i; simpa using congr_fun (congr_fun h i) i
  · intro h; ext i j
    by_cases hij : i = j
    · subst hij; simpa using h i
    · simp [Matrix.diagonal_apply_ne _ hij]

private lemma diag_eq_one_iff {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    Matrix.diagonal d = (1 : Matrix ι ι ℝ) ↔ ∀ i, d i = 1 := by
  constructor
  · intro h i; simpa using congr_fun (congr_fun h i) i
  · intro h; ext i j
    by_cases hij : i = j
    · subst hij; simpa using h i
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private lemma diag_le_one_iff {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (∀ i j, Matrix.diagonal d i j ≤ (1 : Matrix ι ι ℝ) i j) ↔ ∀ i, d i ≤ 1 := by
  constructor
  · intro h i; simpa using h i i
  · intro h i j
    by_cases hij : i = j
    · subst hij; simpa using h i
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private lemma zero_le_diag_iff {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (∀ i j, (0 : Matrix ι ι ℝ) i j ≤ Matrix.diagonal d i j) ↔ ∀ i, 0 ≤ d i := by
  constructor
  · intro h i; simpa using h i i
  · intro h i j
    by_cases hij : i = j
    · subst hij; simpa using h i
    · simp [Matrix.diagonal_apply_ne _ hij]

/-- Exact equivalence between `IsFeasibleP2` and the diagonal-matrix formulation of constraints
in Theorem 1. -/
theorem isFeasibleP2_diag_iff (P : SystemParams N M) (a : Allocation N M)
    (Q : Ao1Idx N M → ℝ) (T : ℝ) :
    IsFeasibleP2 P a Q T ↔
      Matrix.diagonal ((selAssocMat N M)ᵀ *ᵥ Q) *
        (Matrix.diagonal ((selAssocMat N M)ᵀ *ᵥ Q) - 1) = 0 ∧
      Matrix.diagonal ((rowSumMat N M)ᵀ *ᵥ ((selAssocMat N M)ᵀ *ᵥ Q)) = 1 ∧
      (∀ i j, Matrix.diagonal ((selOffloadMat N M)ᵀ *ᵥ Q) i j ≤
        (1 : Matrix (Fin N) (Fin N) ℝ) i j) ∧
      (∀ i j, (0 : Matrix (Fin N) (Fin N) ℝ) i j ≤
        Matrix.diagonal ((selOffloadMat N M)ᵀ *ᵥ Q) i j) ∧
      (∀ m : Fin M,
        serverColVec a.bandwidth m ⬝ᵥ ((selAssocMat N M)ᵀ *ᵥ Q) - P.maxBandwidth ≤ 0) ∧
      (∀ m : Fin M,
        serverColVec a.serverPower m ⬝ᵥ ((selAssocMat N M)ᵀ *ᵥ Q) - P.serverMaxPower m ≤ 0) ∧
      (∀ m : Fin M,
        serverColVec a.serverFreq m ⬝ᵥ ((selAssocMat N M)ᵀ *ᵥ Q) - P.serverMaxFreq m ≤ 0) ∧
      (∀ n : Fin N, ∀ m : Fin M,
        (Q ⬝ᵥ (qcqpDelayMatT1 P a n m *ᵥ Q)) + (qcqpDelayVecT2 P a n ⬝ᵥ Q) +
          (qcqpDelayVecT3 P a n m ⬝ᵥ Q) ≤ T) := by
  simp only [isFeasibleP2_iff, diag_mul_sub_one_eq_zero_iff, diag_eq_one_iff, diag_le_one_iff,
    zero_le_diag_iff, ge_iff_le]

/-- **Theorem 1 (QCQP reformulation)**: under `Q = packAo1Vec a.offload a.assoc`, QCQP Problem
`\mathcal{P}_2` achieves the exact same objective value as Problem `\mathcal{P}_1`, and
`(a.assoc, a.offload, a.delayAux)` is feasible for `\mathcal{P}_1` if and only if
`(Q, a.delayAux)` is feasible for `\mathcal{P}_2`. -/
theorem theorem1_qcqp_reformulation (P : SystemParams N M) (y : ℝ) (a : Allocation N M) :
    qcqpObjValue P y a (packAo1Vec a.offload a.assoc) a.delayAux = problemP1Objective P y a ∧
    (IsFeasibleP1 P a ↔ IsFeasibleP2 P a (packAo1Vec a.offload a.assoc) a.delayAux) := by
  refine ⟨?_, ?_⟩
  · simp only [qcqpObjValue_apply, problemP1Objective_apply]
    have hq : packAo1Vec a.offload a.assoc ⬝ᵥ
        (qcqpObjMatP0 P y a *ᵥ packAo1Vec a.offload a.assoc) =
        ∑ n, ∑ m, aoPart1CoeffG P y a n m * a.assoc n m * a.offload n :=
      bilinearPairMat_quadForm (aoPart1CoeffG P y a) (packAo1Vec a.offload a.assoc)
    have hw0 : qcqpObjVecW0 P y a ⬝ᵥ packAo1Vec a.offload a.assoc =
        ∑ n, aoPart1CoeffA P y a n * a.offload n := by
      simp [qcqpObjVecW0, dotProduct, Fintype.sum_sum_type]
    have hw1 : qcqpObjVecW1 P y a ⬝ᵥ packAo1Vec a.offload a.assoc =
        ∑ n, ∑ m, aoPart1CoeffB P y a n m * a.assoc n m := by
      simp [qcqpObjVecW1, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hq, hw0, hw1]
    have hsum_eq :
        (∑ n, ∑ m, aoPart1CoeffG P y a n m * a.assoc n m * a.offload n) +
          (∑ n, ∑ m, aoPart1CoeffB P y a n m * a.assoc n m) =
        ∑ n, ∑ m, (aoPart1CoeffB P y a n m * a.assoc n m +
          aoPart1CoeffG P y a n m * a.assoc n m * a.offload n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    linarith
  · simp only [isFeasibleP1_iff, isFeasibleP2_iff, selAssocMat_transpose_mulVec,
      selOffloadMat_transpose_mulVec, rowSumMat_transpose_mulVec, serverColVec_dotProduct_selAssoc,
      packAo1Vec_inl, packAo1Vec_inr, qcqpDelayExpr_eq_pairDelay, sub_nonpos, ge_iff_le]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨fun p ↦ h1 p.1 p.2, h2, h3, h4, h5, h6, h7, h8⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨fun n m ↦ h1 (n, m), h2, h3, h4, h5, h6, h7, h8⟩

/-- **Theorem 1 (bijection form for arbitrary `(Q, T)`)**: unpacking any QCQP decision pair
`(Q, T)` into `withAo1Vars a (unpackAo1Offload Q) (unpackAo1Assoc Q) T` preserves both objective
value and feasibility between `\mathcal{P}_2` and `\mathcal{P}_1`. -/
theorem theorem1_qcqp_bijection (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (Q : Ao1Idx N M → ℝ) (T : ℝ) :
    qcqpObjValue P y a Q T =
      problemP1Objective P y (withAo1Vars a (unpackAo1Offload Q) (unpackAo1Assoc Q) T) ∧
    (IsFeasibleP2 P a Q T ↔
      IsFeasibleP1 P (withAo1Vars a (unpackAo1Offload Q) (unpackAo1Assoc Q) T)) := by
  let a' := withAo1Vars a (unpackAo1Offload Q) (unpackAo1Assoc Q) T
  have href := theorem1_qcqp_reformulation P y a'
  have hpack : packAo1Vec a'.offload a'.assoc = Q := packAo1Vec_unpack Q
  have hobj : qcqpObjValue P y a' Q T = qcqpObjValue P y a Q T := rfl
  have hfeas : IsFeasibleP2 P a' Q T ↔ IsFeasibleP2 P a Q T := Iff.rfl
  rw [hpack] at href
  exact ⟨hobj.symm.trans href.1, hfeas.symm.trans href.2.symm⟩

/-! ### Fixed-Association LP / Convexity in `(φ, T)` -/

/-- For fixed user-server association `x` and continuous resources `a`, the `\mathcal{P}_1`
objective is affine, hence convex, in `(φ, T)`. -/
theorem convexOn_problemP1Objective_fixedAssoc (P : SystemParams N M) (y : ℝ)
    (a : Allocation N M) (x : Fin N → Fin M → ℝ) :
    ConvexOn ℝ (Set.univ : Set ((Fin N → ℝ) × ℝ))
      (fun p ↦ problemP1Objective P y (withAo1Vars a p.1 x p.2)) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ α β _ _ hαβ ↦ ?_⟩
  rcases p₁ with ⟨φ₁, T₁⟩; rcases p₂ with ⟨φ₂, T₂⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, problemP1Objective_apply, withAo1Vars_delayAux, withAo1Vars_offload,
    withAo1Vars_assoc, aoPart1CoeffA_withAo1Vars, aoPart1CoeffB_withAo1Vars,
    aoPart1CoeffG_withAo1Vars]
  have hsumA :
      (∑ n : Fin N, aoPart1CoeffA P y a n * (α * φ₁ n + β * φ₂ n)) =
      α * (∑ n : Fin N, aoPart1CoeffA P y a n * φ₁ n) +
        β * (∑ n : Fin N, aoPart1CoeffA P y a n * φ₂ n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hsumBG :
      (∑ n : Fin N, ∑ m : Fin M, (aoPart1CoeffB P y a n m * x n m +
        aoPart1CoeffG P y a n m * x n m * (α * φ₁ n + β * φ₂ n))) =
      α * (∑ n : Fin N, ∑ m : Fin M, (aoPart1CoeffB P y a n m * x n m +
          aoPart1CoeffG P y a n m * x n m * φ₁ n)) +
        β * (∑ n : Fin N, ∑ m : Fin M, (aoPart1CoeffB P y a n m * x n m +
          aoPart1CoeffG P y a n m * x n m * φ₂ n)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : aoPart1CoeffB P y a n m * x n m =
        (α + β) * (aoPart1CoeffB P y a n m * x n m) := by rw [hαβ, one_mul]
    linarith
  exact le_of_eq (by rw [hsumA, hsumBG]; ring)

/-- For fixed user-server association `x` and continuous resources `a`, the `\mathcal{P}_1`
feasible set in `(φ, T)` is convex. -/
theorem convex_isFeasibleP1_fixedAssoc (P : SystemParams N M) (a : Allocation N M)
    (x : Fin N → Fin M → ℝ) :
    Convex ℝ { p : (Fin N → ℝ) × ℝ | IsFeasibleP1 P (withAo1Vars a p.1 x p.2) } := by
  rintro ⟨φ₁, T₁⟩ hp₁ ⟨φ₂, T₂⟩ hp₂ α β hα hβ hαβ
  change IsFeasibleP1 P (withAo1Vars a φ₁ x T₁) at hp₁
  change IsFeasibleP1 P (withAo1Vars a φ₂ x T₂) at hp₂
  change IsFeasibleP1 P (withAo1Vars a (α • φ₁ + β • φ₂) x (α * T₁ + β * T₂))
  simp only [isFeasibleP1_iff, withAo1Vars_assoc, withAo1Vars_offload, withAo1Vars_delayAux,
    withAo1Vars_bandwidth, withAo1Vars_serverPower, withAo1Vars_serverFreq] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨h1₁, h2₁, h3₁, h4₁, h5₁, h6₁, h7₁, h8₁⟩
  rcases hp₂ with ⟨_, _, h3₂, h4₂, _, _, _, h8₂⟩
  refine ⟨h1₁, h2₁, ?_, ?_, h5₁, h6₁, h7₁, ?_⟩
  · intro n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := add_le_add (mul_le_mul_of_nonneg_left (h3₁ n) hα) (mul_le_mul_of_nonneg_left (h3₂ n) hβ)
    linarith
  · intro n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα (h4₁ n)) (mul_nonneg hβ (h4₂ n))
  · intro n m
    have hdelay :
        pairDelay P (withAo1Vars a (α • φ₁ + β • φ₂) x (α * T₁ + β * T₂)) n m =
        α * pairDelay P (withAo1Vars a φ₁ x T₁) n m +
          β * pairDelay P (withAo1Vars a φ₂ x T₂) n m := by
      simp only [pairDelay_apply, serverTime_apply, userTime_apply, timeT1_apply, timeT2_apply,
        timeT3_apply, timeT4_apply, withAo1Vars_assoc, withAo1Vars_offload, withAo1Vars_userFreq,
        withAo1Vars_serverFreq, uplinkRate_withAo1Vars, downlinkRate_withAo1Vars, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have hsub : 1 - (α * φ₁ n + β * φ₂ n) = α * (1 - φ₁ n) + β * (1 - φ₂ n) := by linarith
      rw [hsub]; ring
    rw [hdelay]
    exact add_le_add (mul_le_mul_of_nonneg_left (h8₁ n m) hα)
      (mul_le_mul_of_nonneg_left (h8₂ n m) hβ)

/-- For fixed user-server association `x` and continuous resources `a`, the QCQP `\mathcal{P}_2`
objective `qcqpObjValue P y a (packAo1Vec φ x) T` is convex in `(φ, T)`. -/
theorem convexOn_qcqpObjValue_fixedAssoc (P : SystemParams N M) (y : ℝ) (a : Allocation N M)
    (x : Fin N → Fin M → ℝ) :
    ConvexOn ℝ (Set.univ : Set ((Fin N → ℝ) × ℝ))
      (fun p ↦ qcqpObjValue P y a (packAo1Vec p.1 x) p.2) := by
  have hfun :
      (fun p : (Fin N → ℝ) × ℝ ↦ qcqpObjValue P y a (packAo1Vec p.1 x) p.2) =
      fun p ↦ problemP1Objective P y (withAo1Vars a p.1 x p.2) := by
    funext p
    simpa only [unpackAo1Offload_packAo1Vec, unpackAo1Assoc_packAo1Vec] using
      (theorem1_qcqp_bijection P y a (packAo1Vec p.1 x) p.2).1
  rw [hfun]
  exact convexOn_problemP1Objective_fixedAssoc P y a x

/-- For fixed user-server association `x` and continuous resources `a`, the QCQP `\mathcal{P}_2`
feasible set in `(φ, T)` is convex. -/
theorem convex_isFeasibleP2_fixedAssoc (P : SystemParams N M) (a : Allocation N M)
    (x : Fin N → Fin M → ℝ) :
    Convex ℝ { p : (Fin N → ℝ) × ℝ | IsFeasibleP2 P a (packAo1Vec p.1 x) p.2 } := by
  have hset :
      { p : (Fin N → ℝ) × ℝ | IsFeasibleP2 P a (packAo1Vec p.1 x) p.2 } =
      { p : (Fin N → ℝ) × ℝ | IsFeasibleP1 P (withAo1Vars a p.1 x p.2) } := by
    ext p
    have hbij := (theorem1_qcqp_bijection P 0 a (packAo1Vec p.1 x) p.2).2
    rw [unpackAo1Offload_packAo1Vec, unpackAo1Assoc_packAo1Vec] at hbij
    exact hbij
  rw [hset]
  exact convex_isFeasibleP1_fixedAssoc P a x

end Papers.arxiv_2310_17872
