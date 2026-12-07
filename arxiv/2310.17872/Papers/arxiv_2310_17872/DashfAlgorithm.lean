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

public import PaperLib.Optimization.NonlinearProgramming.QuadraticTransform
public import Papers.arxiv_2310_17872.AoPart1Qcqp
public import Papers.arxiv_2310_17872.AoPart1Sdr
public import Papers.arxiv_2310_17872.AoPart2Concavity
public import Papers.arxiv_2310_17872.AoPart2Fractional
public import Papers.arxiv_2310_17872.SystemModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dinkelbach Reformulation and DASHF Algorithm End-to-End Convergence

This module formalizes Dinkelbach's parametric fractional-programming reformulation (Section II-C)
and Algorithm 1 (`\label{algo:AO}`, the DASHF Algorithm, Section III) of `arXiv:2310.17872v3`
(Qian and Zhao, 2023), wiring the AO Part 1 QCQP/SDR reformulations (`AoPart1Qcqp`, `AoPart1Sdr`)
and the AO Part 2 quadratic-transform fractional-programming step (`AoPart2Concavity`,
`AoPart2Fractional`) directly into monotone SCR ascent. All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_17872.dinkelbachObjective_eq_dinkelbachSubproblem_sub`,
  `Papers.arxiv_2310_17872.dinkelbachObjective_at_totalDelay`,
  `Papers.arxiv_2310_17872.dinkelbachObjective_with_totalDelay`,
  `Papers.arxiv_2310_17872.dinkelbachObjective_le_dinkelbachSubproblem`,
  `Papers.arxiv_2310_17872.dinkelbachObjective_eq_dinkelbachSubproblem_iff`,
  `Papers.arxiv_2310_17872.scr_ge_iff_dinkelbachObjective_nonneg`,
  `Papers.arxiv_2310_17872.isMaxOn_scr_iff_dinkelbachObjective_eq_zero`,
  `Papers.arxiv_2310_17872.isMaxOn_scr_iff_dinkelbachObjective_le_zero`.
- `Papers.arxiv_2310_17872.dashfInitAssoc`, `Papers.arxiv_2310_17872.dashfInitAlloc`,
  `Papers.arxiv_2310_17872.dashfInitAlloc_isFeasiblePositiveRates`,
  `Papers.arxiv_2310_17872.algorithm1LiteralY`,
  `Papers.arxiv_2310_17872.serviceCostRatio_lt_algorithm1LiteralY`,
  `Papers.arxiv_2310_17872.dinkelbachObjective_algorithm1LiteralY_neg`.
- `Papers.arxiv_2310_17872.DashfState`, `Papers.arxiv_2310_17872.dashfInitState`,
  `Papers.arxiv_2310_17872.AoPart1StepValid`, `Papers.arxiv_2310_17872.AoPart2StepValid`,
  `Papers.arxiv_2310_17872.DashfStepValid`,
  `Papers.arxiv_2310_17872.AoPart1StepValid.of_qcqp_le`,
  `Papers.arxiv_2310_17872.AoPart1StepValid.of_sdr_rank1_le`,
  `Papers.arxiv_2310_17872.AoPart2StepValid.of_activeSurrogate_le`,
  `Papers.arxiv_2310_17872.dashf_full_ao_scr_monotone_step`,
  `Papers.arxiv_2310_17872.dashf_full_ao_scr_strict_step`.
- `Papers.arxiv_2310_17872.dashfStep`, `Papers.arxiv_2310_17872.dashfIterate`,
  `Papers.arxiv_2310_17872.dashf_scr_monotone_step`,
  `Papers.arxiv_2310_17872.dashf_scr_strict_step`,
  `Papers.arxiv_2310_17872.dashf_scr_monotone_iterate`,
  `Papers.arxiv_2310_17872.dashfStopCriterion`,
  `Papers.arxiv_2310_17872.dashfStopCriterion_iff_le_one_add_mul`.

## Source correspondence

- Problem (`main.tex` lines 236–253) and Algorithm 1 (`\label{algo:AO}`,
  `main.tex` lines 348–370) in `main.tex` (`arXiv:2310.17872v3`).
-/

public section

namespace Papers.arxiv_2310_17872

/-! ### Dinkelbach Parametric Reformulation and Auxiliary Delay Epigraph -/

/-- Exact decomposition relating `dinkelbachObjective` (with epigraph variable `a.delayAux`) to
`Optimization.dinkelbachSubproblem` evaluated at the true worst-case delay `totalDelay P a`. -/
theorem dinkelbachObjective_eq_dinkelbachSubproblem_sub {N M : ℕ} (P : SystemParams N M)
    (y : ℝ) (a : Allocation N M) :
    dinkelbachObjective P y a =
      Optimization.dinkelbachSubproblem (totalServiceScore P) (weightedCost P) y a -
        y * P.delayWeight * (a.delayAux - totalDelay P a) := by
  simp only [dinkelbachObjective_apply, Optimization.dinkelbachSubproblem_apply,
    totalServiceScore_apply, weightedCost_apply, totalEnergyAssigned_apply]
  have hsum :
      (∑ n : Fin N, ∑ m : Fin M, (a.assoc n m * serviceScore P a n m -
        y * P.energyWeight * (userEnergyAssigned P a n m + serverEnergy P a n m))) =
      (∑ n : Fin N, ∑ m : Fin M, a.assoc n m * serviceScore P a n m) -
        y * P.energyWeight *
          ∑ n : Fin N, ∑ m : Fin M, (userEnergyAssigned P a n m + serverEnergy P a n m) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum]
  ring

/-- When the auxiliary delay epigraph variable equals `totalDelay P a`, `dinkelbachObjective`
coincides with `Optimization.dinkelbachSubproblem (totalServiceScore P) (weightedCost P)`. -/
theorem dinkelbachObjective_at_totalDelay {N M : ℕ} (P : SystemParams N M)
    (y : ℝ) (a : Allocation N M) (hT : a.delayAux = totalDelay P a) :
    dinkelbachObjective P y a =
      Optimization.dinkelbachSubproblem (totalServiceScore P) (weightedCost P) y a := by
  rw [dinkelbachObjective_eq_dinkelbachSubproblem_sub, hT, sub_self, mul_zero, sub_zero]

/-- Replacing `a.delayAux` with `totalDelay P a` evaluates `dinkelbachObjective` to
`Optimization.dinkelbachSubproblem (totalServiceScore P) (weightedCost P) y a`. -/
theorem dinkelbachObjective_with_totalDelay {N M : ℕ} (P : SystemParams N M)
    (y : ℝ) (a : Allocation N M) :
    dinkelbachObjective P y { a with delayAux := totalDelay P a } =
      Optimization.dinkelbachSubproblem (totalServiceScore P) (weightedCost P) y a := by
  have hscore : totalServiceScore P { a with delayAux := totalDelay P a } = totalServiceScore P a :=
    rfl
  have hcost : weightedCost P { a with delayAux := totalDelay P a } = weightedCost P a := rfl
  rw [dinkelbachObjective_at_totalDelay P y { a with delayAux := totalDelay P a } rfl,
    Optimization.dinkelbachSubproblem_apply, Optimization.dinkelbachSubproblem_apply,
    hscore, hcost]

/-- For any feasible allocation of Problem (`\ref{prob1}`) in a nonempty network, the worst-case
delay `totalDelay P a` is bounded above by the epigraph variable `a.delayAux`. -/
theorem totalDelay_le_delayAux_of_isFeasibleProb1 {N M : ℕ} [NeZero N] [NeZero M]
    {P : SystemParams N M} {a : Allocation N M} (ha : IsFeasibleProb1 P a) :
    totalDelay P a ≤ a.delayAux :=
  (totalDelay_le_iff P a a.delayAux).mpr ha.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Upper bound `dinkelbachObjective P y a ≤ Optimization.dinkelbachSubproblem ...` for any
feasible allocation with `y ≥ 0` and `P.delayWeight ≥ 0`. -/
theorem dinkelbachObjective_le_dinkelbachSubproblem {N M : ℕ} [NeZero N] [NeZero M]
    {P : SystemParams N M} {a : Allocation N M} {y : ℝ}
    (ha : IsFeasibleProb1 P a) (hy : 0 ≤ y) (hωt : 0 ≤ P.delayWeight) :
    dinkelbachObjective P y a ≤
      Optimization.dinkelbachSubproblem (totalServiceScore P) (weightedCost P) y a := by
  rw [dinkelbachObjective_eq_dinkelbachSubproblem_sub]
  have hT : 0 ≤ a.delayAux - totalDelay P a :=
    sub_nonneg.mpr (totalDelay_le_delayAux_of_isFeasibleProb1 ha)
  have hpen : 0 ≤ y * P.delayWeight * (a.delayAux - totalDelay P a) := by positivity
  linarith

/-- When `y * P.delayWeight > 0`, equality between `dinkelbachObjective P y a` and
`Optimization.dinkelbachSubproblem (totalServiceScore P) (weightedCost P) y a` holds if and only
if the epigraph constraint `a.delayAux = totalDelay P a` is active. -/
theorem dinkelbachObjective_eq_dinkelbachSubproblem_iff {N M : ℕ}
    (P : SystemParams N M) (a : Allocation N M) {y : ℝ} (hyω : 0 < y * P.delayWeight) :
    dinkelbachObjective P y a =
      Optimization.dinkelbachSubproblem (totalServiceScore P) (weightedCost P) y a ↔
    a.delayAux = totalDelay P a := by
  rw [dinkelbachObjective_eq_dinkelbachSubproblem_sub]
  constructor
  · intro h
    have hmul : y * P.delayWeight * (a.delayAux - totalDelay P a) = 0 := by linarith
    have hsub : a.delayAux - totalDelay P a = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hyω)
    exact sub_eq_zero.mp hsub
  · intro hT
    rw [hT, sub_self, mul_zero, sub_zero]

/-- Tightening `delayAux` to `totalDelay P a` preserves `IsFeasibleProb1`. -/
theorem withTotalDelay_isFeasibleProb1 {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    (ha : IsFeasibleProb1 P a) :
    IsFeasibleProb1 P { a with delayAux := totalDelay P a } := by
  refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  intro n m
  exact pairDelay_le_totalDelay P a n m

/-- Tightening `delayAux` to `totalDelay P a` preserves `IsFeasiblePositiveRates`. -/
theorem withTotalDelay_isFeasiblePositiveRates {N M : ℕ} {P : SystemParams N M}
    {a : Allocation N M} (ha : IsFeasiblePositiveRates P a) :
    IsFeasiblePositiveRates P { a with delayAux := totalDelay P a } :=
  ⟨withTotalDelay_isFeasibleProb1 ha.1, ha.2⟩

/-- Tightening `delayAux` to `totalDelay P a` never decreases `dinkelbachObjective` when `y ≥ 0`
and `P.delayWeight ≥ 0`. -/
theorem dinkelbachObjective_le_with_totalDelay {N M : ℕ} [NeZero N] [NeZero M]
    {P : SystemParams N M} {a : Allocation N M} {y : ℝ}
    (ha : IsFeasibleProb1 P a) (hy : 0 ≤ y) (hωt : 0 ≤ P.delayWeight) :
    dinkelbachObjective P y a ≤ dinkelbachObjective P y { a with delayAux := totalDelay P a } := by
  rw [dinkelbachObjective_with_totalDelay]
  exact dinkelbachObjective_le_dinkelbachSubproblem ha hy hωt

/-- Dinkelbach parametric equivalence (`main.tex` lines 236–251): under `SystemParams.Valid` and
`IsFeasiblePositiveRates`, `y ≤ serviceCostRatio P a` holds if and only if
`0 ≤ dinkelbachObjective P y { a with delayAux := totalDelay P a }`. -/
theorem scr_ge_iff_dinkelbachObjective_nonneg {N M : ℕ} [NeZero N]
    {P : SystemParams N M} {a : Allocation N M} {y : ℝ}
    (hP : P.Valid) (ha : IsFeasiblePositiveRates P a) :
    y ≤ serviceCostRatio P a ↔
      0 ≤ dinkelbachObjective P y { a with delayAux := totalDelay P a } := by
  rw [serviceCostRatio_apply,
    Optimization.div_ge_iff_dinkelbachSubproblem_nonneg (weightedCost_pos hP ha),
    dinkelbachObjective_with_totalDelay]

/-- Dinkelbach global optimality characterization (`main.tex` lines 236–251, Dinkelbach 1967):
on any feasible positive-rate domain `F`, an allocation `aStar ∈ F` with active epigraph
`aStar.delayAux = totalDelay P aStar` maximizes `serviceCostRatio P` over `F` if and only if
the Dinkelbach objective at `y* = serviceCostRatio P aStar` is nonpositive across `F` (with
epigraphs tightened to `totalDelay`) and vanishes at `aStar`. -/
theorem isMaxOn_scr_iff_dinkelbachObjective_eq_zero {N M : ℕ} [NeZero N]
    {P : SystemParams N M} (hP : P.Valid) {F : Set (Allocation N M)}
    (hF : ∀ a ∈ F, IsFeasiblePositiveRates P a) {aStar : Allocation N M} (haStar : aStar ∈ F)
    (hT : aStar.delayAux = totalDelay P aStar) :
    IsMaxOn (serviceCostRatio P) F aStar ↔
      (∀ a ∈ F, dinkelbachObjective P (serviceCostRatio P aStar)
        { a with delayAux := totalDelay P a } ≤ 0) ∧
      dinkelbachObjective P (serviceCostRatio P aStar) aStar = 0 := by
  have hcost_star : weightedCost P aStar ≠ 0 := ne_of_gt (weightedCost_pos hP (hF aStar haStar))
  have hzero : dinkelbachObjective P (serviceCostRatio P aStar) aStar = 0 := by
    rw [dinkelbachObjective_at_totalDelay P _ aStar hT, Optimization.dinkelbachSubproblem_apply,
      serviceCostRatio_apply, div_mul_cancel₀ _ hcost_star, sub_self]
  rw [isMaxOn_iff]
  constructor
  · intro hmax
    refine ⟨fun a ha ↦ ?_, hzero⟩
    have hcost : 0 < weightedCost P a := weightedCost_pos hP (hF a ha)
    have hle : serviceCostRatio P a ≤ serviceCostRatio P aStar := hmax a ha
    rw [serviceCostRatio_apply, div_le_iff₀ hcost, ← sub_nonpos] at hle
    rw [dinkelbachObjective_with_totalDelay, Optimization.dinkelbachSubproblem_apply]
    exact hle
  · rintro ⟨hle, _⟩ a ha
    have hcost : 0 < weightedCost P a := weightedCost_pos hP (hF a ha)
    have ha_le := hle a ha
    rw [dinkelbachObjective_with_totalDelay, Optimization.dinkelbachSubproblem_apply,
      sub_nonpos, ← div_le_iff₀ hcost, ← serviceCostRatio_apply] at ha_le
    exact ha_le

/-- Epigraph-direct Dinkelbach global optimality equivalence (`main.tex` lines 236–251): when the
feasible set `F` is closed under tightening `delayAux` to `totalDelay P a`, maximizing
`serviceCostRatio P` on `F` is equivalent to
`dinkelbachObjective P (serviceCostRatio P aStar) a ≤ 0` for all `a ∈ F` and `= 0` at `aStar`. -/
theorem isMaxOn_scr_iff_dinkelbachObjective_le_zero {N M : ℕ} [NeZero N]
    {P : SystemParams N M} (hP : P.Valid) {F : Set (Allocation N M)}
    (hF : ∀ a ∈ F, IsFeasiblePositiveRates P a)
    (hF_tight : ∀ a ∈ F, { a with delayAux := totalDelay P a } ∈ F)
    {aStar : Allocation N M} (haStar : aStar ∈ F)
    (hT : aStar.delayAux = totalDelay P aStar) :
    IsMaxOn (serviceCostRatio P) F aStar ↔
      (∀ a ∈ F, dinkelbachObjective P (serviceCostRatio P aStar) a ≤ 0) ∧
      dinkelbachObjective P (serviceCostRatio P aStar) aStar = 0 := by
  have : NeZero M := ⟨fun hM ↦ by subst hM; have := (hF aStar haStar).1.2.1 0; simp at this⟩
  have hy_nn : 0 ≤ serviceCostRatio P aStar := le_of_lt (serviceCostRatio_pos hP (hF aStar haStar))
  have hωt : 0 ≤ P.delayWeight := le_of_lt hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [isMaxOn_scr_iff_dinkelbachObjective_eq_zero hP hF haStar hT]
  constructor
  · rintro ⟨hle, hzero⟩
    refine ⟨fun a ha ↦ ?_, hzero⟩
    exact le_trans (dinkelbachObjective_le_with_totalDelay (hF a ha).1 hy_nn hωt) (hle a ha)
  · rintro ⟨hle, hzero⟩
    exact ⟨fun a ha ↦ hle _ (hF_tight a ha), hzero⟩

/-! ### Algorithm 1 Initialization and Literal Sum-of-Ratios Discrepancy -/

/-- Round-robin binary association matrix `x^{(0)}_{n,m} = 1` iff `m = n mod M`, generalizing
`(e_1, ..., e_M)^T` from Algorithm 1 (`main.tex` line 351) to arbitrary `N, M`. -/
def dashfInitAssoc (N M : ℕ) (n : Fin N) (m : Fin M) : ℝ :=
  if m.1 = n.1 % M then 1 else 0

lemma dashfInitAssoc_def (N M : ℕ) :
    dashfInitAssoc N M = fun n m ↦ if m.1 = n.1 % M then 1 else 0 := by rfl

@[simp] lemma dashfInitAssoc_apply (N M : ℕ) (n : Fin N) (m : Fin M) :
    dashfInitAssoc N M n m = if m.1 = n.1 % M then 1 else 0 := by rfl

private noncomputable def dashfInitAllocBase {N M : ℕ} (P : SystemParams N M) :
    Allocation N M where
  assoc := dashfInitAssoc N M
  offload := fun _ ↦ 1 / 2
  bandwidth := fun _ _ ↦ P.maxBandwidth / (N : ℝ)
  userPower := P.userMaxPower
  serverPower := fun _ m ↦ P.serverMaxPower m / (N : ℝ)
  userFreq := P.userMaxFreq
  serverFreq := fun _ m ↦ P.serverMaxFreq m / (N : ℝ)
  delayAux := 0

/-- Initial feasible allocation of Algorithm 1 (`main.tex` line 351):
`b_{n,m}^{(0)} = b_max / N`, `p_n^{(0)} = p_max^{(n)}`, `p_{n,m}^{(0)} = p_max^{(m)} / N`,
`F_n^{(0)} = F_max^{(n)}`, `F_{n,m}^{(0)} = F_max^{(m)} / N`, `φ_n^{(0)} = 1/2`,
`x^{(0)} = dashfInitAssoc N M`, and active epigraph `T^{(0)} = totalDelay P a^{(0)}`. -/
noncomputable def dashfInitAlloc {N M : ℕ} (P : SystemParams N M) : Allocation N M :=
  { dashfInitAllocBase P with delayAux := totalDelay P (dashfInitAllocBase P) }

@[simp] lemma dashfInitAlloc_assoc {N M : ℕ} (P : SystemParams N M) :
    (dashfInitAlloc P).assoc = dashfInitAssoc N M := by rfl

@[simp] lemma dashfInitAlloc_offload {N M : ℕ} (P : SystemParams N M) :
    (dashfInitAlloc P).offload = fun _ ↦ (1 / 2 : ℝ) := by rfl

@[simp] lemma dashfInitAlloc_bandwidth {N M : ℕ} (P : SystemParams N M) :
    (dashfInitAlloc P).bandwidth = fun _ _ ↦ P.maxBandwidth / (N : ℝ) := by rfl

@[simp] lemma dashfInitAlloc_userPower {N M : ℕ} (P : SystemParams N M) :
    (dashfInitAlloc P).userPower = P.userMaxPower := by rfl

@[simp] lemma dashfInitAlloc_serverPower {N M : ℕ} (P : SystemParams N M) :
    (dashfInitAlloc P).serverPower = fun _ m ↦ P.serverMaxPower m / (N : ℝ) := by rfl

@[simp] lemma dashfInitAlloc_userFreq {N M : ℕ} (P : SystemParams N M) :
    (dashfInitAlloc P).userFreq = P.userMaxFreq := by rfl

@[simp] lemma dashfInitAlloc_serverFreq {N M : ℕ} (P : SystemParams N M) :
    (dashfInitAlloc P).serverFreq = fun _ m ↦ P.serverMaxFreq m / (N : ℝ) := by rfl

@[simp] lemma dashfInitAlloc_delayAux {N M : ℕ} (P : SystemParams N M) :
    (dashfInitAlloc P).delayAux = totalDelay P (dashfInitAlloc P) := by rfl

/-- General feasibility of Algorithm 1's initialization `dashfInitAlloc P`: for every nonempty
network (`N ≥ 1, M ≥ 1`) and every valid parameter set `P.Valid`, `dashfInitAlloc P` satisfies
`IsFeasiblePositiveRates`. -/
theorem dashfInitAlloc_isFeasiblePositiveRates {N M : ℕ} [NeZero N] [NeZero M]
    {P : SystemParams N M} (hP : P.Valid) :
    IsFeasiblePositiveRates P (dashfInitAlloc P) := by
  obtain ⟨_, hbmax, hpumax, hpsmax, hfumax, hfsmax, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hP
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hle1 : ∀ n m, dashfInitAssoc N M n m ≤ 1 := by
    intro n m; rw [dashfInitAssoc_apply]; split_ifs <;> norm_num
  have hbudget : ∀ (c : ℝ), 0 < c → ∀ m : Fin M,
      ∑ n : Fin N, dashfInitAssoc N M n m * (c / (N : ℝ)) ≤ c := by
    intro c hc m
    calc
      ∑ n : Fin N, dashfInitAssoc N M n m * (c / (N : ℝ))
          ≤ ∑ _n : Fin N, 1 * (c / (N : ℝ)) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (hle1 n m) (div_nonneg (le_of_lt hc) (le_of_lt hNpos))
      _ = (N : ℝ) * (c / (N : ℝ)) := by simp
      _ = c := mul_div_cancel₀ c hNne
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n m; simp only [dashfInitAlloc_assoc, dashfInitAssoc_apply]; split_ifs <;> simp
  · intro n
    let m₀ : Fin M := ⟨n.1 % M, Nat.mod_lt n.1 hMpos⟩
    have hsum : ∑ m : Fin M, dashfInitAssoc N M n m =
        ∑ m : Fin M, if m = m₀ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [dashfInitAssoc_apply, Fin.ext_iff, m₀]
    rw [dashfInitAlloc_assoc, hsum]
    simp
  · intro _; simp only [dashfInitAlloc_offload]; constructor <;> norm_num
  · intro m; simpa only [dashfInitAlloc_assoc, dashfInitAlloc_bandwidth] using
      hbudget P.maxBandwidth hbmax m
  · intro n; simp only [dashfInitAlloc_userPower]; exact le_rfl
  · intro m; simpa only [dashfInitAlloc_assoc, dashfInitAlloc_serverPower] using
      hbudget (P.serverMaxPower m) (hpsmax m) m
  · intro n; simp only [dashfInitAlloc_userFreq]; exact le_rfl
  · intro m; simpa only [dashfInitAlloc_assoc, dashfInitAlloc_serverFreq] using
      hbudget (P.serverMaxFreq m) (hfsmax m) m
  · intro _ _; simp only [dashfInitAlloc_bandwidth]
    exact div_nonneg (le_of_lt hbmax) (le_of_lt hNpos)
  · intro n; simp only [dashfInitAlloc_userPower]; exact le_of_lt (hpumax n)
  · intro _ m; simp only [dashfInitAlloc_serverPower]
    exact div_nonneg (le_of_lt (hpsmax m)) (le_of_lt hNpos)
  · intro n; simp only [dashfInitAlloc_userFreq]; exact le_of_lt (hfumax n)
  · intro _ m; simp only [dashfInitAlloc_serverFreq]
    exact div_nonneg (le_of_lt (hfsmax m)) (le_of_lt hNpos)
  · intro n m; rw [dashfInitAlloc_delayAux]; exact pairDelay_le_totalDelay P _ n m
  · intro _ _; simp only [dashfInitAlloc_bandwidth]; exact div_pos hbmax hNpos
  · intro n; simp only [dashfInitAlloc_userPower]; exact hpumax n
  · intro _ m; simp only [dashfInitAlloc_serverPower]; exact div_pos (hpsmax m) hNpos
  · intro n; simp only [dashfInitAlloc_userFreq]; exact hfumax n
  · intro _ m; simp only [dashfInitAlloc_serverFreq]; exact div_pos (hfsmax m) hNpos

/-- The literal sum-of-ratios update formula printed in Algorithm 1 (`main.tex` lines 353 and 363),
which places `\sum_{n,m}` outside the fraction instead of computing the global ratio of sums
`serviceCostRatio` from eq. (2). -/
noncomputable def algorithm1LiteralY {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) : ℝ :=
  ∑ n, ∑ m, a.assoc n m * serviceScore P a n m /
    (P.delayWeight * a.delayAux +
      P.energyWeight * (userEnergyAssigned P a n m + serverEnergy P a n m))

lemma algorithm1LiteralY_def {N M : ℕ} (P : SystemParams N M) :
    algorithm1LiteralY P = fun a ↦ ∑ n, ∑ m, a.assoc n m * serviceScore P a n m /
      (P.delayWeight * a.delayAux +
        P.energyWeight * (userEnergyAssigned P a n m + serverEnergy P a n m)) := by rfl

@[simp] lemma algorithm1LiteralY_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    algorithm1LiteralY P a = ∑ n, ∑ m, a.assoc n m * serviceScore P a n m /
      (P.delayWeight * a.delayAux +
        P.energyWeight * (userEnergyAssigned P a n m + serverEnergy P a n m)) := by rfl

private lemma pairEnergy_nonneg {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    (hP : P.Valid) (ha : IsFeasiblePositiveRates P a) (n : Fin N) (m : Fin M) :
    0 ≤ userEnergyAssigned P a n m + serverEnergy P a n m := by
  obtain ⟨ha1, hbw, hpu, hps, hfu, hfs⟩ := ha
  obtain ⟨hσ, _, _, _, _, _, hg, hd, ht, heu, hes, _, _, hκu, hκs, hωb, _, _, _, _⟩ := hP
  obtain ⟨hx01, _, hφ, _, _, _, _, _, _, _, _, _, _, _⟩ := ha1
  have hx_nonneg : 0 ≤ a.assoc n m := by rcases hx01 n m with h0 | h1 <;> linarith
  have := (hφ n).1; have : 0 ≤ 1 - a.offload n := by linarith [(hφ n).2]
  have := uplinkRate_pos (hg n m) hσ (hbw n m) (hpu n)
  have := downlinkRate_pos (hg n m) hσ (hbw n m) (hps n m)
  have := ht n; have := hd n; have := heu n; have := hes m; have := hκu n; have := hκs m
  have := hfu n; have := hfs n m; have := hpu n; have := hps n m
  simp only [userEnergyAssigned_apply, serverEnergy_apply, energyT1_apply, energyT2_apply,
    energyT3_apply, energyT4_apply, timeT2_apply, timeT4_apply]
  positivity

private lemma pairEnergy_pos_of_assoc_eq_one {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    (hP : P.Valid) (ha : IsFeasiblePositiveRates P a) {n : Fin N} {m : Fin M}
    (hxm : a.assoc n m = 1) :
    0 < userEnergyAssigned P a n m + serverEnergy P a n m := by
  obtain ⟨ha1, hbw, hpu, hps, hfu, hfs⟩ := ha
  obtain ⟨hσ, _, _, _, _, _, hg, hd, ht, heu, hes, _, _, hκu, hκs, hωb, _, _, _, _⟩ := hP
  obtain ⟨_, _, hφ, _, _, _, _, _, _, _, _, _, _, _⟩ := ha1
  have hr1 := uplinkRate_pos (hg n m) hσ (hbw n m) (hpu n)
  have hr2 := downlinkRate_pos (hg n m) hσ (hbw n m) (hps n m)
  have hht := ht n; have hhd := hd n; have hheu := heu n; have hhes := hes m
  have hhκu := hκu n; have hhκs := hκs m; have hhfu := hfu n; have hhfs := hfs n m
  have hhpu := hpu n; have hhps := hps n m
  have h2 : 0 ≤ energyT2 P a n m := by
    rw [energyT2_apply, timeT2_apply, hxm]; have := (hφ n).1; positivity
  have h4 : 0 ≤ energyT4 P a n m := by
    rw [energyT4_apply, timeT4_apply, hxm]; have : 0 ≤ 1 - a.offload n := by linarith [(hφ n).2]
    positivity
  have h13 : 0 < a.assoc n m * energyT1 P a n + energyT3 P a n m := by
    rw [hxm, one_mul, energyT1_apply, energyT3_apply, hxm]
    have h1 : 0 ≤ P.userEpochs n * P.userCap n * a.offload n * P.adapterSize n *
        P.flopsPerParam n * a.userFreq n ^ 2 := by have := (hφ n).1; positivity
    have h3 : 0 ≤ P.serverEpochs m * P.serverCap m * 1 * (1 - a.offload n) * P.adapterSize n *
        P.flopsPerParam n * a.serverFreq n m ^ 2 := by
      have : 0 ≤ 1 - a.offload n := by linarith [(hφ n).2]
      positivity
    rcases lt_or_eq_of_le (hφ n).1 with hφ_pos | hφ_zero
    · have h1' : 0 < P.userEpochs n * P.userCap n * a.offload n * P.adapterSize n *
          P.flopsPerParam n * a.userFreq n ^ 2 := by positivity
      linarith
    · have h3' : 0 < P.serverEpochs m * P.serverCap m * 1 * (1 - a.offload n) * P.adapterSize n *
          P.flopsPerParam n * a.serverFreq n m ^ 2 := by
        rw [show 1 - a.offload n = 1 by linarith]; positivity
      linarith
  simp only [userEnergyAssigned_apply, serverEnergy_apply]
  linarith

private lemma exists_assoc_eq_one {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    (ha : IsFeasibleProb1 P a) (n : Fin N) : ∃ m : Fin M, a.assoc n m = 1 := by
  by_contra! hall
  have hzero : ∑ m : Fin M, a.assoc n m = 0 :=
    Finset.sum_eq_zero fun m _ ↦ (ha.1 n m).resolve_right (hall m)
  linarith [ha.2.1 n]

/-- General multi-user discrepancy (Discrepancy #3): whenever `N ≥ 2` and
`a.delayAux = totalDelay P a`, the literal sum-of-ratios `algorithm1LiteralY` printed in Algorithm 1
(`main.tex` lines 353, 363) is strictly greater than the true global `serviceCostRatio` from
eq. (2). -/
theorem serviceCostRatio_lt_algorithm1LiteralY {N M : ℕ} (hN : 2 ≤ N)
    {P : SystemParams N M} (hP : P.Valid) {a : Allocation N M}
    (ha : IsFeasiblePositiveRates P a) (hT : a.delayAux = totalDelay P a) :
    serviceCostRatio P a < algorithm1LiteralY P a := by
  have : NeZero N := ⟨by omega⟩
  have ⟨ha1, hbw, _, hps, _, hfs⟩ := ha
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hωt, hωe⟩ := hP
  have hcost_pos : 0 < weightedCost P a := weightedCost_pos hP ha
  have hpair_nn : ∀ n m, 0 ≤ pairDelay P a n m := by
    intro n m
    have ⟨hσ, _, _, _, _, _, hg, hd, ht, heu, hes, hgu, hgs, _, _, hωb, _, _, _, _⟩ := hP
    have hx_nn : 0 ≤ a.assoc n m := by rcases ha1.1 n m with h0 | h1 <;> linarith
    have := (ha1.2.2.1 n).1; have : 0 ≤ 1 - a.offload n := by linarith [(ha1.2.2.1 n).2]
    have := uplinkRate_pos (hg n m) hσ (hbw n m) (ha.2.2.1 n)
    have := downlinkRate_pos (hg n m) hσ (hbw n m) (hps n m)
    have := ht n; have := hd n; have := heu n; have := hes m; have := hgu n; have := hgs m
    have := ha.2.2.2.2.1 n; have := hfs n m
    simp only [pairDelay_apply, serverTime_apply, userTime_apply, timeT1_apply, timeT2_apply,
      timeT3_apply, timeT4_apply]
    positivity
  have htd_nn : 0 ≤ totalDelay P a :=
    let n₀ : Fin N := 0
    let m₀ : Fin M := (exists_assoc_eq_one ha1 n₀).choose
    le_trans (hpair_nn n₀ m₀) (pairDelay_le_totalDelay P a n₀ m₀)
  have hterm_le : ∀ n m,
      a.assoc n m * serviceScore P a n m / weightedCost P a ≤
        a.assoc n m * serviceScore P a n m /
          (P.delayWeight * a.delayAux +
            P.energyWeight * (userEnergyAssigned P a n m + serverEnergy P a n m)) := by
    intro n m
    rcases ha1.1 n m with h0 | h1
    · rw [h0, zero_mul, zero_div, zero_div]
    · rw [h1, one_mul]
      have hsc_pos := serviceScore_pos hP (hps n m) (hfs n m) (hbw n m)
      have hpe_pos := pairEnergy_pos_of_assoc_eq_one hP ha h1
      have hden_pos : 0 < P.delayWeight * a.delayAux +
          P.energyWeight * (userEnergyAssigned P a n m + serverEnergy P a n m) := by
        rw [hT]; nlinarith
      have hpe_le :
          userEnergyAssigned P a n m + serverEnergy P a n m ≤ totalEnergyAssigned P a := by
        rw [totalEnergyAssigned_apply]
        calc userEnergyAssigned P a n m + serverEnergy P a n m
            ≤ ∑ m' : Fin M, (userEnergyAssigned P a n m' + serverEnergy P a n m') :=
              Finset.single_le_sum (fun m' _ ↦ pairEnergy_nonneg hP ha n m') (Finset.mem_univ m)
          _ ≤ ∑ n' : Fin N, ∑ m' : Fin M,
                (userEnergyAssigned P a n' m' + serverEnergy P a n' m') :=
              Finset.single_le_sum
                (fun n' _ ↦ Finset.sum_nonneg fun m' _ ↦ pairEnergy_nonneg hP ha n' m')
                (Finset.mem_univ n)
      have hden_le : P.delayWeight * a.delayAux +
          P.energyWeight * (userEnergyAssigned P a n m + serverEnergy P a n m) ≤
          weightedCost P a := by
        rw [weightedCost_apply, hT]; nlinarith
      exact div_le_div_of_nonneg_left (le_of_lt hsc_pos) hden_pos hden_le
  let n₀ : Fin N := ⟨0, by omega⟩
  let n₁ : Fin N := ⟨1, by omega⟩
  have hn₀₁ : n₀ ≠ n₁ := by intro h; simp [n₀, n₁, Fin.ext_iff] at h
  obtain ⟨m₀, hm₀⟩ := exists_assoc_eq_one ha1 n₀
  obtain ⟨m₁, hm₁⟩ := exists_assoc_eq_one ha1 n₁
  have hlt0 :
      a.assoc n₀ m₀ * serviceScore P a n₀ m₀ / weightedCost P a <
        a.assoc n₀ m₀ * serviceScore P a n₀ m₀ /
          (P.delayWeight * a.delayAux +
            P.energyWeight * (userEnergyAssigned P a n₀ m₀ + serverEnergy P a n₀ m₀)) := by
    rw [hm₀, one_mul]
    have hsc_pos := serviceScore_pos hP (hps n₀ m₀) (hfs n₀ m₀) (hbw n₀ m₀)
    have hpe₀_pos := pairEnergy_pos_of_assoc_eq_one hP ha hm₀
    have hpe₁_pos := pairEnergy_pos_of_assoc_eq_one hP ha hm₁
    have hden_pos : 0 < P.delayWeight * a.delayAux +
        P.energyWeight * (userEnergyAssigned P a n₀ m₀ + serverEnergy P a n₀ m₀) := by
      rw [hT]; nlinarith
    have hrow0 : userEnergyAssigned P a n₀ m₀ + serverEnergy P a n₀ m₀ ≤
        ∑ m' : Fin M, (userEnergyAssigned P a n₀ m' + serverEnergy P a n₀ m') :=
      Finset.single_le_sum (fun m' _ ↦ pairEnergy_nonneg hP ha n₀ m') (Finset.mem_univ m₀)
    have hrow1 : userEnergyAssigned P a n₁ m₁ + serverEnergy P a n₁ m₁ ≤
        ∑ m' : Fin M, (userEnergyAssigned P a n₁ m' + serverEnergy P a n₁ m') :=
      Finset.single_le_sum (fun m' _ ↦ pairEnergy_nonneg hP ha n₁ m') (Finset.mem_univ m₁)
    have htwo :
        (∑ m' : Fin M, (userEnergyAssigned P a n₀ m' + serverEnergy P a n₀ m')) +
          (∑ m' : Fin M, (userEnergyAssigned P a n₁ m' + serverEnergy P a n₁ m')) ≤
        totalEnergyAssigned P a := by
      rw [totalEnergyAssigned_apply]
      have hsub : ({n₀, n₁} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun n ↦ ∑ m' : Fin M, (userEnergyAssigned P a n m' + serverEnergy P a n m'))
        hsub fun n _ _ ↦ Finset.sum_nonneg fun m _ ↦ pairEnergy_nonneg hP ha n m
      rwa [Finset.sum_pair hn₀₁] at hle
    have hden_lt : P.delayWeight * a.delayAux +
        P.energyWeight * (userEnergyAssigned P a n₀ m₀ + serverEnergy P a n₀ m₀) <
        weightedCost P a := by
      rw [weightedCost_apply, hT]; nlinarith
    exact div_lt_div_of_pos_left hsc_pos hden_pos hden_lt
  have hrow_lt := Finset.sum_lt_sum (fun m _ ↦ hterm_le n₀ m) ⟨m₀, Finset.mem_univ m₀, hlt0⟩
  have hsum_lt := Finset.sum_lt_sum (fun n _ ↦ Finset.sum_le_sum fun m _ ↦ hterm_le n m)
    ⟨n₀, Finset.mem_univ n₀, hrow_lt⟩
  have hlhs : serviceCostRatio P a =
      ∑ n : Fin N, ∑ m : Fin M, a.assoc n m * serviceScore P a n m / weightedCost P a := by
    rw [serviceCostRatio_apply, totalServiceScore_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_div _ _ _
  rw [hlhs, algorithm1LiteralY_apply]
  exact hsum_lt

/-- Because `serviceCostRatio P a < algorithm1LiteralY P a` for `N ≥ 2`, substituting Algorithm 1's
literal `y` into `dinkelbachObjective` yields a strictly negative value at `a` itself (violating
Dinkelbach's zero-crossing invariant `dinkelbachObjective P (SCR a) a = 0`). -/
theorem dinkelbachObjective_algorithm1LiteralY_neg {N M : ℕ} (hN : 2 ≤ N)
    {P : SystemParams N M} (hP : P.Valid) {a : Allocation N M}
    (ha : IsFeasiblePositiveRates P a) (hT : a.delayAux = totalDelay P a) :
    dinkelbachObjective P (algorithm1LiteralY P a) a < 0 := by
  have : NeZero N := ⟨by omega⟩
  have hcost_pos : 0 < weightedCost P a := weightedCost_pos hP ha
  have hlt := serviceCostRatio_lt_algorithm1LiteralY hN hP ha hT
  rw [serviceCostRatio_apply, div_lt_iff₀ hcost_pos] at hlt
  rw [dinkelbachObjective_at_totalDelay P _ a hT, Optimization.dinkelbachSubproblem_apply]
  linarith

/-! ### Algorithm 1 (DASHF) State Transitions and End-to-End AO Wiring -/

/-- State of Algorithm 1 (`\label{algo:AO}`, DASHF Algorithm) at iteration `i`, consisting of the
current feasible resource allocation `alloc` and Dinkelbach multiplier `paramY = y^{(i)}`. -/
@[ext]
structure DashfState (N M : ℕ) where
  /-- Current joint association and resource allocation `(x^{(i)}, φ^{(i)}, b^{(i)}, ...)`. -/
  alloc : Allocation N M
  /-- Current Dinkelbach ratio parameter `y^{(i)}`. -/
  paramY : ℝ

/-- Initial state of Algorithm 1 equipped with the true global SCR ratio
`y^{(0)} = serviceCostRatio P (dashfInitAlloc P)`. -/
noncomputable def dashfInitState {N M : ℕ} (P : SystemParams N M) : DashfState N M where
  alloc := dashfInitAlloc P
  paramY := serviceCostRatio P (dashfInitAlloc P)

@[simp] lemma dashfInitState_alloc {N M : ℕ} (P : SystemParams N M) :
    (dashfInitState P).alloc = dashfInitAlloc P := by rfl

@[simp] lemma dashfInitState_paramY {N M : ℕ} (P : SystemParams N M) :
    (dashfInitState P).paramY = serviceCostRatio P (dashfInitAlloc P) := by rfl

/-- Validity specification for AO Part 1 (`main.tex` line 359): given `y` and `a₀`, update
`(x, φ, T)` while keeping `(b, p_u, p_s, f_u, f_s)` fixed, preserving `IsFeasiblePositiveRates`,
enforcing the active epigraph `a_mid.delayAux = totalDelay P a_mid`, and not decreasing the
Dinkelbach objective. -/
def AoPart1StepValid {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a₀ a_mid : Allocation N M) : Prop :=
  IsFeasiblePositiveRates P a_mid ∧
  a_mid.bandwidth = a₀.bandwidth ∧
  a_mid.userPower = a₀.userPower ∧
  a_mid.serverPower = a₀.serverPower ∧
  a_mid.userFreq = a₀.userFreq ∧
  a_mid.serverFreq = a₀.serverFreq ∧
  a_mid.delayAux = totalDelay P a_mid ∧
  dinkelbachObjective P y { a₀ with delayAux := totalDelay P a₀ } ≤ dinkelbachObjective P y a_mid

/-- Unfolding characterization of `AoPart1StepValid`. -/
lemma aoPart1StepValid_iff {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a₀ a_mid : Allocation N M) :
    AoPart1StepValid P y a₀ a_mid ↔
      IsFeasiblePositiveRates P a_mid ∧
      a_mid.bandwidth = a₀.bandwidth ∧
      a_mid.userPower = a₀.userPower ∧
      a_mid.serverPower = a₀.serverPower ∧
      a_mid.userFreq = a₀.userFreq ∧
      a_mid.serverFreq = a₀.serverFreq ∧
      a_mid.delayAux = totalDelay P a_mid ∧
      dinkelbachObjective P y { a₀ with delayAux := totalDelay P a₀ } ≤
        dinkelbachObjective P y a_mid := Iff.rfl

/-- Validity specification for AO Part 2 (`main.tex` line 361): given `y` and `a_mid`, update
`(b, p_u, p_s, f_u, f_s, T)` while keeping `(x, φ)` fixed, preserving `IsFeasiblePositiveRates`,
enforcing the active epigraph `a₁.delayAux = totalDelay P a₁`, and not decreasing the Dinkelbach
objective. -/
def AoPart2StepValid {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a_mid a₁ : Allocation N M) : Prop :=
  IsFeasiblePositiveRates P a₁ ∧
  a₁.assoc = a_mid.assoc ∧
  a₁.offload = a_mid.offload ∧
  a₁.delayAux = totalDelay P a₁ ∧
  dinkelbachObjective P y { a_mid with delayAux := totalDelay P a_mid } ≤
    dinkelbachObjective P y a₁

/-- Unfolding characterization of `AoPart2StepValid`. -/
lemma aoPart2StepValid_iff {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a_mid a₁ : Allocation N M) :
    AoPart2StepValid P y a_mid a₁ ↔
      IsFeasiblePositiveRates P a₁ ∧
      a₁.assoc = a_mid.assoc ∧
      a₁.offload = a_mid.offload ∧
      a₁.delayAux = totalDelay P a₁ ∧
      dinkelbachObjective P y { a_mid with delayAux := totalDelay P a_mid } ≤
        dinkelbachObjective P y a₁ := Iff.rfl

/-- Combined validity predicate for a full AO Part 1 + AO Part 2 iteration (`main.tex` lines
359–361): `a₁` satisfies `IsFeasiblePositiveRates`, achieves `a₁.delayAux = totalDelay P a₁`,
and does not decrease the Dinkelbach objective relative to `a₀`. -/
def DashfStepValid {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a₀ a₁ : Allocation N M) : Prop :=
  IsFeasiblePositiveRates P a₁ ∧
  a₁.delayAux = totalDelay P a₁ ∧
  dinkelbachObjective P y { a₀ with delayAux := totalDelay P a₀ } ≤ dinkelbachObjective P y a₁

/-- Unfolding characterization of `DashfStepValid`. -/
lemma dashfStepValid_iff {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a₀ a₁ : Allocation N M) :
    DashfStepValid P y a₀ a₁ ↔
      IsFeasiblePositiveRates P a₁ ∧
      a₁.delayAux = totalDelay P a₁ ∧
      dinkelbachObjective P y { a₀ with delayAux := totalDelay P a₀ } ≤
        dinkelbachObjective P y a₁ := Iff.rfl

/-- Composing a valid AO Part 1 update with a valid AO Part 2 update yields a valid DASHF step. -/
theorem DashfStepValid.of_aoParts {N M : ℕ} {P : SystemParams N M} {y : ℝ}
    {a₀ a_mid a₁ : Allocation N M}
    (h1 : AoPart1StepValid P y a₀ a_mid) (h2 : AoPart2StepValid P y a_mid a₁) :
    DashfStepValid P y a₀ a₁ := by
  obtain ⟨_, _, _, _, _, _, hT_mid, hobj1⟩ := h1
  obtain ⟨ha₁, _, _, hT₁, hobj2⟩ := h2
  have hmid_eq : { a_mid with delayAux := totalDelay P a_mid } = a_mid := by
    ext <;> simp [hT_mid]
  rw [hmid_eq] at hobj2
  exact ⟨ha₁, hT₁, le_trans hobj1 hobj2⟩

/-- Tightening `delayAux` on any feasible allocation is a trivial valid DASHF step. -/
theorem DashfStepValid.refl {N M : ℕ} {P : SystemParams N M} (y : ℝ) {a : Allocation N M}
    (ha : IsFeasiblePositiveRates P a) :
    DashfStepValid P y a { a with delayAux := totalDelay P a } :=
  ⟨withTotalDelay_isFeasiblePositiveRates ha, rfl, le_rfl⟩

/-- Any `IsFeasibleP1` update `(φ₁, x₁, T₁)` applied to an `IsFeasiblePositiveRates` allocation
`a₀` preserves full `IsFeasiblePositiveRates` feasibility. -/
theorem isFeasiblePositiveRates_withAo1Vars_of_isFeasibleP1 {N M : ℕ} {P : SystemParams N M}
    {a₀ : Allocation N M} (ha₀ : IsFeasiblePositiveRates P a₀)
    {φ₁ : Fin N → ℝ} {x₁ : Fin N → Fin M → ℝ} {T₁ : ℝ}
    (h1 : IsFeasibleP1 P (withAo1Vars a₀ φ₁ x₁ T₁)) :
    IsFeasiblePositiveRates P (withAo1Vars a₀ φ₁ x₁ T₁) := by
  obtain ⟨ha01, hbw, hpu, hps, hfu, hfs⟩ := ha₀
  obtain ⟨_, _, _, _, hpu_le, _, hfu_le, _, hbw_nn, hpu_nn, hps_nn, hfu_nn, hfs_nn, _⟩ := ha01
  rw [isFeasibleP1_iff] at h1
  simp only [withAo1Vars_assoc, withAo1Vars_offload, withAo1Vars_bandwidth,
    withAo1Vars_serverPower, withAo1Vars_serverFreq, withAo1Vars_delayAux] at h1
  obtain ⟨hbin, hrow, hφle, hφge, hb_le, hps_le, hfs_le, hT_le⟩ := h1
  simp only [isFeasiblePositiveRates_iff, isFeasibleProb1_iff, withAo1Vars_assoc,
    withAo1Vars_offload, withAo1Vars_bandwidth, withAo1Vars_userPower, withAo1Vars_serverPower,
    withAo1Vars_userFreq, withAo1Vars_serverFreq, withAo1Vars_delayAux]
  refine ⟨⟨?_, hrow, fun n ↦ ⟨hφge n, hφle n⟩, ?_, hpu_le, ?_, hfu_le, ?_,
    hbw_nn, hpu_nn, hps_nn, hfu_nn, hfs_nn, hT_le⟩, hbw, hpu, hps, hfu, hfs⟩
  · intro n m; exact (binary_iff_mul_sub_one_eq_zero _).mpr (hbin n m)
  · intro m; simpa only [mul_comm (x₁ _ m)] using hb_le m
  · intro m; simpa only [mul_comm (x₁ _ m)] using hps_le m
  · intro m; simpa only [mul_comm (x₁ _ m)] using hfs_le m

/-- Wiring AO Part 1 from Problem `\mathcal{P}_1`: any feasible `(φ₁, x₁, T₁)` improving
`problemP1Objective` yields a valid `AoPart1StepValid` update after tightening `delayAux`. -/
theorem AoPart1StepValid.of_problemP1_le {N M : ℕ} [NeZero N] [NeZero M]
    {P : SystemParams N M} {y : ℝ} (hP : P.Valid) (hy : 0 ≤ y) {a₀ : Allocation N M}
    (ha₀ : IsFeasiblePositiveRates P a₀) {φ₁ : Fin N → ℝ} {x₁ : Fin N → Fin M → ℝ} {T₁ : ℝ}
    (h1 : IsFeasibleP1 P (withAo1Vars a₀ φ₁ x₁ T₁))
    (hobj : problemP1Objective P y (withAo1Vars a₀ φ₁ x₁ T₁) ≤
      problemP1Objective P y { a₀ with delayAux := totalDelay P a₀ }) :
    AoPart1StepValid P y a₀
      { withAo1Vars a₀ φ₁ x₁ T₁ with delayAux := totalDelay P (withAo1Vars a₀ φ₁ x₁ T₁) } := by
  let a1 := withAo1Vars a₀ φ₁ x₁ T₁
  have ha1 : IsFeasiblePositiveRates P a1 :=
    isFeasiblePositiveRates_withAo1Vars_of_isFeasibleP1 ha₀ h1
  have hsum0 : ∀ n, ∑ m, ({ a₀ with delayAux := totalDelay P a₀ }).assoc n m = 1 := ha₀.1.2.1
  have hsum1 : ∀ n, ∑ m, a1.assoc n m = 1 := ha1.1.2.1
  have hobj_dink : dinkelbachObjective P y { a₀ with delayAux := totalDelay P a₀ } ≤
      dinkelbachObjective P y a1 := by
    rw [problemP1Objective_eq_neg_dinkelbachObjective P y a1 hsum1,
      problemP1Objective_eq_neg_dinkelbachObjective P y _ hsum0] at hobj
    linarith
  have htight := dinkelbachObjective_le_with_totalDelay ha1.1 hy
    (le_of_lt hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  exact ⟨withTotalDelay_isFeasiblePositiveRates ha1, withAo1Vars_bandwidth a₀ φ₁ x₁ T₁,
    withAo1Vars_userPower a₀ φ₁ x₁ T₁, withAo1Vars_serverPower a₀ φ₁ x₁ T₁,
    withAo1Vars_userFreq a₀ φ₁ x₁ T₁, withAo1Vars_serverFreq a₀ φ₁ x₁ T₁, rfl,
    le_trans hobj_dink htight⟩

/-- Wiring AO Part 1 directly from Theorem 1 (QCQP Problem `\mathcal{P}_2`): any feasible
`(Q₁, T₁)` improving `qcqpObjValue` yields a valid `AoPart1StepValid` update. -/
theorem AoPart1StepValid.of_qcqp_le {N M : ℕ} [NeZero N] [NeZero M]
    {P : SystemParams N M} {y : ℝ} (hP : P.Valid) (hy : 0 ≤ y) {a₀ : Allocation N M}
    (ha₀ : IsFeasiblePositiveRates P a₀) {Q₁ : Ao1Idx N M → ℝ} {T₁ : ℝ}
    (h2 : IsFeasibleP2 P a₀ Q₁ T₁)
    (hobj : qcqpObjValue P y a₀ Q₁ T₁ ≤
      qcqpObjValue P y a₀ (packAo1Vec a₀.offload a₀.assoc) (totalDelay P a₀)) :
    let a1 := withAo1Vars a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
    AoPart1StepValid P y a₀ { a1 with delayAux := totalDelay P a1 } := by
  intro a1
  obtain ⟨hobj1, hiff1⟩ := theorem1_qcqp_bijection P y a₀ Q₁ T₁
  have h0bij := (theorem1_qcqp_bijection P y a₀
    (packAo1Vec a₀.offload a₀.assoc) (totalDelay P a₀)).1
  have ha0eq : withAo1Vars a₀ (unpackAo1Offload (packAo1Vec a₀.offload a₀.assoc))
      (unpackAo1Assoc (packAo1Vec a₀.offload a₀.assoc)) (totalDelay P a₀) =
      { a₀ with delayAux := totalDelay P a₀ } := by
    ext <;> simp
  rw [ha0eq] at h0bij
  have hobj_p1 : problemP1Objective P y a1 ≤
      problemP1Objective P y { a₀ with delayAux := totalDelay P a₀ } := by
    rw [← hobj1, ← h0bij]
    exact hobj
  exact AoPart1StepValid.of_problemP1_le hP hy ha₀ (hiff1.mp h2) hobj_p1

/-- Wiring AO Part 1 directly from Theorem 2 (rank-1 SDR Problem `\mathcal{P}_3`): any feasible
rank-1 solution `(homogenizeGram Q₁, T₁)` improving `Matrix.trace (sdrObjMatP1 * S)` yields a
valid `AoPart1StepValid` update. -/
theorem AoPart1StepValid.of_sdr_rank1_le {N M : ℕ} [NeZero N] [NeZero M]
    {P : SystemParams N M} {y : ℝ} (hP : P.Valid) (hy : 0 ≤ y) {a₀ : Allocation N M}
    (ha₀ : IsFeasiblePositiveRates P a₀) {Q₁ : Ao1Idx N M → ℝ} {T₁ : ℝ}
    (h3 : IsFeasibleP3 P a₀ (Optimization.homogenizeGram Q₁) T₁)
    (hobj : Matrix.trace (sdrObjMatP1 P y a₀ T₁ * Optimization.homogenizeGram Q₁) ≤
      Matrix.trace (sdrObjMatP1 P y a₀ (totalDelay P a₀) *
        Optimization.homogenizeGram (packAo1Vec a₀.offload a₀.assoc))) :
    let a1 := withAo1Vars a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
    AoPart1StepValid P y a₀ { a1 with delayAux := totalDelay P a1 } := by
  obtain ⟨htr1, hiff3⟩ := theorem2_sdr_lifting_and_rank1_iff P y a₀ Q₁ T₁
  have htr0 := (theorem2_sdr_lifting_and_rank1_iff P y a₀
    (packAo1Vec a₀.offload a₀.assoc) (totalDelay P a₀)).1
  rw [htr1, htr0] at hobj
  exact AoPart1StepValid.of_qcqp_le hP hy ha₀ (hiff3.mp h3) hobj

/-- Any continuous resource vector `v₁ ∈ IsFeasibleAoPart2 P a_mid.assoc a_mid.offload` applied to
an `IsFeasiblePositiveRates` allocation `a_mid` preserves full `IsFeasiblePositiveRates`. -/
theorem isFeasiblePositiveRates_mkAllocation_of_mem_isFeasibleAoPart2 {N M : ℕ}
    {P : SystemParams N M} {a_mid : Allocation N M} (ha_mid : IsFeasiblePositiveRates P a_mid)
    {v₁ : ResourceVars N M} (hv₁ : v₁ ∈ IsFeasibleAoPart2 P a_mid.assoc a_mid.offload) :
    IsFeasiblePositiveRates P (mkAllocation a_mid.assoc a_mid.offload v₁) := by
  rw [mem_isFeasibleAoPart2_iff, mem_positiveResourceDomain_iff] at hv₁
  obtain ⟨⟨hbw, hpu, hps, hfu, hfs⟩, hb_le, hpu_le, hps_le, hfu_le, hfs_le, hT_le⟩ := hv₁
  simp only [isFeasiblePositiveRates_iff, isFeasibleProb1_iff, mkAllocation_assoc,
    mkAllocation_offload, mkAllocation_bandwidth, mkAllocation_userPower, mkAllocation_serverPower,
    mkAllocation_userFreq, mkAllocation_serverFreq, mkAllocation_delayAux]
  refine ⟨⟨ha_mid.1.1, ha_mid.1.2.1, ha_mid.1.2.2.1, hb_le, hpu_le, hps_le, hfu_le, hfs_le,
    fun n m ↦ le_of_lt (hbw n m), fun n ↦ le_of_lt (hpu n), fun n m ↦ le_of_lt (hps n m),
    fun n ↦ le_of_lt (hfu n), fun n m ↦ le_of_lt (hfs n m), hT_le⟩,
    hbw, hpu, hps, hfu, hfs⟩

/-- Wiring AO Part 2 directly from `AoPart2Fractional`: any feasible resource vector
`v₁ ∈ IsFeasibleAoPart2 P a_mid.assoc a_mid.offload` improving the concave active-pair surrogate
`aoPart2ActiveSurrogateObj` yields a valid `AoPart2StepValid` update after tightening `delayAux`. -/
theorem AoPart2StepValid.of_activeSurrogate_le {N M : ℕ} [NeZero N] [NeZero M]
    {P : SystemParams N M} {y : ℝ} (hP : P.Valid) (hy : 0 ≤ y) {a_mid : Allocation N M}
    (ha_mid : IsFeasiblePositiveRates P a_mid) {v₁ : ResourceVars N M}
    (hv₁ : v₁ ∈ IsFeasibleAoPart2 P a_mid.assoc a_mid.offload)
    (hstep : aoPart2ActiveSurrogateObj P y
        (fpOptWeight1 P { a_mid with delayAux := totalDelay P a_mid })
        (fpOptWeight2 P { a_mid with delayAux := totalDelay P a_mid })
        { a_mid with delayAux := totalDelay P a_mid } ≤
      aoPart2ActiveSurrogateObj P y
        (fpOptWeight1 P { a_mid with delayAux := totalDelay P a_mid })
        (fpOptWeight2 P { a_mid with delayAux := totalDelay P a_mid })
        (mkAllocation a_mid.assoc a_mid.offload v₁)) :
    let a₁ := mkAllocation a_mid.assoc a_mid.offload v₁
    AoPart2StepValid P y a_mid { a₁ with delayAux := totalDelay P a₁ } := by
  intro a₁
  have ha₁ : IsFeasiblePositiveRates P a₁ :=
    isFeasiblePositiveRates_mkAllocation_of_mem_isFeasibleAoPart2 ha_mid hv₁
  have hmidT : IsFeasiblePositiveRates P { a_mid with delayAux := totalDelay P a_mid } :=
    withTotalDelay_isFeasiblePositiveRates ha_mid
  have hmono := aoPart2_iteration_monotone hP hy hmidT ha₁
    (mkAllocation_assoc a_mid.assoc a_mid.offload v₁)
    (mkAllocation_offload a_mid.assoc a_mid.offload v₁) hstep
  rw [aoPart2Objective_eq_dinkelbachObjective P y _ hmidT.1.2.1,
    aoPart2Objective_eq_dinkelbachObjective P y a₁ ha₁.1.2.1] at hmono
  have htight := dinkelbachObjective_le_with_totalDelay ha₁.1 hy
    (le_of_lt hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  exact ⟨withTotalDelay_isFeasiblePositiveRates ha₁,
    mkAllocation_assoc a_mid.assoc a_mid.offload v₁,
    mkAllocation_offload a_mid.assoc a_mid.offload v₁, rfl, le_trans hmono htight⟩

/-! ### Algorithm 1 Iteration Dynamics and Monotone SCR Convergence -/

/-- One outer iteration of Algorithm 1 (`\label{algo:AO}`, `main.tex` lines 359–363), advancing
the allocation via `step` and updating `y^{(i+1)} := serviceCostRatio P a^{(i+1)}`. -/
noncomputable def dashfStep {N M : ℕ} (P : SystemParams N M)
    (step : ℝ → Allocation N M → Allocation N M) (s : DashfState N M) : DashfState N M :=
  let a' := step s.paramY s.alloc
  { alloc := a', paramY := serviceCostRatio P a' }

lemma dashfStep_def {N M : ℕ} (P : SystemParams N M)
    (step : ℝ → Allocation N M → Allocation N M) (s : DashfState N M) :
    dashfStep P step s =
      { alloc := step s.paramY s.alloc,
        paramY := serviceCostRatio P (step s.paramY s.alloc) } := by
  rw [dashfStep]

@[simp]
lemma dashfStep_alloc {N M : ℕ} (P : SystemParams N M)
    (step : ℝ → Allocation N M → Allocation N M) (s : DashfState N M) :
    (dashfStep P step s).alloc = step s.paramY s.alloc := by
  rw [dashfStep]

@[simp]
lemma dashfStep_paramY {N M : ℕ} (P : SystemParams N M)
    (step : ℝ → Allocation N M → Allocation N M) (s : DashfState N M) :
    (dashfStep P step s).paramY = serviceCostRatio P (step s.paramY s.alloc) := by
  rw [dashfStep]

/-- `k`-fold iteration of Algorithm 1 starting from initial state `s₀`. -/
noncomputable def dashfIterate {N M : ℕ} (P : SystemParams N M)
    (step : ℝ → Allocation N M → Allocation N M) (s₀ : DashfState N M) : ℕ → DashfState N M
  | 0 => s₀
  | k + 1 => dashfStep P step (dashfIterate P step s₀ k)

@[simp]
lemma dashfIterate_zero {N M : ℕ} (P : SystemParams N M)
    (step : ℝ → Allocation N M → Allocation N M) (s₀ : DashfState N M) :
    dashfIterate P step s₀ 0 = s₀ := by
  rw [dashfIterate]

@[simp]
lemma dashfIterate_succ {N M : ℕ} (P : SystemParams N M)
    (step : ℝ → Allocation N M → Allocation N M) (s₀ : DashfState N M) (k : ℕ) :
    dashfIterate P step s₀ (k + 1) = dashfStep P step (dashfIterate P step s₀ k) := by
  rw [dashfIterate]

/-- Single-step monotone SCR ascent of Algorithm 1 (`main.tex` line 363): if `s.paramY` equals
`serviceCostRatio P s.alloc` and `step` satisfies `DashfStepValid`, then
`s.paramY ≤ (dashfStep P step s).paramY`. -/
theorem dashf_scr_monotone_step {N M : ℕ} [NeZero N]
    {P : SystemParams N M} {step : ℝ → Allocation N M → Allocation N M} {s : DashfState N M}
    (hP : P.Valid) (hs : IsFeasiblePositiveRates P s.alloc)
    (hy : s.paramY = serviceCostRatio P s.alloc)
    (hstep : DashfStepValid P s.paramY s.alloc (step s.paramY s.alloc)) :
    s.paramY ≤ (dashfStep P step s).paramY := by
  rcases s with ⟨a₀, y⟩
  simp only [dashfStep_paramY] at hy hstep ⊢
  subst hy
  obtain ⟨ha₁, hT₁, hobj⟩ := hstep
  rw [dinkelbachObjective_with_totalDelay,
    dinkelbachObjective_at_totalDelay P (serviceCostRatio P a₀) _ hT₁] at hobj
  rw [serviceCostRatio_apply]
  exact Optimization.dinkelbach_monotone_step
    (ne_of_gt (weightedCost_pos hP hs)) (weightedCost_pos hP ha₁) hobj

/-- Single-step strict SCR ascent of Algorithm 1 (`main.tex` line 363): whenever the updated
allocation `a₁ = step s.paramY s.alloc` is feasible with active epigraph
`a₁.delayAux = totalDelay P a₁` and strictly positive Dinkelbach objective
`0 < dinkelbachObjective P s.paramY a₁`, the SCR ratio strictly increases
(`s.paramY < (dashfStep P step s).paramY`). -/
theorem dashf_scr_strict_step {N M : ℕ} [NeZero N]
    {P : SystemParams N M} {step : ℝ → Allocation N M → Allocation N M} {s : DashfState N M}
    (hP : P.Valid)
    (hy : s.paramY = serviceCostRatio P s.alloc)
    (ha₁ : IsFeasiblePositiveRates P (step s.paramY s.alloc))
    (hT₁ : (step s.paramY s.alloc).delayAux = totalDelay P (step s.paramY s.alloc))
    (hstrict : 0 < dinkelbachObjective P s.paramY (step s.paramY s.alloc)) :
    s.paramY < (dashfStep P step s).paramY := by
  rcases s with ⟨a₀, y⟩
  dsimp only at hy
  simp only [dashfStep_paramY] at ha₁ hT₁ hstrict ⊢
  subst hy
  have hcost : 0 < weightedCost P (step (serviceCostRatio P a₀) a₀) := weightedCost_pos hP ha₁
  rw [dinkelbachObjective_at_totalDelay P _ _ hT₁, Optimization.dinkelbachSubproblem_apply,
    sub_pos, ← lt_div_iff₀ hcost, ← serviceCostRatio_apply] at hstrict
  exact hstrict

/-- End-to-end single-iteration DASHF SCR monotonicity directly connecting a QCQP (Theorem 1)
AO Part 1 improvement and an active-pair quadratic-transform (Section III-B) AO Part 2
improvement to `serviceCostRatio P a₀ ≤ serviceCostRatio P a₁`. -/
theorem dashf_full_ao_scr_monotone_step {N M : ℕ} [NeZero N] [NeZero M]
    {P : SystemParams N M} (hP : P.Valid) {a₀ : Allocation N M}
    (ha₀ : IsFeasiblePositiveRates P a₀)
    {Q₁ : Ao1Idx N M → ℝ} {T₁ : ℝ} (h2 : IsFeasibleP2 P a₀ Q₁ T₁)
    (hobj1 : qcqpObjValue P (serviceCostRatio P a₀) a₀ Q₁ T₁ ≤
      qcqpObjValue P (serviceCostRatio P a₀) a₀
        (packAo1Vec a₀.offload a₀.assoc) (totalDelay P a₀))
    {v₁ : ResourceVars N M}
    (hv₁ : v₁ ∈ IsFeasibleAoPart2 P (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁))
    (hobj2 :
      let a_mid_raw := withAo1Vars a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
      let a_mid := { a_mid_raw with delayAux := totalDelay P a_mid_raw }
      aoPart2ActiveSurrogateObj P (serviceCostRatio P a₀)
          (fpOptWeight1 P a_mid) (fpOptWeight2 P a_mid) a_mid ≤
        aoPart2ActiveSurrogateObj P (serviceCostRatio P a₀)
          (fpOptWeight1 P a_mid) (fpOptWeight2 P a_mid)
          (mkAllocation (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁) v₁)) :
    let a₁_raw := mkAllocation (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁) v₁
    serviceCostRatio P a₀ ≤ serviceCostRatio P { a₁_raw with delayAux := totalDelay P a₁_raw } := by
  intro a₁_raw
  let y := serviceCostRatio P a₀
  have hy_nonneg : 0 ≤ y := le_of_lt (serviceCostRatio_pos hP ha₀)
  let a_mid_raw := withAo1Vars a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
  let a_mid := { a_mid_raw with delayAux := totalDelay P a_mid_raw }
  have h1 : AoPart1StepValid P y a₀ a_mid :=
    AoPart1StepValid.of_qcqp_le hP hy_nonneg ha₀ h2 hobj1
  have hassoc : a_mid.assoc = unpackAo1Assoc Q₁ :=
    withAo1Vars_assoc a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
  have hoff : a_mid.offload = unpackAo1Offload Q₁ :=
    withAo1Vars_offload a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
  have hmid_eq : { a_mid with delayAux := totalDelay P a_mid } = a_mid := by ext <;> rfl
  have hv₁' : v₁ ∈ IsFeasibleAoPart2 P a_mid.assoc a_mid.offload := by
    rw [hassoc, hoff]; exact hv₁
  have h2_valid_raw := AoPart2StepValid.of_activeSurrogate_le hP hy_nonneg h1.1 hv₁' (by
    rw [hmid_eq, hassoc, hoff]; exact hobj2)
  have h2_valid : AoPart2StepValid P y a_mid { a₁_raw with delayAux := totalDelay P a₁_raw } := by
    simpa only [hassoc, hoff] using h2_valid_raw
  have hfull : DashfStepValid P y a₀ { a₁_raw with delayAux := totalDelay P a₁_raw } :=
    DashfStepValid.of_aoParts h1 h2_valid
  exact dashf_scr_monotone_step (step := fun _ _ ↦ { a₁_raw with delayAux := totalDelay P a₁_raw })
    (s := ⟨a₀, y⟩) hP ha₀ rfl hfull

private lemma fpNumerator1_pos_of_active {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    {n : Fin N} {m : Fin M} (hP : P.Valid) (ha : IsFeasiblePositiveRates P a)
    (hact : a.assoc n m * a.offload n ≠ 0) : 0 < fpNumerator1 P a n m := by
  obtain ⟨ha1, _, hpu, _, _, _⟩ := ha
  obtain ⟨hx01, _, hφ, _, _, _, _, _, _, _, _, _, _, _⟩ := ha1
  obtain ⟨_, _, _, _, _, _, _, hd, _, _, _, _, _, _, _, hωb, _, _, _, _⟩ := hP
  have hx_nonneg : 0 ≤ a.assoc n m := by rcases hx01 n m with h0 | h1 <;> linarith
  have hprod_pos : 0 < a.assoc n m * a.offload n :=
    lt_of_le_of_ne (mul_nonneg hx_nonneg (hφ n).1) (Ne.symm hact)
  have hpu0 := hpu n; have hd0 := hd n; rw [fpNumerator1_apply]
  rw [show a.userPower n * a.assoc n m * a.offload n * P.adapterSize n * P.bitWidth =
    a.userPower n * (a.assoc n m * a.offload n) * P.adapterSize n * P.bitWidth by ring]
  positivity

private lemma fpNumerator2_pos_of_active {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    {n : Fin N} {m : Fin M} (hP : P.Valid) (ha : IsFeasiblePositiveRates P a)
    (hact : a.assoc n m * (1 - a.offload n) ≠ 0) : 0 < fpNumerator2 P a n m := by
  obtain ⟨ha1, _, _, hps, _, _⟩ := ha
  obtain ⟨hx01, _, hφ, _, _, _, _, _, _, _, _, _, _, _⟩ := ha1
  obtain ⟨_, _, _, _, _, _, _, hd, _, _, _, _, _, _, _, hωb, _, _, _, _⟩ := hP
  have hx_nonneg : 0 ≤ a.assoc n m := by rcases hx01 n m with h0 | h1 <;> linarith
  have hφ1_nonneg : 0 ≤ 1 - a.offload n := by linarith [(hφ n).2]
  have hprod_pos : 0 < a.assoc n m * (1 - a.offload n) :=
    lt_of_le_of_ne (mul_nonneg hx_nonneg hφ1_nonneg) (Ne.symm hact)
  have hps0 := hps n m; have hd0 := hd n; rw [fpNumerator2_apply]
  rw [show a.serverPower n m * a.assoc n m * (1 - a.offload n) * P.adapterSize n * P.bitWidth =
    a.serverPower n m * (a.assoc n m * (1 - a.offload n)) * P.adapterSize n * P.bitWidth by ring]
  positivity

/-- End-to-end single-iteration strict DASHF SCR ascent: under the hypotheses of
`dashf_full_ao_scr_monotone_step`, if either AO Part 1 strictly decreases the QCQP objective
`qcqpObjValue` or AO Part 2 strictly increases the active-pair surrogate
`aoPart2ActiveSurrogateObj`, then `serviceCostRatio P a₀ < serviceCostRatio P a₁`. -/
theorem dashf_full_ao_scr_strict_step {N M : ℕ} [NeZero N] [NeZero M]
    {P : SystemParams N M} (hP : P.Valid) {a₀ : Allocation N M}
    (ha₀ : IsFeasiblePositiveRates P a₀)
    {Q₁ : Ao1Idx N M → ℝ} {T₁ : ℝ} (h2 : IsFeasibleP2 P a₀ Q₁ T₁)
    (hobj1 : qcqpObjValue P (serviceCostRatio P a₀) a₀ Q₁ T₁ ≤
      qcqpObjValue P (serviceCostRatio P a₀) a₀
        (packAo1Vec a₀.offload a₀.assoc) (totalDelay P a₀))
    {v₁ : ResourceVars N M}
    (hv₁ : v₁ ∈ IsFeasibleAoPart2 P (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁))
    (hobj2 :
      let a_mid_raw := withAo1Vars a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
      let a_mid := { a_mid_raw with delayAux := totalDelay P a_mid_raw }
      aoPart2ActiveSurrogateObj P (serviceCostRatio P a₀)
          (fpOptWeight1 P a_mid) (fpOptWeight2 P a_mid) a_mid ≤
        aoPart2ActiveSurrogateObj P (serviceCostRatio P a₀)
          (fpOptWeight1 P a_mid) (fpOptWeight2 P a_mid)
          (mkAllocation (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁) v₁))
    (hstrict :
      let a_mid_raw := withAo1Vars a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
      let a_mid := { a_mid_raw with delayAux := totalDelay P a_mid_raw }
      qcqpObjValue P (serviceCostRatio P a₀) a₀ Q₁ T₁ <
          qcqpObjValue P (serviceCostRatio P a₀) a₀
            (packAo1Vec a₀.offload a₀.assoc) (totalDelay P a₀) ∨
        aoPart2ActiveSurrogateObj P (serviceCostRatio P a₀)
            (fpOptWeight1 P a_mid) (fpOptWeight2 P a_mid) a_mid <
          aoPart2ActiveSurrogateObj P (serviceCostRatio P a₀)
            (fpOptWeight1 P a_mid) (fpOptWeight2 P a_mid)
            (mkAllocation (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁) v₁)) :
    let a₁_raw := mkAllocation (unpackAo1Assoc Q₁) (unpackAo1Offload Q₁) v₁
    serviceCostRatio P a₀ < serviceCostRatio P { a₁_raw with delayAux := totalDelay P a₁_raw } := by
  intro a₁_raw
  let y := serviceCostRatio P a₀
  have hy_nonneg : 0 ≤ y := le_of_lt (serviceCostRatio_pos hP ha₀)
  have hωt : 0 ≤ P.delayWeight := le_of_lt hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let a_mid_raw := withAo1Vars a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
  let a_mid := { a_mid_raw with delayAux := totalDelay P a_mid_raw }
  have h1 : AoPart1StepValid P y a₀ a_mid :=
    AoPart1StepValid.of_qcqp_le hP hy_nonneg ha₀ h2 hobj1
  have hassoc : a_mid.assoc = unpackAo1Assoc Q₁ :=
    withAo1Vars_assoc a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
  have hoff : a_mid.offload = unpackAo1Offload Q₁ :=
    withAo1Vars_offload a₀ (unpackAo1Offload Q₁) (unpackAo1Assoc Q₁) T₁
  have hmid_eq : { a_mid with delayAux := totalDelay P a_mid } = a_mid := by ext <;> rfl
  have hv₁' : v₁ ∈ IsFeasibleAoPart2 P a_mid.assoc a_mid.offload := by
    rw [hassoc, hoff]; exact hv₁
  have h2_valid_raw := AoPart2StepValid.of_activeSurrogate_le hP hy_nonneg h1.1 hv₁' (by
    rw [hmid_eq, hassoc, hoff]; exact hobj2)
  have h2_valid : AoPart2StepValid P y a_mid { a₁_raw with delayAux := totalDelay P a₁_raw } := by
    simpa only [hassoc, hoff] using h2_valid_raw
  have hfull : DashfStepValid P y a₀ { a₁_raw with delayAux := totalDelay P a₁_raw } :=
    DashfStepValid.of_aoParts h1 h2_valid
  have hzero : dinkelbachObjective P y { a₀ with delayAux := totalDelay P a₀ } = 0 := by
    rw [dinkelbachObjective_with_totalDelay, Optimization.dinkelbachSubproblem_apply,
      show y = serviceCostRatio P a₀ from rfl, serviceCostRatio_apply,
      div_mul_cancel₀ _ (ne_of_gt (weightedCost_pos hP ha₀)), sub_self]
  have hpos_dink :
      0 < dinkelbachObjective P y { a₁_raw with delayAux := totalDelay P a₁_raw } := by
    rcases hstrict with hlt1 | hlt2
    · obtain ⟨hobj1_bij, hiff1⟩ := theorem1_qcqp_bijection P y a₀ Q₁ T₁
      have h0bij := (theorem1_qcqp_bijection P y a₀
        (packAo1Vec a₀.offload a₀.assoc) (totalDelay P a₀)).1
      have ha0eq : withAo1Vars a₀ (unpackAo1Offload (packAo1Vec a₀.offload a₀.assoc))
          (unpackAo1Assoc (packAo1Vec a₀.offload a₀.assoc)) (totalDelay P a₀) =
          { a₀ with delayAux := totalDelay P a₀ } := by
        ext <;> simp
      rw [ha0eq] at h0bij
      have ha_mid_raw : IsFeasiblePositiveRates P a_mid_raw :=
        isFeasiblePositiveRates_withAo1Vars_of_isFeasibleP1 ha₀ (hiff1.mp h2)
      have hobj_p1 : problemP1Objective P y a_mid_raw <
          problemP1Objective P y { a₀ with delayAux := totalDelay P a₀ } := by
        rw [← hobj1_bij, ← h0bij]; exact hlt1
      rw [problemP1Objective_eq_neg_dinkelbachObjective P y a_mid_raw ha_mid_raw.1.2.1,
        problemP1Objective_eq_neg_dinkelbachObjective P y { a₀ with delayAux := totalDelay P a₀ }
          ha₀.1.2.1] at hobj_p1
      have htight := dinkelbachObjective_le_with_totalDelay ha_mid_raw.1 hy_nonneg hωt
      have hmid_le := h2_valid.2.2.2.2
      rw [hmid_eq] at hmid_le
      linarith
    · have ha₁_raw : IsFeasiblePositiveRates P a₁_raw := by
        simpa only [hassoc, hoff] using
          isFeasiblePositiveRates_mkAllocation_of_mem_isFeasibleAoPart2 h1.1 hv₁'
      have heq_mid : aoPart2Objective P y a_mid =
          aoPart2ActiveSurrogateObj P y (fpOptWeight1 P a_mid) (fpOptWeight2 P a_mid) a_mid :=
        (aoPart2ActiveSurrogateObj_eq_aoPart2Objective_opt hP y h1.1).symm
      have hz1 : ∀ n m, a₁_raw.assoc n m * a₁_raw.offload n ≠ 0 →
          0 < fpOptWeight1 P a_mid n m := by
        intro n m hact
        have hassoc1 : a₁_raw.assoc = a_mid.assoc := by
          rw [hassoc]; exact mkAllocation_assoc _ _ _
        have hoff1 : a₁_raw.offload = a_mid.offload := by
          rw [hoff]; exact mkAllocation_offload _ _ _
        rw [hassoc1, hoff1] at hact
        exact fpOptWeight1_pos (fpNumerator1_pos_of_active hP h1.1 hact)
          (uplinkRate_pos (hP.2.2.2.2.2.2.1 n m) hP.1 (h1.1.2.1 n m) (h1.1.2.2.1 n))
      have hz2 : ∀ n m, a₁_raw.assoc n m * (1 - a₁_raw.offload n) ≠ 0 →
          0 < fpOptWeight2 P a_mid n m := by
        intro n m hact
        have hassoc1 : a₁_raw.assoc = a_mid.assoc := by
          rw [hassoc]; exact mkAllocation_assoc _ _ _
        have hoff1 : a₁_raw.offload = a_mid.offload := by
          rw [hoff]; exact mkAllocation_offload _ _ _
        rw [hassoc1, hoff1] at hact
        exact fpOptWeight2_pos (fpNumerator2_pos_of_active hP h1.1 hact)
          (downlinkRate_pos (hP.2.2.2.2.2.2.1 n m) hP.1 (h1.1.2.1 n m) (h1.1.2.2.2.1 n m))
      have hle_raw : aoPart2ActiveSurrogateObj P y (fpOptWeight1 P a_mid) (fpOptWeight2 P a_mid)
          a₁_raw ≤ aoPart2Objective P y a₁_raw :=
        aoPart2ActiveSurrogateObj_le_aoPart2Objective hP hy_nonneg
          ha₁_raw.2.1 ha₁_raw.2.2.1 ha₁_raw.2.2.2.1 hz1 hz2
      have hlt_ao : aoPart2Objective P y a_mid < aoPart2Objective P y a₁_raw := by
        linarith
      rw [aoPart2Objective_eq_dinkelbachObjective P y a_mid h1.1.1.2.1,
        aoPart2Objective_eq_dinkelbachObjective P y a₁_raw ha₁_raw.1.2.1] at hlt_ao
      have htight := dinkelbachObjective_le_with_totalDelay ha₁_raw.1 hy_nonneg hωt
      have h1_le := h1.2.2.2.2.2.2.2
      linarith
  exact dashf_scr_strict_step
    (step := fun _ _ ↦ { a₁_raw with delayAux := totalDelay P a₁_raw })
    (s := ⟨a₀, y⟩) hP rfl hfull.1 hfull.2.1 hpos_dink

/-- Loop invariant across `k` iterations of Algorithm 1: every iterate preserves
`IsFeasiblePositiveRates` and maintains `paramY = serviceCostRatio P alloc`. -/
theorem dashfIterate_invariant {N M : ℕ} {P : SystemParams N M}
    {step : ℝ → Allocation N M → Allocation N M} {s₀ : DashfState N M}
    (hs₀ : IsFeasiblePositiveRates P s₀.alloc)
    (hy₀ : s₀.paramY = serviceCostRatio P s₀.alloc)
    (hvalid : ∀ y a, IsFeasiblePositiveRates P a → DashfStepValid P y a (step y a)) (k : ℕ) :
    IsFeasiblePositiveRates P (dashfIterate P step s₀ k).alloc ∧
      (dashfIterate P step s₀ k).paramY =
        serviceCostRatio P (dashfIterate P step s₀ k).alloc := by
  induction k with
  | zero => exact ⟨hs₀, hy₀⟩
  | succ k ih =>
    obtain ⟨hak, _⟩ := ih
    exact ⟨(hvalid _ _ hak).1, rfl⟩

/-- Adjacent-iterate SCR monotonicity `y^{(k)} ≤ y^{(k+1)}` for Algorithm 1. -/
theorem dashf_scr_monotone_succ {N M : ℕ} [NeZero N]
    {P : SystemParams N M} {step : ℝ → Allocation N M → Allocation N M} {s₀ : DashfState N M}
    (hP : P.Valid) (hs₀ : IsFeasiblePositiveRates P s₀.alloc)
    (hy₀ : s₀.paramY = serviceCostRatio P s₀.alloc)
    (hvalid : ∀ y a, IsFeasiblePositiveRates P a → DashfStepValid P y a (step y a)) (k : ℕ) :
    (dashfIterate P step s₀ k).paramY ≤ (dashfIterate P step s₀ (k + 1)).paramY := by
  obtain ⟨hak, hyk⟩ := dashfIterate_invariant hs₀ hy₀ hvalid k
  exact dashf_scr_monotone_step hP hak hyk (hvalid _ _ hak)

/-- Multi-iteration monotone SCR ascent `y^{(0)} ≤ y^{(1)} ≤ ... ≤ y^{(k)}` (`j ≤ k`) for
Algorithm 1. -/
theorem dashf_scr_monotone_iterate {N M : ℕ} [NeZero N]
    {P : SystemParams N M} {step : ℝ → Allocation N M → Allocation N M} {s₀ : DashfState N M}
    (hP : P.Valid) (hs₀ : IsFeasiblePositiveRates P s₀.alloc)
    (hy₀ : s₀.paramY = serviceCostRatio P s₀.alloc)
    (hvalid : ∀ y a, IsFeasiblePositiveRates P a → DashfStepValid P y a (step y a))
    {j k : ℕ} (hjk : j ≤ k) :
    (dashfIterate P step s₀ j).paramY ≤ (dashfIterate P step s₀ k).paramY := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact le_trans ih (dashf_scr_monotone_succ hP hs₀ hy₀ hvalid m)

/-- Stopping criterion `y^{(i+1)} / y^{(i)} - 1 ≤ ε` of Algorithm 1 (`main.tex` line 355). -/
def dashfStopCriterion (yPrev yNext ε : ℝ) : Prop :=
  yNext / yPrev - 1 ≤ ε

/-- Unfolding characterization of `dashfStopCriterion`. -/
lemma dashfStopCriterion_iff (yPrev yNext ε : ℝ) :
    dashfStopCriterion yPrev yNext ε ↔ yNext / yPrev - 1 ≤ ε := Iff.rfl

/-- When `y^{(i)} > 0`, the relative-improvement stopping criterion `y^{(i+1)} / y^{(i)} - 1 ≤ ε`
is equivalent to `y^{(i+1)} ≤ (1 + ε) * y^{(i)}`. -/
theorem dashfStopCriterion_iff_le_one_add_mul {yPrev yNext ε : ℝ} (hy : 0 < yPrev) :
    dashfStopCriterion yPrev yNext ε ↔ yNext ≤ (1 + ε) * yPrev := by
  rw [dashfStopCriterion, sub_le_iff_le_add', div_le_iff₀ hy]

end Papers.arxiv_2310_17872
