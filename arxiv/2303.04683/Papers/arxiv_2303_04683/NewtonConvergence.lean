module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Xinyu Zhou, Yang Li, Liangxin
   Qian, "Optimizing Utility-Energy Efficiency for the Metaverse over Wireless Networks under
   Physical Layer Security", arXiv:2303.04683 (v1), https://arxiv.org/abs/2303.04683. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04683.ModifiedNewton

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-User Full-Step Newton Convergence and Quantitative $\varepsilon$-Optimality

This module completes the analysis of Section 5.1, Section 5.2
(`\label{secproveP1v2}`, Algorithm 1 `\label{algo:MN}` and Theorem 1 `\label{thm:main}`), and
Appendix A of `arXiv:2303.04683v1` in the single-user ($N \le 1$) regime,
establishing global convergence and quantitative $\varepsilon$-global optimality for the repaired
full-step ($\zeta = 1$, $J_i = 0$) modified Newton / Dinkelbach iteration:

1. **Quantitative $\varepsilon$-Optimality Bound**:
   `FDMANetwork.weightedSumUEE_sub_le_of_isGlobalOptP3_subsingleton` bounds the $\mathbb{P}_1$
   suboptimality gap by $|\phi_{1,n}| / p_n^{\mathrm{cir}} \le \|\bm{\phi}\|_2 / p_n^{\mathrm{cir}}$
   at every $\mathbb{P}_3$ optimum when `[Subsingleton (Fin N)]`.
2. **Full-Step ($\zeta = 1$) Trace Construction and Monotonicity**:
   `FDMANetwork.IsFullStepNewtonTrace`, `FDMANetwork.fullStepNewtonTrace_eq_optimal`,
   `FDMANetwork.monotone_weightedSumUEE_of_isFullStepNewtonTrace_subsingleton`, and
   `FDMANetwork.exists_fullStepNewtonTrace_subsingleton` construct the full-step iteration from
   any positive-utility feasible point and prove monotone objective improvement.
3. **Unconditional Single-User Global Convergence & Non-Vacuity Witness**:
   `FDMANetwork.tendsto_and_globalOpt_of_isFullStepNewtonTrace_singleUser` proves
   $\|\bm{\phi}\|_2 \to 0$, quantitative $\varepsilon$-global optimality for $\mathbb{P}_1$, and
   primal/objective convergence to a global optimum of $\mathbb{P}_1$ and $\mathbb{P}_2$,
   instantiated on a non-degenerate positive-eavesdropper Metaverse network in
   `exists_intended_singleUser_fullStep_convergence`. Multi-user counterexamples to Appendix A Eq.
   and Algorithm 1 diagonal Armijo backtracking are formalized separately in
   `NewtonCounterexamples`.

## Main declarations

* `Papers.arxiv_2303_04683.FDMANetwork.abs_phi_le_residualNorm`
* `Papers.arxiv_2303_04683.FDMANetwork.weightedSumUEE_sub_le_of_isGlobalOptP3_subsingleton`
* `Papers.arxiv_2303_04683.FDMANetwork.IsFullStepNewtonTrace`,
  `FDMANetwork.fullStepNewtonTrace_eq_optimal`,
  `FDMANetwork.monotone_weightedSumUEE_of_isFullStepNewtonTrace_subsingleton`,
  `FDMANetwork.exists_fullStepNewtonTrace_subsingleton`,
  `FDMANetwork.tendsto_and_globalOpt_of_isFullStepNewtonTrace_singleUser`
* `Papers.arxiv_2303_04683.exists_intended_singleUser_fullStep_convergence`

## Source correspondence

* Section 5.1–§5.2 Algorithm 1 (`\label{algo:MN}`, lines 1393–1448) & Theorem 1 (`\label{thm:main}`,
  lines 1504–1515): `FDMANetwork.weightedSumUEE_sub_le_of_isGlobalOptP3_subsingleton`,
  `FDMANetwork.IsFullStepNewtonTrace`, `FDMANetwork.exists_fullStepNewtonTrace_subsingleton`,
  `FDMANetwork.tendsto_and_globalOpt_of_isFullStepNewtonTrace_singleUser`,
  `exists_intended_singleUser_fullStep_convergence`.

## Formalization Notes

* The unproved multi-user ($N \ge 2$) convergence claim of Theorem 1 and the
  diagonal Armijo line-search step (`\label{newton_method}`, line 1416) are refuted in
  `NewtonCounterexamples`; for $N = 1$, the full-step ($\zeta = 1$, $J_i = 0$) iteration converges
  globally to the optimum of $\mathbb{P}_1$ and $\mathbb{P}_2$ without Armijo backtracking.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_04683

/-! ### Single-User Full-Step ($\zeta = 1$) Convergence and $\varepsilon$-Optimality -/

namespace FDMANetwork

variable {N : ℕ}

/-- Componentwise bound $|\phi_{1,n}| \le \|\bm{\phi}\|_2$ and $|\phi_{2,n}| \le \|\bm{\phi}\|_2$
for the Euclidean residual norm. -/
theorem abs_phi_le_residualNorm (sys : FDMANetwork N) (p B β ν : Fin N → ℝ) (n : Fin N) :
    |sys.phi1 p B β n| ≤ sys.residualNorm p B β ν ∧
      |sys.phi2 p ν n| ≤ sys.residualNorm p B β ν := by
  have hterm : sys.phi1 p B β n ^ 2 + sys.phi2 p ν n ^ 2 ≤ sys.residualSqNorm p B β ν :=
    Finset.single_le_sum (f := fun k : Fin N ↦ sys.phi1 p B β k ^ 2 + sys.phi2 p ν k ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ n)
  rw [residualNorm_def]
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (sys.phi2 p ν n)])
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (sys.phi1 p B β n)])

/-- Quantitative single-user optimality gap bound: when `[Subsingleton (Fin N)]`, $\nu_n > 0$, and
$(\bm{p}, \bm{B})$ globally maximizes $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$, every feasible
allocation $(\bm{p}', \bm{B}')$ of $\mathbb{P}_1$ satisfies
`weightedSumUEE p' B' - weightedSumUEE p B ≤ |phi1 p B β n| / circuitPower n ≤
residualNorm p B β ν / circuitPower n`. -/
theorem weightedSumUEE_sub_le_of_isGlobalOptP3_subsingleton (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) [Subsingleton (Fin N)] {β ν p B : Fin N → ℝ} (n : Fin N)
    (hν : 0 < ν n) (hopt3 : sys.IsGlobalOptP3 β ν p B)
    {p' B' : Fin N → ℝ} (hfeas' : sys.IsFeasibleP1 p' B') :
    sys.weightedSumUEE p' B' - sys.weightedSumUEE p B ≤
        |sys.phi1 p B β n| / sys.circuitPower n ∧
      sys.weightedSumUEE p' B' ≤
        sys.weightedSumUEE p B + sys.residualNorm p B β ν / sys.circuitPower n := by
  have hpcir : 0 < sys.circuitPower n := hwf.circuitPower_pos n
  have hden_p : 0 < p n + sys.circuitPower n := sys.add_circuitPower_pos hwf n (hopt3.1.1 n)
  have hden_p' : 0 < p' n + sys.circuitPower n := sys.add_circuitPower_pos hwf n (hfeas'.1 n)
  have hobj_single : ∀ q C : Fin N → ℝ,
      sys.weightedSumUEE q C =
        sys.weightedUtility n (q n) (C n) / (q n + sys.circuitPower n) := fun q C ↦ by
    simp only [weightedSumUEE_def, priorityWeight_mul_userUEE]
    exact Finset.sum_eq_single n (fun k _ hkn ↦ absurd (Subsingleton.elim k n) hkn)
      (fun hnot ↦ absurd (Finset.mem_univ n) hnot)
  have hP3_single : ∀ q C : Fin N → ℝ,
      sys.objP3 β ν q C =
        ν n * (sys.weightedUtility n (q n) (C n) - β n * (q n + sys.circuitPower n)) := fun q C ↦ by
    rw [objP3_def, Finset.sum_eq_single n (fun k _ hkn ↦ absurd (Subsingleton.elim k n) hkn)
      (fun hnot ↦ absurd (Finset.mem_univ n) hnot), parametricTermP3_def]
  have hle3 := hopt3.2 p' B' hfeas'
  rw [hP3_single, hP3_single] at hle3
  have hterm_le :
      sys.weightedUtility n (p' n) (B' n) - β n * (p' n + sys.circuitPower n) ≤
        -sys.phi1 p B β n := by
    have h1 := le_of_mul_le_mul_left hle3 hν
    linarith [sys.phi1_def p B β n]
  have hgap :
      sys.weightedSumUEE p' B' - sys.weightedSumUEE p B ≤
        |sys.phi1 p B β n| / sys.circuitPower n := by
    rw [hobj_single p' B', hobj_single p B]
    have hβ_eq : β n - sys.weightedUtility n (p n) (B n) / (p n + sys.circuitPower n) =
        sys.phi1 p B β n / (p n + sys.circuitPower n) := by
      rw [phi1_def]; field_simp [hden_p.ne']; ring
    have hp'_step :
        sys.weightedUtility n (p' n) (B' n) / (p' n + sys.circuitPower n) - β n ≤
          (-sys.phi1 p B β n) / (p' n + sys.circuitPower n) := by
      rw [show sys.weightedUtility n (p' n) (B' n) / (p' n + sys.circuitPower n) - β n =
        (sys.weightedUtility n (p' n) (B' n) - β n * (p' n + sys.circuitPower n)) /
          (p' n + sys.circuitPower n) by field_simp [hden_p'.ne']]
      exact div_le_div_of_nonneg_right hterm_le hden_p'.le
    rcases le_or_gt (sys.phi1 p B β n) 0 with hneg | hpos
    · have h1 : (-sys.phi1 p B β n) / (p' n + sys.circuitPower n) ≤
          |sys.phi1 p B β n| / sys.circuitPower n := by
        rw [abs_of_nonpos hneg]
        exact div_le_div_of_nonneg_left (neg_nonneg.mpr hneg) hpcir (by linarith [hfeas'.1 n])
      have h2 : β n - sys.weightedUtility n (p n) (B n) / (p n + sys.circuitPower n) ≤ 0 := by
        rw [hβ_eq]; exact div_nonpos_of_nonpos_of_nonneg hneg hden_p.le
      linarith
    · have h1 : (-sys.phi1 p B β n) / (p' n + sys.circuitPower n) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden_p'.le
      have h2 : β n - sys.weightedUtility n (p n) (B n) / (p n + sys.circuitPower n) ≤
          |sys.phi1 p B β n| / sys.circuitPower n := by
        rw [hβ_eq, abs_of_pos hpos]
        exact div_le_div_of_nonneg_left hpos.le hpcir (by linarith [hopt3.1.1 n])
      linarith
  have hres_le :
      |sys.phi1 p B β n| / sys.circuitPower n ≤ sys.residualNorm p B β ν / sys.circuitPower n :=
    div_le_div_of_nonneg_right (sys.abs_phi_le_residualNorm p B β ν n).1 hpcir.le
  exact ⟨hgap, by linarith⟩

/-- Execution trace of the repaired full-step ($\zeta = 1$) modified Newton / Dinkelbach parametric
iteration initialized at $(\bm{p}_0, \bm{B}_0) \in \mathrm{feasibleSetP1}$. -/
def IsFullStepNewtonTrace (sys : FDMANetwork N)
    (pSeq BSeq βSeq νSeq : ℕ → Fin N → ℝ) : Prop :=
  sys.IsFeasibleP1 (pSeq 0) (BSeq 0) ∧
    βSeq 0 = sys.algo1InitBeta (pSeq 0) (BSeq 0) ∧
    νSeq 0 = sys.algo1InitNu (pSeq 0) ∧
    ∀ i : ℕ,
      sys.IsGlobalOptP3 (βSeq i) (νSeq i) (pSeq (i + 1)) (BSeq (i + 1)) ∧
      βSeq (i + 1) = sys.newtonStepBeta (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) 1 ∧
      νSeq (i + 1) = sys.newtonStepNu (pSeq (i + 1)) (νSeq i) 1

/-- Definitional unfolding of `FDMANetwork.IsFullStepNewtonTrace`. -/
theorem isFullStepNewtonTrace_def (sys : FDMANetwork N)
    (pSeq BSeq βSeq νSeq : ℕ → Fin N → ℝ) :
    sys.IsFullStepNewtonTrace pSeq BSeq βSeq νSeq =
      (sys.IsFeasibleP1 (pSeq 0) (BSeq 0) ∧
        βSeq 0 = sys.algo1InitBeta (pSeq 0) (BSeq 0) ∧
        νSeq 0 = sys.algo1InitNu (pSeq 0) ∧
        ∀ i : ℕ,
          sys.IsGlobalOptP3 (βSeq i) (νSeq i) (pSeq (i + 1)) (BSeq (i + 1)) ∧
          βSeq (i + 1) = sys.newtonStepBeta (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) 1 ∧
          νSeq (i + 1) = sys.newtonStepNu (pSeq (i + 1)) (νSeq i) 1) := rfl

/-- Logical equivalence unfolding `FDMANetwork.IsFullStepNewtonTrace`. -/
@[simp, grind =]
theorem isFullStepNewtonTrace_iff (sys : FDMANetwork N)
    (pSeq BSeq βSeq νSeq : ℕ → Fin N → ℝ) :
    sys.IsFullStepNewtonTrace pSeq BSeq βSeq νSeq ↔
      sys.IsFeasibleP1 (pSeq 0) (BSeq 0) ∧
        βSeq 0 = sys.algo1InitBeta (pSeq 0) (BSeq 0) ∧
        νSeq 0 = sys.algo1InitNu (pSeq 0) ∧
        ∀ i : ℕ,
          sys.IsGlobalOptP3 (βSeq i) (νSeq i) (pSeq (i + 1)) (BSeq (i + 1)) ∧
          βSeq (i + 1) = sys.newtonStepBeta (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) 1 ∧
          νSeq (i + 1) = sys.newtonStepNu (pSeq (i + 1)) (νSeq i) 1 := Iff.rfl

/-- Along any `IsFullStepNewtonTrace` on a well-formed network, every iterate `(pSeq i, BSeq i)` is
feasible for $\mathbb{P}_1$ and satisfies `βSeq i = optimalBeta (pSeq i) (BSeq i)` and
`νSeq i = optimalNu (pSeq i)`. -/
theorem fullStepNewtonTrace_eq_optimal (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {pSeq BSeq βSeq νSeq : ℕ → Fin N → ℝ}
    (htrace : sys.IsFullStepNewtonTrace pSeq BSeq βSeq νSeq) (i : ℕ) :
    sys.IsFeasibleP1 (pSeq i) (BSeq i) ∧
      βSeq i = sys.optimalBeta (pSeq i) (BSeq i) ∧
      νSeq i = sys.optimalNu (pSeq i) := by
  rcases htrace with ⟨hfeas0, hβ0, hν0, hstep⟩
  cases i with
  | zero => exact ⟨hfeas0, hβ0, hν0⟩
  | succ k =>
    obtain ⟨hopt3, hβ_step, hν_step⟩ := hstep k
    refine ⟨hopt3.1, ?_, ?_⟩
    · ext n; rw [hβ_step, sys.newtonStepBeta_one hwf _ _ _ n (hopt3.1.1 n)]
    · ext n; rw [hν_step, sys.newtonStepNu_one hwf _ _ n (hopt3.1.1 n)]

/-- Single-user monotonicity along any `IsFullStepNewtonTrace`: when `[Subsingleton (Fin N)]`,
$\phi_{1,n}(\bm{p}_{i+1}, \bm{B}_{i+1}, \bm{\beta}_i) \le 0$, each coordinate $\beta_{i,n}$ is
monotone non-decreasing, and `weightedSumUEE (pSeq i) (BSeq i)` is monotone non-decreasing. -/
theorem monotone_weightedSumUEE_of_isFullStepNewtonTrace_subsingleton (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) [Subsingleton (Fin N)]
    {pSeq BSeq βSeq νSeq : ℕ → Fin N → ℝ}
    (htrace : sys.IsFullStepNewtonTrace pSeq BSeq βSeq νSeq) :
    (∀ i : ℕ, sys.weightedSumUEE (pSeq i) (BSeq i) = ∑ n : Fin N, βSeq i n) ∧
      (∀ i : ℕ, ∀ n : Fin N, sys.phi1 (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) n ≤ 0) ∧
      (∀ i : ℕ, ∀ n : Fin N, βSeq i n ≤ βSeq (i + 1) n) ∧
      Monotone (fun i : ℕ ↦ sys.weightedSumUEE (pSeq i) (BSeq i)) := by
  have hobj_eq : ∀ i : ℕ, sys.weightedSumUEE (pSeq i) (BSeq i) = ∑ n : Fin N, βSeq i n := fun i ↦ by
    obtain ⟨_, hβ_i, _⟩ := sys.fullStepNewtonTrace_eq_optimal hwf htrace i
    rw [hβ_i, ← objP2_def, sys.objP2_optimalBeta_eq_weightedSumUEE]
  have hphi1_nonpos : ∀ i : ℕ, ∀ n : Fin N,
      sys.phi1 (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) n ≤ 0 := by
    intro i n
    obtain ⟨hfeas_i, hβ_i, hν_i⟩ := sys.fullStepNewtonTrace_eq_optimal hwf htrace i
    have hopt3 := (htrace.2.2.2 i).1
    have hself0 : sys.objP3 (βSeq i) (νSeq i) (pSeq i) (BSeq i) = 0 := by
      rw [objP3_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hden := (sys.add_circuitPower_pos hwf k (hfeas_i.1 k)).ne'
      rw [parametricTermP3_def, hβ_i, optimalBeta_def, div_mul_cancel₀ _ hden, sub_self, mul_zero]
    have hnext : sys.objP3 (βSeq i) (νSeq i) (pSeq (i + 1)) (BSeq (i + 1)) =
        νSeq i n * (-sys.phi1 (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) n) := by
      rw [objP3_def, Finset.sum_eq_single n (fun k _ hkn ↦ absurd (Subsingleton.elim k n) hkn)
        (fun hnot ↦ absurd (Finset.mem_univ n) hnot), parametricTermP3_def, phi1_def]
      ring
    have hle := hopt3.2 (pSeq i) (BSeq i) hfeas_i
    rw [hself0, hnext] at hle
    have hν_pos : 0 < νSeq i n := hν_i ▸ sys.optimalNu_pos hwf n (hfeas_i.1 n)
    linarith [nonneg_of_mul_nonneg_right hle hν_pos]
  have hβ_step_le : ∀ i : ℕ, ∀ n : Fin N, βSeq i n ≤ βSeq (i + 1) n := by
    intro i n
    have hopt3 := (htrace.2.2.2 i).1
    have hβ_next := (htrace.2.2.2 i).2.1
    have hden := sys.add_circuitPower_pos hwf n (hopt3.1.1 n)
    have hphi := hphi1_nonpos i n
    rw [hβ_next, newtonStepBeta_def, one_mul]
    linarith [div_nonpos_of_nonpos_of_nonneg hphi hden.le]
  have hmono : Monotone (fun i : ℕ ↦ sys.weightedSumUEE (pSeq i) (BSeq i)) := by
    refine monotone_nat_of_le_succ fun i ↦ ?_
    rw [hobj_eq i, hobj_eq (i + 1)]
    exact Finset.sum_le_sum fun n _ ↦ hβ_step_le i n
  exact ⟨hobj_eq, hphi1_nonpos, hβ_step_le, hmono⟩

/-- Existence of an infinite `IsFullStepNewtonTrace` from any initial feasible allocation
$(\bm{p}_0, \bm{B}_0)$ with strictly positive initial utility when `[Subsingleton (Fin N)]` and
$N > 0$. -/
theorem exists_fullStepNewtonTrace_subsingleton (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    [Subsingleton (Fin N)] (hN : 0 < N)
    (hstrict : ∀ n : Fin N, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (htend0 : ∀ n : Fin N, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    {p₀ B₀ : Fin N → ℝ} (hfeas₀ : sys.IsFeasibleP1 p₀ B₀)
    (hpos₀ : 0 < sys.weightedUtility ⟨0, hN⟩ (p₀ ⟨0, hN⟩) (B₀ ⟨0, hN⟩)) :
    ∃ pSeq BSeq βSeq νSeq : ℕ → Fin N → ℝ,
      pSeq 0 = p₀ ∧ BSeq 0 = B₀ ∧ sys.IsFullStepNewtonTrace pSeq BSeq βSeq νSeq := by
  let n₀ : Fin N := ⟨0, hN⟩
  let State := { q : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) //
    sys.IsFeasibleP1 q.1 q.2.1 ∧
      q.2.2.1 = sys.optimalBeta q.1 q.2.1 ∧
      q.2.2.2 = sys.optimalNu q.1 ∧
      0 < q.2.2.1 n₀ }
  have hβ0_pos : 0 < sys.optimalBeta p₀ B₀ n₀ :=
    div_pos hpos₀ (sys.add_circuitPower_pos hwf n₀ (hfeas₀.1 n₀))
  let s₀ : State := ⟨(p₀, B₀, sys.algo1InitBeta p₀ B₀, sys.algo1InitNu p₀),
    hfeas₀, rfl, rfl, hβ0_pos⟩
  have hnext : ∀ s : State,
      ∃ s' : State,
        sys.IsGlobalOptP3 s.1.2.2.1 s.1.2.2.2 s'.1.1 s'.1.2.1 ∧
        s'.1.2.2.1 = sys.newtonStepBeta s'.1.1 s'.1.2.1 s.1.2.2.1 1 ∧
        s'.1.2.2.2 = sys.newtonStepNu s'.1.1 s.1.2.2.2 1 := by
    intro ⟨⟨p, B, β, ν⟩, hfeas, hβ_eq, hν_eq, hβ_pos0⟩
    dsimp only at hfeas hβ_eq hν_eq hβ_pos0
    have hβ_pos : ∀ n : Fin N, 0 < β n := fun n ↦ Subsingleton.elim n n₀ ▸ hβ_pos0
    have hν_pos : ∀ n : Fin N, 0 < ν n := fun n ↦ hν_eq ▸ sys.optimalNu_pos hwf n (hfeas.1 n)
    obtain ⟨⟨pNext, BNext⟩, hopt3, _⟩ :=
      sys.existsUnique_isGlobalOptP3 hwf hcond1 hcond2 hN hstrict htend0 hbdry hβ_pos hν_pos
    dsimp only at hopt3
    let βNext : Fin N → ℝ := sys.newtonStepBeta pNext BNext β 1
    let νNext : Fin N → ℝ := sys.newtonStepNu pNext ν 1
    have hβNext_opt : βNext = sys.optimalBeta pNext BNext := by
      ext n; exact sys.newtonStepBeta_one hwf pNext BNext β n (hopt3.1.1 n)
    have hνNext_opt : νNext = sys.optimalNu pNext := by
      ext n; exact sys.newtonStepNu_one hwf pNext ν n (hopt3.1.1 n)
    have hself0 : sys.objP3 β ν p B = 0 := by
      rw [objP3_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hden := (sys.add_circuitPower_pos hwf k (hfeas.1 k)).ne'
      rw [parametricTermP3_def, hβ_eq, optimalBeta_def, div_mul_cancel₀ _ hden, sub_self, mul_zero]
    have hle := hopt3.2 p B hfeas
    rw [hself0, objP3_def, Finset.sum_eq_single n₀
      (fun k _ hkn ↦ absurd (Subsingleton.elim k n₀) hkn)
      (fun hnot ↦ absurd (Finset.mem_univ n₀) hnot), parametricTermP3_def] at hle
    have hterm_nn := nonneg_of_mul_nonneg_right hle (hν_pos n₀)
    have hden_next := sys.add_circuitPower_pos hwf n₀ (hopt3.1.1 n₀)
    have hβ_le_next : β n₀ ≤ βNext n₀ := by
      rw [hβNext_opt, optimalBeta_def, le_div_iff₀ hden_next]; linarith
    exact ⟨⟨(pNext, BNext, βNext, νNext), hopt3.1, hβNext_opt, hνNext_opt,
      lt_of_lt_of_le hβ_pos0 hβ_le_next⟩, hopt3, rfl, rfl⟩
  let stepFn : State → State := fun s ↦ (hnext s).choose
  let seq : ℕ → State := fun i ↦ Nat.rec s₀ (fun _ s ↦ stepFn s) i
  refine ⟨fun i ↦ (seq i).1.1, fun i ↦ (seq i).1.2.1,
    fun i ↦ (seq i).1.2.2.1, fun i ↦ (seq i).1.2.2.2, rfl, rfl,
    hfeas₀, rfl, rfl, fun i ↦ (hnext (seq i)).choose_spec⟩

private lemma utility_sublinear_upper_bound {sys : FDMANetwork 1}
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (htend0 : Tendsto (deriv (sys.utilityFun 0)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ {p B : ℝ}, 0 ≤ p → 0 < B → sys.minRate 0 ≤ sys.transmissionRate 0 p B →
      sys.weightedUtility 0 p B ≤ M + ε * p := by
  have hg := hwf.channelGain_pos 0
  have hσ := hwf.noisePSD_pos 0
  have hc := hwf.priorityWeight_pos 0
  have hlog2 := Real.log_pos one_lt_two
  set K : ℝ := sys.priorityWeight 0 * sys.channelGain 0 / (sys.noisePSD 0 * Real.log 2)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set δ : ℝ := ε / K
  have hδ_pos : 0 < δ := div_pos hε hK_pos
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htend0 (Iio_mem_nhds hδ_pos))
  set R₀ : ℝ := max R₁ 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_right R₁ 1)
  set C₀ : ℝ := max (sys.utilityFun 0 0) (sys.utilityFun 0 R₀)
  set M : ℝ := max (sys.priorityWeight 0 * C₀) 1
  refine ⟨M, lt_of_lt_of_le one_pos (le_max_right _ 1), fun {p B} hp hB hrate ↦ ?_⟩
  have hrs_nn : 0 ≤ sys.secrecyRate 0 p B :=
    (sys.secrecyRate_nonneg_of_condition1 hcond1 0 hrate).2
  set x : ℝ := sys.secrecyRate 0 p B
  have hfx_le : sys.utilityFun 0 x ≤ C₀ + δ * x := by
    rcases eq_or_lt_of_le hrs_nn with hx0 | hx_pos
    · rw [← hx0]; linarith [le_max_left (sys.utilityFun 0 0) (sys.utilityFun 0 R₀)]
    · rcases le_or_gt x R₀ with hx_le | hx_gt
      · have hm := hcond2.monotoneOn_Ioi 0 hx_pos hR₀_pos hx_le
        linarith [le_max_right (sys.utilityFun 0 0) (sys.utilityFun 0 R₀), mul_pos hδ_pos hx_pos]
      · have hcont : ContinuousOn (sys.utilityFun 0) (Icc R₀ x) := fun y hy ↦
          (hcond2.differentiableOn_Ioi 0 y (lt_of_lt_of_le hR₀_pos hy.1)).continuousAt
            |>.continuousWithinAt
        have hdiff : DifferentiableOn ℝ (sys.utilityFun 0) (Ioo R₀ x) := fun y hy ↦
          (hcond2.differentiableOn_Ioi 0 y (hR₀_pos.trans hy.1)).differentiableWithinAt
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (sys.utilityFun 0) hx_gt hcont hdiff
        have hξ_der : deriv (sys.utilityFun 0) ξ < δ :=
          hR₁ ξ ((le_max_left R₁ 1).trans hξ_mem.1.le)
        have hsub_le : sys.utilityFun 0 x - sys.utilityFun 0 R₀ ≤ δ * (x - R₀) := by
          have hm := mul_le_mul_of_nonneg_right hξ_der.le (sub_pos.mpr hx_gt).le
          rwa [hξ_eq, div_mul_cancel₀ _ (sub_pos.mpr hx_gt).ne'] at hm
        linarith [le_max_right (sys.utilityFun 0 0) (sys.utilityFun 0 R₀), mul_pos hδ_pos hR₀_pos]
  have hx_le_p : x ≤ (sys.channelGain 0 / (sys.noisePSD 0 * Real.log 2)) * p := by
    have hre_nn : 0 ≤ sys.eavesdropRate 0 := (hcond1 0).2.2
    have harg_pos : 0 < 1 + sys.channelGain 0 * p / (sys.noisePSD 0 * B) := by positivity
    have hlog_le := Real.log_le_sub_one_of_pos harg_pos
    have hmulB := mul_le_mul_of_nonneg_left
      (show Real.log (1 + sys.channelGain 0 * p / (sys.noisePSD 0 * B)) ≤
        sys.channelGain 0 * p / (sys.noisePSD 0 * B) by linarith) hB.le
    have hdiv := div_le_div_of_nonneg_right hmulB hlog2.le
    have hr_eq : sys.transmissionRate 0 p B =
        B * Real.log (1 + sys.channelGain 0 * p / (sys.noisePSD 0 * B)) / Real.log 2 := by
      rw [FDMANetwork.transmissionRate_def, Real.logb]; ring
    have hrhs_eq : B * (sys.channelGain 0 * p / (sys.noisePSD 0 * B)) / Real.log 2 =
        (sys.channelGain 0 / (sys.noisePSD 0 * Real.log 2)) * p := by
      field_simp [hB.ne', hσ.ne', hlog2.ne']
    dsimp [x]; rw [FDMANetwork.secrecyRate_def, hr_eq]; linarith
  have hwut_le : sys.weightedUtility 0 p B ≤
      sys.priorityWeight 0 * C₀ + sys.priorityWeight 0 * δ * x := by
    rw [FDMANetwork.weightedUtility_def]; change sys.priorityWeight 0 * sys.utilityFun 0 x ≤ _
    nlinarith
  have hKδ : sys.priorityWeight 0 * δ *
      ((sys.channelGain 0 / (sys.noisePSD 0 * Real.log 2)) * p) = ε * p := by
    dsimp [δ, K]; field_simp [hK_pos.ne', hσ.ne', hlog2.ne']
  have hx_scaled : sys.priorityWeight 0 * δ * x ≤ ε * p := by
    rw [← hKδ]; exact mul_le_mul_of_nonneg_left hx_le_p (by positivity)
  linarith [le_max_left (sys.priorityWeight 0 * C₀) 1]

private lemma continuousOn_weightedUtility_Ici_minPower {sys : FDMANetwork 1}
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (hbdry : sys.HasBoundaryContinuity) :
    ContinuousOn (fun q : ℝ ↦ sys.weightedUtility 0 q sys.bTotal)
      (Ici (sys.minPowerGivenB 0 sys.bTotal)) := by
  have hB := hwf.bTotal_pos
  have hg := hwf.channelGain_pos 0
  have hσ := hwf.noisePSD_pos 0
  have hpMin_pos : 0 < sys.minPowerGivenB 0 sys.bTotal := sys.minPowerGivenB_pos hwf hcond1 0 hB
  have hsec_cont : ContinuousOn (fun q : ℝ ↦ sys.secrecyRate 0 q sys.bTotal)
      (Ici (sys.minPowerGivenB 0 sys.bTotal)) := by
    have harg : ContinuousOn (fun q : ℝ ↦ 1 + sys.channelGain 0 * q / (sys.noisePSD 0 * sys.bTotal))
        (Ici (sys.minPowerGivenB 0 sys.bTotal)) :=
      continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div_const _)
    have hlog := ContinuousOn.log harg fun q hq ↦ by
      have hq_nn : 0 ≤ q := hpMin_pos.le.trans hq; positivity
    have hrate : ContinuousOn (fun q : ℝ ↦ sys.transmissionRate 0 q sys.bTotal)
        (Ici (sys.minPowerGivenB 0 sys.bTotal)) := by
      simp only [FDMANetwork.transmissionRate_def, Real.logb]
      exact continuousOn_const.mul (hlog.div_const (Real.log 2))
    exact (hrate.sub continuousOn_const).congr fun q _ ↦ rfl
  rcases hbdry 0 with hlt | hcont0
  · refine continuousOn_const.mul ?_
    intro q hq
    have hq_nn : 0 ≤ q := hpMin_pos.le.trans hq
    have hrate_ge := (sys.transmissionRate_ge_minRate_iff_ge_minPowerGivenB hwf 0 hq_nn hB).mpr hq
    have hrs_pos : 0 < sys.secrecyRate 0 q sys.bTotal := by
      rw [FDMANetwork.secrecyRate_def]; linarith
    exact ContinuousAt.comp_continuousWithinAt (g := sys.utilityFun 0)
      (f := fun r ↦ sys.secrecyRate 0 r sys.bTotal)
      (hcond2.differentiableOn_Ioi 0 _ hrs_pos).continuousAt (hsec_cont q hq)
  · have hf_cont : ContinuousOn (sys.utilityFun 0) (Ici (0 : ℝ)) := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · exact continuousWithinAt_Ioi_iff_Ici.mp hcont0
      · exact (hcond2.differentiableOn_Ioi 0 x hx_pos).continuousAt.continuousWithinAt
    refine continuousOn_const.mul (hf_cont.comp hsec_cont fun q hq ↦ ?_)
    have hq_nn : 0 ≤ q := hpMin_pos.le.trans hq
    have hrate_ge := (sys.transmissionRate_ge_minRate_iff_ge_minPowerGivenB hwf 0 hq_nn hB).mpr hq
    exact (sys.secrecyRate_nonneg_of_condition1 hcond1 0 hrate_ge).2

/-- Unconditional global convergence and quantitative $\varepsilon$-global optimality of the
repaired full-step ($\zeta = 1$) modified Newton / Dinkelbach iteration on a 1-user network:
starting from any positive-utility feasible point, `weightedSumUEE` increases monotonically,
$\phi_{1,0} \to 0$, $\phi_{2,0} \to 0$, $\|\bm{\phi}\|_2 \to 0$, the iterates achieve quantitative
$\varepsilon$-global optimality for $\mathbb{P}_1$, and $(\bm{p}_i, \bm{B}_i)$ converges to the
global optimum of $\mathbb{P}_1$ and $\mathbb{P}_2$. -/
theorem tendsto_and_globalOpt_of_isFullStepNewtonTrace_singleUser (sys : FDMANetwork 1)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (hbdry : sys.HasBoundaryContinuity)
    (hstrict : ∀ n : Fin 1, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (htend0 : ∀ n : Fin 1, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    {pSeq BSeq βSeq νSeq : ℕ → Fin 1 → ℝ}
    (htrace : sys.IsFullStepNewtonTrace pSeq BSeq βSeq νSeq)
    (hpos₀ : 0 < sys.weightedUtility 0 (pSeq 0 0) (BSeq 0 0)) :
    Monotone (fun i : ℕ ↦ sys.weightedSumUEE (pSeq i) (BSeq i)) ∧
      Tendsto (fun i : ℕ ↦ sys.phi1 (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) 0) atTop (𝓝 0) ∧
      Tendsto (fun i : ℕ ↦ sys.phi2 (pSeq (i + 1)) (νSeq i) 0) atTop (𝓝 0) ∧
      Tendsto (fun i : ℕ ↦ sys.residualNorm (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) (νSeq i))
        atTop (𝓝 0) ∧
      (∀ ε > 0, ∃ I : ℕ, ∀ i ≥ I, ∀ p' B' : Fin 1 → ℝ, sys.IsFeasibleP1 p' B' →
        sys.weightedSumUEE p' B' ≤ sys.weightedSumUEE (pSeq i) (BSeq i) + ε) ∧
      (∃ pOpt BOpt : Fin 1 → ℝ,
        sys.IsGlobalOptP1 pOpt BOpt ∧
        sys.IsGlobalOptP2 pOpt BOpt (sys.optimalBeta pOpt BOpt) ∧
        Tendsto pSeq atTop (𝓝 pOpt) ∧
        Tendsto BSeq atTop (𝓝 BOpt) ∧
        Tendsto (fun i : ℕ ↦ sys.weightedSumUEE (pSeq i) (BSeq i))
          atTop (𝓝 (sys.weightedSumUEE pOpt BOpt))) := by
  obtain ⟨hobj_sum, hphi1_le0, hβ_step_le, hmono_obj⟩ :=
    sys.monotone_weightedSumUEE_of_isFullStepNewtonTrace_subsingleton hwf htrace
  have hobj_eq_β : ∀ i : ℕ, sys.weightedSumUEE (pSeq i) (BSeq i) = βSeq i 0 := fun i ↦ by
    simpa [Fin.sum_univ_one] using hobj_sum i
  have hmono_β : Monotone (fun i : ℕ ↦ βSeq i 0) :=
    monotone_nat_of_le_succ fun i ↦ hβ_step_le i 0
  have hβ0_pos : 0 < βSeq 0 0 := by
    rw [htrace.2.1, algo1InitBeta_apply, optimalBeta_def]
    exact div_pos hpos₀ (sys.add_circuitPower_pos hwf 0 (htrace.1.1 0))
  have hβi_pos : ∀ i : ℕ, 0 < βSeq i 0 := fun i ↦ lt_of_lt_of_le hβ0_pos (hmono_β (Nat.zero_le i))
  obtain ⟨M₁, hM₁_pos, hsub1⟩ := utility_sublinear_upper_bound hwf hcond1 hcond2 (htend0 0) one_pos
  have hpcir : 0 < sys.circuitPower 0 := hwf.circuitPower_pos 0
  have hbdd_β : BddAbove (range fun i : ℕ ↦ βSeq i 0) := by
    refine ⟨M₁ / sys.circuitPower 0 + 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨hfeas_i, hβ_i, _⟩ := sys.fullStepNewtonTrace_eq_optimal hwf htrace i
    have hden := sys.add_circuitPower_pos hwf 0 (hfeas_i.1 0)
    have hle := hsub1 (hfeas_i.1 0) (hfeas_i.2.1 0) (hfeas_i.2.2.2 0)
    dsimp only
    rw [hβ_i, optimalBeta_def, div_le_iff₀ hden]
    have : M₁ / sys.circuitPower 0 * sys.circuitPower 0 = M₁ := div_mul_cancel₀ M₁ hpcir.ne'
    nlinarith [hfeas_i.1 0, div_pos hM₁_pos hpcir]
  set βStar : ℝ := ⨆ i : ℕ, βSeq i 0
  have htend_β : Tendsto (fun i : ℕ ↦ βSeq i 0) atTop (𝓝 βStar) :=
    tendsto_atTop_ciSup hmono_β hbdd_β
  have hβStar_pos : 0 < βStar := lt_of_lt_of_le hβ0_pos (le_ciSup hbdd_β 0)
  obtain ⟨M₂, hM₂_pos, hsub2⟩ :=
    utility_sublinear_upper_bound hwf hcond1 hcond2 (htend0 0) (half_pos hβ0_pos)
  set Pmax : ℝ := 2 * M₂ / βSeq 0 0
  have hp_ub : ∀ i : ℕ, pSeq (i + 1) 0 ≤ Pmax := by
    intro i
    have hopt3 := (htrace.2.2.2 i).1
    have hfeas1 := hopt3.1
    have hnn : 0 ≤ -sys.phi1 (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) 0 :=
      neg_nonneg.mpr (hphi1_le0 i 0)
    rw [phi1_def] at hnn
    have hwut_lb : βSeq 0 0 * pSeq (i + 1) 0 ≤
        sys.weightedUtility 0 (pSeq (i + 1) 0) (BSeq (i + 1) 0) := by
      have hβ_ge0 : βSeq 0 0 ≤ βSeq i 0 := hmono_β (Nat.zero_le i)
      nlinarith [hfeas1.1 0, hpcir]
    have hwut_ub := hsub2 (hfeas1.1 0) (hfeas1.2.1 0) (hfeas1.2.2.2 0)
    have hp_half : (βSeq 0 0 / 2) * pSeq (i + 1) 0 ≤ M₂ := by linarith
    dsimp [Pmax]
    rw [le_div_iff₀ hβ0_pos]; linarith
  have hB_succ_eq : ∀ i : ℕ, BSeq (i + 1) = fun _ ↦ sys.bTotal := by
    intro i
    obtain ⟨hfeas_i, _, hν_i⟩ := sys.fullStepNewtonTrace_eq_optimal hwf htrace i
    have hβ_all : ∀ n : Fin 1, 0 < βSeq i n := fun n ↦ Subsingleton.elim n 0 ▸ hβi_pos i
    have hν_all : ∀ n : Fin 1, 0 < νSeq i n := fun n ↦ hν_i ▸ sys.optimalNu_pos hwf n (hfeas_i.1 n)
    obtain ⟨lam_i, ⟨hl_pos, hl_sum⟩, _⟩ :=
      sys.existsUnique_lambdaSharp hwf hcond1 hcond2 one_pos hstrict htend0 hβ_all hν_all
    obtain ⟨_, hB_eq⟩ := sys.eq_optP3_of_isGlobalOptP3 hwf hcond1 hcond2 hstrict htend0 hbdry
      hβ_all hν_all hl_pos hl_sum (htrace.2.2.2 i).1
    ext n; rw [Subsingleton.elim n 0, hB_eq, optBandwidthP3_def]
    simpa [totalBandwidthFn_def, Fin.sum_univ_one] using hl_sum
  have htend_phi1 :
      Tendsto (fun i : ℕ ↦ sys.phi1 (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) 0) atTop (𝓝 0) := by
    have hdiff_β : Tendsto (fun i : ℕ ↦ βSeq i 0 - βSeq (i + 1) 0) atTop (𝓝 0) := by
      simpa using htend_β.sub ((tendsto_add_atTop_iff_nat 1).mpr htend_β)
    have hlo_t : Tendsto
        (fun i : ℕ ↦ (βSeq i 0 - βSeq (i + 1) 0) * (Pmax + sys.circuitPower 0)) atTop (𝓝 0) := by
      simpa using hdiff_β.mul_const (Pmax + sys.circuitPower 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_t tendsto_const_nhds (fun i ↦ ?_)
      (fun i ↦ hphi1_le0 i 0)
    obtain ⟨hfeas1, hβ1, _⟩ := sys.fullStepNewtonTrace_eq_optimal hwf htrace (i + 1)
    have hden := sys.add_circuitPower_pos hwf 0 (hfeas1.1 0)
    have hphi_eq : sys.phi1 (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) 0 =
        (βSeq i 0 - βSeq (i + 1) 0) * (pSeq (i + 1) 0 + sys.circuitPower 0) := by
      have hβ1_0 : βSeq (i + 1) 0 = sys.optimalBeta (pSeq (i + 1)) (BSeq (i + 1)) 0 :=
        congrFun hβ1 0
      rw [phi1_def, hβ1_0, optimalBeta_def]; field_simp [hden.ne']; ring
    rw [hphi_eq]
    have hle_diff : βSeq i 0 - βSeq (i + 1) 0 ≤ 0 := sub_nonpos.mpr (hβ_step_le i 0)
    exact mul_le_mul_of_nonpos_left (by linarith [hp_ub i]) hle_diff
  let βStarVec : Fin 1 → ℝ := fun _ ↦ βStar
  let νOneVec : Fin 1 → ℝ := fun _ ↦ 1
  obtain ⟨⟨pOpt, BOpt⟩, hopt3_star, _⟩ := sys.existsUnique_isGlobalOptP3 hwf hcond1 hcond2
    one_pos hstrict htend0 hbdry (fun _ ↦ hβStar_pos) (fun _ ↦ one_pos)
  dsimp only at hopt3_star
  have hBOpt_eq : BOpt = fun _ ↦ sys.bTotal := by
    obtain ⟨lam_s, ⟨hls_pos, hls_sum⟩, _⟩ := sys.existsUnique_lambdaSharp hwf hcond1 hcond2
      one_pos hstrict htend0 (β := βStarVec) (ν := νOneVec) (fun _ ↦ hβStar_pos) (fun _ ↦ one_pos)
    obtain ⟨_, hB_s⟩ := sys.eq_optP3_of_isGlobalOptP3 hwf hcond1 hcond2 hstrict htend0 hbdry
      (fun _ ↦ hβStar_pos) (fun _ ↦ one_pos) hls_pos hls_sum hopt3_star
    ext n; rw [Subsingleton.elim n 0, hB_s, optBandwidthP3_def]
    simpa [totalBandwidthFn_def, Fin.sum_univ_one] using hls_sum
  set pMin : ℝ := sys.minPowerGivenB 0 sys.bTotal
  have hp_lb : ∀ i : ℕ, pMin ≤ pSeq (i + 1) 0 := by
    intro i
    have hfeas1 := (htrace.2.2.2 i).1.1
    have hrate1 := hfeas1.2.2.2 0
    rw [hB_succ_eq i] at hrate1
    exact (sys.transmissionRate_ge_minRate_iff_ge_minPowerGivenB hwf 0 (hfeas1.1 0)
      hwf.bTotal_pos).mp hrate1
  have hwut_cont := continuousOn_weightedUtility_Ici_minPower hwf hcond1 hcond2 hbdry
  have htend_p_succ : Tendsto (fun i : ℕ ↦ pSeq (i + 1) 0) atTop (𝓝 (pOpt 0)) := by
    by_contra hnot
    rw [(nhds_basis_opens (pOpt 0)).tendsto_right_iff, not_forall] at hnot
    obtain ⟨U, hU⟩ := hnot
    rw [not_imp] at hU
    obtain ⟨⟨hpOpt_mem, hU_open⟩, hfreq⟩ := hU
    rw [Filter.not_eventually] at hfreq
    obtain ⟨φ, hφ_mono, hφ_out⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hmem_Icc : ∀ k : ℕ, pSeq (φ k + 1) 0 ∈ Icc pMin (max Pmax pMin) := fun k ↦
      ⟨hp_lb (φ k), (hp_ub (φ k)).trans (le_max_left Pmax pMin)⟩
    obtain ⟨pLim, hpLim_mem, ψ, hψ_mono, htend_sub⟩ := isCompact_Icc.tendsto_subseq hmem_Icc
    let pLimVec : Fin 1 → ℝ := fun _ ↦ pLim
    have hpMin_pos : 0 < pMin := sys.minPowerGivenB_pos hwf hcond1 0 hwf.bTotal_pos
    have hfeas_lim : sys.IsFeasibleP1 pLimVec BOpt := by
      rw [hBOpt_eq]
      refine ⟨fun _ ↦ hpMin_pos.le.trans hpLim_mem.1, fun _ ↦ hwf.bTotal_pos,
        by simp, fun n ↦ ?_⟩
      rw [Subsingleton.elim n 0]
      exact (sys.transmissionRate_ge_minRate_iff_ge_minPowerGivenB hwf 0
        (hpMin_pos.le.trans hpLim_mem.1) hwf.bTotal_pos).mpr hpLim_mem.1
    have hwut_sub : Tendsto
        (fun k : ℕ ↦ sys.weightedUtility 0 (pSeq (φ (ψ k) + 1) 0) sys.bTotal)
        atTop (𝓝 (sys.weightedUtility 0 pLim sys.bTotal)) :=
      (hwut_cont pLim hpLim_mem.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_sub
          (Eventually.of_forall fun k ↦ (hmem_Icc (ψ k)).1))
    have hβ_sub : Tendsto (fun k : ℕ ↦ βSeq (φ (ψ k)) 0) atTop (𝓝 βStar) :=
      htend_β.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hopt3_lim : sys.IsGlobalOptP3 βStarVec νOneVec pLimVec BOpt := by
      refine ⟨hfeas_lim, fun p' B' hfeas' ↦ ?_⟩
      have hstep_ineq : ∀ k : ℕ,
          sys.weightedUtility 0 (p' 0) (B' 0) -
              βSeq (φ (ψ k)) 0 * (p' 0 + sys.circuitPower 0) ≤
            sys.weightedUtility 0 (pSeq (φ (ψ k) + 1) 0) sys.bTotal -
              βSeq (φ (ψ k)) 0 * (pSeq (φ (ψ k) + 1) 0 + sys.circuitPower 0) := by
        intro k
        set m := φ (ψ k)
        obtain ⟨hfeas_m, _, hν_m⟩ := sys.fullStepNewtonTrace_eq_optimal hwf htrace m
        have hν_pos_m : 0 < νSeq m 0 := hν_m ▸ sys.optimalNu_pos hwf 0 (hfeas_m.1 0)
        have hle := (htrace.2.2.2 m).1.2 p' B' hfeas'
        simp only [objP3_def, Fin.sum_univ_one, parametricTermP3_def] at hle
        have hB_m : BSeq (m + 1) 0 = sys.bTotal := congrFun (hB_succ_eq m) 0
        rw [hB_m] at hle
        exact le_of_mul_le_mul_left hle hν_pos_m
      have hlhs : Tendsto
          (fun k : ℕ ↦ sys.weightedUtility 0 (p' 0) (B' 0) -
            βSeq (φ (ψ k)) 0 * (p' 0 + sys.circuitPower 0))
          atTop (𝓝 (sys.weightedUtility 0 (p' 0) (B' 0) -
            βStar * (p' 0 + sys.circuitPower 0))) :=
        tendsto_const_nhds.sub (hβ_sub.mul_const _)
      have hrhs : Tendsto
          (fun k : ℕ ↦ sys.weightedUtility 0 (pSeq (φ (ψ k) + 1) 0) sys.bTotal -
            βSeq (φ (ψ k)) 0 * (pSeq (φ (ψ k) + 1) 0 + sys.circuitPower 0))
          atTop (𝓝 (sys.weightedUtility 0 pLim sys.bTotal -
            βStar * (pLim + sys.circuitPower 0))) :=
        hwut_sub.sub (hβ_sub.mul (htend_sub.add_const _))
      have hlim_ineq := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep_ineq)
      simp only [objP3_def, Fin.sum_univ_one, parametricTermP3_def, βStarVec, νOneVec, pLimVec,
        hBOpt_eq, one_mul]
      exact hlim_ineq
    obtain ⟨hp_eq, _⟩ := sys.isGlobalOptP3_unique hwf hcond1 hcond2 hstrict hbdry
      (fun _ ↦ one_pos) hopt3_lim hopt3_star
    have hpLim_eq : pLim = pOpt 0 := congrFun hp_eq 0
    rw [hpLim_eq] at htend_sub
    obtain ⟨K, hK⟩ := eventually_atTop.mp (htend_sub (hU_open.mem_nhds hpOpt_mem))
    exact hφ_out (ψ K) (hK K le_rfl)
  have htend_p0 : Tendsto (fun i : ℕ ↦ pSeq i 0) atTop (𝓝 (pOpt 0)) :=
    (tendsto_add_atTop_iff_nat 1).mp htend_p_succ
  have htend_p : Tendsto pSeq atTop (𝓝 pOpt) :=
    tendsto_pi_nhds.mpr fun n ↦ Subsingleton.elim n 0 ▸ htend_p0
  have htend_B : Tendsto BSeq atTop (𝓝 BOpt) := by
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    exact tendsto_const_nhds.congr fun i ↦ by rw [hB_succ_eq i, hBOpt_eq]
  have htend_phi2 : Tendsto (fun i : ℕ ↦ sys.phi2 (pSeq (i + 1)) (νSeq i) 0) atTop (𝓝 0) := by
    have hden_opt : pOpt 0 + sys.circuitPower 0 ≠ 0 :=
      (sys.add_circuitPower_pos hwf 0 (hopt3_star.1.1 0)).ne'
    have hnum_t : Tendsto (fun i : ℕ ↦ pSeq (i + 1) 0 + sys.circuitPower 0)
        atTop (𝓝 (pOpt 0 + sys.circuitPower 0)) := htend_p_succ.add_const _
    have hden_t : Tendsto (fun i : ℕ ↦ pSeq i 0 + sys.circuitPower 0)
        atTop (𝓝 (pOpt 0 + sys.circuitPower 0)) := htend_p0.add_const _
    have hquot_t : Tendsto
        (fun i : ℕ ↦ -1 + (pSeq (i + 1) 0 + sys.circuitPower 0) / (pSeq i 0 + sys.circuitPower 0))
        atTop (𝓝 0) := by
      simpa [div_self hden_opt] using (hnum_t.div hden_t hden_opt).const_add (-1 : ℝ)
    refine hquot_t.congr fun i ↦ ?_
    obtain ⟨_, _, hν_i⟩ := sys.fullStepNewtonTrace_eq_optimal hwf htrace i
    simp [phi2_def, hν_i, optimalNu_def, div_eq_inv_mul]
  have htend_res :
      Tendsto (fun i : ℕ ↦ sys.residualNorm (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) (νSeq i))
        atTop (𝓝 0) := by
    have hsq_t :
        Tendsto (fun i : ℕ ↦ sys.residualSqNorm (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) (νSeq i))
          atTop (𝓝 0) := by
      have hsum_t : Tendsto
          (fun i : ℕ ↦ sys.phi1 (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) 0 ^ 2 +
            sys.phi2 (pSeq (i + 1)) (νSeq i) 0 ^ 2) atTop (𝓝 0) := by
        simpa using (htend_phi1.pow 2).add (htend_phi2.pow 2)
      exact hsum_t.congr fun i ↦ by simp [residualSqNorm_def]
    have hsqrt_t := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_t
    rw [Real.sqrt_zero] at hsqrt_t
    exact hsqrt_t.congr fun i ↦ (sys.residualNorm_def _ _ _ _).symm
  have hβStar_eq_opt : βStarVec = sys.optimalBeta pOpt BOpt := by
    have hpOpt_ge : pOpt 0 ∈ Ici pMin := by
      have hr := hopt3_star.1.2.2.2 0
      rw [hBOpt_eq] at hr
      exact (sys.transmissionRate_ge_minRate_iff_ge_minPowerGivenB hwf 0 (hopt3_star.1.1 0)
        hwf.bTotal_pos).mp hr
    have hwut_t : Tendsto (fun i : ℕ ↦ sys.weightedUtility 0 (pSeq (i + 1) 0) sys.bTotal)
        atTop (𝓝 (sys.weightedUtility 0 (pOpt 0) sys.bTotal)) :=
      (hwut_cont (pOpt 0) hpOpt_ge).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_p_succ
          (Eventually.of_forall hp_lb))
    have hzero_seq : ∀ i : ℕ,
        sys.weightedUtility 0 (pSeq (i + 1) 0) sys.bTotal -
          βSeq (i + 1) 0 * (pSeq (i + 1) 0 + sys.circuitPower 0) = 0 := by
      intro i
      obtain ⟨hfeas1, hβ1, _⟩ := sys.fullStepNewtonTrace_eq_optimal hwf htrace (i + 1)
      have hden := (sys.add_circuitPower_pos hwf 0 (hfeas1.1 0)).ne'
      have hB1 : BSeq (i + 1) 0 = sys.bTotal := congrFun (hB_succ_eq i) 0
      rw [← hB1, hβ1, optimalBeta_def, div_mul_cancel₀ _ hden, sub_self]
    have htend_lhs : Tendsto
        (fun i : ℕ ↦ sys.weightedUtility 0 (pSeq (i + 1) 0) sys.bTotal -
          βSeq (i + 1) 0 * (pSeq (i + 1) 0 + sys.circuitPower 0))
        atTop (𝓝 (sys.weightedUtility 0 (pOpt 0) sys.bTotal -
          βStar * (pOpt 0 + sys.circuitPower 0))) :=
      hwut_t.sub (((tendsto_add_atTop_iff_nat 1).mpr htend_β).mul (htend_p_succ.add_const _))
    have hlim_zero :
        sys.weightedUtility 0 (pOpt 0) sys.bTotal -
          βStar * (pOpt 0 + sys.circuitPower 0) = 0 :=
      tendsto_nhds_unique htend_lhs (tendsto_const_nhds.congr fun i ↦ (hzero_seq i).symm)
    ext n; rw [Subsingleton.elim n 0]; dsimp [βStarVec]
    have hden := (sys.add_circuitPower_pos hwf 0 (hopt3_star.1.1 0)).ne'
    have hB0_opt : BOpt 0 = sys.bTotal := congrFun hBOpt_eq 0
    rw [optimalBeta_def, hB0_opt, eq_div_iff hden]; linarith
  have hopt3_nuOpt :
      sys.IsGlobalOptP3 (sys.optimalBeta pOpt BOpt) (sys.optimalNu pOpt) pOpt BOpt := by
    rw [← hβStar_eq_opt]
    refine ⟨hopt3_star.1, fun p' B' hfeas' ↦ ?_⟩
    have hle := hopt3_star.2 p' B' hfeas'
    simp only [objP3_def, Fin.sum_univ_one, parametricTermP3_def, one_mul] at hle ⊢
    exact mul_le_mul_of_nonneg_left hle (sys.optimalNu_pos hwf 0 (hopt3_star.1.1 0)).le
  have hfp_opt : sys.IsParametricFixedPoint pOpt BOpt (sys.optimalBeta pOpt BOpt)
      (sys.optimalNu pOpt) := ⟨hopt3_star.1, fun _ ↦ rfl, hopt3_nuOpt, fun _ ↦ rfl⟩
  obtain ⟨hopt1, hopt2⟩ := sys.isGlobalOptP1_of_isParametricFixedPoint_subsingleton hwf hfp_opt
  have hobj_opt_eq : sys.weightedSumUEE pOpt BOpt = βStar := by
    rw [← sys.objP2_optimalBeta_eq_weightedSumUEE, ← hβStar_eq_opt, objP2_def, Fin.sum_univ_one]
  have htend_obj : Tendsto (fun i : ℕ ↦ sys.weightedSumUEE (pSeq i) (BSeq i))
      atTop (𝓝 (sys.weightedSumUEE pOpt BOpt)) := by
    rw [hobj_opt_eq]; exact htend_β.congr fun i ↦ (hobj_eq_β i).symm
  have heps_opt : ∀ ε > 0, ∃ I : ℕ, ∀ i ≥ I, ∀ p' B' : Fin 1 → ℝ, sys.IsFeasibleP1 p' B' →
      sys.weightedSumUEE p' B' ≤ sys.weightedSumUEE (pSeq i) (BSeq i) + ε := by
    intro ε hε
    obtain ⟨I, hI⟩ := eventually_atTop.mp
      (htend_obj (Ioi_mem_nhds (show sys.weightedSumUEE pOpt BOpt - ε <
        sys.weightedSumUEE pOpt BOpt by linarith)))
    exact ⟨I, fun i hi p' B' hfeas' ↦ by linarith [hopt1.2 p' B' hfeas', mem_Ioi.mp (hI i hi)]⟩
  exact ⟨hmono_obj, htend_phi1, htend_phi2, htend_res, heps_opt,
    ⟨pOpt, BOpt, hopt1, hopt2, htend_p, htend_B, htend_obj⟩⟩

end FDMANetwork

/-- Concrete non-degenerate single-user Metaverse network with positive eavesdropper rate
$0 < r_{0,\mathrm{e}} < r_0^{\min}$ jointly instantiating `FDMANetwork.IsFullStepNewtonTrace` and
unconditional full-step convergence to the global optimum of $\mathbb{P}_1$ and $\mathbb{P}_2$. -/
theorem exists_intended_singleUser_fullStep_convergence :
    ∃ (sys : FDMANetwork 1) (pSeq BSeq βSeq νSeq : ℕ → Fin 1 → ℝ),
      sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧ sys.HasBoundaryContinuity ∧
      0 < sys.eavesdropRate 0 ∧ sys.eavesdropRate 0 < sys.minRate 0 ∧
      sys.IsFullStepNewtonTrace pSeq BSeq βSeq νSeq ∧
      Monotone (fun i : ℕ ↦ sys.weightedSumUEE (pSeq i) (BSeq i)) ∧
      Tendsto (fun i : ℕ ↦ sys.residualNorm (pSeq (i + 1)) (BSeq (i + 1)) (βSeq i) (νSeq i))
        atTop (𝓝 0) ∧
      (∀ ε > 0, ∃ I : ℕ, ∀ i ≥ I, ∀ p' B' : Fin 1 → ℝ, sys.IsFeasibleP1 p' B' →
        sys.weightedSumUEE p' B' ≤ sys.weightedSumUEE (pSeq i) (BSeq i) + ε) ∧
      ∃ pOpt BOpt : Fin 1 → ℝ,
        sys.IsGlobalOptP1 pOpt BOpt ∧
        Tendsto pSeq atTop (𝓝 pOpt) ∧ Tendsto BSeq atTop (𝓝 BOpt) := by
  let sys : FDMANetwork 1 :=
    { bTotal := 1, channelGain := fun _ ↦ 1, noisePSD := fun _ ↦ 1, eavesdropRate := fun _ ↦ 1 / 2,
      minRate := fun _ ↦ 1, circuitPower := fun _ ↦ 1, priorityWeight := fun _ ↦ 2,
      utilityFun := fun _ ↦ type1Utility 0 1 1 }
  have hwf : sys.IsWellFormed :=
    ⟨one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ zero_lt_two⟩
  have hcond1 : sys.Condition1 := fun _ ↦ ⟨by norm_num [sys], by norm_num [sys], by norm_num [sys]⟩
  obtain ⟨hcond2, hstrict, _, htend0⟩ :=
    sys.strictConcave_and_tendsto_zero_of_heterogeneous_utilities fun _ ↦
      Or.inl ⟨0, 1, 1, one_pos, one_pos, rfl⟩
  have hbdry : sys.HasBoundaryContinuity := fun _ ↦ Or.inl (by norm_num [sys])
  let p₀ : Fin 1 → ℝ := fun _ ↦ 3
  let B₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hrate0 : sys.transmissionRate 0 3 1 = 2 := by
    simp only [sys, FDMANetwork.transmissionRate_def, one_mul, div_one]
    rw [show (1 + 3 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow zero_lt_two one_lt_two.ne']
  have hfeas₀ : sys.IsFeasibleP1 p₀ B₀ := by
    refine ⟨fun _ ↦ by norm_num [p₀], fun _ ↦ one_pos, by simp [B₀, sys], fun n ↦ ?_⟩
    rw [Subsingleton.elim n 0]
    dsimp [p₀, B₀]; rw [hrate0]; norm_num [sys]
  have hpos₀ : 0 < sys.weightedUtility 0 (p₀ 0) (B₀ 0) := by
    rw [FDMANetwork.weightedUtility_def, FDMANetwork.secrecyRate_def]
    dsimp [p₀, B₀]; rw [hrate0]
    simp only [sys, type1Utility_def, zero_add, one_mul]
    exact mul_pos zero_lt_two (Real.log_pos (by norm_num))
  obtain ⟨pSeq, BSeq, βSeq, νSeq, hp0, hB0, htrace⟩ :=
    sys.exists_fullStepNewtonTrace_subsingleton hwf hcond1 hcond2 hbdry Nat.zero_lt_one
      hstrict htend0 hfeas₀ hpos₀
  have hpos_seq0 : 0 < sys.weightedUtility 0 (pSeq 0 0) (BSeq 0 0) := by rwa [hp0, hB0]
  obtain ⟨hmono, _, _, htend_res, heps, ⟨pOpt, BOpt, hopt1, _, htend_p, htend_B, _⟩⟩ :=
    sys.tendsto_and_globalOpt_of_isFullStepNewtonTrace_singleUser hwf hcond1 hcond2 hbdry
      hstrict htend0 htrace hpos_seq0
  exact ⟨sys, pSeq, BSeq, βSeq, νSeq, hwf, hcond1, hcond2, hbdry,
    by norm_num [sys], by norm_num [sys], htrace, hmono, htend_res, heps,
    pOpt, BOpt, hopt1, htend_p, htend_B⟩

end Papers.arxiv_2303_04683
