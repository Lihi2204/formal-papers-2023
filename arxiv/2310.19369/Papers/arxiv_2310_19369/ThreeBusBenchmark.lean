module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2310_19369.NetworkAggregation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Bus Network Benchmark, Five Congestion Bases, and Non-Linear Separability

Formalization of the three-bus wind–thermal–load network benchmark, closed-form primal and dual
optimality across all five congestion bases (for any nonnegative transmission cost `0 ≤ cN`),
non-linear separability in the `(cf, D)` input space, contrast with single-bus linear separability,
Table V size-reduction arithmetic, and a multi-hour 5-basis exact zero-error aggregation theorem
from Section IV-A of David
Cardona-Vasquez, Thomas Klatzer, and Sonja Wogrin (`arXiv:2310.19369v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2310_19369.threeBusNetwork`,
  `Papers.arxiv_2310_19369.threeBusDemand`,
  `Papers.arxiv_2310_19369.threeBusBasis1`, `Papers.arxiv_2310_19369.threeBusBasis2`,
  `Papers.arxiv_2310_19369.threeBusBasis3`, `Papers.arxiv_2310_19369.threeBusBasis4`,
  `Papers.arxiv_2310_19369.threeBusBasis5`,
  `Papers.arxiv_2310_19369.threeBusPrimalMk`, `Papers.arxiv_2310_19369.threeBusDualMk`.
- `Papers.arxiv_2310_19369.threeBusBasis1_optimal`,
  `Papers.arxiv_2310_19369.threeBusBasis2_optimal`,
  `Papers.arxiv_2310_19369.threeBusBasis3_optimal`,
  `Papers.arxiv_2310_19369.threeBusBasis4_optimal`,
  `Papers.arxiv_2310_19369.threeBusBasis5_optimal`,
  `Papers.arxiv_2310_19369.threeBusBasis5_contains_high_and_low_demand`.
- `Papers.arxiv_2310_19369.not_linearlySeparable_threeBus_bases`,
  `Papers.arxiv_2310_19369.singleBus_regimes_linearlySeparable`,
  `Papers.arxiv_2310_19369.threeBus_tableV_reduction`,
  `Papers.arxiv_2310_19369.threeBus_fiveBasis_exact_aggregation`.

## Source correspondence

- `bare_jrnl.tex`, Section IV-A (`\label{ssec:resBasisNetwork}`,
  lines 871–928): Table IV, Figure 3,
  Table V, and Figure 4. (In
  `bare_jrnl.tex` line 926, "while basis 5 are hours where L1 is at its limit" refers to Basis 4
  preceding "finally, basis 5 correspond to hours where both L1 and L2 are at their limit".)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

/-! ### 1. Three-bus network carrier, five congestion bases, and primal/dual constructors -/

section ThreeBusBenchmark

/-- Concrete three-bus wind–thermal–load network: bus `0` hosts the 500 MW wind turbine (`cW = 3`),
bus `1` hosts the 1000 MW thermal generator (`cT = 24`), bus `2` hosts demand (`cNsp = 5000`), and
directed corridors are `L1 : 0 → 2` (limit `F1`), `L2 : 0 → 1` (limit `F2`), and `L3 : 1 → 2`
(limit `F3`) with linear transmission cost `cN`. -/
def threeBusNetwork (F1 F2 F3 cN : ℝ) : NodalNetwork (Fin 3) Unit Unit where
  windBus := fun () ↦ 0
  thermBus := fun () ↦ 1
  pWMin := fun () ↦ 0
  pWMax := fun () ↦ 500
  pTMin := fun () ↦ 0
  pTMax := fun () ↦ 1000
  cW := fun () ↦ 3
  cT := fun () ↦ 24
  cNsp := 5000
  cN := cN
  outCap := fun _ ↦ 2000 + F1 + F2 + F3
  inCap := fun _ ↦ 2000 + F1 + F2 + F3
  lineCap := fun i j ↦
    if i = 0 ∧ j = 2 then F1 else if i = 0 ∧ j = 1 then F2
    else if i = 1 ∧ j = 2 then F3 else 0

/-- Unfolding identity for `threeBusNetwork`. -/
theorem threeBusNetwork_def (F1 F2 F3 cN : ℝ) :
    threeBusNetwork F1 F2 F3 cN =
      { windBus := fun () ↦ 0, thermBus := fun () ↦ 1,
        pWMin := fun () ↦ 0, pWMax := fun () ↦ 500,
        pTMin := fun () ↦ 0, pTMax := fun () ↦ 1000,
        cW := fun () ↦ 3, cT := fun () ↦ 24, cNsp := 5000, cN := cN,
        outCap := fun _ ↦ 2000 + F1 + F2 + F3, inCap := fun _ ↦ 2000 + F1 + F2 + F3,
        lineCap := fun i j ↦
          if i = 0 ∧ j = 2 then F1 else if i = 0 ∧ j = 1 then F2
          else if i = 1 ∧ j = 2 then F3 else 0 } := rfl

/-- Nodal demand vector placing load `D` at bus `2` and zero load at buses `0` and `1`. -/
def threeBusDemand (D : ℝ) : Fin 3 → ℝ := fun i ↦ if i = 2 then D else 0

lemma threeBusDemand_def (D : ℝ) :
    threeBusDemand D = fun i ↦ if i = 2 then D else 0 := rfl

@[simp, grind =]
lemma threeBusDemand_apply (D : ℝ) (i : Fin 3) :
    threeBusDemand D i = if i = 2 then D else 0 := rfl

/-- Basis 1 in `(cf, D)`: uncongested, demand exceeds available wind (`500 * cf < D`,
`500 * cf < F1`). -/
def threeBusBasis1 (F1 : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 500 * p.1 ≤ 500 ∧ 0 < p.2 ∧ p.2 ≤ 1000 ∧ 500 * p.1 < p.2 ∧ 500 * p.1 < F1}

/-- Basis 2 in `(cf, D)`: uncongested, available wind exceeds demand (`D < 500 * cf`,
`D < F1`). -/
def threeBusBasis2 (F1 : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 500 * p.1 ≤ 500 ∧ 0 < p.2 ∧ p.2 ≤ 1000 ∧ p.2 < 500 * p.1 ∧ p.2 < F1}

/-- Basis 3 in `(cf, D)`: corridor `L1` congested, available wind exceeds demand
(`F1 < D < 500 * cf`, `D < F1 + F2`). -/
def threeBusBasis3 (F1 F2 : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 500 * p.1 ≤ 500 ∧ 0 < p.2 ∧ p.2 ≤ 1000 ∧
    F1 < p.2 ∧ p.2 < 500 * p.1 ∧ p.2 < F1 + F2}

/-- Basis 4 in `(cf, D)`: corridor `L1` congested, demand exceeds available wind
(`F1 < 500 * cf < D`, `500 * cf < F1 + F2`). -/
def threeBusBasis4 (F1 F2 : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 500 * p.1 ≤ 500 ∧ 0 < p.2 ∧ p.2 ≤ 1000 ∧
    F1 < 500 * p.1 ∧ 500 * p.1 < p.2 ∧ 500 * p.1 < F1 + F2}

/-- Basis 5 in `(cf, D)`: both corridors `L1` and `L2` congested (`F1 + F2 < 500 * cf` and
`F1 + F2 < D`). -/
def threeBusBasis5 (F1 F2 : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 500 * p.1 ≤ 500 ∧ 0 < p.2 ∧ p.2 ≤ 1000 ∧
    F1 + F2 < 500 * p.1 ∧ F1 + F2 < p.2}

/-- Construct a single-hour dispatch vector for the three-bus network with zero non-supplied
power and directed flows `f02`, `f01`, `f12`. -/
def threeBusPrimalMk (pW pT f02 f01 f12 : ℝ) : NwHourlyDispatch (Fin 3) Unit Unit where
  pW := fun () ↦ pW
  pT := fun () ↦ pT
  nsp := fun _ ↦ 0
  f := fun i j ↦
    if i = 0 ∧ j = 2 then f02 else if i = 0 ∧ j = 1 then f01
    else if i = 1 ∧ j = 2 then f12 else 0

/-- Construct a single-hour dual multiplier vector for the three-bus network with nodal prices
`lam0`, `lam1`, `lam2`, wind shadow price `muW`, and line duals `muL02`, `muL01`. -/
def threeBusDualMk (lam0 lam1 lam2 muW muL02 muL01 : ℝ) :
    NwHourlyDual (Fin 3) Unit Unit where
  lam := fun i ↦ if i = 0 then lam0 else if i = 1 then lam1 else lam2
  muW := fun () ↦ muW
  muT := fun () ↦ 0
  nuOut := fun _ ↦ 0
  nuIn := fun _ ↦ 0
  muLine := fun i j ↦ if i = 0 ∧ j = 2 then muL02 else if i = 0 ∧ j = 1 then muL01 else 0

private lemma threeBus_primal_feasible_mk {F1 F2 F3 cN cf D pW pT f02 f01 f12 : ℝ}
    (hF3 : 1000 + F2 ≤ F3) (hF1_pos : 0 < F1) (hF2_pos : 0 < F2)
    (hpW : 0 ≤ pW ∧ pW ≤ 500 * cf) (hpT : 0 ≤ pT ∧ pT ≤ 1000)
    (hf02 : 0 ≤ f02 ∧ f02 ≤ F1) (hf01 : 0 ≤ f01 ∧ f01 ≤ F2) (hf12 : 0 ≤ f12 ∧ f12 ≤ F3)
    (hb0 : pW = f02 + f01) (hb1 : f01 + pT = f12) (hb2 : f02 + f12 = D) :
    IsNwHourlyFeasible (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D)
      (threeBusPrimalMk pW pT f02 f01 f12) := by
  rw [isNwHourlyFeasible_iff]
  refine ⟨fun () ↦ by simpa [threeBusNetwork, threeBusPrimalMk, mul_comm] using hpW,
    fun () ↦ by simpa [threeBusNetwork, threeBusPrimalMk] using hpT,
    fun i ↦ by fin_cases i <;> simp [nwBusGen_def, threeBusNetwork, threeBusPrimalMk,
      Fin.sum_univ_three] <;> linarith,
    fun i ↦ by fin_cases i <;> simp [threeBusNetwork, threeBusPrimalMk, Fin.sum_univ_three] <;>
      linarith [hf02.2, hf01.2, hf12.2, hF3, hF1_pos, hF2_pos],
    fun i ↦ by fin_cases i <;> simp [threeBusNetwork, threeBusPrimalMk, Fin.sum_univ_three] <;>
      linarith [hf02.2, hf01.2, hf12.2, hF3, hF1_pos, hF2_pos],
    fun _ ↦ le_rfl, fun i j ↦ by
      dsimp only [threeBusNetwork, threeBusPrimalMk]; fin_cases i <;> fin_cases j <;> dsimp only <;>
        first | exact hf02 | exact hf01 | exact hf12 | exact ⟨le_rfl, le_rfl⟩⟩

private lemma threeBus_dual_feasible_mk {F1 F2 F3 cN lam0 lam1 lam2 muW muL02 muL01 : ℝ}
    (hcN : 0 ≤ cN) (hmuW : 0 ≤ muW) (hmuL02 : 0 ≤ muL02) (hmuL01 : 0 ≤ muL01)
    (hcW : lam0 - muW ≤ 3) (hcT : lam1 ≤ 24)
    (hlam0 : lam0 ≤ 5000) (hlam1 : lam1 ≤ 5000) (hlam2 : lam2 ≤ 5000)
    (h02 : lam2 - lam0 - muL02 ≤ cN) (h20 : lam0 - lam2 ≤ cN)
    (h01 : lam1 - lam0 - muL01 ≤ cN) (h10 : lam0 - lam1 ≤ cN)
    (h12 : lam2 - lam1 ≤ cN) (h21 : lam1 - lam2 ≤ cN) :
    IsNwHourlyDualFeasible (threeBusNetwork F1 F2 F3 cN)
      (threeBusDualMk lam0 lam1 lam2 muW muL02 muL01) := by
  rw [isNwHourlyDualFeasible_iff]
  refine ⟨fun () ↦ hmuW, fun () ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp only [threeBusDualMk] <;> norm_num <;>
      assumption,
    fun () ↦ by simpa [threeBusNetwork, threeBusDualMk] using hcW,
    fun () ↦ by simpa [threeBusNetwork, threeBusDualMk] using hcT,
    fun i ↦ by
      fin_cases i <;> simp only [threeBusNetwork, threeBusDualMk] <;> norm_num <;> assumption,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp only [threeBusNetwork, threeBusDualMk] <;>
      norm_num <;> linarith⟩

private lemma threeBus_obj_mk {F1 F2 F3 cN pW pT f02 f01 f12 : ℝ} :
    nwHourlyObj (threeBusNetwork F1 F2 F3 cN) (threeBusPrimalMk pW pT f02 f01 f12) =
      3 * pW + 24 * pT + cN * (f02 + f01 + f12) := by
  simp only [nwHourlyObj_def, threeBusNetwork, threeBusPrimalMk, Fintype.sum_unique,
    Fin.sum_univ_three]; norm_num; ring

private lemma threeBus_dualObj_mk {F1 F2 F3 cN cf D lam0 lam1 lam2 muW muL02 muL01 : ℝ} :
    nwHourlyDualObj (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D)
      (threeBusDualMk lam0 lam1 lam2 muW muL02 muL01) =
      lam2 * D - muW * (500 * cf) - muL02 * F1 - muL01 * F2 := by
  simp only [nwHourlyDualObj_def, threeBusNetwork, threeBusDemand_apply, threeBusDualMk,
    Fintype.sum_unique, Fin.sum_univ_three]; norm_num; ring

private lemma threeBus_optimal_of_gap {F1 F2 F3 cN cf D pW pT f02 f01 f12
    lam0 lam1 lam2 muW muL02 muL01 val : ℝ}
    (hx : IsNwHourlyFeasible (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D)
      (threeBusPrimalMk pW pT f02 f01 f12))
    (hd : IsNwHourlyDualFeasible (threeBusNetwork F1 F2 F3 cN)
      (threeBusDualMk lam0 lam1 lam2 muW muL02 muL01))
    (hgap : 3 * pW + 24 * pT + cN * (f02 + f01 + f12) =
      lam2 * D - muW * (500 * cf) - muL02 * F1 - muL01 * F2)
    (hval : 3 * pW + 24 * pT + cN * (f02 + f01 + f12) = val) :
    IsNwHourlyOptimal (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D)
      (threeBusPrimalMk pW pT f02 f01 f12) ∧
    IsNwHourlyDualOptimal (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D)
      (threeBusDualMk lam0 lam1 lam2 muW muL02 muL01) ∧
    nwHourlyObj (threeBusNetwork F1 F2 F3 cN) (threeBusPrimalMk pW pT f02 f01 f12) = val := by
  have hEq : nwHourlyObj (threeBusNetwork F1 F2 F3 cN) (threeBusPrimalMk pW pT f02 f01 f12) =
      nwHourlyDualObj (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D)
        (threeBusDualMk lam0 lam1 lam2 muW muL02 muL01) := by
    rw [threeBus_obj_mk, threeBus_dualObj_mk, hgap]
  exact ⟨isNwHourlyOptimal_of_complementary_slackness hx hd hEq,
    isNwHourlyDualOptimal_of_complementary_slackness hx hd hEq, by rw [threeBus_obj_mk, hval]⟩

/-! ### 2. Closed-form primal and dual optimality across Bases 1–5 (`0 ≤ cN`) -/

/-- Closed-form primal and dual optimal solution for **Basis 1** (`500 * cf < D`,
`500 * cf < F1`, with `0 ≤ cN ≤ 4976` so thermal dispatch beats non-supplied power). -/
theorem threeBusBasis1_optimal {F1 F2 F3 cN cf D : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF3 : 1000 + F2 ≤ F3) (hcN : 0 ≤ cN) (hcN_le : cN ≤ 4976)
    (hp : (cf, D) ∈ threeBusBasis1 F1) :
    let x := threeBusPrimalMk (500 * cf) (D - 500 * cf) (500 * cf) 0 (D - 500 * cf)
    let d := threeBusDualMk 24 24 (24 + cN) 21 0 0
    IsNwHourlyOptimal (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D) x ∧
      IsNwHourlyDualOptimal (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D) d ∧
      nwHourlyObj (threeBusNetwork F1 F2 F3 cN) x = (24 + cN) * D - 21 * (500 * cf) := by
  rcases hp with ⟨hcf0, _, hD0, hD1, hWD, hWF1⟩; dsimp only at hcf0 hD0 hD1 hWD hWF1
  refine threeBus_optimal_of_gap (threeBus_primal_feasible_mk hF3 hF1 hF2 ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
      ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ ?_)
    (threeBus_dual_feasible_mk hcN ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;> linarith

/-- Closed-form primal and dual optimal solution for **Basis 2** (`D < 500 * cf`,
`D < F1`, with `0 ≤ cN ≤ 4997` so wind dispatch beats non-supplied power). -/
theorem threeBusBasis2_optimal {F1 F2 F3 cN cf D : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF3 : 1000 + F2 ≤ F3) (hcN : 0 ≤ cN) (hcN_le : cN ≤ 4997)
    (hp : (cf, D) ∈ threeBusBasis2 F1) :
    let x := threeBusPrimalMk D 0 D 0 0
    let d := threeBusDualMk 3 3 (3 + cN) 0 0 0
    IsNwHourlyOptimal (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D) x ∧
      IsNwHourlyDualOptimal (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D) d ∧
      nwHourlyObj (threeBusNetwork F1 F2 F3 cN) x = (3 + cN) * D := by
  rcases hp with ⟨_, _, hD0, hD1, hDW, hDF1⟩; dsimp only at hD0 hD1 hDW hDF1
  refine threeBus_optimal_of_gap (threeBus_primal_feasible_mk hF3 hF1 hF2 ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
      ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ ?_)
    (threeBus_dual_feasible_mk hcN ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;> linarith

/-- Closed-form primal and dual optimal solution for **Basis 3** (`F1 < D < 500 * cf`,
`D < F1 + F2`, `0 ≤ cN`, `2 * cN < 21`). -/
theorem threeBusBasis3_optimal {F1 F2 F3 cN cf D : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF3 : 1000 + F2 ≤ F3) (hcN : 0 ≤ cN) (hcN_lt : 2 * cN < 21)
    (hp : (cf, D) ∈ threeBusBasis3 F1 F2) :
    let x := threeBusPrimalMk D 0 F1 (D - F1) (D - F1)
    let d := threeBusDualMk 3 (3 + cN) (3 + 2 * cN) 0 cN 0
    IsNwHourlyOptimal (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D) x ∧
      IsNwHourlyDualOptimal (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D) d ∧
      nwHourlyObj (threeBusNetwork F1 F2 F3 cN) x = (3 + 2 * cN) * D - cN * F1 := by
  rcases hp with ⟨_, _, hD0, hD1, hF1D, hDW, hDF12⟩; dsimp only at hD0 hD1 hF1D hDW hDF12
  refine threeBus_optimal_of_gap (threeBus_primal_feasible_mk hF3 hF1 hF2 ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
      ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ ?_)
    (threeBus_dual_feasible_mk hcN ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;> linarith

/-- Closed-form primal and dual optimal solution for **Basis 4** (`F1 < 500 * cf < D`,
`500 * cf < F1 + F2`, `0 ≤ cN`, `2 * cN < 21`). -/
theorem threeBusBasis4_optimal {F1 F2 F3 cN cf D : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF3 : 1000 + F2 ≤ F3) (hcN : 0 ≤ cN) (hcN_lt : 2 * cN < 21)
    (hp : (cf, D) ∈ threeBusBasis4 F1 F2) :
    let x := threeBusPrimalMk (500 * cf) (D - 500 * cf) F1 (500 * cf - F1) (D - F1)
    let d := threeBusDualMk (24 - cN) 24 (24 + cN) (21 - cN) cN 0
    IsNwHourlyOptimal (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D) x ∧
      IsNwHourlyDualOptimal (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D) d ∧
      nwHourlyObj (threeBusNetwork F1 F2 F3 cN) x =
        (24 + cN) * D - (21 - cN) * (500 * cf) - cN * F1 := by
  rcases hp with ⟨hcf0, _, hD0, hD1, hF1W, hWD, hWF12⟩; dsimp only at hcf0 hD0 hD1 hF1W hWD hWF12
  refine threeBus_optimal_of_gap (threeBus_primal_feasible_mk hF3 hF1 hF2 ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
      ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ ?_)
    (threeBus_dual_feasible_mk hcN ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;> linarith

/-- Closed-form primal and dual optimal solution for **Basis 5** (`F1 + F2 < 500 * cf` and
`F1 + F2 < D`, with `0 ≤ cN` and `2 * cN < 21`): both corridors `L1` and `L2` are congested, and
the exact same dual vector is optimal regardless of whether `D > 500 * cf` or `D < 500 * cf`. -/
theorem threeBusBasis5_optimal {F1 F2 F3 cN cf D : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF3 : 1000 + F2 ≤ F3) (hcN : 0 ≤ cN) (hcN_lt : 2 * cN < 21)
    (hp : (cf, D) ∈ threeBusBasis5 F1 F2) :
    let x := threeBusPrimalMk (F1 + F2) (D - (F1 + F2)) F1 F2 (D - F1)
    let d := threeBusDualMk 3 24 (24 + cN) 0 21 (21 - cN)
    IsNwHourlyOptimal (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D) x ∧
      IsNwHourlyDualOptimal (threeBusNetwork F1 F2 F3 cN) cf (threeBusDemand D) d ∧
      nwHourlyObj (threeBusNetwork F1 F2 F3 cN) x =
        (24 + cN) * D - 21 * F1 - (21 - cN) * F2 := by
  rcases hp with ⟨_, _, _, hD1, hF12W, hF12D⟩; dsimp only at hD1 hF12W hF12D
  refine threeBus_optimal_of_gap (threeBus_primal_feasible_mk hF3 hF1 hF2 ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
      ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ ?_)
    (threeBus_dual_feasible_mk hcN ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;> linarith

/-- Basis 5 simultaneously contains hours with `500 * cf < D` and hours with `D < 500 * cf`, all
sharing the exact same dual-optimal multiplier vector
`threeBusDualMk 3 24 (24 + cN) 0 21 (21 - cN)` for `0 ≤ cN` and `2 * cN < 21`. -/
theorem threeBusBasis5_contains_high_and_low_demand {F1 F2 F3 cN : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF12 : F1 + F2 < 500) (hF3 : 1000 + F2 ≤ F3)
    (hcN : 0 ≤ cN) (hcN_lt : 2 * cN < 21) :
    let d := threeBusDualMk 3 24 (24 + cN) 0 21 (21 - cN)
    ∃ (cf₁ D₁ cf₂ D₂ : ℝ), (cf₁, D₁) ∈ threeBusBasis5 F1 F2 ∧ 500 * cf₁ < D₁ ∧
      (cf₂, D₂) ∈ threeBusBasis5 F1 F2 ∧ D₂ < 500 * cf₂ ∧
      IsNwHourlyDualOptimal (threeBusNetwork F1 F2 F3 cN) cf₁ (threeBusDemand D₁) d ∧
      IsNwHourlyDualOptimal (threeBusNetwork F1 F2 F3 cN) cf₂ (threeBusDemand D₂) d := by
  let cf₁ : ℝ := 1; let D₁ : ℝ := 750; let cf₂ : ℝ := 1; let D₂ : ℝ := (F1 + F2 + 500) / 2
  have hp1 : (cf₁, D₁) ∈ threeBusBasis5 F1 F2 := ⟨by norm_num [cf₁], by norm_num [cf₁],
    by norm_num [D₁], by norm_num [D₁], by dsimp [cf₁]; linarith, by dsimp [D₁]; linarith⟩
  have hp2 : (cf₂, D₂) ∈ threeBusBasis5 F1 F2 := ⟨by norm_num [cf₂], by norm_num [cf₂],
    by dsimp [D₂]; linarith, by dsimp [D₂]; linarith, by dsimp [cf₂]; linarith,
    by dsimp [D₂]; linarith⟩
  exact ⟨cf₁, D₁, cf₂, D₂, hp1, by norm_num [cf₁, D₁], hp2, by dsimp [cf₂, D₂]; linarith,
    (threeBusBasis5_optimal hF1 hF2 hF3 hcN hcN_lt hp1).2.1,
    (threeBusBasis5_optimal hF1 hF2 hF3 hcN hcN_lt hp2).2.1⟩

/-! ### 3. Non-linear separability, Table V reduction, and 5-basis exact aggregation -/

/-- **Non-linear separability in the `(cf, D)` input space**: Basis 5 cannot be separated from
`Basis 3 ∪ Basis 4` by any non-degenerate affine hyperplane `a * cf + b * D = γ` in `ℝ × ℝ`,
because the midpoint of an interior point in Basis 3 and an interior point in Basis 4 lies in the
open interior of Basis 5. -/
theorem not_linearlySeparable_threeBus_bases {F1 F2 : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF12 : F1 + F2 < 500) :
    ¬ ((∃ (a b γ : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧
        (∀ p ∈ threeBusBasis5 F1 F2, γ ≤ a * p.1 + b * p.2) ∧
        (∀ p ∈ threeBusBasis3 F1 F2 ∪ threeBusBasis4 F1 F2, a * p.1 + b * p.2 ≤ γ)) ∨
      (∃ (a b γ : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧
        (∀ p ∈ threeBusBasis5 F1 F2, a * p.1 + b * p.2 ≤ γ) ∧
        (∀ p ∈ threeBusBasis3 F1 F2 ∪ threeBusBasis4 F1 F2, γ ≤ a * p.1 + b * p.2))) := by
  let δ : ℝ := min ((500 - (F1 + F2)) / 4) (F2 / 4)
  have hδ1 : δ ≤ (500 - (F1 + F2)) / 4 := min_le_left _ _
  have hδ2 : δ ≤ F2 / 4 := min_le_right _ _
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  let p3 : ℝ × ℝ := (1, F1 + F2 - δ); let p4 : ℝ × ℝ := ((F1 + F2 - δ) / 500, 1000)
  have hp3 : p3 ∈ threeBusBasis3 F1 F2 := by
    dsimp [threeBusBasis3, p3]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hp4 : p4 ∈ threeBusBasis4 F1 F2 := by
    dsimp [threeBusBasis4, p4]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  let r : ℝ := min (δ / 1000) 1
  have hr1 : r ≤ δ / 1000 := min_le_left _ _; have hr_pos : 0 < r := lt_min (by linarith) one_pos
  have hmid_ball : ∀ u v : ℝ, |u| ≤ r → |v| ≤ r →
      (((p3.1 + p4.1) / 2 + u, (p3.2 + p4.2) / 2 + v) : ℝ × ℝ) ∈ threeBusBasis5 F1 F2 := by
    intro u v hu hv; obtain ⟨hu1, hu2⟩ := abs_le.mp hu; obtain ⟨hv1, hv2⟩ := abs_le.mp hv
    dsimp [threeBusBasis5, p3, p4]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have key : ∀ (a b γ : ℝ), (∀ p ∈ threeBusBasis5 F1 F2, γ ≤ a * p.1 + b * p.2) →
      (∀ p ∈ threeBusBasis3 F1 F2 ∪ threeBusBasis4 F1 F2, a * p.1 + b * p.2 ≤ γ) →
      a = 0 ∧ b = 0 := by
    intro a b γ hB5 hB34
    have hle3 := hB34 p3 (Or.inl hp3); have hle4 := hB34 p4 (Or.inr hp4)
    have hup_a := hB5 _ (hmid_ball r 0 (by simp [abs_of_pos hr_pos]) (by simp [hr_pos.le]))
    have hdn_a :=
      hB5 _ (hmid_ball (-r) 0 (by simp [abs_neg, abs_of_pos hr_pos]) (by simp [hr_pos.le]))
    have hup_b := hB5 _ (hmid_ball 0 r (by simp [hr_pos.le]) (by simp [abs_of_pos hr_pos]))
    have hdn_b :=
      hB5 _ (hmid_ball 0 (-r) (by simp [hr_pos.le]) (by simp [abs_neg, abs_of_pos hr_pos]))
    exact ⟨(mul_eq_zero.mp (by linarith : a * r = 0)).resolve_right hr_pos.ne',
      (mul_eq_zero.mp (by linarith : b * r = 0)).resolve_right hr_pos.ne'⟩
  rintro (⟨a, b, γ, hab, hB5, hB34⟩ | ⟨a, b, γ, hab, hB5, hB34⟩)
  · obtain ⟨ha, hb⟩ := key a b γ hB5 hB34; exact hab.elim (· ha) (· hb)
  · obtain ⟨ha, hb⟩ := key (-a) (-b) (-γ)
      (fun p hp ↦ by linarith [hB5 p hp]) (fun p hp ↦ by linarith [hB34 p hp])
    exact hab.elim (fun h ↦ h (by linarith)) (fun h ↦ h (by linarith))

/-- Contrast with the single-bus three-regime benchmark: the three single-bus regimes in `(cf, D)`
are pairwise strictly separated by the parallel affine lines `D - 500 * cf = 0` and
`D - 500 * cf = 1000`. -/
theorem singleBus_regimes_linearlySeparable :
    let R1 : Set (ℝ × ℝ) := {p | p.2 < 500 * p.1}
    let R2 : Set (ℝ × ℝ) := {p | 500 * p.1 < p.2 ∧ p.2 < 500 * p.1 + 1000}
    let R3 : Set (ℝ × ℝ) := {p | 500 * p.1 + 1000 < p.2}
    (∀ p ∈ R1, (-500) * p.1 + 1 * p.2 < 0) ∧ (∀ p ∈ R2 ∪ R3, 0 < (-500) * p.1 + 1 * p.2) ∧
    (∀ p ∈ R1 ∪ R2, (-500) * p.1 + 1 * p.2 < 1000) ∧
    (∀ p ∈ R3, 1000 < (-500) * p.1 + 1 * p.2) := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩ <;>
    first | (simp only [Set.mem_ofPred_eq] at hp; linarith) |
      (rcases hp with hp | hp <;> simp only [Set.mem_ofPred_eq] at hp <;> linarith)

/-- Exact arithmetic verification of the three-bus problem-size reduction metrics: `5`
representative hours (`45` variables, `55` constraints) vs `8736` complete hours (`78624`
variables, `96096` constraints), exceeding `99.94%` size reduction and `1747×` horizon reduction.
-/
theorem threeBus_tableV_reduction :
    let fullHours : ℕ := 8736; let aggBases : ℕ := 5
    let varsPerHour : ℕ := 9; let consPerHour : ℕ := 11
    varsPerHour * aggBases = 45 ∧ varsPerHour * fullHours = 78624 ∧
    consPerHour * aggBases = 55 ∧ consPerHour * fullHours = 96096 ∧
    ((78624 : ℝ) - 45) / 78624 > 9994 / 10000 ∧
    ((96096 : ℝ) - 55) / 96096 > 9994 / 10000 ∧ (fullHours : ℝ) / aggBases > 1747 := by norm_num

private def fivePairPartition : Finpartition (Finset.univ : Finset (Fin 10)) where
  parts := {{0, 1}, {2, 3}, {4, 5}, {6, 7}, {8, 9}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    refine Finset.disjoint_left.mpr fun z hza hzb ↦ ?_
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hab rfl | (revert z hza hzb; decide)
  sup_parts := by
    ext z
    simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, iff_true]
    fin_cases z
    · exact ⟨{0, 1}, Or.inl rfl, by decide⟩
    · exact ⟨{0, 1}, Or.inl rfl, by decide⟩
    · exact ⟨{2, 3}, Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨{2, 3}, Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨{4, 5}, Or.inr (Or.inr (Or.inl rfl)), by decide⟩
    · exact ⟨{4, 5}, Or.inr (Or.inr (Or.inl rfl)), by decide⟩
    · exact ⟨{6, 7}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩
    · exact ⟨{6, 7}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩
    · exact ⟨{8, 9}, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by decide⟩
    · exact ⟨{8, 9}, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by decide⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ Finset.notMem_empty (0 : Fin 10) (h ▸ by decide),
      fun h ↦ Finset.notMem_empty (2 : Fin 10) (h ▸ by decide),
      fun h ↦ Finset.notMem_empty (4 : Fin 10) (h ▸ by decide),
      fun h ↦ Finset.notMem_empty (6 : Fin 10) (h ▸ by decide),
      fun h ↦ Finset.notMem_empty (8 : Fin 10) (h ▸ by decide)⟩

private lemma fivePairPartition_card : fivePairPartition.parts.card = 5 := by
  change Finset.card (insert ({0, 1} : Finset (Fin 10)) (insert {2, 3} (insert {4, 5}
    (insert {6, 7} ({({8, 9} : Finset (Fin 10))} : Finset (Finset (Fin 10))))))) = 5
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; decide),
    Finset.card_singleton]

/-- **Multi-hour 5-Basis Exact Zero-Error Aggregation on `threeBusNetwork`**: for any line limits
`0 < F1`, `0 < F2`, `F1 + F2 < 500`, `1000 + F2 ≤ F3` and transmission cost `0 ≤ cN` with
`2 * cN < 21`, there exists a 10-hour instance `(cf, D)` with two distinct non-constant `(cf, D)`
hours in each of Bases 1–5 (including both wind-surplus and wind-deficit hours in Basis 5) such
that the 5-cluster Basis-Oriented partition `P` (`P.parts.card = 5`) grouping
`{0, 1}`, `{2, 3}`, `{4, 5}`, `{6, 7}`, `{8, 9}` makes `nwClusterAvg x` optimal for the aggregated
network ED LP with exact zero objective aggregation error. -/
theorem threeBus_fiveBasis_exact_aggregation {F1 F2 F3 cN : ℝ}
    (hF1 : 0 < F1) (hF2 : 0 < F2) (hF12 : F1 + F2 < 500) (hF3 : 1000 + F2 ≤ F3)
    (hcN : 0 ≤ cN) (hcN_lt : 2 * cN < 21) :
    ∃ (cf D : Fin 10 → ℝ) (x : Fin 10 → NwHourlyDispatch (Fin 3) Unit Unit)
      (P : Finpartition (Finset.univ : Finset (Fin 10))),
      ((cf 0, D 0) ∈ threeBusBasis1 F1 ∧ (cf 1, D 1) ∈ threeBusBasis1 F1 ∧ cf 0 ≠ cf 1 ∧
       (cf 2, D 2) ∈ threeBusBasis2 F1 ∧ (cf 3, D 3) ∈ threeBusBasis2 F1 ∧ cf 2 ≠ cf 3 ∧
       (cf 4, D 4) ∈ threeBusBasis3 F1 F2 ∧ (cf 5, D 5) ∈ threeBusBasis3 F1 F2 ∧ cf 4 ≠ cf 5 ∧
       (cf 6, D 6) ∈ threeBusBasis4 F1 F2 ∧ (cf 7, D 7) ∈ threeBusBasis4 F1 F2 ∧ cf 6 ≠ cf 7 ∧
       (cf 8, D 8) ∈ threeBusBasis5 F1 F2 ∧ (cf 9, D 9) ∈ threeBusBasis5 F1 F2 ∧ cf 8 ≠ cf 9) ∧
      IsNwFullOptimal (threeBusNetwork F1 F2 F3 cN) cf (fun k ↦ threeBusDemand (D k)) x ∧
      P.parts.card = 5 ∧
      IsNwAggOptimal (threeBusNetwork F1 F2 F3 cN) P cf
        (fun k ↦ threeBusDemand (D k)) (nwClusterAvg x) ∧
      nwAggObj (threeBusNetwork F1 F2 F3 cN) P (nwClusterAvg x) =
        nwFullObj (threeBusNetwork F1 F2 F3 cN) x ∧
      nwAggOptVal (threeBusNetwork F1 F2 F3 cN) P cf (fun k ↦ threeBusDemand (D k)) =
        nwFullOptVal (threeBusNetwork F1 F2 F3 cN) cf (fun k ↦ threeBusDemand (D k)) := by
  let cf : Fin 10 → ℝ :=
    ![(F1 / 3) / 500, (2 * F1 / 3) / 500,
      F1 / 500, ((F1 + 500) / 2) / 500,
      (F1 + F2) / 500, ((F1 + F2 + 500) / 2) / 500,
      (F1 + F2 / 3) / 500, (F1 + 2 * F2 / 3) / 500,
      1, ((F1 + F2 + 500) / 2) / 500]
  let D : Fin 10 → ℝ :=
    ![600, 800,
      F1 / 3, 2 * F1 / 3,
      F1 + F2 / 3, F1 + 2 * F2 / 3,
      600, 800,
      (F1 + F2 + 500) / 2, 800]
  have hb0 : (cf 0, D 0) ∈ threeBusBasis1 F1 := by
    dsimp [threeBusBasis1, cf, D]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hb1 : (cf 1, D 1) ∈ threeBusBasis1 F1 := by
    dsimp [threeBusBasis1, cf, D]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hb2 : (cf 2, D 2) ∈ threeBusBasis2 F1 := by
    dsimp [threeBusBasis2, cf, D]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hb3 : (cf 3, D 3) ∈ threeBusBasis2 F1 := by
    dsimp [threeBusBasis2, cf, D]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hb4 : (cf 4, D 4) ∈ threeBusBasis3 F1 F2 := by
    dsimp [threeBusBasis3, cf, D]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hb5 : (cf 5, D 5) ∈ threeBusBasis3 F1 F2 := by
    dsimp [threeBusBasis3, cf, D]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hb6 : (cf 6, D 6) ∈ threeBusBasis4 F1 F2 := by
    dsimp [threeBusBasis4, cf, D]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hb7 : (cf 7, D 7) ∈ threeBusBasis4 F1 F2 := by
    dsimp [threeBusBasis4, cf, D]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hb8 : (cf 8, D 8) ∈ threeBusBasis5 F1 F2 := by
    dsimp [threeBusBasis5, cf, D]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hb9 : (cf 9, D 9) ∈ threeBusBasis5 F1 F2 := by
    dsimp [threeBusBasis5, cf, D]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  let x : Fin 10 → NwHourlyDispatch (Fin 3) Unit Unit := fun k ↦
    if k.1 < 2 then
      threeBusPrimalMk (500 * cf k) (D k - 500 * cf k) (500 * cf k) 0 (D k - 500 * cf k)
    else if k.1 < 4 then
      threeBusPrimalMk (D k) 0 (D k) 0 0
    else if k.1 < 6 then
      threeBusPrimalMk (D k) 0 F1 (D k - F1) (D k - F1)
    else if k.1 < 8 then
      threeBusPrimalMk (500 * cf k) (D k - 500 * cf k) F1 (500 * cf k - F1) (D k - F1)
    else
      threeBusPrimalMk (F1 + F2) (D k - (F1 + F2)) F1 F2 (D k - F1)
  let d₁ := threeBusDualMk 24 24 (24 + cN) 21 0 0
  let d₂ := threeBusDualMk 3 3 (3 + cN) 0 0 0
  let d₃ := threeBusDualMk 3 (3 + cN) (3 + 2 * cN) 0 cN 0
  let d₄ := threeBusDualMk (24 - cN) 24 (24 + cN) (21 - cN) cN 0
  let d₅ := threeBusDualMk 3 24 (24 + cN) 0 21 (21 - cN)
  have hcN1 : cN ≤ 4976 := by linarith
  have hcN2 : cN ≤ 4997 := by linarith
  have hPair : ∀ k : Fin 10,
      IsNwHourlyOptimal (threeBusNetwork F1 F2 F3 cN) (cf k) (threeBusDemand (D k)) (x k) ∧
      IsNwHourlyDualOptimal (threeBusNetwork F1 F2 F3 cN) (cf k) (threeBusDemand (D k))
        (if k.1 < 2 then d₁ else if k.1 < 4 then d₂ else if k.1 < 6 then d₃
          else if k.1 < 8 then d₄ else d₅) := by
    intro k; fin_cases k
    · exact ⟨(threeBusBasis1_optimal hF1 hF2 hF3 hcN hcN1 hb0).1,
        (threeBusBasis1_optimal hF1 hF2 hF3 hcN hcN1 hb0).2.1⟩
    · exact ⟨(threeBusBasis1_optimal hF1 hF2 hF3 hcN hcN1 hb1).1,
        (threeBusBasis1_optimal hF1 hF2 hF3 hcN hcN1 hb1).2.1⟩
    · exact ⟨(threeBusBasis2_optimal hF1 hF2 hF3 hcN hcN2 hb2).1,
        (threeBusBasis2_optimal hF1 hF2 hF3 hcN hcN2 hb2).2.1⟩
    · exact ⟨(threeBusBasis2_optimal hF1 hF2 hF3 hcN hcN2 hb3).1,
        (threeBusBasis2_optimal hF1 hF2 hF3 hcN hcN2 hb3).2.1⟩
    · exact ⟨(threeBusBasis3_optimal hF1 hF2 hF3 hcN hcN_lt hb4).1,
        (threeBusBasis3_optimal hF1 hF2 hF3 hcN hcN_lt hb4).2.1⟩
    · exact ⟨(threeBusBasis3_optimal hF1 hF2 hF3 hcN hcN_lt hb5).1,
        (threeBusBasis3_optimal hF1 hF2 hF3 hcN hcN_lt hb5).2.1⟩
    · exact ⟨(threeBusBasis4_optimal hF1 hF2 hF3 hcN hcN_lt hb6).1,
        (threeBusBasis4_optimal hF1 hF2 hF3 hcN hcN_lt hb6).2.1⟩
    · exact ⟨(threeBusBasis4_optimal hF1 hF2 hF3 hcN hcN_lt hb7).1,
        (threeBusBasis4_optimal hF1 hF2 hF3 hcN hcN_lt hb7).2.1⟩
    · exact ⟨(threeBusBasis5_optimal hF1 hF2 hF3 hcN hcN_lt hb8).1,
        (threeBusBasis5_optimal hF1 hF2 hF3 hcN hcN_lt hb8).2.1⟩
    · exact ⟨(threeBusBasis5_optimal hF1 hF2 hF3 hcN hcN_lt hb9).1,
        (threeBusBasis5_optimal hF1 hF2 hF3 hcN hcN_lt hb9).2.1⟩
  let P : Finpartition (Finset.univ : Finset (Fin 10)) := fivePairPartition
  have hFullOpt :
      IsNwFullOptimal (threeBusNetwork F1 F2 F3 cN) cf (fun k ↦ threeBusDemand (D k)) x :=
    (isNwFullOptimal_iff_forall_isNwHourlyOptimal _ _ _ _).mpr fun k ↦ (hPair k).1
  have hShared : ∀ C ∈ P.parts, ∃ d,
      ∀ k ∈ C, IsNwHourlyDualOptimal (threeBusNetwork F1 F2 F3 cN) (cf k)
        (threeBusDemand (D k)) d := by
    intro C hC
    change C ∈ ({{0, 1}, {2, 3}, {4, 5}, {6, 7}, {8, 9}} : Finset (Finset (Fin 10))) at hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · refine ⟨d₁, fun k hk ↦ ?_⟩
      rcases (by simpa using hk : k = 0 ∨ k = 1) with rfl | rfl <;> exact (hPair _).2
    · refine ⟨d₂, fun k hk ↦ ?_⟩
      rcases (by simpa using hk : k = 2 ∨ k = 3) with rfl | rfl <;> exact (hPair _).2
    · refine ⟨d₃, fun k hk ↦ ?_⟩
      rcases (by simpa using hk : k = 4 ∨ k = 5) with rfl | rfl <;> exact (hPair _).2
    · refine ⟨d₄, fun k hk ↦ ?_⟩
      rcases (by simpa using hk : k = 6 ∨ k = 7) with rfl | rfl <;> exact (hPair _).2
    · refine ⟨d₅, fun k hk ↦ ?_⟩
      rcases (by simpa using hk : k = 8 ∨ k = 9) with rfl | rfl <;> exact (hPair _).2
  obtain ⟨hAggOpt, hObjEq, hValEq⟩ :=
    nwAgg_exact_of_shared_dual (threeBusNetwork F1 F2 F3 cN) P cf
      (fun k ↦ threeBusDemand (D k)) x hFullOpt hShared
  refine ⟨cf, D, x, P, ⟨hb0, hb1, fun h ↦ by dsimp [cf] at h; linarith,
    hb2, hb3, fun h ↦ by dsimp [cf] at h; linarith,
    hb4, hb5, fun h ↦ by dsimp [cf] at h; linarith,
    hb6, hb7, fun h ↦ by dsimp [cf] at h; linarith,
    hb8, hb9, fun h ↦ by dsimp [cf] at h; linarith⟩,
    hFullOpt, fivePairPartition_card, hAggOpt, hObjEq, hValEq⟩

end ThreeBusBenchmark

end Papers.arxiv_2310_19369
