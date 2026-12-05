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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2310_19369.EconomicDispatch

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basis-Oriented Economic Dispatch Aggregation and Zipkin Bound `(2a)–(2c)`

Formalization of the aggregated Economic Dispatch linear program `(2a)–(2c)` from Section II-A
of Cardona-Vasquez,
Klatzer, and Wogrin (`arXiv:2310.19369v1`), including Erratum 1 (printed vs. weighted objective),
Zipkin's centroid lower bound, exact zero-error Basis-Oriented aggregation via shared dual
solutions over `Finpartition`, and the 6-hour three-regime benchmark.

## Main declarations

- `Papers.arxiv_2310_19369.edAggPrintedObj`, `Papers.arxiv_2310_19369.edAggWeightedObj`,
  `Papers.arxiv_2310_19369.IsEdAggFeasible`, `Papers.arxiv_2310_19369.IsEdAggPrintedOptimal`,
  `Papers.arxiv_2310_19369.IsEdAggWeightedOptimal`,
  `Papers.arxiv_2310_19369.convex_isEdAggFeasible`,
  `Papers.arxiv_2310_19369.isEdAggWeightedOptimal_iff_forall_hourly`.
- `Papers.arxiv_2310_19369.edAggPrintedObj_ne_edFullObj_counterexample`.
- `Papers.arxiv_2310_19369.edClusterWeight`, `Papers.arxiv_2310_19369.edClusterCentroid`,
  `Papers.arxiv_2310_19369.isEdAggFeasible_centroid_of_isEdFullFeasible`,
  `Papers.arxiv_2310_19369.edAggWeightedObj_centroid_eq_edFullObj`,
  `Papers.arxiv_2310_19369.edAggWeighted_opt_le_edFull_opt`,
  `Papers.arxiv_2310_19369.exists_edAggWeightedOptimal_of_isEdFullFeasible`,
  `Papers.arxiv_2310_19369.edAggWeighted_exact_of_shared_dual`,
  `Papers.arxiv_2310_19369.basisOriented_ed_zero_error`,
  `Papers.arxiv_2310_19369.edAggWeighted_lt_edFull_across_regimes`.

## Source correspondence

- `bare_jrnl.tex`, Section II-A (`\label{ssec:prevED}`, lines
  660–685): aggregated ED `(2a)–(2c)`, Zipkin aggregation bound, and
  Basis-Oriented zero-error centroid aggregation.

## Formalization Notes

- **Erratum 1 (Equation `(2a)`, line 676)**: printed objective omits
  the cluster weight `W r` on `∑_{g, r} C g * p g r`. Formalized and refuted by
  `edAggPrintedObj_ne_edFullObj_counterexample`, and repaired by `edAggWeightedObj`.
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

/-! ### 1. Printed vs. weighted aggregated ED `(2a)–(2c)` and Erratum 1 counterexample -/

section AggregatedAndErratum
variable {G R : Type*}

/-- Verbatim printed aggregated Economic Dispatch objective `(2a)`. -/
def edAggPrintedObj [Fintype G] [Fintype R] (C : G → ℝ) (cNsp : ℝ) (W : R → ℝ)
    (p : G → R → ℝ) (nsp : R → ℝ) : ℝ :=
  (∑ g, ∑ r, C g * p g r) + ∑ r, cNsp * nsp r * W r
lemma edAggPrintedObj_def [Fintype G] [Fintype R] (C : G → ℝ) (cNsp : ℝ) (W : R → ℝ)
    (p : G → R → ℝ) (nsp : R → ℝ) :
    edAggPrintedObj C cNsp W p nsp = (∑ g, ∑ r, C g * p g r) + ∑ r, cNsp * nsp r * W r := rfl

/-- Repaired weighted aggregated Economic Dispatch objective. -/
def edAggWeightedObj [Fintype G] [Fintype R] (C : G → ℝ) (cNsp : ℝ) (W : R → ℝ)
    (p : G → R → ℝ) (nsp : R → ℝ) : ℝ :=
  ∑ r, W r * ((∑ g, C g * p g r) + cNsp * nsp r)
lemma edAggWeightedObj_def [Fintype G] [Fintype R] (C : G → ℝ) (cNsp : ℝ) (W : R → ℝ)
    (p : G → R → ℝ) (nsp : R → ℝ) :
    edAggWeightedObj C cNsp W p nsp = ∑ r, W r * ((∑ g, C g * p g r) + cNsp * nsp r) := rfl

/-- The repaired weighted objective equals the `W`-weighted sum of hourly objectives. -/
theorem edAggWeightedObj_eq_sum_mul_edHourlyObj [Fintype G] [Fintype R] (C : G → ℝ) (cNsp : ℝ)
    (W : R → ℝ) (p : G → R → ℝ) (nsp : R → ℝ) :
    edAggWeightedObj C cNsp W p nsp = ∑ r, W r * edHourlyObj C cNsp (fun g ↦ p g r) (nsp r) := rfl

/-- Aggregated Economic Dispatch feasibility (`(2b)–(2c)`), with explicit `0 ≤ nsp r`. -/
def IsEdAggFeasible [Fintype G] (D_agg : R → ℝ) (pMin : G → ℝ) (pMax_agg : G → R → ℝ)
    (p : G → R → ℝ) (nsp : R → ℝ) : Prop :=
  (∀ r, (∑ g, p g r) + nsp r = D_agg r) ∧
    (∀ g r, pMin g ≤ p g r ∧ p g r ≤ pMax_agg g r) ∧ (∀ r, 0 ≤ nsp r)

/-- Optimality under the verbatim printed aggregated objective `(2a)`. -/
def IsEdAggPrintedOptimal [Fintype G] [Fintype R] (C : G → ℝ) (cNsp : ℝ) (W D_agg : R → ℝ)
    (pMin : G → ℝ) (pMax_agg : G → R → ℝ) (p : G → R → ℝ) (nsp : R → ℝ) : Prop :=
  IsEdAggFeasible D_agg pMin pMax_agg p nsp ∧
    ∀ p' nsp', IsEdAggFeasible D_agg pMin pMax_agg p' nsp' →
      edAggPrintedObj C cNsp W p nsp ≤ edAggPrintedObj C cNsp W p' nsp'

/-- Optimality under the repaired weighted aggregated objective. -/
def IsEdAggWeightedOptimal [Fintype G] [Fintype R] (C : G → ℝ) (cNsp : ℝ) (W D_agg : R → ℝ)
    (pMin : G → ℝ) (pMax_agg : G → R → ℝ) (p : G → R → ℝ) (nsp : R → ℝ) : Prop :=
  IsEdAggFeasible D_agg pMin pMax_agg p nsp ∧
    ∀ p' nsp', IsEdAggFeasible D_agg pMin pMax_agg p' nsp' →
      edAggWeightedObj C cNsp W p nsp ≤ edAggWeightedObj C cNsp W p' nsp'

section
variable [Fintype G] {D_agg nsp : R → ℝ} {pMin : G → ℝ} {pMax_agg p : G → R → ℝ}
@[simp, grind =] lemma isEdAggFeasible_iff : IsEdAggFeasible D_agg pMin pMax_agg p nsp ↔
    (∀ r, (∑ g, p g r) + nsp r = D_agg r) ∧ (∀ g r, pMin g ≤ p g r ∧ p g r ≤ pMax_agg g r) ∧
      (∀ r, 0 ≤ nsp r) := .rfl
lemma IsEdAggFeasible.balance_eq (h : IsEdAggFeasible D_agg pMin pMax_agg p nsp) (r : R) :
    (∑ g, p g r) + nsp r = D_agg r := h.1 r
lemma IsEdAggFeasible.lower_le (h : IsEdAggFeasible D_agg pMin pMax_agg p nsp) (g : G) (r : R) :
    pMin g ≤ p g r := (h.2.1 g r).1
lemma IsEdAggFeasible.le_upper (h : IsEdAggFeasible D_agg pMin pMax_agg p nsp) (g : G) (r : R) :
    p g r ≤ pMax_agg g r := (h.2.1 g r).2
lemma IsEdAggFeasible.nsp_nonneg (h : IsEdAggFeasible D_agg pMin pMax_agg p nsp) (r : R) :
    0 ≤ nsp r := h.2.2 r
/-- Aggregated Economic Dispatch feasibility decouples across representative periods. -/
theorem isEdAggFeasible_iff_forall_hourly : IsEdAggFeasible D_agg pMin pMax_agg p nsp ↔
    ∀ r, IsEdHourlyFeasible (D_agg r) pMin (fun g ↦ pMax_agg g r) (fun g ↦ p g r) (nsp r) := by
  simp only [isEdAggFeasible_iff, isEdHourlyFeasible_iff, forall_and, forall_comm (α := G)]
end

section
variable [Fintype G] [Fintype R] {C pMin : G → ℝ} {cNsp : ℝ} {W D_agg nsp : R → ℝ}
  {pMax_agg p : G → R → ℝ}
@[simp, grind =] lemma isEdAggPrintedOptimal_iff :
    IsEdAggPrintedOptimal C cNsp W D_agg pMin pMax_agg p nsp ↔
      IsEdAggFeasible D_agg pMin pMax_agg p nsp ∧ ∀ p' nsp',
        IsEdAggFeasible D_agg pMin pMax_agg p' nsp' →
          edAggPrintedObj C cNsp W p nsp ≤ edAggPrintedObj C cNsp W p' nsp' := .rfl
lemma IsEdAggPrintedOptimal.isEdAggFeasible
    (h : IsEdAggPrintedOptimal C cNsp W D_agg pMin pMax_agg p nsp) :
    IsEdAggFeasible D_agg pMin pMax_agg p nsp := h.1
lemma IsEdAggPrintedOptimal.le_obj
    (h : IsEdAggPrintedOptimal C cNsp W D_agg pMin pMax_agg p nsp) {p' : G → R → ℝ} {nsp' : R → ℝ}
    (h' : IsEdAggFeasible D_agg pMin pMax_agg p' nsp') :
    edAggPrintedObj C cNsp W p nsp ≤ edAggPrintedObj C cNsp W p' nsp' := h.2 p' nsp' h'
@[simp, grind =] lemma isEdAggWeightedOptimal_iff :
    IsEdAggWeightedOptimal C cNsp W D_agg pMin pMax_agg p nsp ↔
      IsEdAggFeasible D_agg pMin pMax_agg p nsp ∧ ∀ p' nsp',
        IsEdAggFeasible D_agg pMin pMax_agg p' nsp' →
          edAggWeightedObj C cNsp W p nsp ≤ edAggWeightedObj C cNsp W p' nsp' := .rfl
lemma IsEdAggWeightedOptimal.isEdAggFeasible
    (h : IsEdAggWeightedOptimal C cNsp W D_agg pMin pMax_agg p nsp) :
    IsEdAggFeasible D_agg pMin pMax_agg p nsp := h.1
lemma IsEdAggWeightedOptimal.le_obj
    (h : IsEdAggWeightedOptimal C cNsp W D_agg pMin pMax_agg p nsp) {p' : G → R → ℝ} {nsp' : R → ℝ}
    (h' : IsEdAggFeasible D_agg pMin pMax_agg p' nsp') :
    edAggWeightedObj C cNsp W p nsp ≤ edAggWeightedObj C cNsp W p' nsp' := h.2 p' nsp' h'
end

/-- Convexity of the aggregated Economic Dispatch feasible set. -/
theorem convex_isEdAggFeasible [Fintype G] (D_agg : R → ℝ) (pMin : G → ℝ)
    (pMax_agg : G → R → ℝ) :
    Convex ℝ {x : (G → R → ℝ) × (R → ℝ) | IsEdAggFeasible D_agg pMin pMax_agg x.1 x.2} := by
  intro x hx y hy a b ha hb hab; rw [Set.mem_ofPred_eq, isEdAggFeasible_iff_forall_hourly]; intro r
  simpa using convex_isEdHourlyFeasible (D_agg r) pMin (fun g ↦ pMax_agg g r)
    (x := (fun g ↦ x.1 g r, x.2 r)) (y := (fun g ↦ y.1 g r, y.2 r))
    ((isEdAggFeasible_iff_forall_hourly.mp hx) r)
    ((isEdAggFeasible_iff_forall_hourly.mp hy) r) ha hb hab

/-- When all cluster weights `W r` are strictly positive, weighted aggregated optimality
decouples into single-hour optimality at every representative period `r`. -/
theorem isEdAggWeightedOptimal_iff_forall_hourly [Fintype G] [Fintype R] {C : G → ℝ} {cNsp : ℝ}
    {W D_agg : R → ℝ} {pMin : G → ℝ} {pMax_agg p : G → R → ℝ} {nsp : R → ℝ} (hW : ∀ r, 0 < W r) :
    IsEdAggWeightedOptimal C cNsp W D_agg pMin pMax_agg p nsp ↔
      ∀ r, IsEdHourlyOptimal C cNsp (D_agg r) pMin (fun g ↦ pMax_agg g r)
        (fun g ↦ p g r) (nsp r) :=
  ⟨fun h ↦ (weighted_sum_hourly_optimal_iff hW h.isEdAggFeasible).mp h.2,
  fun h ↦ ⟨isEdAggFeasible_iff_forall_hourly.mpr fun r ↦ (h r).isEdHourlyFeasible,
    fun _ _ hp' ↦ by
      simp_rw [edAggWeightedObj_eq_sum_mul_edHourlyObj]
      exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
        ((h r).le_obj ((isEdAggFeasible_iff_forall_hourly.mp hp') r)) (hW r).le⟩⟩

private lemma fin2_dualFeas {lam : ℝ} {muLo muHi : Fin 2 → ℝ} (hlam : lam ≤ 5000)
    (h0 : 0 ≤ muLo 0 ∧ 0 ≤ muHi 0 ∧ lam + muLo 0 - muHi 0 = 3)
    (h1 : 0 ≤ muLo 1 ∧ 0 ≤ muHi 1 ∧ lam + muLo 1 - muHi 1 = 24) :
    IsEdHourlyDualFeasible ![3, 24] 5000 lam muLo muHi :=
  ⟨hlam, fun g ↦ by fin_cases g <;> [exact h0.1; exact h1.1],
    fun g ↦ by fin_cases g <;> [exact h0.2.1; exact h1.2.1],
    fun g ↦ by fin_cases g <;> [exact h0.2.2; exact h1.2.2]⟩

private lemma fin2_bounds {pMax p : Fin 2 → ℝ}
    (h0 : 0 ≤ p 0 ∧ p 0 ≤ pMax 0) (h1 : 0 ≤ p 1 ∧ p 1 ≤ pMax 1) :
    ∀ g, (![0, 0] : Fin 2 → ℝ) g ≤ p g ∧ p g ≤ pMax g :=
  fun g ↦ by fin_cases g <;> [exact h0; exact h1]

private lemma fin2_hourly_pair {D : ℝ} {pMax p : Fin 2 → ℝ} {nsp lam : ℝ} {muLo muHi : Fin 2 → ℝ}
    (hp : IsEdHourlyFeasible D ![0, 0] pMax p nsp)
    (hd : IsEdHourlyDualFeasible ![3, 24] 5000 lam muLo muHi)
    (hEq : edHourlyObj ![3, 24] 5000 p nsp = edHourlyDualObj D ![0, 0] pMax lam muLo muHi) :
    IsEdHourlyOptimal ![3, 24] 5000 D ![0, 0] pMax p nsp ∧
      IsEdHourlyDualOptimal ![3, 24] 5000 D ![0, 0] pMax lam muLo muHi :=
  ⟨isEdHourlyOptimal_of_eq_dualObj hp hd hEq, isEdHourlyDualOptimal_of_eq_primalObj hp hd hEq⟩

/-- **Erratum 1 Counterexample**: On a two-hour constant-demand wind-thermal system
(`C = ![3, 24]`, `cNsp = 5000`, `D = ![200, 200]`, `pMin = ![0, 0]`,
`pMax = fun g _ ↦ ![100, 1000] g`) aggregated into one representative period (`W 0 = 2`), both
hours share the optimal dual `(24, ![0, 0], ![21, 0])`, the full and weighted models both attain
`5400`, whereas every optimal solution of `(2a)` attains `2700 ≠ 5400`. -/
theorem edAggPrintedObj_ne_edFullObj_counterexample :
    let C : Fin 2 → ℝ := ![3, 24]; let cNsp : ℝ := 5000; let D : Fin 2 → ℝ := ![200, 200]
    let pMin : Fin 2 → ℝ := ![0, 0]; let pMax : Fin 2 → Fin 2 → ℝ := fun g _ ↦ ![100, 1000] g
    let W : Fin 1 → ℝ := ![2]; let D_agg : Fin 1 → ℝ := ![200]
    let pMax_agg : Fin 2 → Fin 1 → ℝ := fun g _ ↦ ![100, 1000] g
    ∃ (pFull : Fin 2 → Fin 2 → ℝ) (nspFull : Fin 2 → ℝ)
      (pAgg : Fin 2 → Fin 1 → ℝ) (nspAgg : Fin 1 → ℝ) (lam : ℝ) (muLo muHi : Fin 2 → ℝ),
      lam = 24 ∧ IsEdFullOptimal C cNsp D pMin pMax pFull nspFull ∧
      (∀ k, IsEdHourlyDualOptimal C cNsp (D k) pMin (fun g ↦ pMax g k) lam muLo muHi) ∧
      IsEdAggWeightedOptimal C cNsp W D_agg pMin pMax_agg pAgg nspAgg ∧
      IsEdAggPrintedOptimal C cNsp W D_agg pMin pMax_agg pAgg nspAgg ∧
      edFullObj C cNsp pFull nspFull = 5400 ∧ edAggWeightedObj C cNsp W pAgg nspAgg = 5400 ∧
      edAggPrintedObj C cNsp W pAgg nspAgg = 2700 ∧
      ∀ p' nsp', IsEdAggPrintedOptimal C cNsp W D_agg pMin pMax_agg p' nsp' →
        edAggPrintedObj C cNsp W p' nsp' ≠ edFullObj C cNsp pFull nspFull := by
  intro C cNsp D pMin pMax W D_agg pMax_agg
  let pFull : Fin 2 → Fin 2 → ℝ := fun g _ ↦ ![100, 100] g; let nspFull : Fin 2 → ℝ := ![0, 0]
  let pAgg : Fin 2 → Fin 1 → ℝ := fun g _ ↦ ![100, 100] g; let nspAgg : Fin 1 → ℝ := ![0]
  have hd : IsEdHourlyDualFeasible C cNsp 24 ![0, 0] ![21, 0] :=
    fin2_dualFeas (by norm_num) (by norm_num) (by norm_num)
  have hHour : ∀ k, IsEdHourlyOptimal C cNsp (D k) pMin (fun g ↦ pMax g k)
        (fun g ↦ pFull g k) (nspFull k) ∧
      IsEdHourlyDualOptimal C cNsp (D k) pMin (fun g ↦ pMax g k) 24 ![0, 0] ![21, 0] := fun k ↦
    fin2_hourly_pair ⟨by fin_cases k <;> norm_num [pFull, nspFull, D, Fin.sum_univ_two],
      fin2_bounds (by fin_cases k <;> norm_num [pFull, pMax])
        (by fin_cases k <;> norm_num [pFull, pMax]),
      by fin_cases k <;> norm_num [nspFull]⟩ hd
      (by fin_cases k <;> norm_num [edHourlyObj_def, edHourlyDualObj_def, C, cNsp, D, pMin, pMax,
        pFull, nspFull, Fin.sum_univ_two])
  have hAggFeas : IsEdAggFeasible D_agg pMin pMax_agg pAgg nspAgg :=
    ⟨fun r ↦ by fin_cases r; norm_num [pAgg, nspAgg, D_agg, Fin.sum_univ_two],
      fun g r ↦ by fin_cases g <;> fin_cases r <;> norm_num [pAgg, pMin, pMax_agg],
      fun r ↦ by fin_cases r; norm_num [nspAgg]⟩
  have hPrintedLB : ∀ p' nsp', IsEdAggFeasible D_agg pMin pMax_agg p' nsp' →
      2700 ≤ edAggPrintedObj C cNsp W p' nsp' := fun p' nsp' h' ↦ by
    have hbal := h'.balance_eq 0; simp only [Fin.sum_univ_two] at hbal
    have hD : D_agg 0 = 200 := rfl; have h0hi : p' 0 0 ≤ 100 := h'.le_upper 0 0
    have h1lo : (0 : ℝ) ≤ p' 1 0 := h'.lower_le 1 0; have hnsp : 0 ≤ nsp' 0 := h'.nsp_nonneg 0
    have hval : edAggPrintedObj C cNsp W p' nsp' = 3 * p' 0 0 + 24 * p' 1 0 + 5000 * nsp' 0 * 2 :=
      by simp [edAggPrintedObj, C, cNsp, W, Fin.sum_univ_two]
    linarith
  have hPrintedVal : edAggPrintedObj C cNsp W pAgg nspAgg = 2700 := by
    norm_num [edAggPrintedObj, C, cNsp, W, pAgg, nspAgg, Fin.sum_univ_two]
  have hFullVal : edFullObj C cNsp pFull nspFull = 5400 := by
    norm_num [edFullObj_def, C, cNsp, pFull, nspFull, Fin.sum_univ_two]
  refine ⟨pFull, nspFull, pAgg, nspAgg, 24, ![0, 0], ![21, 0], rfl,
    isEdFullOptimal_iff_forall_hourly.mpr fun k ↦ (hHour k).1, fun k ↦ (hHour k).2,
    (isEdAggWeightedOptimal_iff_forall_hourly (fun r ↦ by fin_cases r; norm_num [W])).mpr
      fun r ↦ by fin_cases r; exact (fin2_hourly_pair ((isEdAggFeasible_iff_forall_hourly.mp
        hAggFeas) 0) hd (by norm_num [edHourlyObj_def, edHourlyDualObj_def, C, cNsp, D_agg, pMin,
          pMax_agg, pAgg, nspAgg, Fin.sum_univ_two])).1,
    ⟨hAggFeas, fun p' nsp' h' ↦ hPrintedVal.le.trans (hPrintedLB p' nsp' h')⟩,
    hFullVal, by norm_num [edAggWeightedObj, C, cNsp, W, pAgg, nspAgg, Fin.sum_univ_two],
    hPrintedVal, fun p' nsp' hp' ↦ ?_⟩
  rw [le_antisymm ((hp'.le_obj hAggFeas).trans_eq hPrintedVal)
    (hPrintedLB p' nsp' hp'.isEdAggFeasible), hFullVal]; norm_num

end AggregatedAndErratum

/-! ### 2. Centroid aggregation over `Finpartition` and exact Basis-Oriented TSA theorem -/

section BasisOrientedAggregation
variable {G K : Type*}

/-- Cluster weight `|cl|` of a finite set of hours `cl : Finset K` in `ℝ`. -/
def edClusterWeight (cl : Finset K) : ℝ := (cl.card : ℝ)
lemma edClusterWeight_def (cl : Finset K) : edClusterWeight cl = (cl.card : ℝ) := rfl

/-- Every cluster belonging to a `Finpartition` has strictly positive weight. -/
theorem edClusterWeight_pos_of_mem_parts [DecidableEq K] {s : Finset K}
    (P : Finpartition s) {cl : Finset K} (hcl : cl ∈ P.parts) : 0 < edClusterWeight cl :=
  Nat.cast_pos.mpr (P.nonempty_of_mem_parts hcl).card_pos

/-- The sum of cluster weights across a partition of `Finset.univ` equals `Fintype.card K`. -/
theorem sum_edClusterWeight_eq_card [Fintype K] [DecidableEq K]
    (P : Finpartition (Finset.univ : Finset K)) :
    ∑ cl ∈ P.parts, edClusterWeight cl = (Fintype.card K : ℝ) := by
  simpa [edClusterWeight, Finset.card_univ] using congrArg (Nat.cast (R := ℝ)) P.sum_card_parts

/-- Cluster centroid `(∑ k ∈ cl, x k) / |cl|` of a time series `x : K → ℝ` on `cl : Finset K`. -/
noncomputable def edClusterCentroid (x : K → ℝ) (cl : Finset K) : ℝ :=
  (∑ k ∈ cl, x k) / (cl.card : ℝ)
lemma edClusterCentroid_def (x : K → ℝ) (cl : Finset K) :
    edClusterCentroid x cl = (∑ k ∈ cl, x k) / (cl.card : ℝ) := rfl

/-- Multiplying cluster weight by centroid recovers the cluster sum when `cl` is nonempty. -/
theorem edClusterWeight_mul_edClusterCentroid_eq_sum {x : K → ℝ} {cl : Finset K}
    (hcl : cl.Nonempty) : edClusterWeight cl * edClusterCentroid x cl = ∑ k ∈ cl, x k :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hcl.card_pos.ne')

/-- Weighted cluster centroids conserve the full-horizon sum over `Finset.univ`. -/
theorem sum_edClusterWeight_mul_edClusterCentroid_eq_sum [Fintype K] [DecidableEq K]
    (P : Finpartition (Finset.univ : Finset K)) (x : K → ℝ) :
    ∑ cl ∈ P.parts, edClusterWeight cl * edClusterCentroid x cl = ∑ k : K, x k := by
  calc ∑ cl ∈ P.parts, edClusterWeight cl * edClusterCentroid x cl
      = ∑ cl ∈ P.parts, ∑ k ∈ cl, x k := Finset.sum_congr rfl fun cl hcl ↦
        edClusterWeight_mul_edClusterCentroid_eq_sum (P.nonempty_of_mem_parts hcl)
    _ = ∑ k ∈ P.parts.biUnion id, x k := (Finset.sum_biUnion P.disjoint).symm
    _ = ∑ k : K, x k := by rw [P.biUnion_parts]

private lemma edHourlyDualObj_centroid_eq [Fintype G] {cl : Finset K} (hcl : cl.Nonempty)
    (D : K → ℝ) (pMin : G → ℝ) (pMax : G → K → ℝ) (lam : ℝ) (muLo muHi : G → ℝ) :
    edHourlyDualObj (edClusterCentroid D cl) pMin (fun g ↦ edClusterCentroid (pMax g) cl)
        lam muLo muHi =
      (∑ k ∈ cl, edHourlyDualObj (D k) pMin (fun g ↦ pMax g k) lam muLo muHi) / (cl.card : ℝ) := by
  have hne : (cl.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcl.card_pos.ne'
  have hlo : ∑ g, muLo g * pMin g = (∑ _k ∈ cl, ∑ g, muLo g * pMin g) / (cl.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]
  have hlam : lam * ((∑ k ∈ cl, D k) / (cl.card : ℝ)) = (∑ k ∈ cl, lam * D k) / (cl.card : ℝ) := by
    rw [mul_div_assoc', Finset.mul_sum]
  have hhi : ∑ g, muHi g * ((∑ k ∈ cl, pMax g k) / (cl.card : ℝ)) =
      (∑ k ∈ cl, ∑ g, muHi g * pMax g k) / (cl.card : ℝ) := by
    simp_rw [mul_div_assoc', Finset.mul_sum]; rw [← Finset.sum_div, Finset.sum_comm]
  simp only [edHourlyDualObj_def, edClusterCentroid, hlam, hhi]
  conv_lhs => rw [hlo, ← add_div, ← sub_div]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

section CentroidTheorems
variable [Fintype G] [Fintype K] [DecidableEq K]

/-- **Convexity / feasibility of cluster centroids**: for any partition `P`, the cluster-centroid
dispatch of any full-horizon feasible dispatch is feasible for the centroid aggregated ED LP. -/
theorem isEdAggFeasible_centroid_of_isEdFullFeasible
    (P : Finpartition (Finset.univ : Finset K)) {D : K → ℝ} {pMin : G → ℝ}
    {pMax p : G → K → ℝ} {nsp : K → ℝ} (hp : IsEdFullFeasible D pMin pMax p nsp) :
    IsEdAggFeasible (fun cl : P.parts ↦ edClusterCentroid D cl.1) pMin
      (fun g cl ↦ edClusterCentroid (pMax g) cl.1)
      (fun g cl ↦ edClusterCentroid (p g) cl.1) (fun cl ↦ edClusterCentroid nsp cl.1) := by
  refine ⟨fun cl ↦ ?_, fun g cl ↦ ⟨?_, div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k _ ↦ hp.le_upper g k) (Nat.cast_nonneg _)⟩,
    fun cl ↦ div_nonneg (Finset.sum_nonneg fun k _ ↦ hp.nsp_nonneg k) (Nat.cast_nonneg _)⟩
  · simp only [edClusterCentroid, ← Finset.sum_div, ← add_div]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact congrArg (· / (cl.1.card : ℝ)) (Finset.sum_congr rfl fun k _ ↦ hp.balance_eq k)
  · have hc : edClusterCentroid (fun _ ↦ pMin g) cl.1 = pMin g := by
      simp [edClusterCentroid, Nat.cast_ne_zero.mpr (P.nonempty_of_mem_parts cl.2).card_pos.ne']
    exact hc ▸ div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k _ ↦ hp.lower_le g k) (Nat.cast_nonneg _)

/-- Objective conservation: the repaired weighted aggregated objective evaluated at cluster
centroids equals the full-horizon objective for any dispatch `(p, nsp)`. -/
theorem edAggWeightedObj_centroid_eq_edFullObj
    (P : Finpartition (Finset.univ : Finset K)) (C : G → ℝ) (cNsp : ℝ)
    (p : G → K → ℝ) (nsp : K → ℝ) :
    edAggWeightedObj C cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
        (fun g cl ↦ edClusterCentroid (p g) cl.1)
        (fun cl ↦ edClusterCentroid nsp cl.1) = edFullObj C cNsp p nsp := by
  have h : ∀ cl ∈ P.parts, edClusterWeight cl * ((∑ g, C g * edClusterCentroid (p g) cl) +
      cNsp * edClusterCentroid nsp cl) = (∑ g, C g * (edClusterWeight cl *
        edClusterCentroid (p g) cl)) + cNsp * (edClusterWeight cl * edClusterCentroid nsp cl) := by
    intro cl _; rw [mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun g _ ↦ by ring) (by ring)
  rw [edAggWeightedObj_def, Finset.sum_coe_sort P.parts (fun cl ↦ edClusterWeight cl *
      ((∑ g, C g * edClusterCentroid (p g) cl) + cNsp * edClusterCentroid nsp cl)),
    Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_comm, edFullObj_def]
  simp only [← Finset.mul_sum, sum_edClusterWeight_mul_edClusterCentroid_eq_sum]

/-- **Zipkin lower bound**: any optimal solution of the repaired weighted centroid-aggregated ED
problem attains at most `edFullObj` of any full-horizon feasible dispatch. -/
theorem edAggWeighted_opt_le_edFull_opt
    (P : Finpartition (Finset.univ : Finset K)) {C : G → ℝ} {cNsp : ℝ} {D : K → ℝ}
    {pMin : G → ℝ} {pMax pFull : G → K → ℝ} {nspFull : K → ℝ}
    {pAgg : G → P.parts → ℝ} {nspAgg : P.parts → ℝ}
    (hAggOpt : IsEdAggWeightedOptimal C cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
      (fun cl : P.parts ↦ edClusterCentroid D cl.1) pMin
      (fun g cl ↦ edClusterCentroid (pMax g) cl.1) pAgg nspAgg)
    (hFullFeas : IsEdFullFeasible D pMin pMax pFull nspFull) :
    edAggWeightedObj C cNsp (fun cl : P.parts ↦ edClusterWeight cl.1) pAgg nspAgg ≤
      edFullObj C cNsp pFull nspFull :=
  (hAggOpt.le_obj (isEdAggFeasible_centroid_of_isEdFullFeasible P hFullFeas)).trans_eq
    (edAggWeightedObj_centroid_eq_edFullObj P C cNsp pFull nspFull)

/-- Whenever the full-horizon ED LP is feasible, the centroid-aggregated weighted ED LP over any
partition `P` admits an optimal dispatch. -/
theorem exists_edAggWeightedOptimal_of_isEdFullFeasible
    (P : Finpartition (Finset.univ : Finset K)) (C : G → ℝ) (cNsp : ℝ) {D : K → ℝ}
    {pMin : G → ℝ} {pMax : G → K → ℝ}
    (hfeas : ∃ pFull nspFull, IsEdFullFeasible D pMin pMax pFull nspFull) :
    ∃ (pAgg : G → P.parts → ℝ) (nspAgg : P.parts → ℝ),
      IsEdAggWeightedOptimal C cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
        (fun cl : P.parts ↦ edClusterCentroid D cl.1) pMin
        (fun g cl ↦ edClusterCentroid (pMax g) cl.1) pAgg nspAgg := by
  classical
  obtain ⟨_, _, hpFull⟩ := hfeas
  have hHourlyOpt : ∀ cl : P.parts, ∃ pCl nspCl, IsEdHourlyOptimal C cNsp
      (edClusterCentroid D cl.1) pMin (fun g ↦ edClusterCentroid (pMax g) cl.1) pCl nspCl :=
    fun cl ↦ by
      obtain ⟨pCl, nspCl, _, _, _, hopt, _, _⟩ :=
        exists_edHourlyOptimal_and_dualOptimal_of_feasible (C := C) (cNsp := cNsp)
          ⟨_, _, (isEdAggFeasible_iff_forall_hourly.mp
            (isEdAggFeasible_centroid_of_isEdFullFeasible P hpFull)) cl⟩
      exact ⟨pCl, nspCl, hopt⟩
  refine ⟨fun g cl ↦ (hHourlyOpt cl).choose g, fun cl ↦ (hHourlyOpt cl).choose_spec.choose, ?_⟩
  rw [isEdAggWeightedOptimal_iff_forall_hourly fun cl ↦ edClusterWeight_pos_of_mem_parts P cl.2]
  exact fun cl ↦ (hHourlyOpt cl).choose_spec.choose_spec

/-- **Exact Zero-Error Basis-Oriented Aggregation Theorem**: if `(pFull, nspFull)` is optimal
for `(1)` and on each cluster `cl ∈ P.parts` there exists a common dual tuple `(lam, muLo, muHi)`
that is dual-optimal for every hour `k ∈ cl`, then the centroid dispatch is optimal and every
optimal aggregated dispatch attains `edFullObj C cNsp pFull nspFull`. -/
theorem edAggWeighted_exact_of_shared_dual
    (P : Finpartition (Finset.univ : Finset K)) {C : G → ℝ} {cNsp : ℝ} {D : K → ℝ}
    {pMin : G → ℝ} {pMax pFull : G → K → ℝ} {nspFull : K → ℝ}
    (hfull : IsEdFullOptimal C cNsp D pMin pMax pFull nspFull)
    (hshared : ∀ cl ∈ P.parts, ∃ (lam : ℝ) (muLo muHi : G → ℝ),
      ∀ k ∈ cl, IsEdHourlyDualOptimal C cNsp (D k) pMin (fun g ↦ pMax g k) lam muLo muHi) :
    IsEdAggWeightedOptimal C cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
        (fun cl : P.parts ↦ edClusterCentroid D cl.1) pMin
        (fun g cl ↦ edClusterCentroid (pMax g) cl.1)
        (fun g cl ↦ edClusterCentroid (pFull g) cl.1)
        (fun cl ↦ edClusterCentroid nspFull cl.1) ∧
      ∀ (pAgg : G → P.parts → ℝ) (nspAgg : P.parts → ℝ),
        IsEdAggWeightedOptimal C cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
          (fun cl : P.parts ↦ edClusterCentroid D cl.1) pMin
          (fun g cl ↦ edClusterCentroid (pMax g) cl.1) pAgg nspAgg →
        edAggWeightedObj C cNsp (fun cl : P.parts ↦ edClusterWeight cl.1) pAgg nspAgg =
          edFullObj C cNsp pFull nspFull := by
  have hCentFeas := isEdAggFeasible_centroid_of_isEdFullFeasible P hfull.isEdFullFeasible
  have hCentOpt : IsEdAggWeightedOptimal C cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
      (fun cl : P.parts ↦ edClusterCentroid D cl.1) pMin
      (fun g cl ↦ edClusterCentroid (pMax g) cl.1)
      (fun g cl ↦ edClusterCentroid (pFull g) cl.1) (fun cl ↦ edClusterCentroid nspFull cl.1) := by
    rw [isEdAggWeightedOptimal_iff_forall_hourly fun cl ↦ edClusterWeight_pos_of_mem_parts P cl.2]
    intro cl; obtain ⟨lam, muLo, muHi, hclDual⟩ := hshared cl.1 cl.2
    obtain ⟨k₀, hk₀⟩ := P.nonempty_of_mem_parts cl.2
    have hDualFeas := (hclDual k₀ hk₀).isEdHourlyDualFeasible
    have hHourEq : ∀ k ∈ cl.1, edHourlyObj C cNsp (fun g ↦ pFull g k) (nspFull k) =
        edHourlyDualObj (D k) pMin (fun g ↦ pMax g k) lam muLo muHi := fun k hk ↦ by
      obtain ⟨_, _, _, hDualk, hEqk⟩ := exists_edHourlyDualOptimal_of_isEdHourlyOptimal
        ((isEdFullOptimal_iff_forall_hourly.mp hfull) k)
      exact hEqk.symm.trans (le_antisymm (hDualk.le_dualObj hDualFeas)
        ((hclDual k hk).le_dualObj hDualk.isEdHourlyDualFeasible)).symm
    have hObjCent : edHourlyObj C cNsp (fun g ↦ edClusterCentroid (pFull g) cl.1)
        (edClusterCentroid nspFull cl.1) =
        (∑ k ∈ cl.1, edHourlyObj C cNsp (fun g ↦ pFull g k) (nspFull k)) / (cl.1.card : ℝ) := by
      simp only [edHourlyObj_def, edClusterCentroid, Finset.sum_add_distrib]
      simp_rw [mul_div_assoc', Finset.mul_sum]; rw [← Finset.sum_div, Finset.sum_comm, ← add_div]
    refine isEdHourlyOptimal_of_eq_dualObj ((isEdAggFeasible_iff_forall_hourly.mp hCentFeas) cl)
      hDualFeas ?_
    rw [hObjCent, edHourlyDualObj_centroid_eq (P.nonempty_of_mem_parts cl.2)]
    exact congrArg (· / (cl.1.card : ℝ)) (Finset.sum_congr rfl hHourEq)
  refine ⟨hCentOpt, fun pAgg nspAgg hAggOpt ↦ le_antisymm
    (edAggWeighted_opt_le_edFull_opt P hAggOpt hfull.isEdFullFeasible) ?_⟩
  rw [← edAggWeightedObj_centroid_eq_edFullObj P C cNsp pFull nspFull]
  exact hCentOpt.le_obj hAggOpt.isEdAggFeasible

/-- **Basis-Oriented Partition Zero-Error Theorem**: `Finpartition.ofSetoid (Setoid.ker duals)`
has at most `(Finset.univ.image duals).card` clusters and yields exact zero aggregation error. -/
theorem basisOriented_ed_zero_error
    {C : G → ℝ} {cNsp : ℝ} {D : K → ℝ} {pMin : G → ℝ} {pMax pFull : G → K → ℝ}
    {nspFull : K → ℝ} (hfull : IsEdFullOptimal C cNsp D pMin pMax pFull nspFull)
    (duals : K → ℝ × (G → ℝ) × (G → ℝ))
    (hduals : ∀ k, IsEdHourlyDualOptimal C cNsp (D k) pMin (fun g ↦ pMax g k)
      (duals k).1 (duals k).2.1 (duals k).2.2) :
    ∃ P : Finpartition (Finset.univ : Finset K),
      P.parts.card ≤ (Finset.univ.image duals).card ∧
      IsEdAggWeightedOptimal C cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
        (fun cl : P.parts ↦ edClusterCentroid D cl.1) pMin
        (fun g cl ↦ edClusterCentroid (pMax g) cl.1)
        (fun g cl ↦ edClusterCentroid (pFull g) cl.1)
        (fun cl ↦ edClusterCentroid nspFull cl.1) ∧
      ∀ (pAgg : G → P.parts → ℝ) (nspAgg : P.parts → ℝ),
        IsEdAggWeightedOptimal C cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
          (fun cl : P.parts ↦ edClusterCentroid D cl.1) pMin
          (fun g cl ↦ edClusterCentroid (pMax g) cl.1) pAgg nspAgg →
        edAggWeightedObj C cNsp (fun cl : P.parts ↦ edClusterWeight cl.1) pAgg nspAgg =
          edFullObj C cNsp pFull nspFull := by
  classical
  let s : Setoid K := Setoid.ker duals
  let P : Finpartition (Finset.univ : Finset K) := Finpartition.ofSetoid s
  have hP : P.parts = Finset.univ.image fun a : K ↦ Finset.univ.filter fun b ↦ s.r a b := rfl
  have hcard : P.parts.card ≤ (Finset.univ.image duals).card := by
    let f : (ℝ × (G → ℝ) × (G → ℝ)) → Finset K := fun d ↦ Finset.univ.filter fun b ↦ d = duals b
    refine (Finset.card_le_card (t := (Finset.univ.image duals).image f) fun cl hcl ↦ ?_).trans
      Finset.card_image_le
    rw [hP, Finset.mem_image] at hcl; obtain ⟨a, _, rfl⟩ := hcl
    exact Finset.mem_image.mpr ⟨duals a, Finset.mem_image_of_mem duals (Finset.mem_univ a),
      by ext b; simp [f, s]⟩
  have hshared : ∀ cl ∈ P.parts, ∃ (lam : ℝ) (muLo muHi : G → ℝ),
      ∀ k ∈ cl, IsEdHourlyDualOptimal C cNsp (D k) pMin (fun g ↦ pMax g k) lam muLo muHi := by
    intro cl hcl; rw [hP, Finset.mem_image] at hcl; obtain ⟨a, _, rfl⟩ := hcl
    refine ⟨(duals a).1, (duals a).2.1, (duals a).2.2, fun k hk ↦ ?_⟩
    have hEq : duals a = duals k := (Finset.mem_filter.mp hk).2; simpa [← hEq] using hduals k
  obtain ⟨hopt, hzero⟩ := edAggWeighted_exact_of_shared_dual P hfull hshared
  exact ⟨P, hcard, hopt, hzero⟩

end CentroidTheorems

private lemma fin6_supIndep (s : Finset (Finset (Fin 6)))
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ x : Fin 6, x ∈ a → x ∉ b) : s.SupIndep id :=
  Finset.supIndep_iff_pairwiseDisjoint.mpr fun a ha b hb hab ↦
    Finset.disjoint_left.mpr (h a ha b hb hab)

/-- **Three-regime Wind + Thermal + NSP benchmark**: on a 6-hour dispatch with wind (`3 €/MWh`),
thermal (`24 €/MWh`, `1000 MW`), and non-supplied power (`5000 €/MWh`), a 3-cluster Basis-Oriented
partition attains exact zero error (`1071700`), whereas cross-regime clustering into 2 clusters
yields `1063300 < 1071700`. -/
theorem edAggWeighted_lt_edFull_across_regimes :
    let C : Fin 2 → ℝ := ![3, 24]; let cNsp : ℝ := 5000; let pMin : Fin 2 → ℝ := ![0, 0]
    let D : Fin 6 → ℝ := ![200, 300, 600, 800, 1200, 1400]
    let pMax : Fin 2 → Fin 6 → ℝ :=
      fun g k ↦ if g = 0 then ![400, 500, 200, 400, 100, 300] k else 1000
    ∃ (PBasis PCross : Finpartition (Finset.univ : Finset (Fin 6)))
      (pFull : Fin 2 → Fin 6 → ℝ) (nspFull : Fin 6 → ℝ)
      (pCross : Fin 2 → PCross.parts → ℝ) (nspCross : PCross.parts → ℝ),
      PBasis.parts.card = 3 ∧ PCross.parts.card = 2 ∧
      IsEdFullOptimal C cNsp D pMin pMax pFull nspFull ∧
      IsEdAggWeightedOptimal C cNsp (fun cl : PBasis.parts ↦ edClusterWeight cl.1)
        (fun cl : PBasis.parts ↦ edClusterCentroid D cl.1) pMin
        (fun g cl ↦ edClusterCentroid (pMax g) cl.1)
        (fun g cl ↦ edClusterCentroid (pFull g) cl.1)
        (fun cl ↦ edClusterCentroid nspFull cl.1) ∧
      edAggWeightedObj C cNsp (fun cl : PBasis.parts ↦ edClusterWeight cl.1)
        (fun g cl ↦ edClusterCentroid (pFull g) cl.1)
        (fun cl ↦ edClusterCentroid nspFull cl.1) = edFullObj C cNsp pFull nspFull ∧
      IsEdAggWeightedOptimal C cNsp (fun cl : PCross.parts ↦ edClusterWeight cl.1)
        (fun cl : PCross.parts ↦ edClusterCentroid D cl.1) pMin
        (fun g cl ↦ edClusterCentroid (pMax g) cl.1) pCross nspCross ∧
      edAggWeightedObj C cNsp (fun cl : PCross.parts ↦ edClusterWeight cl.1) pCross nspCross <
        edFullObj C cNsp pFull nspFull := by
  intro C cNsp pMin D pMax
  let cl0 : Finset (Fin 6) := {0, 1}; let cl1 : Finset (Fin 6) := {2, 3}
  let cl2 : Finset (Fin 6) := {4, 5}; let clMix : Finset (Fin 6) := {0, 1, 2, 3}
  let PBasis : Finpartition (Finset.univ : Finset (Fin 6)) :=
    ⟨{cl0, cl1, cl2}, fin6_supIndep _ (by decide), by decide, by decide⟩
  let PCross : Finpartition (Finset.univ : Finset (Fin 6)) :=
    ⟨{clMix, cl2}, fin6_supIndep _ (by decide), by decide, by decide⟩
  let pFull : Fin 2 → Fin 6 → ℝ :=
    fun g k ↦ if g = 0 then ![200, 300, 200, 400, 100, 300] k else ![0, 0, 400, 400, 1000, 1000] k
  let nspFull : Fin 6 → ℝ := ![0, 0, 0, 0, 100, 100]
  let duals : Fin 6 → ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    ![(3, ![0, 21], ![0, 0]), (3, ![0, 21], ![0, 0]), (24, ![0, 0], ![21, 0]),
      (24, ![0, 0], ![21, 0]), (5000, ![0, 0], ![4997, 4976]), (5000, ![0, 0], ![4997, 4976])]
  have hHourlyPairs : ∀ k : Fin 6,
      IsEdHourlyOptimal C cNsp (D k) pMin (fun g ↦ pMax g k) (fun g ↦ pFull g k) (nspFull k) ∧
        IsEdHourlyDualOptimal C cNsp (D k) pMin (fun g ↦ pMax g k)
          (duals k).1 (duals k).2.1 (duals k).2.2 := fun k ↦
    fin2_hourly_pair
      ⟨by fin_cases k <;> norm_num [pFull, nspFull, D, Fin.sum_univ_two],
        fin2_bounds (by fin_cases k <;> norm_num [pFull, pMax])
          (by fin_cases k <;> norm_num [pFull, pMax]),
        by fin_cases k <;> norm_num [nspFull]⟩
      (fin2_dualFeas (by fin_cases k <;> norm_num [duals])
        (by fin_cases k <;> norm_num [duals]) (by fin_cases k <;> norm_num [duals]))
      (by fin_cases k <;> norm_num [edHourlyObj_def, edHourlyDualObj_def, C, cNsp, D, pMin, pMax,
        pFull, nspFull, duals, Fin.sum_univ_two])
  have hShared : ∀ cl ∈ PBasis.parts, ∃ (lam : ℝ) (muLo muHi : Fin 2 → ℝ),
      ∀ k ∈ cl, IsEdHourlyDualOptimal C cNsp (D k) pMin (fun g ↦ pMax g k) lam muLo muHi := by
    intro cl hcl; simp only [PBasis, Finset.mem_insert, Finset.mem_singleton] at hcl
    rcases hcl with rfl | rfl | rfl
    · refine ⟨3, ![0, 21], ![0, 0], fun k hk ↦ ?_⟩
      rcases (by simpa [cl0] using hk : k = 0 ∨ k = 1) with rfl | rfl <;> exact (hHourlyPairs _).2
    · refine ⟨24, ![0, 0], ![21, 0], fun k hk ↦ ?_⟩
      rcases (by simpa [cl1] using hk : k = 2 ∨ k = 3) with rfl | rfl <;> exact (hHourlyPairs _).2
    · refine ⟨5000, ![0, 0], ![4997, 4976], fun k hk ↦ ?_⟩
      rcases (by simpa [cl2] using hk : k = 4 ∨ k = 5) with rfl | rfl <;> exact (hHourlyPairs _).2
  obtain ⟨hBasisOpt, -⟩ := edAggWeighted_exact_of_shared_dual PBasis
    (isEdFullOptimal_iff_forall_hourly.mpr fun k ↦ (hHourlyPairs k).1) hShared
  let pCross₀ : Fin 2 → Finset (Fin 6) → ℝ :=
    fun g cl ↦ if cl = clMix then ![375, 100] g else ![200, 1000] g
  let nspCross₀ : Finset (Fin 6) → ℝ := fun cl ↦ if cl = clMix then 0 else 100
  let pCross : Fin 2 → PCross.parts → ℝ := fun g cl ↦ pCross₀ g cl.1
  let nspCross : PCross.parts → ℝ := fun cl ↦ nspCross₀ cl.1
  have hclMixNe : clMix ≠ cl2 := by decide
  have hCrossOpt : IsEdAggWeightedOptimal C cNsp (fun cl : PCross.parts ↦ edClusterWeight cl.1)
      (fun cl : PCross.parts ↦ edClusterCentroid D cl.1) pMin
      (fun g cl ↦ edClusterCentroid (pMax g) cl.1) pCross nspCross := by
    rw [isEdAggWeightedOptimal_iff_forall_hourly
      fun cl ↦ edClusterWeight_pos_of_mem_parts PCross cl.2]
    intro ⟨cl, hcl⟩; simp only [PCross, Finset.mem_insert, Finset.mem_singleton] at hcl
    rcases hcl with rfl | rfl
    · exact (fin2_hourly_pair
        ⟨by norm_num [pCross, nspCross, pCross₀, nspCross₀, edClusterCentroid, clMix, D,
            Fin.sum_univ_two, Fin.sum_univ_six],
          fin2_bounds
            (by norm_num [pCross, pCross₀, edClusterCentroid, clMix, pMax, Fin.sum_univ_six])
            (by norm_num [pCross, pCross₀, edClusterCentroid, clMix, pMax, Fin.sum_univ_six]),
          by norm_num [nspCross, nspCross₀]⟩
        (fin2_dualFeas (lam := 24) (muLo := ![0, 0]) (muHi := ![21, 0])
          (by norm_num) (by norm_num) (by norm_num))
        (by norm_num [edHourlyObj_def, edHourlyDualObj_def, C, cNsp, edClusterCentroid, clMix, D,
          pMin, pMax, pCross, nspCross, pCross₀, nspCross₀,
          Fin.sum_univ_two, Fin.sum_univ_six])).1
    · exact (fin2_hourly_pair
        ⟨by norm_num [pCross, nspCross, pCross₀, nspCross₀, hclMixNe.symm, edClusterCentroid, cl2,
            D, Fin.sum_univ_two, Fin.sum_univ_six],
          fin2_bounds
            (by norm_num [pCross, pCross₀, hclMixNe.symm, edClusterCentroid, cl2, pMax,
              Fin.sum_univ_six])
            (by norm_num [pCross, pCross₀, hclMixNe.symm, edClusterCentroid, cl2, pMax,
              Fin.sum_univ_six]),
          by norm_num [nspCross, nspCross₀, hclMixNe.symm]⟩
        (fin2_dualFeas (lam := 5000) (muLo := ![0, 0]) (muHi := ![4997, 4976])
          (by norm_num) (by norm_num) (by norm_num))
        (by norm_num [edHourlyObj_def, edHourlyDualObj_def, C, cNsp, edClusterCentroid, cl2,
          hclMixNe.symm, D, pMin, pMax, pCross, nspCross, pCross₀, nspCross₀,
          Fin.sum_univ_two, Fin.sum_univ_six])).1
  have hFullSum : edFullObj C cNsp pFull nspFull = 1071700 := by
    norm_num [edFullObj_def, C, cNsp, pFull, nspFull, Fin.sum_univ_two, Fin.sum_univ_six]
  have hCrossSum :
      edAggWeightedObj C cNsp (fun cl : PCross.parts ↦ edClusterWeight cl.1) pCross nspCross =
        1063300 := by
    rw [edAggWeightedObj_def, Finset.sum_coe_sort PCross.parts
      (fun cl ↦ edClusterWeight cl * ((∑ g, C g * pCross₀ g cl) + cNsp * nspCross₀ cl))]
    change ∑ cl ∈ ({clMix, cl2} : Finset (Finset (Fin 6))), _ = 1063300
    rw [Finset.sum_pair hclMixNe]
    norm_num [edClusterWeight, clMix, cl2, C, cNsp, pCross₀, nspCross₀, hclMixNe.symm,
      Fin.sum_univ_two]
  refine ⟨PBasis, PCross, pFull, nspFull, pCross, nspCross, by decide, by decide,
    isEdFullOptimal_iff_forall_hourly.mpr fun k ↦ (hHourlyPairs k).1, hBasisOpt,
    edAggWeightedObj_centroid_eq_edFullObj PBasis C cNsp pFull nspFull, hCrossOpt, ?_⟩
  rw [hCrossSum, hFullSum]; norm_num

end BasisOrientedAggregation

end Papers.arxiv_2310_19369
