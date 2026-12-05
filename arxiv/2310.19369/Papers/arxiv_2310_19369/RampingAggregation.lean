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
public import Papers.arxiv_2310_19369.RampingDuality

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Time Series Aggregation and Contiguous Block Decoupling for Ramping Dispatch

Formalization of Section IV-B (`\label{ssec:resRamp}`, Case A `\label{sssec:CaseA}`, Case B
`\label{sssec:CaseB}`, Tables VII–IX `\label{tab_SNR}`)
of David Cardona-Vasquez, Thomas Klatzer, and Sonja Wogrin, *Enhancing Time Series Aggregation For
Power System Optimization Models: Incorporating Network and Ramping Constraints*
(`arXiv:2310.19369v1`), proved under standard Lean axioms.

## Main declarations

- **Case A hourly relaxation & Table VII**: `Papers.arxiv_2310_19369.rmpAggObj`,
  `Papers.arxiv_2310_19369.IsRmpNoRampAggFeasible`,
  `Papers.arxiv_2310_19369.rmpHourlyBasisAgg_le_full`,
  `Papers.arxiv_2310_19369.caseA_hourlyAgg_strict_gap`,
  `Papers.arxiv_2310_19369.tableVII_caseA_arithmetic`.
- **Case B contiguous block decoupling, variable-length basis aggregation & Tables VIII–IX**:
  `Papers.arxiv_2310_19369.IsContiguousPartition`, `Papers.arxiv_2310_19369.rmpBlockObj`,
  `Papers.arxiv_2310_19369.IsRmpBlockFeasible`, `Papers.arxiv_2310_19369.IsRmpBlockOptimal`,
  `Papers.arxiv_2310_19369.rmpFull_decouples_of_zero_boundary_duals`,
  `Papers.arxiv_2310_19369.rmpFull_decouples_of_optimal`,
  `Papers.arxiv_2310_19369.rmpVariableLength_basisAgg_zero_error`,
  `Papers.arxiv_2310_19369.rmpBlockAgg_zero_error`,
  `Papers.arxiv_2310_19369.rmp_twoBlock_concrete_exact`,
  `Papers.arxiv_2310_19369.tableVIII_tableIX_arithmetic`.

## Source correspondence

- `bare_jrnl.tex`, Section IV-B1 Case A (`\label{sssec:CaseA}`,
  Table VII `\label{tab_SNR}`, lines 954–971): `rmpAggObj`, `IsRmpNoRampAggFeasible`,
  `rmpHourlyBasisAgg_le_full`, `caseA_hourlyAgg_strict_gap`, `tableVII_caseA_arithmetic`.
- `bare_jrnl.tex`, Section III-C (`\label{ssec:rampingalg}`,
  lines 831–838) and Section IV-B2 Case B (`\label{sssec:CaseB}`, Table VIII `\label{tab_agg1}`,
  Table IX `\label{tab_summ_all}`, lines 973–1041): `IsContiguousPartition`, `rmpBlockObj`,
  `IsRmpBlockFeasible`, `IsRmpBlockOptimal`, `rmpFull_decouples_of_zero_boundary_duals`,
  `rmpFull_decouples_of_optimal`, `rmpVariableLength_basisAgg_zero_error`, `rmpBlockAgg_zero_error`,
  `rmp_twoBlock_concrete_exact`, `tableVIII_tableIX_arithmetic`.

## Formalization Notes

- **Erratum 5 (Case A `\label{sssec:CaseA}` vs Table VII `\label{tab_SNR}`, lines 957, 965)**:
  `61,722,846` vs. `75,269,408` is an `18.00%` reduction relative to `75,269,408` (vs. `22%`
  stated in text, whereas `(75269408 - 61722846) / 61722846 ≈ 21.95%`; verified in
  `tableVII_caseA_arithmetic`).
- **Erratum 6 (Case B `\label{sssec:CaseB}` & Table IX vs Table VIII `\label{tab_agg1}`,
  lines 977, 986–1014, 1034)**: Table VIII sums to `6,877` total 1st-step subsets (`487` of length
  `≥ 2`, vs. `489` in text) and `72` bases (`70` of length `≥ 2`), while the `681` required
  representative hours sum all `72` bases (`tableVIII_tableIX_arithmetic`).
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

/-! ### 1. Case A Hourly Centroid Relaxation and Table VII -/

section HourlyAgg
variable {M : ℕ} {W Th : Type*} [Fintype W] [Fintype Th] (weight : Fin M → ℝ)
  (vcW : W → ℝ) (vcT : Th → ℝ) (vcNsp : ℝ) (pMinW : W → ℝ) (pMaxW : W → Fin M → ℝ)
  (pMinT : Th → ℝ) (pMaxT : Th → Fin M → ℝ) (D : Fin M → ℝ)
  (pW : W → Fin M → ℝ) (pT : Th → Fin M → ℝ) (nsp : Fin M → ℝ)

/-- Weighted objective `(2a)` of an aggregated ED problem over `M` representative periods. -/
def rmpAggObj : ℝ :=
  (∑ w, ∑ r, weight r * (vcW w * pW w r)) + (∑ t, ∑ r, weight r * (vcT t * pT t r)) +
    ∑ r, weight r * (vcNsp * nsp r)

lemma rmpAggObj_def : rmpAggObj weight vcW vcT vcNsp pW pT nsp =
    (∑ w, ∑ r, weight r * (vcW w * pW w r)) + (∑ t, ∑ r, weight r * (vcT t * pT t r)) +
      ∑ r, weight r * (vcNsp * nsp r) := rfl

@[simp, grind =] lemma rmpAggObj_apply : rmpAggObj weight vcW vcT vcNsp pW pT nsp =
    (∑ w, ∑ r, weight r * (vcW w * pW w r)) + (∑ t, ∑ r, weight r * (vcT t * pT t r)) +
      ∑ r, weight r * (vcNsp * nsp r) := rfl

/-- Feasibility `(2b)–(2c)` of an aggregated unlinked ED problem over `M` representative periods. -/
def IsRmpNoRampAggFeasible : Prop :=
  (∀ r, (∑ w, pW w r) + (∑ t, pT t r) + nsp r = D r) ∧
  (∀ w r, pMinW w ≤ pW w r ∧ pW w r ≤ pMaxW w r) ∧
  (∀ t r, pMinT t ≤ pT t r ∧ pT t r ≤ pMaxT t r) ∧ (∀ r, 0 ≤ nsp r)

@[simp, grind =] lemma isRmpNoRampAggFeasible_iff :
    IsRmpNoRampAggFeasible pMinW pMaxW pMinT pMaxT D pW pT nsp ↔
      (∀ r, (∑ w, pW w r) + (∑ t, pT t r) + nsp r = D r) ∧
      (∀ w r, pMinW w ≤ pW w r ∧ pW w r ≤ pMaxW w r) ∧
      (∀ t r, pMinT t ≤ pT t r ∧ pT t r ≤ pMaxT t r) ∧ (∀ r, 0 ≤ nsp r) := .rfl

end HourlyAgg

section HourlyAggThm
variable {M N : ℕ} {W Th : Type*} [Fintype W] [Fintype Th]

/-- **Case A centroid relaxation**: averaging any full-feasible ramping dispatch over a surjective
hourly partition `π : Fin (N + 1) → Fin M` yields an unlinked aggregated-feasible dispatch with
identical objective, so the unlinked hourly-basis aggregate lower-bounds the full ramping model. -/
theorem rmpHourlyBasisAgg_le_full (π : Fin (N + 1) → Fin M) (hsurj : Function.Surjective π)
    {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ} {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ}
    {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ} {D : Fin (N + 1) → ℝ} {ru rd : Th → ℝ}
    {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ} {nsp : Fin (N + 1) → ℝ}
    (hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp) :
    let weight : Fin M → ℝ := fun r ↦ ((Finset.univ.filter fun k ↦ π k = r).card : ℝ)
    let D_agg : Fin M → ℝ := fun r ↦ (∑ k with π k = r, D k) / weight r
    let pMaxW_agg : W → Fin M → ℝ := fun w r ↦ (∑ k with π k = r, pMaxW w k) / weight r
    let pMaxT_agg : Th → Fin M → ℝ := fun t r ↦ (∑ k with π k = r, pMaxT t k) / weight r
    let pW_agg : W → Fin M → ℝ := fun w r ↦ (∑ k with π k = r, pW w k) / weight r
    let pT_agg : Th → Fin M → ℝ := fun t r ↦ (∑ k with π k = r, pT t k) / weight r
    let nsp_agg : Fin M → ℝ := fun r ↦ (∑ k with π k = r, nsp k) / weight r
    IsRmpNoRampAggFeasible pMinW pMaxW_agg pMinT pMaxT_agg D_agg pW_agg pT_agg nsp_agg ∧
    rmpAggObj weight vcW vcT vcNsp pW_agg pT_agg nsp_agg = rmpFullObj vcW vcT vcNsp pW pT nsp := by
  intro weight D_agg pMaxW_agg pMaxT_agg pW_agg pT_agg nsp_agg
  have hpf := hp; rw [isRmpFullFeasible_iff] at hpf
  have hwPos : ∀ r, 0 < weight r := fun r ↦ by
    obtain ⟨k, hk⟩ := hsurj r
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)
  refine ⟨⟨fun r ↦ ?_, fun w r ↦ ⟨?_, ?_⟩, fun t r ↦ ⟨?_, ?_⟩, fun r ↦ ?_⟩, ?_⟩
  · simp only [pW_agg, pT_agg, nsp_agg, D_agg, ← Finset.sum_div]; rw [← add_div, ← add_div]
    congr 1
    rw [Finset.sum_comm (f := fun w k ↦ pW w k), Finset.sum_comm (f := fun t k ↦ pT t k),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hpf.1 k
  · rw [le_div_iff₀ (hwPos r), show pMinW w * weight r = ∑ _k with π _k = r, pMinW w by
      simp [weight, mul_comm]]
    exact Finset.sum_le_sum fun k _ ↦ (hpf.2.2.2.1 w k).1
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ (hpf.2.2.2.1 w k).2) (hwPos r).le
  · rw [le_div_iff₀ (hwPos r), show pMinT t * weight r = ∑ _k with π _k = r, pMinT t by
      simp [weight, mul_comm]]
    exact Finset.sum_le_sum fun k _ ↦ (hpf.2.2.2.2.1 t k).1
  · exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k _ ↦ (hpf.2.2.2.2.1 t k).2) (hwPos r).le
  · exact div_nonneg (Finset.sum_nonneg fun k _ ↦ hpf.2.2.2.2.2 k) (hwPos r).le
  · have hfib (f : Fin (N + 1) → ℝ) (c : ℝ) :
        ∑ r, weight r * (c * ((∑ k with π k = r, f k) / weight r)) = ∑ k, c * f k := by
      simp_rw [show ∀ r, weight r * (c * ((∑ k with π k = r, f k) / weight r)) =
          ∑ k with π k = r, c * f k from fun r ↦ by
        rw [mul_left_comm, mul_div_cancel₀ _ (hwPos r).ne', Finset.mul_sum]]
      exact Finset.sum_fiberwise Finset.univ π (fun k ↦ c * f k)
    simp only [rmpAggObj_apply, rmpFullObj_apply, pW_agg, pT_agg, nsp_agg, hfib]

end HourlyAggThm

/-- Concrete 4-period witness for Case A: clustering hours by 1-hour basis
with weights `[2, 2]` yields strictly lower objective (`102 < 114`) than the full ramping LP. -/
theorem caseA_hourlyAgg_strict_gap :
    let weight : Fin 2 → ℝ := ![2, 2]; let D : Fin 4 → ℝ := ![1, 2, 1, 2]
    let D_agg : Fin 2 → ℝ := ![1, 2]
    ∃ pW_agg pT_agg nsp_agg,
      IsRmpNoRampAggFeasible (fun _ : Unit ↦ 0) (fun _ ↦ ![2, 0]) (fun _ : Unit ↦ 0)
        (fun _ _ ↦ 10) D_agg pW_agg pT_agg nsp_agg ∧
      ∀ pW pT nsp, IsRmpFullFeasible (fun _ : Unit ↦ 0) (fun _ ↦ ![2, 0, 2, 0])
        (fun _ : Unit ↦ 0) (fun _ _ ↦ 10) D (fun _ ↦ 0.5) (fun _ ↦ 0.5) pW pT nsp →
        rmpAggObj weight (fun _ : Unit ↦ 3) (fun _ : Unit ↦ 24) 5000 pW_agg pT_agg nsp_agg <
          rmpFullObj (fun _ : Unit ↦ 3) (fun _ : Unit ↦ 24) 5000 pW pT nsp := by
  intro weight D D_agg
  refine ⟨fun _ ↦ ![1, 0], fun _ ↦ ![0, 2], ![0, 0],
    ⟨fun r ↦ by fin_cases r <;> norm_num [D_agg], fun _ r ↦ by fin_cases r <;> norm_num,
      fun _ r ↦ by fin_cases r <;> norm_num, fun r ↦ by fin_cases r <;> norm_num⟩,
    fun pW pT nsp hp ↦ ?_⟩
  have hpf := hp; rw [isRmpFullFeasible_iff] at hpf
  have hAgg : rmpAggObj weight (fun _ : Unit ↦ (3 : ℝ)) (fun _ : Unit ↦ (24 : ℝ)) 5000
      (fun _ : Unit ↦ ![1, 0]) (fun _ : Unit ↦ ![0, 2]) ![0, 0] = 102 := by
    norm_num [rmpAggObj, weight, Fin.sum_univ_two]
  have hr0 := hpf.2.1 () 0; have hr2 := hpf.2.1 () 2
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hr0 hr2
  have hb0 := hpf.1 0; have hb1 := hpf.1 1; have hb2 := hpf.1 2; have hb3 := hpf.1 3
  have hw1 := (hpf.2.2.2.1 () 1).2; have hw3 := (hpf.2.2.2.1 () 3).2
  have hw1lo := (hpf.2.2.2.1 () 1).1; have hw3lo := (hpf.2.2.2.1 () 3).1
  simp only [D, Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at *
  have hObj : rmpFullObj (fun _ : Unit ↦ (3 : ℝ)) (fun _ : Unit ↦ (24 : ℝ)) 5000 pW pT nsp =
      3 * (pW () 0 + pW () 1 + pW () 2 + pW () 3) +
      24 * (pT () 0 + pT () 1 + pT () 2 + pT () 3) +
      5000 * (nsp 0 + nsp 1 + nsp 2 + nsp 3) := by
    simp only [rmpFullObj_apply, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Fin.sum_univ_succ, Fin.default_eq_zero, Fin.isValue]; norm_num; ring
  linarith [(hpf.2.2.2.1 () 0).1, (hpf.2.2.2.1 () 2).1, (hpf.2.2.2.2.1 () 0).1,
    (hpf.2.2.2.2.1 () 1).1, (hpf.2.2.2.2.1 () 2).1, (hpf.2.2.2.2.1 () 3).1, hpf.2.2.2.2.2 0,
    hpf.2.2.2.2.2 1, hpf.2.2.2.2.2 2, hpf.2.2.2.2.2 3]

/-- Table VII and Section IV-B1 percentage discrepancy
(Erratum 5): 53 bases out of 8,736 hours is a `99.39%` variable reduction (`8683 / 8736`), while
the objective difference `61,722,846` vs. `75,269,408` is `18.00%` (`< 19%`, `≠ 22%`) relative to
`75,269,408`, whereas `(75269408 - 61722846) / 61722846 ≈ 21.95%`. -/
theorem tableVII_caseA_arithmetic :
    let fullObj : ℚ := 75269408; let aggObj : ℚ := 61722846
    (9939 / 10000 : ℚ) < (8736 - 53 : ℚ) / 8736 ∧ (8736 - 53 : ℚ) / 8736 < 9940 / 10000 ∧
    (fullObj - aggObj) / fullObj ≠ 22 / 100 ∧ (fullObj - aggObj) / fullObj < 19 / 100 ∧
    (179 / 1000 : ℚ) < (fullObj - aggObj) / fullObj ∧ (fullObj - aggObj) / fullObj < 181 / 1000 ∧
    (219 / 1000 : ℚ) < (fullObj - aggObj) / aggObj ∧
    (fullObj - aggObj) / aggObj < 220 / 1000 := by norm_num

/-! ### 2. Case B Contiguous Block Decoupling and Variable-Length Basis Aggregation -/

section BlockDecoupling

/-- A `Finpartition` of `Fin (N + 1)` is contiguous when every part is an order interval. -/
def IsContiguousPartition {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (N + 1)))) : Prop :=
  ∀ s ∈ P.parts, ∀ a ∈ s, ∀ c ∈ s, ∀ b, a ≤ b → b ≤ c → b ∈ s

@[simp, grind =] lemma isContiguousPartition_iff {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (N + 1)))) :
    IsContiguousPartition P ↔
      ∀ s ∈ P.parts, ∀ a ∈ s, ∀ c ∈ s, ∀ b, a ≤ b → b ≤ c → b ∈ s := .rfl

section BlockDefs
variable {N : ℕ} {W Th : Type*} [Fintype W] [Fintype Th] (s : Finset (Fin (N + 1)))
  (vcW : W → ℝ) (vcT : Th → ℝ) (vcNsp : ℝ) (pMinW : W → ℝ) (pMaxW : W → Fin (N + 1) → ℝ)
  (pMinT : Th → ℝ) (pMaxT : Th → Fin (N + 1) → ℝ) (D : Fin (N + 1) → ℝ) (ru rd : Th → ℝ)
  (pW : W → Fin (N + 1) → ℝ) (pT : Th → Fin (N + 1) → ℝ) (nsp : Fin (N + 1) → ℝ)

/-- Block objective on a subset `s : Finset (Fin (N + 1))`. -/
def rmpBlockObj : ℝ :=
  (∑ w, ∑ k ∈ s, vcW w * pW w k) + (∑ t, ∑ k ∈ s, vcT t * pT t k) + ∑ k ∈ s, vcNsp * nsp k

lemma rmpBlockObj_def : rmpBlockObj s vcW vcT vcNsp pW pT nsp =
    (∑ w, ∑ k ∈ s, vcW w * pW w k) + (∑ t, ∑ k ∈ s, vcT t * pT t k) +
      ∑ k ∈ s, vcNsp * nsp k := rfl

@[simp, grind =] lemma rmpBlockObj_apply : rmpBlockObj s vcW vcT vcNsp pW pT nsp =
    (∑ w, ∑ k ∈ s, vcW w * pW w k) + (∑ t, ∑ k ∈ s, vcT t * pT t k) +
      ∑ k ∈ s, vcNsp * nsp k := rfl

/-- Block feasibility on `s : Finset (Fin (N + 1))` with internal ramping constraints. -/
def IsRmpBlockFeasible : Prop :=
  (∀ k ∈ s, (∑ w, pW w k) + (∑ t, pT t k) + nsp k = D k) ∧
  (∀ t (j : Fin N), j.castSucc ∈ s → j.succ ∈ s → pT t j.succ - pT t j.castSucc ≤ ru t) ∧
  (∀ t (j : Fin N), j.castSucc ∈ s → j.succ ∈ s → pT t j.castSucc - pT t j.succ ≤ rd t) ∧
  (∀ w, ∀ k ∈ s, pMinW w ≤ pW w k ∧ pW w k ≤ pMaxW w k) ∧
  (∀ t, ∀ k ∈ s, pMinT t ≤ pT t k ∧ pT t k ≤ pMaxT t k) ∧ (∀ k ∈ s, 0 ≤ nsp k)

@[simp, grind =] lemma isRmpBlockFeasible_iff :
    IsRmpBlockFeasible s pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp ↔
      (∀ k ∈ s, (∑ w, pW w k) + (∑ t, pT t k) + nsp k = D k) ∧
      (∀ t (j : Fin N), j.castSucc ∈ s → j.succ ∈ s → pT t j.succ - pT t j.castSucc ≤ ru t) ∧
      (∀ t (j : Fin N), j.castSucc ∈ s → j.succ ∈ s → pT t j.castSucc - pT t j.succ ≤ rd t) ∧
      (∀ w, ∀ k ∈ s, pMinW w ≤ pW w k ∧ pW w k ≤ pMaxW w k) ∧
      (∀ t, ∀ k ∈ s, pMinT t ≤ pT t k ∧ pT t k ≤ pMaxT t k) ∧ (∀ k ∈ s, 0 ≤ nsp k) := .rfl

/-- Block optimality on `s : Finset (Fin (N + 1))`. -/
def IsRmpBlockOptimal : Prop :=
  IsRmpBlockFeasible s pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp ∧
    ∀ pW' pT' nsp', IsRmpBlockFeasible s pMinW pMaxW pMinT pMaxT D ru rd pW' pT' nsp' →
      rmpBlockObj s vcW vcT vcNsp pW pT nsp ≤ rmpBlockObj s vcW vcT vcNsp pW' pT' nsp'

@[simp, grind =] lemma isRmpBlockOptimal_iff :
    IsRmpBlockOptimal s vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp ↔
      IsRmpBlockFeasible s pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp ∧
        ∀ pW' pT' nsp', IsRmpBlockFeasible s pMinW pMaxW pMinT pMaxT D ru rd pW' pT' nsp' →
          rmpBlockObj s vcW vcT vcNsp pW pT nsp ≤ rmpBlockObj s vcW vcT vcNsp pW' pT' nsp' := .rfl

end BlockDefs

variable {N : ℕ} {W Th : Type*} [Fintype W] [Fintype Th]

/-- **Case B exact temporal decoupling**: if a partition `P` of `Fin (N + 1)` has zero ramping
duals across all inter-part transitions, then every part restriction is block-optimal and the full
objective decomposes as the sum of block objectives. -/
theorem rmpFull_decouples_of_zero_boundary_duals
    (P : Finpartition (Finset.univ : Finset (Fin (N + 1))))
    {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ} {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ}
    {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ} {D : Fin (N + 1) → ℝ} {ru rd : Th → ℝ}
    {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ} {nsp : Fin (N + 1) → ℝ}
    {mc : Fin (N + 1) → ℝ} {muUp muDn : Th → Fin N → ℝ}
    {nuLoW nuHiW : W → Fin (N + 1) → ℝ} {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}
    (hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (heq : rmpFullObj vcW vcT vcNsp pW pT nsp =
      rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (hzero : ∀ t (j : Fin N), (∀ s ∈ P.parts, ¬(j.castSucc ∈ s ∧ j.succ ∈ s)) →
      muUp t j = 0 ∧ muDn t j = 0) :
    (∀ s ∈ P.parts, IsRmpBlockOptimal s vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp) ∧
    rmpFullObj vcW vcT vcNsp pW pT nsp = ∑ s ∈ P.parts, rmpBlockObj s vcW vcT vcNsp pW pT nsp := by
  have hpf := hp; rw [isRmpFullFeasible_iff] at hpf
  have hdf := hd; rw [isRmpDualFeasible_iff] at hdf
  have hbnd : ∀ s ∈ P.parts, ∀ t (j : Fin N), (j.castSucc ∈ s ↔ j.succ ∈ s) ∨
      (muUp t j = 0 ∧ muDn t j = 0) := fun s hs t j ↦ by
    by_cases h1 : j.castSucc ∈ s <;> by_cases h2 : j.succ ∈ s
    · exact Or.inl ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · refine Or.inr (hzero t j fun s' hs' ⟨hc, hsu⟩ ↦ ?_)
      rcases eq_or_ne s s' with rfl | hne
      · exact h2 hsu
      · exact Finset.disjoint_left.mp (P.disjoint hs hs' hne) h1 hc
    · refine Or.inr (hzero t j fun s' hs' ⟨hc, hsu⟩ ↦ ?_)
      rcases eq_or_ne s s' with rfl | hne
      · exact h1 hc
      · exact Finset.disjoint_left.mp (P.disjoint hs hs' hne) h2 hsu
    · exact Or.inl ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
  have hcs := (rmp_complementary_slackness_iff hp hd).mp heq
  refine ⟨fun s hs ↦ ⟨⟨fun k _ ↦ hpf.1 k, fun t j _ _ ↦ hpf.2.1 t j,
    fun t j _ _ ↦ hpf.2.2.1 t j, fun w k _ ↦ hpf.2.2.2.1 w k, fun t k _ ↦ hpf.2.2.2.2.1 t k,
    fun k _ ↦ hpf.2.2.2.2.2 k⟩, fun pW' pT' nsp' hps ↦ ?_⟩, ?_⟩
  · have hblk : IsRmpBlockFeasible s pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp :=
      ⟨fun k _ ↦ hpf.1 k, fun t j _ _ ↦ hpf.2.1 t j, fun t j _ _ ↦ hpf.2.2.1 t j,
        fun w k _ ↦ hpf.2.2.2.1 w k, fun t k _ ↦ hpf.2.2.2.2.1 t k, fun k _ ↦ hpf.2.2.2.2.2 k⟩
    have h0 := rmpFinset_gap_eq s (vcNsp := vcNsp) (pMinW := pMinW) (pMaxW := pMaxW)
      (pMinT := pMinT) (pMaxT := pMaxT) (ru := ru) (rd := rd) hblk.1 hdf.2.1 hdf.2.2.1
      (hbnd s hs)
    have h1 := rmpFinset_gap_eq s (vcNsp := vcNsp) (pMinW := pMinW) (pMaxW := pMaxW)
      (pMinT := pMinT) (pMaxT := pMaxT) (ru := ru) (rd := rd) hps.1 hdf.2.1 hdf.2.2.1 (hbnd s hs)
    have hcsS : (∑ k ∈ s, (vcNsp - mc k) * nsp k) +
        (∑ w, ∑ k ∈ s, nuLoW w k * (pW w k - pMinW w)) +
        (∑ w, ∑ k ∈ s, nuHiW w k * (pMaxW w k - pW w k)) +
        (∑ t, ∑ k ∈ s, nuLoT t k * (pT t k - pMinT t)) +
        (∑ t, ∑ k ∈ s, nuHiT t k * (pMaxT t k - pT t k)) +
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
          muUp t j * (ru t - (pT t j.succ - pT t j.castSucc))) +
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
          muDn t j * (rd t - (pT t j.castSucc - pT t j.succ))) = 0 := by
      simp [hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1, hcs.2.2.2.2.2.2]
    have hnn : 0 ≤ (∑ k ∈ s, (vcNsp - mc k) * nsp' k) +
        (∑ w, ∑ k ∈ s, nuLoW w k * (pW' w k - pMinW w)) +
        (∑ w, ∑ k ∈ s, nuHiW w k * (pMaxW w k - pW' w k)) +
        (∑ t, ∑ k ∈ s, nuLoT t k * (pT' t k - pMinT t)) +
        (∑ t, ∑ k ∈ s, nuHiT t k * (pMaxT t k - pT' t k)) +
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
          muUp t j * (ru t - (pT' t j.succ - pT' t j.castSucc))) +
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
          muDn t j * (rd t - (pT' t j.castSucc - pT' t j.succ))) :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (Finset.sum_nonneg fun k hk ↦ mul_nonneg (sub_nonneg.mpr (hdf.1 k)) (hps.2.2.2.2.2 k hk))
        (Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun k hk ↦
          mul_nonneg (hdf.2.2.2.2.2.1 w k) (sub_nonneg.mpr (hps.2.2.2.1 w k hk).1)))
        (Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun k hk ↦
          mul_nonneg (hdf.2.2.2.2.2.2.1 w k) (sub_nonneg.mpr (hps.2.2.2.1 w k hk).2)))
        (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k hk ↦
          mul_nonneg (hdf.2.2.2.2.2.2.2.1 t k) (sub_nonneg.mpr (hps.2.2.2.2.1 t k hk).1)))
        (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k hk ↦
          mul_nonneg (hdf.2.2.2.2.2.2.2.2 t k) (sub_nonneg.mpr (hps.2.2.2.2.1 t k hk).2)))
        (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j hj ↦ mul_nonneg (hdf.2.2.2.1 t j)
          (sub_nonneg.mpr (hps.2.1 t j (Finset.mem_filter.mp hj).2.1
            (Finset.mem_filter.mp hj).2.2))))
        (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j hj ↦ mul_nonneg (hdf.2.2.2.2.1 t j)
          (sub_nonneg.mpr (hps.2.2.1 t j (Finset.mem_filter.mp hj).2.1
            (Finset.mem_filter.mp hj).2.2)))
    simp only [rmpBlockObj_apply]; linarith [h0, hcsS, h1, hnn]
  · have hpart (g : Fin (N + 1) → ℝ) : ∑ k, g k = ∑ s ∈ P.parts, ∑ k ∈ s, g k :=
      (congrArg (fun S ↦ ∑ k ∈ S, g k) P.biUnion_parts.symm).trans
        (Finset.sum_biUnion P.supIndep.pairwiseDisjoint)
    simp only [rmpFullObj_apply, rmpBlockObj_apply, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (hpart (fun k ↦ vcNsp * nsp k))
    · rw [Finset.sum_comm (f := fun s w ↦ ∑ k ∈ s, vcW w * pW w k)]
      exact Finset.sum_congr rfl fun w _ ↦ hpart (fun k ↦ vcW w * pW w k)
    · rw [Finset.sum_comm (f := fun s t ↦ ∑ k ∈ s, vcT t * pT t k)]
      exact Finset.sum_congr rfl fun t _ ↦ hpart (fun k ↦ vcT t * pT t k)

/-- **Case B exact temporal decoupling for optimal primal-dual pairs**: given a primal-optimal
dispatch and a dual-optimal multiplier tuple whose ramping multipliers vanish across all inter-part
transitions of `P`, every part restriction is block-optimal and the full objective equals the sum
of block objectives (discharging zero duality gap automatically via strong LP duality). -/
theorem rmpFull_decouples_of_optimal
    (P : Finpartition (Finset.univ : Finset (Fin (N + 1))))
    {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ} {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ}
    {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ} {D : Fin (N + 1) → ℝ} {ru rd : Th → ℝ}
    {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ} {nsp : Fin (N + 1) → ℝ}
    {mc : Fin (N + 1) → ℝ} {muUp muDn : Th → Fin N → ℝ}
    {nuLoW nuHiW : W → Fin (N + 1) → ℝ} {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}
    (hp : IsRmpFullOptimal vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualOptimal vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd
      mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (hzero : ∀ t (j : Fin N), (∀ s ∈ P.parts, ¬(j.castSucc ∈ s ∧ j.succ ∈ s)) →
      muUp t j = 0 ∧ muDn t j = 0) :
    (∀ s ∈ P.parts, IsRmpBlockOptimal s vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp) ∧
    rmpFullObj vcW vcT vcNsp pW pT nsp = ∑ s ∈ P.parts, rmpBlockObj s vcW vcT vcNsp pW pT nsp := by
  have heq := rmp_duality_eq_of_optimal hp hd
  rw [isRmpFullOptimal_iff] at hp; rw [isRmpDualOptimal_iff] at hd
  exact rmpFull_decouples_of_zero_boundary_duals P hp.1 hd.1 heq hzero

/-- **Variable-length basis aggregation (Step 2 / Case B)**: averaging `M` (`0 < M`) blocks of
equal length `K + 1` sharing identical local dual multipliers and complementary slackness yields a
`(K + 1)`-period centroid block whose optimal cost scaled by `M` equals the exact sum of block
costs. -/
theorem rmpVariableLength_basisAgg_zero_error {M K N : ℕ} (hM : 0 < M)
    {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ} {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ}
    {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ} {D : Fin (N + 1) → ℝ} {ru rd : Th → ℝ}
    {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ} {nsp : Fin (N + 1) → ℝ}
    (idx : Fin M → Fin (K + 1) → Fin (N + 1)) (hInj : ∀ m, Function.Injective (idx m))
    (hSucc : ∀ m (j : Fin K), (idx m j.succ).val = (idx m j.castSucc).val + 1)
    (hpB : ∀ m, IsRmpBlockFeasible (Finset.image (idx m) Finset.univ)
      pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    {mcB : Fin (K + 1) → ℝ} {muUpB muDnB : Th → Fin K → ℝ}
    {nuLoWB nuHiWB : W → Fin (K + 1) → ℝ} {nuLoTB nuHiTB : Th → Fin (K + 1) → ℝ}
    (hdB : IsRmpDualFeasible vcW vcT vcNsp mcB muUpB muDnB nuLoWB nuHiWB nuLoTB nuHiTB)
    (hcsB : (∀ m l, (vcNsp - mcB l) * nsp (idx m l) = 0) ∧
      (∀ m w l, nuLoWB w l * (pW w (idx m l) - pMinW w) = 0) ∧
      (∀ m w l, nuHiWB w l * (pMaxW w (idx m l) - pW w (idx m l)) = 0) ∧
      (∀ m t l, nuLoTB t l * (pT t (idx m l) - pMinT t) = 0) ∧
      (∀ m t l, nuHiTB t l * (pMaxT t (idx m l) - pT t (idx m l)) = 0) ∧
      (∀ m t j, muUpB t j * (ru t - (pT t (idx m j.succ) - pT t (idx m j.castSucc))) = 0) ∧
      (∀ m t j, muDnB t j * (rd t - (pT t (idx m j.castSucc) - pT t (idx m j.succ))) = 0)) :
    let D_avg : Fin (K + 1) → ℝ := fun l ↦ (∑ m : Fin M, D (idx m l)) / M
    let pMaxW_avg : W → Fin (K + 1) → ℝ := fun w l ↦ (∑ m : Fin M, pMaxW w (idx m l)) / M
    let pMaxT_avg : Th → Fin (K + 1) → ℝ := fun t l ↦ (∑ m : Fin M, pMaxT t (idx m l)) / M
    let pW_avg : W → Fin (K + 1) → ℝ := fun w l ↦ (∑ m : Fin M, pW w (idx m l)) / M
    let pT_avg : Th → Fin (K + 1) → ℝ := fun t l ↦ (∑ m : Fin M, pT t (idx m l)) / M
    let nsp_avg : Fin (K + 1) → ℝ := fun l ↦ (∑ m : Fin M, nsp (idx m l)) / M
    IsRmpFullOptimal vcW vcT vcNsp pMinW pMaxW_avg pMinT pMaxT_avg D_avg ru rd pW_avg pT_avg
      nsp_avg ∧
    (M : ℝ) * rmpFullObj vcW vcT vcNsp pW_avg pT_avg nsp_avg =
      ∑ m : Fin M, rmpBlockObj (Finset.image (idx m) Finset.univ) vcW vcT vcNsp pW pT nsp := by
  intro D_avg pMaxW_avg pMaxT_avg pW_avg pT_avg nsp_avg
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMem (m l) : idx m l ∈ Finset.image (idx m) Finset.univ :=
    Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have hTr (m) (j : Fin K) :
      ∃ tj : Fin N, tj.castSucc = idx m j.castSucc ∧ tj.succ = idx m j.succ :=
    ⟨⟨(idx m j.castSucc).val, by have := hSucc m j; have := (idx m j.succ).isLt; omega⟩,
      rfl, Fin.ext (by simp [hSucc m j])⟩
  have hpAvg : IsRmpFullFeasible pMinW pMaxW_avg pMinT pMaxT_avg D_avg ru rd
      pW_avg pT_avg nsp_avg := by
    rw [isRmpFullFeasible_iff]
    refine ⟨fun l ↦ ?_, fun t j ↦ ?_, fun t j ↦ ?_, fun w l ↦ ⟨?_, ?_⟩, fun t l ↦ ⟨?_, ?_⟩,
      fun l ↦ ?_⟩
    · simp only [pW_avg, pT_avg, nsp_avg, D_avg, ← Finset.sum_div]; rw [← add_div, ← add_div]
      congr 1
      rw [Finset.sum_comm (f := fun w m ↦ pW w (idx m l)),
        Finset.sum_comm (f := fun t m ↦ pT t (idx m l)),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ (hpB m).1 (idx m l) (hMem m l)
    · rw [← sub_div, div_le_iff₀ hMpos, ← Finset.sum_sub_distrib,
        show ru t * M = ∑ _m : Fin M, ru t by simp [mul_comm]]
      refine Finset.sum_le_sum fun m _ ↦ ?_; obtain ⟨tj, h1, h2⟩ := hTr m j
      simpa [h1, h2] using (hpB m).2.1 t tj (h1 ▸ hMem m j.castSucc) (h2 ▸ hMem m j.succ)
    · rw [← sub_div, div_le_iff₀ hMpos, ← Finset.sum_sub_distrib,
        show rd t * M = ∑ _m : Fin M, rd t by simp [mul_comm]]
      refine Finset.sum_le_sum fun m _ ↦ ?_; obtain ⟨tj, h1, h2⟩ := hTr m j
      simpa [h1, h2] using (hpB m).2.2.1 t tj (h1 ▸ hMem m j.castSucc) (h2 ▸ hMem m j.succ)
    · rw [le_div_iff₀ hMpos, show pMinW w * M = ∑ _m : Fin M, pMinW w by simp [mul_comm]]
      exact Finset.sum_le_sum fun m _ ↦ ((hpB m).2.2.2.1 w (idx m l) (hMem m l)).1
    · exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun m _ ↦ ((hpB m).2.2.2.1 w (idx m l) (hMem m l)).2) hMpos.le
    · rw [le_div_iff₀ hMpos, show pMinT t * M = ∑ _m : Fin M, pMinT t by simp [mul_comm]]
      exact Finset.sum_le_sum fun m _ ↦ ((hpB m).2.2.2.2.1 t (idx m l) (hMem m l)).1
    · exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun m _ ↦ ((hpB m).2.2.2.2.1 t (idx m l) (hMem m l)).2) hMpos.le
    · exact div_nonneg (Finset.sum_nonneg fun m _ ↦ (hpB m).2.2.2.2.2 (idx m l) (hMem m l))
        hMpos.le
  have hsub_avg (f : Fin M → ℝ) (c : ℝ) : (∑ m, f m) / M - c = (∑ m, (f m - c)) / M := by
    field_simp [hMpos.ne']
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hdiff_avg (f g : Fin M → ℝ) (c : ℝ) :
      c - ((∑ m, f m) / M - (∑ m, g m) / M) = (∑ m, (c - (f m - g m))) / M := by
    field_simp [hMpos.ne']
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hcsAvg : (∀ l, (vcNsp - mcB l) * nsp_avg l = 0) ∧
      (∀ w l, nuLoWB w l * (pW_avg w l - pMinW w) = 0) ∧
      (∀ w l, nuHiWB w l * (pMaxW_avg w l - pW_avg w l) = 0) ∧
      (∀ t l, nuLoTB t l * (pT_avg t l - pMinT t) = 0) ∧
      (∀ t l, nuHiTB t l * (pMaxT_avg t l - pT_avg t l) = 0) ∧
      (∀ t (j : Fin K), muUpB t j * (ru t - (pT_avg t j.succ - pT_avg t j.castSucc)) = 0) ∧
      (∀ t (j : Fin K), muDnB t j * (rd t - (pT_avg t j.castSucc - pT_avg t j.succ)) = 0) :=
    ⟨fun l ↦ by simp only [nsp_avg, mul_div_assoc', Finset.mul_sum, hcsB.1,
        Finset.sum_const_zero, zero_div],
      fun w l ↦ by
        dsimp only [pW_avg]; rw [hsub_avg, mul_div_assoc', Finset.mul_sum]; simp [hcsB.2.1],
      fun w l ↦ by simp only [pMaxW_avg, pW_avg, ← sub_div, ← Finset.sum_sub_distrib,
        mul_div_assoc', Finset.mul_sum, hcsB.2.2.1, Finset.sum_const_zero, zero_div],
      fun t l ↦ by
        dsimp only [pT_avg]; rw [hsub_avg, mul_div_assoc', Finset.mul_sum]; simp [hcsB.2.2.2.1],
      fun t l ↦ by simp only [pMaxT_avg, pT_avg, ← sub_div, ← Finset.sum_sub_distrib,
        mul_div_assoc', Finset.mul_sum, hcsB.2.2.2.2.1, Finset.sum_const_zero, zero_div],
      fun t j ↦ by
        dsimp only [pT_avg]
        rw [hdiff_avg, mul_div_assoc', Finset.mul_sum]; simp [hcsB.2.2.2.2.2.1],
      fun t j ↦ by
        dsimp only [pT_avg]
        rw [hdiff_avg, mul_div_assoc', Finset.mul_sum]; simp [hcsB.2.2.2.2.2.2]⟩
  refine ⟨isRmpFullOptimal_of_complementary_slackness hpAvg hdB hcsAvg, ?_⟩
  have hblk (m) : rmpBlockObj (Finset.image (idx m) Finset.univ) vcW vcT vcNsp pW pT nsp =
      (∑ w, ∑ l : Fin (K + 1), vcW w * pW w (idx m l)) +
      (∑ t, ∑ l : Fin (K + 1), vcT t * pT t (idx m l)) +
      ∑ l : Fin (K + 1), vcNsp * nsp (idx m l) :=
    by simp only [rmpBlockObj_apply, Finset.sum_image (fun _ _ _ _ h ↦ hInj m h)]
  simp only [hblk, Finset.sum_add_distrib, rmpFullObj_apply, mul_add, pW_avg, pT_avg, nsp_avg,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [Finset.sum_comm (f := fun m w ↦ ∑ l, vcW w * pW w (idx m l))]
    simp_rw [mul_left_comm (M : ℝ) (vcW _), mul_div_cancel₀ _ hMpos.ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm (f := fun m t ↦ ∑ l, vcT t * pT t (idx m l))]
    simp_rw [mul_left_comm (M : ℝ) (vcT _), mul_div_cancel₀ _ hMpos.ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
  · simp_rw [mul_left_comm (M : ℝ) vcNsp, mul_div_cancel₀ _ hMpos.ne', Finset.mul_sum]
    exact Finset.sum_comm

/-- Two-block specialization (`M = 2`) of `rmpVariableLength_basisAgg_zero_error`. -/
theorem rmpBlockAgg_zero_error {K N : ℕ}
    {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ} {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ}
    {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ} {D : Fin (N + 1) → ℝ} {ru rd : Th → ℝ}
    {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ} {nsp : Fin (N + 1) → ℝ}
    (idx : Fin 2 → Fin (K + 1) → Fin (N + 1)) (hInj : ∀ m, Function.Injective (idx m))
    (hSucc : ∀ m (j : Fin K), (idx m j.succ).val = (idx m j.castSucc).val + 1)
    (hpB : ∀ m, IsRmpBlockFeasible (Finset.image (idx m) Finset.univ)
      pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    {mcB : Fin (K + 1) → ℝ} {muUpB muDnB : Th → Fin K → ℝ}
    {nuLoWB nuHiWB : W → Fin (K + 1) → ℝ} {nuLoTB nuHiTB : Th → Fin (K + 1) → ℝ}
    (hdB : IsRmpDualFeasible vcW vcT vcNsp mcB muUpB muDnB nuLoWB nuHiWB nuLoTB nuHiTB)
    (hcsB : (∀ m l, (vcNsp - mcB l) * nsp (idx m l) = 0) ∧
      (∀ m w l, nuLoWB w l * (pW w (idx m l) - pMinW w) = 0) ∧
      (∀ m w l, nuHiWB w l * (pMaxW w (idx m l) - pW w (idx m l)) = 0) ∧
      (∀ m t l, nuLoTB t l * (pT t (idx m l) - pMinT t) = 0) ∧
      (∀ m t l, nuHiTB t l * (pMaxT t (idx m l) - pT t (idx m l)) = 0) ∧
      (∀ m t j, muUpB t j * (ru t - (pT t (idx m j.succ) - pT t (idx m j.castSucc))) = 0) ∧
      (∀ m t j, muDnB t j * (rd t - (pT t (idx m j.castSucc) - pT t (idx m j.succ))) = 0)) :
    let D_avg : Fin (K + 1) → ℝ := fun l ↦ (D (idx 0 l) + D (idx 1 l)) / 2
    let pMaxW_avg : W → Fin (K + 1) → ℝ := fun w l ↦ (pMaxW w (idx 0 l) + pMaxW w (idx 1 l)) / 2
    let pMaxT_avg : Th → Fin (K + 1) → ℝ := fun t l ↦ (pMaxT t (idx 0 l) + pMaxT t (idx 1 l)) / 2
    let pW_avg : W → Fin (K + 1) → ℝ := fun w l ↦ (pW w (idx 0 l) + pW w (idx 1 l)) / 2
    let pT_avg : Th → Fin (K + 1) → ℝ := fun t l ↦ (pT t (idx 0 l) + pT t (idx 1 l)) / 2
    let nsp_avg : Fin (K + 1) → ℝ := fun l ↦ (nsp (idx 0 l) + nsp (idx 1 l)) / 2
    IsRmpFullOptimal vcW vcT vcNsp pMinW pMaxW_avg pMinT pMaxT_avg D_avg ru rd
      pW_avg pT_avg nsp_avg ∧
    2 * rmpFullObj vcW vcT vcNsp pW_avg pT_avg nsp_avg =
      rmpBlockObj (Finset.image (idx 0) Finset.univ) vcW vcT vcNsp pW pT nsp +
      rmpBlockObj (Finset.image (idx 1) Finset.univ) vcW vcT vcNsp pW pT nsp := by
  simpa [Fin.sum_univ_two] using
    rmpVariableLength_basisAgg_zero_error (M := 2) Nat.zero_lt_two idx hInj hSucc hpB hdB hcsB

/-- Concrete 4-period single-bus `(4)` instance with non-identical
contiguous 2-period blocks `{0, 1}` and `{2, 3}`, active intra-block ramping (`muUp () 0 = 21` and
`muUp () 2 = 21`), and zero inter-block boundary multipliers (`muUp () 1 = 0`, `muDn () 1 = 0`):
`rmpFull_decouples_of_optimal` and `rmpBlockAgg_zero_error` certify primal/dual optimality, exact
block decoupling (`7530 + 9000 = 16530`), and zero-error 2-period centroid aggregation
(`2 * 8265 = 16530`). -/
theorem rmp_twoBlock_concrete_exact :
    let vcW : Unit → ℝ := fun _ ↦ 3; let vcT : Unit → ℝ := fun _ ↦ 24; let vcNsp : ℝ := 5000
    let pMinW : Unit → ℝ := fun _ ↦ 0; let pMaxW : Unit → Fin 4 → ℝ := fun _ ↦ ![80, 60, 90, 80]
    let pMinT : Unit → ℝ := fun _ ↦ 0; let pMaxT : Unit → Fin 4 → ℝ := fun _ _ ↦ 1000
    let D : Fin 4 → ℝ := ![150, 260, 170, 310]
    let ru : Unit → ℝ := fun _ ↦ 100; let rd : Unit → ℝ := fun _ ↦ 100
    let pW : Unit → Fin 4 → ℝ := fun _ ↦ ![50, 60, 40, 80]
    let pT : Unit → Fin 4 → ℝ := fun _ ↦ ![100, 200, 130, 230]
    let nsp : Fin 4 → ℝ := fun _ ↦ 0; let mc : Fin 4 → ℝ := ![3, 45, 3, 45]
    let muUp : Unit → Fin 3 → ℝ := fun _ ↦ ![21, 0, 21]; let muDn : Unit → Fin 3 → ℝ := fun _ _ ↦ 0
    let nuHiW : Unit → Fin 4 → ℝ := fun _ ↦ ![0, 42, 0, 42]
    let idx : Fin 2 → Fin 2 → Fin 4 := fun m l ↦ if m = 0 then l.castAdd 2 else l.natAdd 2
    let D_avg : Fin 2 → ℝ := fun l ↦ (D (idx 0 l) + D (idx 1 l)) / 2
    let pMaxW_avg : Unit → Fin 2 → ℝ := fun w l ↦ (pMaxW w (idx 0 l) + pMaxW w (idx 1 l)) / 2
    let pMaxT_avg : Unit → Fin 2 → ℝ := fun t l ↦ (pMaxT t (idx 0 l) + pMaxT t (idx 1 l)) / 2
    let pW_avg : Unit → Fin 2 → ℝ := fun w l ↦ (pW w (idx 0 l) + pW w (idx 1 l)) / 2
    let pT_avg : Unit → Fin 2 → ℝ := fun t l ↦ (pT t (idx 0 l) + pT t (idx 1 l)) / 2
    let nsp_avg : Fin 2 → ℝ := fun l ↦ (nsp (idx 0 l) + nsp (idx 1 l)) / 2
    ∃ P : Finpartition (Finset.univ : Finset (Fin 4)),
      P.parts = {({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))} ∧
      IsContiguousPartition P ∧
      0 < muUp () 0 ∧ 0 < muUp () 2 ∧ muUp () 1 = 0 ∧ muDn () 1 = 0 ∧
      IsRmpFullOptimal vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp ∧
      IsRmpDualOptimal vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd
        mc muUp muDn (fun _ _ ↦ 0) nuHiW (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      (∀ s ∈ P.parts,
        IsRmpBlockOptimal s vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp) ∧
      IsRmpFullOptimal vcW vcT vcNsp pMinW pMaxW_avg pMinT pMaxT_avg D_avg ru rd
        pW_avg pT_avg nsp_avg ∧
      rmpFullObj vcW vcT vcNsp pW pT nsp = 16530 ∧
      2 * rmpFullObj vcW vcT vcNsp pW_avg pT_avg nsp_avg =
        rmpFullObj vcW vcT vcNsp pW pT nsp := by
  intro vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp mc muUp muDn nuHiW
    idx D_avg pMaxW_avg pMaxT_avg pW_avg pT_avg nsp_avg
  let b0 : Finset (Fin 4) := {0, 1}; let b1 : Finset (Fin 4) := {2, 3}
  have hDisj : ({b0, b1} : Finset (Finset (Fin 4))).SupIndep id :=
    Finset.supIndep_iff_pairwiseDisjoint.mpr fun a ha b hb hab ↦ Finset.disjoint_left.mpr (by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hab | exact by decide)
  let P : Finpartition (Finset.univ : Finset (Fin 4)) := ⟨{b0, b1}, hDisj, by decide, by decide⟩
  let z4 : Unit → Fin 4 → ℝ := fun _ _ ↦ 0
  have hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp := by
    rw [isRmpFullFeasible_iff]
    exact ⟨fun k ↦ by fin_cases k <;> norm_num [pW, pT, nsp, D],
      fun _ j ↦ by fin_cases j <;> norm_num [pT, ru],
      fun _ j ↦ by fin_cases j <;> norm_num [pT, rd],
      fun _ k ↦ by fin_cases k <;> norm_num [pMinW, pMaxW, pW],
      fun _ k ↦ by fin_cases k <;> norm_num [pMinT, pMaxT, pT], fun _ ↦ le_rfl⟩
  have hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn z4 nuHiW z4 z4 := by
    rw [isRmpDualFeasible_iff]
    exact ⟨fun k ↦ by fin_cases k <;> norm_num [mc, vcNsp],
      fun _ k ↦ by fin_cases k <;> norm_num [mc, vcW, z4, nuHiW],
      fun _ k ↦ by fin_cases k <;>
        norm_num [mc, vcT, muUp, muDn, z4, rmpInDual_def, rmpOutDual_def],
      fun _ j ↦ by fin_cases j <;> norm_num [muUp], fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ k ↦ by fin_cases k <;> norm_num [nuHiW], fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hcs : (∀ k, (vcNsp - mc k) * nsp k = 0) ∧ (∀ w k, z4 w k * (pW w k - pMinW w) = 0) ∧
      (∀ w k, nuHiW w k * (pMaxW w k - pW w k) = 0) ∧ (∀ t k, z4 t k * (pT t k - pMinT t) = 0) ∧
      (∀ t k, z4 t k * (pMaxT t k - pT t k) = 0) ∧
      (∀ t (j : Fin 3), muUp t j * (ru t - (pT t j.succ - pT t j.castSucc)) = 0) ∧
      (∀ t (j : Fin 3), muDn t j * (rd t - (pT t j.castSucc - pT t j.succ)) = 0) :=
    ⟨fun _ ↦ mul_zero _, fun _ _ ↦ zero_mul _,
      fun _ k ↦ by fin_cases k <;> norm_num [nuHiW, pMaxW, pW],
      fun _ _ ↦ zero_mul _, fun _ _ ↦ zero_mul _,
      fun _ j ↦ by fin_cases j <;> norm_num [muUp, ru, pT], fun _ _ ↦ zero_mul _⟩
  have hpOpt := isRmpFullOptimal_of_complementary_slackness hp hd hcs
  have hdOpt := isRmpDualOptimal_of_complementary_slackness hp hd hcs
  have hdec := rmpFull_decouples_of_optimal P hpOpt hdOpt fun _ j hj ↦ by
    fin_cases j
    · exact False.elim (hj b0 (by simp [P]) (by simp [b0]))
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hj b1 (by simp [P]) (by simp [b1]))
  let mcB : Fin 2 → ℝ := ![3, 45]; let nuHiWB : Unit → Fin 2 → ℝ := fun _ ↦ ![0, 42]
  let muUpB : Unit → Fin 1 → ℝ := fun _ ↦ ![21]; let muDnB : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
  let z2 : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
  have hdB : IsRmpDualFeasible vcW vcT vcNsp mcB muUpB muDnB z2 nuHiWB z2 z2 := by
    rw [isRmpDualFeasible_iff]
    exact ⟨fun l ↦ by fin_cases l <;> norm_num [mcB, vcNsp],
      fun _ l ↦ by fin_cases l <;> norm_num [mcB, vcW, z2, nuHiWB],
      fun _ l ↦ by
        fin_cases l <;> norm_num [mcB, vcT, muUpB, muDnB, z2, rmpInDual_def, rmpOutDual_def],
      fun _ j ↦ by fin_cases j; norm_num [muUpB], fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ l ↦ by fin_cases l <;> norm_num [nuHiWB], fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have h0 : Finset.image (idx (0 : Fin 2)) Finset.univ = b0 := by ext x; fin_cases x <;> decide
  have h1 : Finset.image (idx (1 : Fin 2)) Finset.univ = b1 := by ext x; fin_cases x <;> decide
  have hpB : ∀ m : Fin 2, IsRmpBlockFeasible (Finset.image (idx m) Finset.univ)
      pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp := fun m ↦ by
    fin_cases m <;> [exact h0.symm ▸ (hdec.1 b0 (by simp [P])).1;
      exact h1.symm ▸ (hdec.1 b1 (by simp [P])).1]
  have hcsB : (∀ m l, (vcNsp - mcB l) * nsp (idx m l) = 0) ∧
      (∀ m w l, z2 w l * (pW w (idx m l) - pMinW w) = 0) ∧
      (∀ m w l, nuHiWB w l * (pMaxW w (idx m l) - pW w (idx m l)) = 0) ∧
      (∀ m t l, z2 t l * (pT t (idx m l) - pMinT t) = 0) ∧
      (∀ m t l, z2 t l * (pMaxT t (idx m l) - pT t (idx m l)) = 0) ∧
      (∀ m t j, muUpB t j * (ru t - (pT t (idx m j.succ) - pT t (idx m j.castSucc))) = 0) ∧
      (∀ m t j, muDnB t j * (rd t - (pT t (idx m j.castSucc) - pT t (idx m j.succ))) = 0) :=
    ⟨fun _ _ ↦ mul_zero _, fun _ _ _ ↦ zero_mul _,
      fun m _ l ↦ by fin_cases m <;> fin_cases l <;> norm_num [nuHiWB, idx, pMaxW, pW],
      fun _ _ _ ↦ zero_mul _, fun _ _ _ ↦ zero_mul _,
      fun m _ j ↦ by fin_cases m <;> fin_cases j <;> norm_num [muUpB, ru, idx, pT],
      fun _ _ _ ↦ zero_mul _⟩
  have hagg := rmpBlockAgg_zero_error idx (by decide) (by decide) hpB hdB hcsB
  have hsumB : rmpBlockObj (Finset.image (idx 0) Finset.univ) vcW vcT vcNsp pW pT nsp +
      rmpBlockObj (Finset.image (idx 1) Finset.univ) vcW vcT vcNsp pW pT nsp =
      rmpFullObj vcW vcT vcNsp pW pT nsp := by
    rw [hdec.2, h0, h1, show P.parts = {b0, b1} from rfl, Finset.sum_pair (by decide)]
  have hval : rmpFullObj vcW vcT vcNsp pW pT nsp = 16530 := by
    simp only [rmpFullObj_apply, vcW, vcT, vcNsp, pW, pT, nsp, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_succ, Fin.default_eq_zero,
      Fin.isValue]; norm_num
  have hContig : IsContiguousPartition P := by
    rw [isContiguousPartition_iff]; change ∀ s ∈ ({b0, b1} : Finset (Finset (Fin 4))), _; decide
  exact ⟨P, rfl, hContig, by norm_num [muUp], by norm_num [muUp], rfl, rfl, hpOpt, hdOpt,
    hdec.1, hagg.1, hval, hagg.2.trans hsumB⟩

end BlockDecoupling

/-! ### 3. Tables VIII and IX Summary Arithmetic -/

/-- Table VIII and Table IX exact integer totals
and percentage reductions (Erratum 6: 6,877 total subsets, 487 subsets of length `≥ 2` vs. `489`,
72 total bases with 70 of length `≥ 2`, max length `53`, `681` representative hours summing all
72 bases, `681 + 59 = 740`, and Table IX reductions `99.94%`, `92.20%`, `91.53%`). -/
theorem tableVIII_tableIX_arithmetic :
    let subsets : List ℕ := [6390, 1, 189, 133, 77, 41, 12, 3, 6, 2, 10, 2, 4, 1, 1, 2, 1, 1, 1]
    let bases : List ℕ := [2, 1, 7, 9, 10, 8, 4, 3, 6, 2, 7, 2, 4, 1, 1, 2, 1, 1, 1]
    let lens : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 21, 27, 35, 43, 53]
    subsets.sum = 6877 ∧ subsets.sum ≠ 489 ∧ (subsets.drop 1).sum = 487 ∧
    (subsets.drop 1).sum ≠ 489 ∧ bases.sum = 72 ∧ bases.sum ≠ 70 ∧ (bases.drop 1).sum = 70 ∧
    lens.foldl max 0 = 53 ∧ (List.zipWith (· * ·) lens subsets).sum = 8736 ∧
    (List.zipWith (· * ·) lens bases).sum = 681 ∧ (681 : ℕ) + 59 = 740 ∧
    (9994 / 10000 : ℚ) < (8736 - 5 : ℚ) / 8736 ∧ (8736 - 5 : ℚ) / 8736 < 9995 / 10000 ∧
    (9220 / 10000 : ℚ) < (8736 - 681 : ℚ) / 8736 ∧ (8736 - 681 : ℚ) / 8736 < 9221 / 10000 ∧
    (91529 / 100000 : ℚ) < (8736 - 740 : ℚ) / 8736 ∧
    (8736 - 740 : ℚ) / 8736 < 91530 / 100000 := by
  intro subsets bases lens
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩ <;> decide

end Papers.arxiv_2310_19369
