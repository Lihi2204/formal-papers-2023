module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasha Rozhkovskaya, "Lattice aggregations of boxes and symmetric functions", arXiv:2312.03168
(v1), https://arxiv.org/abs/2312.03168. Original paper copyright (c) 2023 Natasha Rozhkovskaya,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2312_03168.SelfAggregation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Asymptotics of Two-Dimensional Self-Aggregations and Three-Dimensional Cube Ties

This module formalizes the second half of Section 7.2 (Proposition 7.1, Table 9,
Remark 7.1, Example 7.1, Table 10) and Section 7.3 (Figures 11–13) of Natasha
Rozhkovskaya, *"Lattice aggregations of boxes and symmetric functions"*, `arXiv:2312.03168v1`.

## Main declarations

* `Papers.arxiv_2312_03168.partitionProb_two_self_double`,
  `Papers.arxiv_2312_03168.partitionProb_two_self_add_head`,
  `Papers.arxiv_2312_03168.partitionProb_two_self_ne_add_head_le`: exact two-dimensional
  self-aggregation transition probabilities and uniform bound away from
  $[a + b, a]$.
* `Papers.arxiv_2312_03168.unique_isHighestWeightResult_two_self_of_add_three_lt`,
  `Papers.arxiv_2312_03168.isHighestWeightResult_two_self_of_add_three_lt`: uniqueness of the
  most frequent self-aggregation transition $[\lambda_0, \lambda_1] \mapsto
  [\lambda_0 + \lambda_1, \lambda_0]$ when $\lambda_1 + 3 < \lambda_0$.
* `Papers.arxiv_2312_03168.mostFreqSelfAgg2DSeq`,
  `Papers.arxiv_2312_03168.prop62d_part2_gap_counterexample`,
  `Papers.arxiv_2312_03168.mostFreqSelfAgg2DSeq_parts_eq_fib`,
  `Papers.arxiv_2312_03168.tendsto_mostFreqSelfAgg2DSeq_ratio`,
  `Papers.arxiv_2312_03168.tendsto_mostFreqSelfAgg2DSeq_prob`,
  `Papers.arxiv_2312_03168.tendsto_mostFreqSelfAgg2DSeq_prob_other`,
  `Papers.arxiv_2312_03168.table_ten_trajectory_ten_six`: Fibonacci representation, convergence of
  aspect ratios to $\varphi = (1 + \sqrt{5}) / 2$, convergence of transition probabilities to
  $1/2 - 1/(\varphi + 1)$, vanishing of non-maximal probabilities along moving sequences
  $\nu_N \ne \lambda^{(N+1)}$, and the `[10, 6]` trajectory.
* `Papers.arxiv_2312_03168.cube3`, `Papers.arxiv_2312_03168.isHighestWeightResult_cube3_self`,
  `Papers.arxiv_2312_03168.isHighestWeightResult_cube3_self_iff`,
  `Papers.arxiv_2312_03168.cube3HighestWeightEquiv`,
  `Papers.arxiv_2312_03168.ncard_isHighestWeightResult_cube3_self`,
  `Papers.arxiv_2312_03168.ncard_isHighestWeightResult_cube3_twenty`,
  `Papers.arxiv_2312_03168.ncard_isHighestWeightResult_cube3_thirty_two`: three-dimensional
  self-aggregation tie multiplicities at cubic partitions $[a, a, a]$ (`171` for $a = 20$ and
  `465` for $a = 32$).

## Source correspondence

* Section 7.2 (Proposition 7.1, Table 9, Remark 7.1, Example 7.1, Table 10,
  lines 1040–1152): `partitionProb_two_self_double`,
  `partitionProb_two_self_add_head`, `isHighestWeightResult_two_self_of_add_three_lt`,
  `unique_isHighestWeightResult_two_self_of_add_three_lt`, `mostFreqSelfAgg2DSeq`,
  `prop62d_part2_gap_counterexample`, `mostFreqSelfAgg2DSeq_parts_eq_fib`,
  `tendsto_mostFreqSelfAgg2DSeq_ratio`, `tendsto_mostFreqSelfAgg2DSeq_prob`,
  `tendsto_mostFreqSelfAgg2DSeq_prob_other`, `table_ten_trajectory_ten_six`.
* Section 7.3 (Figures 11–13, lines 1156–1229): `cube3`, `partitionTotalAttachments_cube3_self`,
  `isHighestWeightResult_cube3_self`, `isHighestWeightResult_cube3_self_iff`,
  `cube3HighestWeightEquiv`, `ncard_isHighestWeightResult_cube3_self`,
  `ncard_isHighestWeightResult_cube3_twenty`, `ncard_isHighestWeightResult_cube3_thirty_two`.

## Formalization Notes

* In Proposition 7.1(2) (lines 1045–1060), $\lambda^{(1)}_1 - \lambda^{(1)}_2 >
  3$ alone does not preserve the gap condition at $N = 2$ unless $3 < \lambda^{(1)}_2$
  (`prop62d_part2_gap_counterexample` for $\lambda^{(1)} = [5, 1]$). Hence
  `mostFreqSelfAgg2DSeq_step`, `tendsto_mostFreqSelfAgg2DSeq_prob`, and
  `tendsto_mostFreqSelfAgg2DSeq_prob_other` include `3 < lam.parts 1`.
-/

public section

namespace Papers.arxiv_2312_03168

/-! ### Two-dimensional self-aggregations and golden-ratio stabilization -/

section TwoDimSelfAgg

private lemma coordAttachmentCount_of_bounds_local {a b w : ℕ+}
    (h : max a b ≤ w ∧ w ≤ a + b) :
    coordAttachmentCount a b w =
      if w = max a b then Int.natAbs ((b : ℤ) - (a : ℤ)) + 1 else 2 := by
  rw [coordAttachmentCount_def]
  split_ifs <;> rfl

private lemma coordAttachmentCount_of_not_bounds_local {a b w : ℕ+}
    (h : ¬ (max a b ≤ w ∧ w ≤ a + b)) : coordAttachmentCount a b w = 0 := by
  rw [coordAttachmentCount_def]
  split_ifs
  rfl

/-- Exact transition probability to $[2a, 2b]$ in two-dimensional self-aggregation of $[a, b]$
($b < a$, Table 9 row 1): $P^{[2a, 2b]}_{[a,b],[a,b]} = \frac{1}{2(a + b)}$. -/
theorem partitionProb_two_self_double {a b : ℕ+} (hba : b < a) :
    let lam := mkPart2 a b hba.le
    let nu := mkPart2 (2 * a) (2 * b)
      (by rw [← PNat.coe_le_coe, PNat.mul_coe, PNat.mul_coe]; exact Nat.mul_le_mul_left 2 hba.le)
    partitionProb lam lam nu = 1 / (2 * ((a : ℝ) + (b : ℝ))) := by
  intro lam nu
  have hba_nat : (b : ℕ) < (a : ℕ) := hba
  have hlt : lam.parts 1 < lam.parts 0 := by
    simp only [lam, mkPart2_parts_zero, mkPart2_parts_one]; exact hba
  have horb : partitionOrbit nu = {box2 (2 * a) (2 * b), box2 (2 * b) (2 * a)} := by
    simpa only [nu, mkPart2_parts_zero, mkPart2_parts_one] using partitionOrbit_two nu
  have hne : box2 (2 * a) (2 * b) ≠ box2 (2 * b) (2 * a) := by
    intro h
    have h0 := congr_arg (fun f : Fin 2 → ℕ+ ↦ (f 0 : ℕ)) h
    simp only [box2_zero, PNat.mul_coe, PNat.val_ofNat] at h0
    omega
  rw [partitionProb_two_self_of_lt hlt, horb, Finset.sum_pair hne]
  have h1 : boxProb lam.parts lam.parts (box2 (2 * a) (2 * b)) =
      1 / ((a : ℝ) + (b : ℝ)) := by
    have h2a : (2 : ℕ+) * a = a + a := by
      rw [← PNat.coe_inj]; simp; omega
    have h2b : (2 : ℕ+) * b = b + b := by
      rw [← PNat.coe_inj]; simp; omega
    have heq : box2 (2 * a) (2 * b) =
        box2 (lam.parts 0 + lam.parts 0) (lam.parts 1 + lam.parts 1) := by
      ext i; fin_cases i <;>
        simp [lam, mkPart2_parts_zero, mkPart2_parts_one, box2_zero, box2_one, h2a, h2b]
    rw [heq, boxProb_two_add_add, totalAttachments_two]
    simp only [lam, mkPart2_parts_zero, mkPart2_parts_one]
    have ha : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr a.pos
    have hb : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr b.pos
    have hd : (a : ℝ) + (b : ℝ) ≠ 0 := by linarith
    push_cast; field_simp; ring
  have h2 : boxProb lam.parts lam.parts (box2 (2 * b) (2 * a)) = 0 := by
    apply boxProb_two_otherwise
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp [lam, mkPart2_parts_zero, mkPart2_parts_one]; omega
    · intro z₀ _ hlt2 h; rw [box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj] at h
      simp [lam, mkPart2_parts_one] at h; omega
    · intro z₁ _ hlt2 h; rw [box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj] at h
      simp [lam, mkPart2_parts_zero] at h; omega
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp [lam, mkPart2_parts_zero, mkPart2_parts_one, max_self]; omega
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp [lam, mkPart2_parts_zero, mkPart2_parts_one, max_self]; omega
  have h3 : boxProb lam.parts (box2 (lam.parts 1) (lam.parts 0)) (box2 (2 * a) (2 * b)) = 0 := by
    apply boxProb_two_otherwise
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp [lam, mkPart2_parts_zero, mkPart2_parts_one]; omega
    · intro z₀ _ _ h; rw [box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj] at h
      simp [lam, mkPart2_parts_zero, mkPart2_parts_one] at h; omega
    · intro z₁ _ _ h; rw [box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj] at h
      simp [lam, mkPart2_parts_zero, mkPart2_parts_one] at h; omega
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp [lam, mkPart2_parts_zero, mkPart2_parts_one]; omega
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp [lam, mkPart2_parts_zero, mkPart2_parts_one]; omega
  have h4 : boxProb lam.parts (box2 (lam.parts 1) (lam.parts 0)) (box2 (2 * b) (2 * a)) = 0 := by
    apply boxProb_two_otherwise
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp [lam, mkPart2_parts_zero, mkPart2_parts_one]; omega
    · intro z₀ _ _ h; rw [box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj] at h
      simp [lam, mkPart2_parts_zero, mkPart2_parts_one] at h; omega
    · intro z₁ _ _ h; rw [box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj] at h
      simp [lam, mkPart2_parts_zero, mkPart2_parts_one] at h; omega
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp [lam, mkPart2_parts_zero, mkPart2_parts_one]; omega
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp [lam, mkPart2_parts_zero, mkPart2_parts_one]; omega
  rw [h1, h2, h3, h4]
  have hd : (a : ℝ) + (b : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Exact transition probability to $[a + b, a]$ in two-dimensional self-aggregation of $[a, b]$
($b < a$ and $a \ne 2b$, Table 9 last row):
$P^{[a + b, a]}_{[a,b],[a,b]} = \frac{a - b + 1}{2(a + b)}$. -/
theorem partitionProb_two_self_add_head {a b : ℕ+} (hba : b < a) (hab2 : a ≠ 2 * b) :
    let lam := mkPart2 a b hba.le
    let nu := mkPart2 (a + b) a (by rw [← PNat.coe_le_coe]; simp)
    partitionProb lam lam nu = ((a : ℝ) - (b : ℝ) + 1) / (2 * ((a : ℝ) + (b : ℝ))) := by
  intro lam nu
  have hba_nat : (b : ℕ) < (a : ℕ) := hba
  have hab2_nat : (a : ℕ) ≠ 2 * (b : ℕ) := by
    intro heq
    apply hab2
    rw [← PNat.coe_inj]
    simpa [PNat.mul_coe] using heq
  have hlt : lam.parts 1 < lam.parts 0 := by
    simp only [lam, mkPart2_parts_zero, mkPart2_parts_one]; exact hba
  have horb : partitionOrbit nu = {box2 (a + b) a, box2 a (a + b)} := by
    simpa only [nu, mkPart2_parts_zero, mkPart2_parts_one] using partitionOrbit_two nu
  have hne : box2 (a + b) a ≠ box2 a (a + b) := by
    rw [ne_eq, box2_eq_iff, ← PNat.coe_inj]; simp
  rw [partitionProb_two_self_of_lt hlt, horb, Finset.sum_pair hne]
  have h1 : boxProb lam.parts lam.parts (box2 (a + b) a) = 0 := by
    apply boxProb_two_otherwise
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp only [lam, mkPart2_parts_zero, mkPart2_parts_one, PNat.add_coe]; omega
    · intro z₀ _ _ h
      have h1' := congr_arg (fun f : Fin 2 → ℕ+ ↦ f 1) h
      simp only [lam, box2_one, mkPart2_parts_one, ← PNat.coe_inj, PNat.add_coe] at h1'
      omega
    · intro z₁ _ _ h
      have h0' := congr_arg (fun f : Fin 2 → ℕ+ ↦ f 0) h
      simp only [lam, box2_zero, mkPart2_parts_zero, ← PNat.coe_inj, PNat.add_coe] at h0'
      omega
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp only [lam, mkPart2_parts_zero, mkPart2_parts_one, max_self, PNat.add_coe]; omega
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp only [lam, mkPart2_parts_zero, mkPart2_parts_one, max_self, PNat.add_coe]; omega
  have h2 : boxProb lam.parts lam.parts (box2 a (a + b)) = 0 := by
    apply boxProb_two_otherwise
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp only [lam, mkPart2_parts_zero, mkPart2_parts_one, PNat.add_coe]; omega
    · intro z₀ _ _ h
      have h1' := congr_arg (fun f : Fin 2 → ℕ+ ↦ f 1) h
      simp only [lam, box2_one, mkPart2_parts_one, ← PNat.coe_inj, PNat.add_coe] at h1'
      omega
    · intro z₁ _ hlt2 h
      have h1' := congr_arg (fun f : Fin 2 → ℕ+ ↦ (f 1 : ℕ)) h
      simp only [lam, box2_one, mkPart2_parts_zero, mkPart2_parts_one, PNat.add_coe,
        ← PNat.coe_lt_coe] at h1' hlt2
      omega
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp only [lam, mkPart2_parts_zero, mkPart2_parts_one, max_self, PNat.add_coe]; omega
    · rw [ne_eq, box2_eq_iff, ← PNat.coe_inj, ← PNat.coe_inj]
      simp only [lam, mkPart2_parts_zero, mkPart2_parts_one, max_self, PNat.add_coe]; omega
  have h3 : boxProb lam.parts (box2 (lam.parts 1) (lam.parts 0)) (box2 (a + b) a) =
      ((2 * ((a : ℝ) - (b : ℝ)) + 2)) / (4 * ((a : ℝ) + (b : ℝ))) := by
    have heq : box2 (a + b) a =
        box2 (lam.parts 0 + (box2 (lam.parts 1) (lam.parts 0)) 0)
          (max (lam.parts 1) ((box2 (lam.parts 1) (lam.parts 0)) 1)) := by
      ext i; fin_cases i <;>
        simp [lam, mkPart2_parts_zero, mkPart2_parts_one, box2_zero, box2_one, max_eq_right hba.le]
    rw [heq, boxProb_two_add_max, totalAttachments_two]
    simp only [lam, mkPart2_parts_zero, mkPart2_parts_one, box2_zero, box2_one]
    have hsub : ((a : ℤ) - (b : ℤ)).natAbs = (a : ℕ) - (b : ℕ) := by omega
    rw [hsub]
    have hba_nat' : (b : ℕ) ≤ (a : ℕ) := hba.le
    push_cast
    rw [Nat.cast_sub hba_nat']
    ring
  have h4 : boxProb lam.parts (box2 (lam.parts 1) (lam.parts 0)) (box2 a (a + b)) =
      ((2 * ((a : ℝ) - (b : ℝ)) + 2)) / (4 * ((a : ℝ) + (b : ℝ))) := by
    have heq : box2 a (a + b) =
        box2 (max (lam.parts 0) ((box2 (lam.parts 1) (lam.parts 0)) 0))
          (lam.parts 1 + (box2 (lam.parts 1) (lam.parts 0)) 1) := by
      ext i; fin_cases i <;>
        simp [lam, mkPart2_parts_zero, mkPart2_parts_one, box2_zero, box2_one,
          max_eq_left hba.le, add_comm]
    rw [heq, boxProb_two_max_add, totalAttachments_two]
    simp only [lam, mkPart2_parts_zero, mkPart2_parts_one, box2_zero, box2_one]
    have hsub : ((b : ℤ) - (a : ℤ)).natAbs = (a : ℕ) - (b : ℕ) := by omega
    rw [hsub]
    have hba_nat' : (b : ℕ) ≤ (a : ℕ) := hba.le
    push_cast
    rw [Nat.cast_sub hba_nat']
    ring
  rw [h1, h2, h3, h4]
  have hd : (a : ℝ) + (b : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma boxProb_two_self_le_one_div (a b : ℕ+) (z : Fin 2 → ℕ+) :
    boxProb (box2 a b) (box2 a b) z ≤ 1 / ((a : ℝ) + (b : ℝ)) := by
  rw [boxProb_eq_div, totalAttachments_two]
  simp only [box2_zero, box2_one]
  have ha : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr a.pos
  have hb : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr b.pos
  have htot : ((2 * ((a : ℕ) + (b : ℕ) + (a : ℕ) + (b : ℕ)) : ℕ) : ℝ) =
      4 * ((a : ℝ) + (b : ℝ)) := by push_cast; ring
  rw [htot]
  have hcnt : attachmentCount (box2 a b) (box2 a b) z ≤ 4 := by
    rw [attachmentCount_eq_prod_coord]
    split_ifs with hex
    · by_cases hb0 : max a a ≤ z 0 ∧ z 0 ≤ a + a
      · by_cases hb1 : max b b ≤ z 1 ∧ z 1 ≤ b + b
        · rw [Fin.prod_univ_two]
          simp only [box2_zero, box2_one]
          rw [coordAttachmentCount_of_bounds_local hb0, coordAttachmentCount_of_bounds_local hb1]
          simp only [sub_self, Int.natAbs_zero, zero_add]
          split_ifs <;> omega
        · rw [Fin.prod_univ_two]
          simp only [box2_zero, box2_one]
          rw [coordAttachmentCount_of_not_bounds_local hb1, mul_zero]; omega
      · rw [Fin.prod_univ_two]
        simp only [box2_zero, box2_one]
        rw [coordAttachmentCount_of_not_bounds_local hb0, zero_mul]; omega
    · omega
  have hcnt_r : (attachmentCount (box2 a b) (box2 a b) z : ℝ) ≤ 4 := Nat.cast_le.mpr hcnt
  have hd : 0 < 4 * ((a : ℝ) + (b : ℝ)) := by linarith
  calc
    (attachmentCount (box2 a b) (box2 a b) z : ℝ) / (4 * ((a : ℝ) + (b : ℝ))) ≤
        4 / (4 * ((a : ℝ) + (b : ℝ))) := div_le_div_of_nonneg_right hcnt_r hd.le
    _ = 1 / ((a : ℝ) + (b : ℝ)) := by field_simp

private lemma boxProb_two_rot_le_one_div {a b : ℕ+} (hba : b < a) {z : Fin 2 → ℕ+}
    (hz1 : z ≠ box2 (a + b) a) (hz2 : z ≠ box2 a (a + b)) :
    boxProb (box2 a b) (box2 b a) z ≤ 1 / ((a : ℝ) + (b : ℝ)) := by
  have hba_nat : (b : ℕ) < (a : ℕ) := hba
  rw [boxProb_eq_div, totalAttachments_two]
  simp only [box2_zero, box2_one]
  have ha : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr a.pos
  have hb : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr b.pos
  have htot : ((2 * ((a : ℕ) + (b : ℕ) + (b : ℕ) + (a : ℕ)) : ℕ) : ℝ) =
      4 * ((a : ℝ) + (b : ℝ)) := by push_cast; ring
  rw [htot]
  have hcnt : attachmentCount (box2 a b) (box2 b a) z ≤ 4 := by
    rw [attachmentCount_eq_prod_coord]
    split_ifs with hex
    · by_cases hb0 : max a b ≤ z 0 ∧ z 0 ≤ a + b
      · by_cases hb1 : max b a ≤ z 1 ∧ z 1 ≤ b + a
        · rw [Fin.prod_univ_two]
          simp only [box2_zero, box2_one]
          rw [coordAttachmentCount_of_bounds_local hb0, coordAttachmentCount_of_bounds_local hb1]
          by_cases heq0 : z 0 = max a b
          · by_cases heq1 : z 1 = max b a
            · exfalso
              obtain ⟨j, hj⟩ := hex
              fin_cases j
              · simp only [Fin.zero_eta] at hj
                have hmax0 : max a b = a := max_eq_left hba.le
                rw [hj, hmax0] at heq0
                have := congr_arg (fun p : ℕ+ ↦ (p : ℕ)) heq0
                simp at this
              · simp only [Fin.mk_one] at hj
                have hmax1 : max b a = a := max_eq_right hba.le
                rw [hj, hmax1] at heq1
                have := congr_arg (fun p : ℕ+ ↦ (p : ℕ)) heq1
                simp at this
            · exfalso
              have hmax0 : max a b = a := max_eq_left hba.le
              rw [hmax0] at heq0
              obtain ⟨j, hj⟩ := hex
              fin_cases j
              · simp only [Fin.zero_eta] at hj
                rw [hj] at heq0
                have := congr_arg (fun p : ℕ+ ↦ (p : ℕ)) heq0
                simp at this
              · simp only [Fin.mk_one] at hj
                apply hz2
                ext i; fin_cases i
                · simp [heq0]
                · simp [hj, add_comm]
          · by_cases heq1 : z 1 = max b a
            · exfalso
              have hmax1 : max b a = a := max_eq_right hba.le
              rw [hmax1] at heq1
              obtain ⟨j, hj⟩ := hex
              fin_cases j
              · simp only [Fin.zero_eta] at hj
                apply hz1
                ext i; fin_cases i
                · simp [hj]
                · simp [heq1]
              · simp only [Fin.mk_one] at hj
                rw [hj] at heq1
                have := congr_arg (fun p : ℕ+ ↦ (p : ℕ)) heq1
                simp at this
            · simp only [heq0, heq1, ↓reduceIte]
              norm_num
        · rw [Fin.prod_univ_two]
          simp only [box2_zero, box2_one]
          rw [coordAttachmentCount_of_not_bounds_local hb1, mul_zero]; omega
      · rw [Fin.prod_univ_two]
        simp only [box2_zero, box2_one]
        rw [coordAttachmentCount_of_not_bounds_local hb0, zero_mul]; omega
    · omega
  have hcnt_r : (attachmentCount (box2 a b) (box2 b a) z : ℝ) ≤ 4 := Nat.cast_le.mpr hcnt
  have hd : 0 < 4 * ((a : ℝ) + (b : ℝ)) := by linarith
  calc
    (attachmentCount (box2 a b) (box2 b a) z : ℝ) / (4 * ((a : ℝ) + (b : ℝ))) ≤
        4 / (4 * ((a : ℝ) + (b : ℝ))) := div_le_div_of_nonneg_right hcnt_r hd.le
    _ = 1 / ((a : ℝ) + (b : ℝ)) := by field_simp

/-- Uniform upper bound $P^\rho_{[a,b],[a,b]} \le \frac{2}{a + b}$ for every $\rho \ne [a + b, a]$
when $b < a$. -/
theorem partitionProb_two_self_ne_add_head_le {a b : ℕ+} (hba : b < a)
    {rho : LengthPartition 2}
    (hrho : rho ≠ mkPart2 (a + b) a (by rw [← PNat.coe_le_coe]; simp)) :
    partitionProb (mkPart2 a b hba.le) (mkPart2 a b hba.le) rho ≤ 2 / ((a : ℝ) + (b : ℝ)) := by
  let lam := mkPart2 a b hba.le
  let nu := mkPart2 (a + b) a (by rw [← PNat.coe_le_coe]; simp)
  have hlt : lam.parts 1 < lam.parts 0 := by
    simp only [lam, mkPart2_parts_zero, mkPart2_parts_one]; exact hba
  have horb_nu : partitionOrbit nu = {box2 (a + b) a, box2 a (a + b)} := by
    simpa only [nu, mkPart2_parts_zero, mkPart2_parts_one] using partitionOrbit_two nu
  have hdisj : Disjoint (partitionOrbit rho) (partitionOrbit nu) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact hrho ((mem_partitionOrbit_iff.mp hz1).symm.trans (mem_partitionOrbit_iff.mp hz2))
  have hcard : (partitionOrbit rho).card ≤ 2 := by
    rw [partitionOrbit_two rho]
    exact (Finset.card_insert_le _ _).trans (by simp)
  rw [partitionProb_two_self_of_lt hlt]
  have hterm : ∀ z ∈ partitionOrbit rho,
      boxProb lam.parts lam.parts z + boxProb lam.parts (box2 (lam.parts 1) (lam.parts 0)) z ≤
        2 / ((a : ℝ) + (b : ℝ)) := by
    intro z hz
    have hnot_nu : z ∉ partitionOrbit nu := Finset.disjoint_left.mp hdisj hz
    rw [horb_nu, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_nu
    have h1 := boxProb_two_self_le_one_div a b z
    have h2 := boxProb_two_rot_le_one_div hba hnot_nu.1 hnot_nu.2
    have heq1 : lam.parts = box2 a b := mkPart2_parts a b hba.le
    have heq2 : box2 (lam.parts 1) (lam.parts 0) = box2 b a := by
      simp only [lam, mkPart2_parts_zero, mkPart2_parts_one]
    rw [heq2, heq1]
    calc
      boxProb (box2 a b) (box2 a b) z + boxProb (box2 a b) (box2 b a) z ≤
          1 / ((a : ℝ) + (b : ℝ)) + 1 / ((a : ℝ) + (b : ℝ)) := add_le_add h1 h2
      _ = 2 / ((a : ℝ) + (b : ℝ)) := by ring
  have hsum :
      ∑ z ∈ partitionOrbit rho,
        (boxProb lam.parts lam.parts z +
          boxProb lam.parts (box2 (lam.parts 1) (lam.parts 0)) z) ≤
        ((partitionOrbit rho).card : ℝ) * (2 / ((a : ℝ) + (b : ℝ))) := by
    calc
      ∑ z ∈ partitionOrbit rho,
          (boxProb lam.parts lam.parts z +
            boxProb lam.parts (box2 (lam.parts 1) (lam.parts 0)) z) ≤
          ∑ _z ∈ partitionOrbit rho, (2 / ((a : ℝ) + (b : ℝ))) :=
        Finset.sum_le_sum hterm
      _ = ((partitionOrbit rho).card : ℝ) * (2 / ((a : ℝ) + (b : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have ha : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr a.pos
  have hb : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr b.pos
  have hnonneg : 0 ≤ 2 / ((a : ℝ) + (b : ℝ)) := by positivity
  have hcard_r : ((partitionOrbit rho).card : ℝ) ≤ 2 := Nat.cast_le.mpr hcard
  nlinarith

/-- Proposition 7.1(1): for a length-$2$ partition
$\lambda = (\lambda_0, \lambda_1)$ with $\lambda_1 + 3 < \lambda_0$, every other partition
$\rho \ne (\lambda_0 + \lambda_1, \lambda_0)$ has strictly smaller self-aggregation probability,
so $(\lambda_0 + \lambda_1, \lambda_0)$ is the unique highest probability weight result. -/
theorem unique_isHighestWeightResult_two_self_of_add_three_lt (lam : LengthPartition 2)
    (h : lam.parts 1 + 3 < lam.parts 0) :
    let nu := mkPart2 (lam.parts 0 + lam.parts 1) (lam.parts 0)
      (by rw [← PNat.coe_le_coe]; simp)
    IsHighestWeightResult lam lam nu ∧
      ∀ rho : LengthPartition 2, rho ≠ nu →
        partitionProb lam lam rho < partitionProb lam lam nu := by
  intro nu
  have hba : lam.parts 1 < lam.parts 0 := by
    rw [← PNat.coe_lt_coe]
    have h' : (lam.parts 1 : ℕ) + 3 < (lam.parts 0 : ℕ) := by
      simpa only [← PNat.coe_lt_coe, PNat.add_coe, PNat.val_ofNat] using h
    omega
  have hlam : lam = mkPart2 (lam.parts 0) (lam.parts 1) hba.le := by
    ext i; fin_cases i <;> simp [mkPart2_parts_zero, mkPart2_parts_one]
  have hprob_nu :
      ((lam.parts 0 : ℝ) - (lam.parts 1 : ℝ) + 1) /
        (2 * ((lam.parts 0 : ℝ) + (lam.parts 1 : ℝ))) ≤ partitionProb lam lam nu := by
    have horb : partitionOrbit nu =
        {box2 (lam.parts 0 + lam.parts 1) (lam.parts 0),
          box2 (lam.parts 0) (lam.parts 0 + lam.parts 1)} := by
      simpa only [nu, mkPart2_parts_zero, mkPart2_parts_one] using partitionOrbit_two nu
    have hne : box2 (lam.parts 0 + lam.parts 1) (lam.parts 0) ≠
        box2 (lam.parts 0) (lam.parts 0 + lam.parts 1) := by
      rw [ne_eq, box2_eq_iff, ← PNat.coe_inj]; simp
    rw [partitionProb_two_self_of_lt hba, horb, Finset.sum_pair hne]
    have h1 : 0 ≤ boxProb lam.parts lam.parts (box2 (lam.parts 0 + lam.parts 1) (lam.parts 0)) :=
      boxProb_nonneg _ _ _
    have h2 : 0 ≤ boxProb lam.parts lam.parts (box2 (lam.parts 0) (lam.parts 0 + lam.parts 1)) :=
      boxProb_nonneg _ _ _
    have h3 : boxProb lam.parts (box2 (lam.parts 1) (lam.parts 0))
        (box2 (lam.parts 0 + lam.parts 1) (lam.parts 0)) =
        ((2 * ((lam.parts 0 : ℝ) - (lam.parts 1 : ℝ)) + 2)) /
          (4 * ((lam.parts 0 : ℝ) + (lam.parts 1 : ℝ))) := by
      have heq : box2 (lam.parts 0 + lam.parts 1) (lam.parts 0) =
          box2 (lam.parts 0 + (box2 (lam.parts 1) (lam.parts 0)) 0)
            (max (lam.parts 1) ((box2 (lam.parts 1) (lam.parts 0)) 1)) := by
        ext i; fin_cases i <;> simp [box2_zero, box2_one, max_eq_right hba.le]
      rw [heq, boxProb_two_add_max, totalAttachments_two]
      simp only [box2_zero, box2_one]
      have hsub : ((lam.parts 0 : ℤ) - (lam.parts 1 : ℤ)).natAbs =
          (lam.parts 0 : ℕ) - (lam.parts 1 : ℕ) := by
        have hba_nat : (lam.parts 1 : ℕ) < (lam.parts 0 : ℕ) := hba
        omega
      rw [hsub]
      have hba_nat : (lam.parts 1 : ℕ) ≤ (lam.parts 0 : ℕ) := hba.le
      push_cast
      rw [Nat.cast_sub hba_nat]
      ring
    have h4 : boxProb lam.parts (box2 (lam.parts 1) (lam.parts 0))
        (box2 (lam.parts 0) (lam.parts 0 + lam.parts 1)) =
        ((2 * ((lam.parts 0 : ℝ) - (lam.parts 1 : ℝ)) + 2)) /
          (4 * ((lam.parts 0 : ℝ) + (lam.parts 1 : ℝ))) := by
      have heq : box2 (lam.parts 0) (lam.parts 0 + lam.parts 1) =
          box2 (max (lam.parts 0) ((box2 (lam.parts 1) (lam.parts 0)) 0))
            (lam.parts 1 + (box2 (lam.parts 1) (lam.parts 0)) 1) := by
        ext i; fin_cases i <;> simp [box2_zero, box2_one, max_eq_left hba.le, add_comm]
      rw [heq, boxProb_two_max_add, totalAttachments_two]
      simp only [box2_zero, box2_one]
      have hsub : ((lam.parts 1 : ℤ) - (lam.parts 0 : ℤ)).natAbs =
          (lam.parts 0 : ℕ) - (lam.parts 1 : ℕ) := by
        have hba_nat : (lam.parts 1 : ℕ) < (lam.parts 0 : ℕ) := hba
        omega
      rw [hsub]
      have hba_nat : (lam.parts 1 : ℕ) ≤ (lam.parts 0 : ℕ) := hba.le
      push_cast
      rw [Nat.cast_sub hba_nat]
      ring
    have ha : (0 : ℝ) < (lam.parts 0 : ℝ) := Nat.cast_pos.mpr (lam.parts 0).pos
    have hb : (0 : ℝ) < (lam.parts 1 : ℝ) := Nat.cast_pos.mpr (lam.parts 1).pos
    have hd : (lam.parts 0 : ℝ) + (lam.parts 1 : ℝ) ≠ 0 := by positivity
    have hsum34 :
        (((2 * ((lam.parts 0 : ℝ) - (lam.parts 1 : ℝ)) + 2)) /
          (4 * ((lam.parts 0 : ℝ) + (lam.parts 1 : ℝ))) +
        ((2 * ((lam.parts 0 : ℝ) - (lam.parts 1 : ℝ)) + 2)) /
          (4 * ((lam.parts 0 : ℝ) + (lam.parts 1 : ℝ)))) / 2 =
        ((lam.parts 0 : ℝ) - (lam.parts 1 : ℝ) + 1) /
          (2 * ((lam.parts 0 : ℝ) + (lam.parts 1 : ℝ))) := by
      field_simp
      ring
    linarith
  have ha : (0 : ℝ) < (lam.parts 0 : ℝ) := Nat.cast_pos.mpr (lam.parts 0).pos
  have hb : (0 : ℝ) < (lam.parts 1 : ℝ) := Nat.cast_pos.mpr (lam.parts 1).pos
  have hgap : (4 : ℝ) < (lam.parts 0 : ℝ) - (lam.parts 1 : ℝ) + 1 := by
    have h' : (lam.parts 1 : ℕ) + 3 < (lam.parts 0 : ℕ) := by
      simpa only [← PNat.coe_lt_coe, PNat.add_coe, PNat.val_ofNat] using h
    have h'' : (lam.parts 1 : ℝ) + 3 < (lam.parts 0 : ℝ) := by exact_mod_cast h'
    linarith
  have hpos_nu : 0 < partitionProb lam lam nu := by
    have hpos_lhs :
        0 < ((lam.parts 0 : ℝ) - (lam.parts 1 : ℝ) + 1) /
          (2 * ((lam.parts 0 : ℝ) + (lam.parts 1 : ℝ))) := by positivity
    linarith
  have hstrict : ∀ rho : LengthPartition 2, rho ≠ nu →
      partitionProb lam lam rho < partitionProb lam lam nu := by
    intro rho hrho
    have hle : partitionProb lam lam rho ≤ 2 / ((lam.parts 0 : ℝ) + (lam.parts 1 : ℝ)) := by
      conv_lhs => rw [hlam]
      exact partitionProb_two_self_ne_add_head_le hba hrho
    have hlt_main : 2 / ((lam.parts 0 : ℝ) + (lam.parts 1 : ℝ)) <
        ((lam.parts 0 : ℝ) - (lam.parts 1 : ℝ) + 1) /
          (2 * ((lam.parts 0 : ℝ) + (lam.parts 1 : ℝ))) := by
      have hd : 0 < 2 * ((lam.parts 0 : ℝ) + (lam.parts 1 : ℝ)) := by linarith
      have heq2 : 2 / ((lam.parts 0 : ℝ) + (lam.parts 1 : ℝ)) =
          4 / (2 * ((lam.parts 0 : ℝ) + (lam.parts 1 : ℝ))) := by field_simp; ring
      rw [heq2]
      exact div_lt_div_of_pos_right hgap hd
    linarith
  refine ⟨(isHighestWeightResult_def lam lam nu).mpr
    ⟨(partitionProb_ne_zero_iff lam lam nu).mp hpos_nu.ne', fun rho ↦ ?_⟩, hstrict⟩
  by_cases hrho : rho = nu
  · rw [hrho]
  · exact (hstrict rho hrho).le

/-- Proposition 7.1(1): $(\lambda_0 + \lambda_1, \lambda_0)$ is a highest
probability weight result of $[\lambda] + [\lambda]$ whenever $\lambda_1 + 3 < \lambda_0$. -/
theorem isHighestWeightResult_two_self_of_add_three_lt (lam : LengthPartition 2)
    (h : lam.parts 1 + 3 < lam.parts 0) :
    IsHighestWeightResult lam lam
      (mkPart2 (lam.parts 0 + lam.parts 1) (lam.parts 0) (by rw [← PNat.coe_le_coe]; simp)) :=
  (unique_isHighestWeightResult_two_self_of_add_three_lt lam h).1

/-- Sequence $\lambda^{(N)}$ of most frequent two-dimensional self-aggregations starting at
$\lambda^{(1)} = \lambda$ (with index $N = 0$ also set to $\lambda$ so that the step rule
$\lambda^{(N + 1)} = (\lambda^{(N)}_0 + \lambda^{(N)}_1, \lambda^{(N)}_0)$ holds for all
$N \ge 1$). -/
def mostFreqSelfAgg2DSeq (lam : LengthPartition 2) : ℕ → LengthPartition 2
  | 0 => lam
  | 1 => lam
  | n + 2 =>
      let prev := mostFreqSelfAgg2DSeq lam (n + 1)
      mkPart2 (prev.parts 0 + prev.parts 1) (prev.parts 0) (by rw [← PNat.coe_le_coe]; simp)

@[simp]
theorem mostFreqSelfAgg2DSeq_one (lam : LengthPartition 2) :
    mostFreqSelfAgg2DSeq lam 1 = lam := by rfl

theorem mostFreqSelfAgg2DSeq_succ_of_pos (lam : LengthPartition 2) {N : ℕ} (hN : 1 ≤ N) :
    mostFreqSelfAgg2DSeq lam (N + 1) =
      mkPart2 ((mostFreqSelfAgg2DSeq lam N).parts 0 + (mostFreqSelfAgg2DSeq lam N).parts 1)
        ((mostFreqSelfAgg2DSeq lam N).parts 0) (by rw [← PNat.coe_le_coe]; simp) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨k, rfl⟩
  rfl

/-- At every step $N \ge 1$, if $\lambda^{(1)}_1 + 3 < \lambda^{(1)}_0$ and $3 < \lambda^{(1)}_1$,
then $\lambda^{(N + 1)}$ is the unique highest probability weight result of self-aggregating
$\lambda^{(N)}$. -/
theorem mostFreqSelfAgg2DSeq_step (lam : LengthPartition 2)
    (h : lam.parts 1 + 3 < lam.parts 0) (h₂ : 3 < lam.parts 1) {N : ℕ} (hN : 1 ≤ N) :
    (mostFreqSelfAgg2DSeq lam N).parts 1 + 3 < (mostFreqSelfAgg2DSeq lam N).parts 0 ∧
      IsHighestWeightResult (mostFreqSelfAgg2DSeq lam N) (mostFreqSelfAgg2DSeq lam N)
        (mostFreqSelfAgg2DSeq lam (N + 1)) ∧
      ∀ rho : LengthPartition 2, rho ≠ mostFreqSelfAgg2DSeq lam (N + 1) →
        partitionProb (mostFreqSelfAgg2DSeq lam N) (mostFreqSelfAgg2DSeq lam N) rho <
          partitionProb (mostFreqSelfAgg2DSeq lam N) (mostFreqSelfAgg2DSeq lam N)
            (mostFreqSelfAgg2DSeq lam (N + 1)) := by
  have hgap : ∀ n : ℕ,
      (mostFreqSelfAgg2DSeq lam (n + 1)).parts 1 + 3 <
        (mostFreqSelfAgg2DSeq lam (n + 1)).parts 0 ∧
      3 < (mostFreqSelfAgg2DSeq lam (n + 1)).parts 1 := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h, by simpa using h₂⟩
    | succ n ih =>
      rw [mostFreqSelfAgg2DSeq_succ_of_pos lam (by omega : 1 ≤ n + 1)]
      simp only [mkPart2_parts_zero, mkPart2_parts_one, ← PNat.coe_lt_coe, PNat.add_coe,
        PNat.val_ofNat] at ih ⊢
      omega
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨n, rfl⟩
  have hn := (hgap n).1
  have hu := unique_isHighestWeightResult_two_self_of_add_three_lt
    (mostFreqSelfAgg2DSeq lam (n + 1)) hn
  rw [mostFreqSelfAgg2DSeq_succ_of_pos lam (by omega : 1 ≤ n + 1)]
  exact ⟨hn, hu.1, hu.2⟩

/-- Counterexample showing why `3 < lam.parts 1` is required in Proposition 7.1(2)
(`mostFreqSelfAgg2DSeq_step`): for $\lambda^{(1)} = [5, 1]$, $\lambda^{(1)}_1 + 3 < \lambda^{(1)}_0$
holds, yet $\lambda^{(2)} = [6, 5]$ transitions to $[11, 10]$ with higher probability ($3/22$) than
to $\lambda^{(3)} = [11, 6]$ ($2/22$), so $\lambda^{(3)}$ is not a highest probability weight result
of $[\lambda^{(2)}] + [\lambda^{(2)}]$. -/
theorem prop62d_part2_gap_counterexample :
    let lam := mkPart2 5 1 (by decide)
    let s := mostFreqSelfAgg2DSeq lam
    let alt := mkPart2 11 10 (by decide)
    lam.parts 1 + 3 < lam.parts 0 ∧
      partitionProb (s 2) (s 2) (s 3) < partitionProb (s 2) (s 2) alt ∧
      ¬ IsHighestWeightResult (s 2) (s 2) (s 3) := by
  intro lam s alt
  have h51 : (5 : ℕ+) + 1 = 6 := by rw [← PNat.coe_inj]; simp
  have h65 : (6 : ℕ+) + 5 = 11 := by rw [← PNat.coe_inj]; simp
  have hs2 : s 2 = mkPart2 6 5 (by decide) := by
    ext i; fin_cases i
    · change (mostFreqSelfAgg2DSeq lam (1 + 1)).parts 0 = (mkPart2 6 5 _).parts 0
      simp [mostFreqSelfAgg2DSeq_succ_of_pos lam (N := 1) (by decide), lam, h51]
    · change (mostFreqSelfAgg2DSeq lam (1 + 1)).parts 1 = (mkPart2 6 5 _).parts 1
      simp [mostFreqSelfAgg2DSeq_succ_of_pos lam (N := 1) (by decide), lam]
  have hs3 : s 3 = mkPart2 11 6 (by decide) := by
    have hs2' : mostFreqSelfAgg2DSeq lam 2 = mkPart2 6 5 (by decide) := hs2
    ext i; fin_cases i
    · change (mostFreqSelfAgg2DSeq lam (2 + 1)).parts 0 = (mkPart2 11 6 _).parts 0
      simp [mostFreqSelfAgg2DSeq_succ_of_pos lam (N := 2) (by decide), hs2', h65]
    · change (mostFreqSelfAgg2DSeq lam (2 + 1)).parts 1 = (mkPart2 11 6 _).parts 1
      simp [mostFreqSelfAgg2DSeq_succ_of_pos lam (N := 2) (by decide), hs2']
  have hprob_s3 : partitionProb (s 2) (s 2) (s 3) = 2 / 22 := by
    have h1 := partitionProb_two_self_add_head (a := (6 : ℕ+)) (b := (5 : ℕ+))
      (by decide) (by decide)
    have hnu : mkPart2 (6 + 5) 6 (by rw [← PNat.coe_le_coe]; simp) = mkPart2 11 6 (by decide) := by
      ext i; fin_cases i <;> simp [h65]
    rw [hnu] at h1
    rw [hs2, hs3]
    simpa only [PNat.val_ofNat, Nat.cast_ofNat] using h1.trans (by norm_num)
  have hprob_alt : partitionProb (s 2) (s 2) alt = 3 / 22 := by
    rw [hs2]
    have hlt : (mkPart2 6 5 (by decide)).parts 1 < (mkPart2 6 5 (by decide)).parts 0 := by
      simp only [mkPart2_parts_zero, mkPart2_parts_one]; decide
    have horb : partitionOrbit alt = {box2 11 10, box2 10 11} := by
      simpa only [alt, mkPart2_parts_zero, mkPart2_parts_one] using partitionOrbit_two alt
    have hne : box2 11 10 ≠ box2 10 11 := by rw [ne_eq, box2_eq_iff]; decide
    rw [partitionProb_two_self_of_lt hlt, horb, Finset.sum_pair hne]
    simp only [mkPart2_parts, mkPart2_parts_zero, mkPart2_parts_one]
    have h55 : (5 : ℕ+) + 5 = 10 := by rw [← PNat.coe_inj]; simp
    have h56 : (5 : ℕ+) + 6 = 11 := by rw [← PNat.coe_inj]; simp
    have hT1 : (totalAttachments (box2 6 5) (box2 6 5) : ℝ) = 44 := by
      rw [totalAttachments_two]; simp only [box2_zero, box2_one]; norm_num
    have hT2 : (totalAttachments (box2 6 5) (box2 5 6) : ℝ) = 44 := by
      rw [totalAttachments_two]; simp only [box2_zero, box2_one]; norm_num
    have h1 : boxProb (box2 6 5) (box2 6 5) (box2 11 10) = 4 / 44 := by
      simpa [h55, hT1] using boxProb_two_sub_first (box2 6 5) (box2 6 5) (z₀ := 11)
        (by simp only [Fin.isValue, box2_zero]; decide)
        (by simp only [Fin.isValue, box2_zero]; decide)
    have h2 : boxProb (box2 6 5) (box2 6 5) (box2 10 11) = 0 := by
      apply boxProb_two_otherwise <;>
        simp only [ne_eq, box2_eq_iff, box2_zero, box2_one, ← PNat.coe_inj] <;> simp
    have h3 : boxProb (box2 6 5) (box2 5 6) (box2 11 10) = 4 / 44 := by
      simpa [h65, hT2] using boxProb_two_sub_second (box2 6 5) (box2 5 6) (z₁ := 10)
        (by simp only [Fin.isValue, box2_one]; decide)
        (by simp only [Fin.isValue, box2_one]; decide)
    have h4 : boxProb (box2 6 5) (box2 5 6) (box2 10 11) = 4 / 44 := by
      simpa [h56, hT2] using boxProb_two_sub_first (box2 6 5) (box2 5 6) (z₀ := 10)
        (by simp only [Fin.isValue, box2_zero]; decide)
        (by simp only [Fin.isValue, box2_zero]; decide)
    rw [h1, h2, h3, h4]
    norm_num
  refine ⟨by simp only [lam, mkPart2_parts_zero, mkPart2_parts_one]; decide, ?_, fun hhw ↦ ?_⟩
  · rw [hprob_s3, hprob_alt]; norm_num
  · have hle := ((isHighestWeightResult_def _ _ _).mp hhw).2 alt
    rw [hprob_s3, hprob_alt] at hle; norm_num at hle

/-- Fibonacci closed-form formula (Proposition 7.1(2), line 1099): for every $N \ge 2$,
$\lambda^{(N)}_0 = F_N \lambda_0 + F_{N - 1} \lambda_1$ and
$\lambda^{(N)}_1 = F_{N - 1} \lambda_0 + F_{N - 2} \lambda_1$. -/
theorem mostFreqSelfAgg2DSeq_parts_eq_fib (lam : LengthPartition 2) {N : ℕ} (hN : 2 ≤ N) :
    ((mostFreqSelfAgg2DSeq lam N).parts 0 : ℕ) =
        Nat.fib N * (lam.parts 0 : ℕ) + Nat.fib (N - 1) * (lam.parts 1 : ℕ) ∧
      ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℕ) =
        Nat.fib (N - 1) * (lam.parts 0 : ℕ) + Nat.fib (N - 2) * (lam.parts 1 : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero =>
    simp [mostFreqSelfAgg2DSeq, Nat.fib_two, Nat.fib_one]
  | succ k ih =>
    have hstep := mostFreqSelfAgg2DSeq_succ_of_pos lam (N := 2 + k) (by omega)
    have hidx : 2 + (k + 1) = (2 + k) + 1 := by omega
    have ih' := ih (by omega)
    rw [hidx, hstep]
    simp only [mkPart2_parts_zero, mkPart2_parts_one, PNat.add_coe, ih'.1, ih'.2]
    refine ⟨?_, ?_⟩
    · have hf1 : Nat.fib ((2 + k) + 1) = Nat.fib (2 + k) + Nat.fib (2 + k - 1) := by
        have hfib := Nat.fib_add_two (n := 2 + k - 1)
        have heq1 : 2 + k - 1 + 2 = 2 + k + 1 := by omega
        have heq2 : 2 + k - 1 + 1 = 2 + k := by omega
        rw [heq1, heq2] at hfib
        linarith
      have hf2 : Nat.fib (2 + k + 1 - 1) = Nat.fib (2 + k - 1) + Nat.fib (2 + k - 2) := by
        have hfib := Nat.fib_add_two (n := 2 + k - 2)
        have heq1 : 2 + k - 2 + 2 = 2 + k + 1 - 1 := by omega
        have heq2 : 2 + k - 2 + 1 = 2 + k - 1 := by omega
        rw [heq1, heq2] at hfib
        linarith
      rw [hf1, hf2]
      ring
    · have heq : 2 + k + 1 - 1 = 2 + k := by omega
      have heq2 : 2 + k + 1 - 2 = 2 + k - 1 := by omega
      rw [heq, heq2]

private lemma tendsto_goldenConj_pow_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.goldenConj ^ n) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩)

private lemma tendsto_mostFreqSelfAgg2DSeq_snd_atTop (lam : LengthPartition 2) :
    Filter.Tendsto (fun N : ℕ ↦ ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt B
  filter_upwards [Filter.eventually_ge_atTop (M + 6)] with N hN
  have hfib := (mostFreqSelfAgg2DSeq_parts_eq_fib lam (by omega : 2 ≤ N)).2
  have hM_le_fib : M ≤ Nat.fib (N - 1) :=
    (by omega : M ≤ N - 1).trans (Nat.le_fib_self (by omega : 5 ≤ N - 1))
  have ha1 : 1 ≤ (lam.parts 0 : ℕ) := (lam.parts 0).pos
  have hnat : M ≤ ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℕ) := by
    rw [hfib]
    nlinarith
  exact hM.le.trans (Nat.cast_le.mpr hnat)

/-- Proposition 7.1(2) (line 1104): the aspect ratio of the most frequent
self-aggregation rectangles converges to the golden ratio $\varphi = \frac{1 + \sqrt{5}}{2}$. -/
theorem tendsto_mostFreqSelfAgg2DSeq_ratio (lam : LengthPartition 2) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) / ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ))
      Filter.atTop (nhds Real.goldenRatio) := by
  have hdiff :
      Filter.Tendsto
        (fun N : ℕ ↦
          ((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) -
            Real.goldenRatio * ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ))
        Filter.atTop (nhds 0) := by
    have hev :
        ∀ᶠ N : ℕ in Filter.atTop,
          ((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) -
            Real.goldenRatio * ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ) =
            Real.goldenConj ^ (N - 1) * (lam.parts 0 : ℝ) +
              Real.goldenConj ^ (N - 2) * (lam.parts 1 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      obtain ⟨h0, h1⟩ := mostFreqSelfAgg2DSeq_parts_eq_fib lam hN
      have h0r : ((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) =
          (Nat.fib N : ℝ) * (lam.parts 0 : ℝ) + (Nat.fib (N - 1) : ℝ) * (lam.parts 1 : ℝ) := by
        exact_mod_cast h0
      have h1r : ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ) =
          (Nat.fib (N - 1) : ℝ) * (lam.parts 0 : ℝ) +
            (Nat.fib (N - 2) : ℝ) * (lam.parts 1 : ℝ) := by
        exact_mod_cast h1
      have hf1 := Real.fib_succ_sub_goldenRatio_mul_fib (N - 1)
      have hf2 := Real.fib_succ_sub_goldenRatio_mul_fib (N - 2)
      have heq1 : N - 1 + 1 = N := by omega
      have heq2 : N - 2 + 1 = N - 1 := by omega
      rw [heq1] at hf1
      rw [heq2] at hf2
      rw [h0r, h1r]
      calc
        ((Nat.fib N : ℝ) * (lam.parts 0 : ℝ) + (Nat.fib (N - 1) : ℝ) * (lam.parts 1 : ℝ)) -
            Real.goldenRatio *
              ((Nat.fib (N - 1) : ℝ) * (lam.parts 0 : ℝ) +
                (Nat.fib (N - 2) : ℝ) * (lam.parts 1 : ℝ)) =
            ((Nat.fib N : ℝ) - Real.goldenRatio * (Nat.fib (N - 1) : ℝ)) * (lam.parts 0 : ℝ) +
              ((Nat.fib (N - 1) : ℝ) - Real.goldenRatio * (Nat.fib (N - 2) : ℝ)) *
                (lam.parts 1 : ℝ) := by ring
        _ = Real.goldenConj ^ (N - 1) * (lam.parts 0 : ℝ) +
              Real.goldenConj ^ (N - 2) * (lam.parts 1 : ℝ) := by rw [hf1, hf2]
    rw [Filter.tendsto_congr' hev]
    have ht1 : Filter.Tendsto (fun N : ℕ ↦ Real.goldenConj ^ (N - 1)) Filter.atTop (nhds 0) :=
      tendsto_goldenConj_pow_atTop.comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
    have ht2 : Filter.Tendsto (fun N : ℕ ↦ Real.goldenConj ^ (N - 2)) Filter.atTop (nhds 0) :=
      tendsto_goldenConj_pow_atTop.comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 2, fun n hn ↦ by omega⟩)
    simpa using (ht1.mul_const (lam.parts 0 : ℝ)).add (ht2.mul_const (lam.parts 1 : ℝ))
  have hdiv0 :
      Filter.Tendsto
        (fun N : ℕ ↦
          (((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) -
              Real.goldenRatio * ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ)) /
            ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ))
        Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      hdiff.mul (Filter.Tendsto.inv_tendsto_atTop (tendsto_mostFreqSelfAgg2DSeq_snd_atTop lam))
  have hrew :
      (fun N : ℕ ↦
        ((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) / ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ)) =
        fun N : ℕ ↦
          (((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) -
              Real.goldenRatio * ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ)) /
            ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ) + Real.goldenRatio := by
    ext N
    have hne : ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((mostFreqSelfAgg2DSeq lam N).parts 1).pos.ne'
    field_simp
    ring
  rw [hrew]
  simpa using hdiv0.add tendsto_const_nhds

/-- Proposition 7.1(2) (line 1109): the transition probabilities along the most
frequent two-dimensional self-aggregation sequence converge to
$\frac{1}{2} - \frac{1}{\varphi + 1}$. -/
theorem tendsto_mostFreqSelfAgg2DSeq_prob (lam : LengthPartition 2)
    (h : lam.parts 1 + 3 < lam.parts 0) (h₂ : 3 < lam.parts 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        partitionProb (mostFreqSelfAgg2DSeq lam N) (mostFreqSelfAgg2DSeq lam N)
          (mostFreqSelfAgg2DSeq lam (N + 1)))
      Filter.atTop (nhds (1 / 2 - 1 / (Real.goldenRatio + 1))) := by
  have hev :
      ∀ᶠ N : ℕ in Filter.atTop,
        partitionProb (mostFreqSelfAgg2DSeq lam N) (mostFreqSelfAgg2DSeq lam N)
          (mostFreqSelfAgg2DSeq lam (N + 1)) =
          (((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) /
              ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ) - 1 +
            ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ)⁻¹) /
          (2 * (((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) /
              ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ) + 1)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
    have hN : 1 ≤ N := by omega
    have hgap := (mostFreqSelfAgg2DSeq_step lam h h₂ hN).1
    have hba : (mostFreqSelfAgg2DSeq lam N).parts 1 < (mostFreqSelfAgg2DSeq lam N).parts 0 := by
      have h' : ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℕ) + 3 <
          ((mostFreqSelfAgg2DSeq lam N).parts 0 : ℕ) := by
        simpa only [← PNat.coe_lt_coe, PNat.add_coe, PNat.val_ofNat] using hgap
      rw [← PNat.coe_lt_coe]
      omega
    have hab2 : (mostFreqSelfAgg2DSeq lam N).parts 0 ≠
        2 * (mostFreqSelfAgg2DSeq lam N).parts 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨k, rfl⟩
      have hk : 1 ≤ k := by omega
      have hgapk := (mostFreqSelfAgg2DSeq_step lam h h₂ hk).1
      rw [mostFreqSelfAgg2DSeq_succ_of_pos lam hk, ne_eq, ← PNat.coe_inj]
      simp only [mkPart2_parts_zero, mkPart2_parts_one, PNat.add_coe, PNat.mul_coe,
        PNat.val_ofNat, ← PNat.coe_lt_coe] at hgapk ⊢
      omega
    have hlamN : mostFreqSelfAgg2DSeq lam N =
        mkPart2 ((mostFreqSelfAgg2DSeq lam N).parts 0)
          ((mostFreqSelfAgg2DSeq lam N).parts 1) hba.le := by
      ext i; fin_cases i <;> simp [mkPart2_parts_zero, mkPart2_parts_one]
    rw [mostFreqSelfAgg2DSeq_succ_of_pos lam hN]
    conv_lhs =>
      arg 1; rw [hlamN]
    conv_lhs =>
      arg 2; rw [hlamN]
    rw [partitionProb_two_self_add_head hba hab2]
    have ha : (0 : ℝ) < ((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) :=
      Nat.cast_pos.mpr ((mostFreqSelfAgg2DSeq lam N).parts 0).pos
    have hb : (0 : ℝ) < ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ) :=
      Nat.cast_pos.mpr ((mostFreqSelfAgg2DSeq lam N).parts 1).pos
    have hb_ne : ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ) ≠ 0 := hb.ne'
    have hab_ne : ((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) +
        ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ) ≠ 0 := by linarith
    field_simp
  rw [Filter.tendsto_congr' hev]
  have hratio := tendsto_mostFreqSelfAgg2DSeq_ratio lam
  have hinv := Filter.Tendsto.inv_tendsto_atTop (tendsto_mostFreqSelfAgg2DSeq_snd_atTop lam)
  have hnum : Filter.Tendsto
      (fun N : ℕ ↦
        ((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) / ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ) -
          1 + ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ)⁻¹)
      Filter.atTop (nhds (Real.goldenRatio - 1 + 0)) :=
    (hratio.sub tendsto_const_nhds).add hinv
  have hden : Filter.Tendsto
      (fun N : ℕ ↦
        2 * (((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) /
          ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ) + 1))
      Filter.atTop (nhds (2 * (Real.goldenRatio + 1))) :=
    tendsto_const_nhds.mul (hratio.add tendsto_const_nhds)
  have hden_ne : 2 * (Real.goldenRatio + 1) ≠ 0 := by
    have := Real.goldenRatio_pos; linarith
  have hlim : (Real.goldenRatio - 1 + 0) / (2 * (Real.goldenRatio + 1)) =
      1 / 2 - 1 / (Real.goldenRatio + 1) := by
    have hphi1 : Real.goldenRatio + 1 ≠ 0 := by have := Real.goldenRatio_pos; linarith
    field_simp
    ring
  rw [← hlim]
  exact hnum.div hden hden_ne

/-- Remark 7.1 (line 1115): for any sequence of partitions $\nu_N$ with
$\nu_N \ne \lambda^{(N + 1)}$ eventually, the transition probability
$P^{\nu_N}_{\lambda^{(N)}, \lambda^{(N)}}$ converges to $0$ as $N \to \infty$. -/
theorem tendsto_mostFreqSelfAgg2DSeq_prob_other (lam : LengthPartition 2)
    (h : lam.parts 1 + 3 < lam.parts 0) (h₂ : 3 < lam.parts 1)
    (nu : ℕ → LengthPartition 2)
    (hnu : ∀ᶠ N : ℕ in Filter.atTop, nu N ≠ mostFreqSelfAgg2DSeq lam (N + 1)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        partitionProb (mostFreqSelfAgg2DSeq lam N) (mostFreqSelfAgg2DSeq lam N) (nu N))
      Filter.atTop (nhds 0) := by
  have hlow : ∀ᶠ N : ℕ in Filter.atTop,
      (0 : ℝ) ≤
        partitionProb (mostFreqSelfAgg2DSeq lam N) (mostFreqSelfAgg2DSeq lam N) (nu N) :=
    Filter.Eventually.of_forall fun _ ↦ partitionProb_nonneg _ _ _
  have hhigh : ∀ᶠ N : ℕ in Filter.atTop,
      partitionProb (mostFreqSelfAgg2DSeq lam N) (mostFreqSelfAgg2DSeq lam N) (nu N) ≤
        2 / ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ) := by
    filter_upwards [hnu, Filter.eventually_ge_atTop 1] with N hne hN
    have hgap := (mostFreqSelfAgg2DSeq_step lam h h₂ hN).1
    have hba : (mostFreqSelfAgg2DSeq lam N).parts 1 < (mostFreqSelfAgg2DSeq lam N).parts 0 := by
      have h' : ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℕ) + 3 <
          ((mostFreqSelfAgg2DSeq lam N).parts 0 : ℕ) := by
        simpa only [← PNat.coe_lt_coe, PNat.add_coe, PNat.val_ofNat] using hgap
      rw [← PNat.coe_lt_coe]
      omega
    have hlamN : mostFreqSelfAgg2DSeq lam N =
        mkPart2 ((mostFreqSelfAgg2DSeq lam N).parts 0)
          ((mostFreqSelfAgg2DSeq lam N).parts 1) hba.le := by
      ext i; fin_cases i <;> simp [mkPart2_parts_zero, mkPart2_parts_one]
    have hne' : nu N ≠ mkPart2 ((mostFreqSelfAgg2DSeq lam N).parts 0 +
        (mostFreqSelfAgg2DSeq lam N).parts 1)
        ((mostFreqSelfAgg2DSeq lam N).parts 0) (by rw [← PNat.coe_le_coe]; simp) := by
      simpa [mostFreqSelfAgg2DSeq_succ_of_pos lam hN] using hne
    have hle1 : partitionProb (mostFreqSelfAgg2DSeq lam N) (mostFreqSelfAgg2DSeq lam N) (nu N) ≤
        2 / (((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) +
          ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ)) := by
      conv_lhs =>
        arg 1; rw [hlamN]
      conv_lhs =>
        arg 2; rw [hlamN]
      exact partitionProb_two_self_ne_add_head_le hba hne'
    have ha : (0 : ℝ) < ((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) :=
      Nat.cast_pos.mpr ((mostFreqSelfAgg2DSeq lam N).parts 0).pos
    have hb : (0 : ℝ) < ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ) :=
      Nat.cast_pos.mpr ((mostFreqSelfAgg2DSeq lam N).parts 1).pos
    exact hle1.trans (div_le_div_of_nonneg_left (by norm_num) hb (by linarith))
  have hupper : Filter.Tendsto (fun N : ℕ ↦ 2 / ((mostFreqSelfAgg2DSeq lam N).parts 1 : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (Filter.Tendsto.inv_tendsto_atTop
        (tendsto_mostFreqSelfAgg2DSeq_snd_atTop lam))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hlow hhigh

/-- Specialization of `tendsto_mostFreqSelfAgg2DSeq_prob_other` to a fixed length-$2$ partition
$\nu$. -/
theorem tendsto_mostFreqSelfAgg2DSeq_prob_other_const (lam : LengthPartition 2)
    (h : lam.parts 1 + 3 < lam.parts 0) (h₂ : 3 < lam.parts 1) (nu : LengthPartition 2) :
    Filter.Tendsto
      (fun N : ℕ ↦ partitionProb (mostFreqSelfAgg2DSeq lam N) (mostFreqSelfAgg2DSeq lam N) nu)
      Filter.atTop (nhds 0) := by
  refine tendsto_mostFreqSelfAgg2DSeq_prob_other lam h h₂ (fun _ ↦ nu) ?_
  filter_upwards [tendsto_mostFreqSelfAgg2DSeq_snd_atTop lam (Filter.eventually_gt_atTop
    (nu.parts 0 : ℝ)), Filter.eventually_ge_atTop 1] with N hgt hN heq
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hgt
  have h0 : (nu.parts 0 : ℝ) = ((mostFreqSelfAgg2DSeq lam (N + 1)).parts 0 : ℝ) := by rw [heq]
  rw [mostFreqSelfAgg2DSeq_succ_of_pos lam hN] at h0
  simp only [mkPart2_parts_zero, PNat.add_coe, Nat.cast_add] at h0
  have ha : (0 : ℝ) < ((mostFreqSelfAgg2DSeq lam N).parts 0 : ℝ) :=
    Nat.cast_pos.mpr ((mostFreqSelfAgg2DSeq lam N).parts 0).pos
  linarith

/-- Example 7.1 / Table 10 (lines 1117–1151): exact partitions $\lambda^{(N)}$
($N = 1, \dots, 9$) and exact transition probabilities $P^{\lambda^{(N)}}_{\lambda^{(N-1)},
\lambda^{(N-1)}}$ along the trajectory starting at $\lambda^{(0)} = [6, 4]$,
$\lambda^{(1)} = [10, 6]$. -/
theorem table_ten_trajectory_ten_six :
    let lam1 := mkPart2 10 6 (by decide)
    let p (a b : ℕ+) (h : b ≤ a := by decide) := mkPart2 a b h
    let s := mostFreqSelfAgg2DSeq lam1
    s 1 = p 10 6 ∧ s 2 = p 16 10 ∧ s 3 = p 26 16 ∧ s 4 = p 42 26 ∧
      s 5 = p 68 42 ∧ s 6 = p 110 68 ∧ s 7 = p 178 110 ∧ s 8 = p 288 178 ∧ s 9 = p 466 288 ∧
      partitionProb (p 6 4) (p 6 4) (s 1) = 6 / 40 ∧
      partitionProb (s 1) (s 1) (s 2) = 10 / 64 ∧
      partitionProb (s 2) (s 2) (s 3) = 14 / 104 ∧
      partitionProb (s 3) (s 3) (s 4) = 22 / 168 ∧
      partitionProb (s 4) (s 4) (s 5) = 34 / 272 ∧
      partitionProb (s 5) (s 5) (s 6) = 54 / 440 ∧
      partitionProb (s 6) (s 6) (s 7) = 86 / 712 ∧
      partitionProb (s 7) (s 7) (s 8) = 138 / 1152 ∧
      partitionProb (s 8) (s 8) (s 9) = 222 / 1864 := by
  intro lam1 p s
  have hs1 : s 1 = p 10 6 := rfl
  have hstep : ∀ (N : ℕ) (a b : ℕ+) (hN : 1 ≤ N) (hab : b ≤ a) (hab' : a ≤ a + b),
      s N = p a b hab → s (N + 1) = p (a + b) a hab' := by
    intro N a b hN hab hab' hprev
    dsimp [s, p] at hprev ⊢
    rw [mostFreqSelfAgg2DSeq_succ_of_pos lam1 hN]
    ext i
    fin_cases i <;> simp [hprev, mkPart2_parts_zero, mkPart2_parts_one]
  have hs2 : s 2 = p 16 10 := hstep 1 10 6 (by decide) (by decide) (by decide) hs1
  have hs3 : s 3 = p 26 16 := hstep 2 16 10 (by decide) (by decide) (by decide) hs2
  have hs4 : s 4 = p 42 26 := hstep 3 26 16 (by decide) (by decide) (by decide) hs3
  have hs5 : s 5 = p 68 42 := hstep 4 42 26 (by decide) (by decide) (by decide) hs4
  have hs6 : s 6 = p 110 68 := hstep 5 68 42 (by decide) (by decide) (by decide) hs5
  have hs7 : s 7 = p 178 110 := hstep 6 110 68 (by decide) (by decide) (by decide) hs6
  have hs8 : s 8 = p 288 178 := hstep 7 178 110 (by decide) (by decide) (by decide) hs7
  have hs9 : s 9 = p 466 288 := hstep 8 288 178 (by decide) (by decide) (by decide) hs8
  clear hstep
  have hprob : ∀ (a b c : ℕ+) (hab : b < a) (hab2 : (a : ℕ) ≠ 2 * (b : ℕ))
      (hca : a ≤ c) (hc : a + b = c) (r : ℝ),
      ((a : ℝ) - (b : ℝ) + 1) / (2 * ((a : ℝ) + (b : ℝ))) = r →
        partitionProb (mkPart2 a b hab.le) (mkPart2 a b hab.le) (mkPart2 c a hca) = r := by
    intro a b c hab hab2 hca hc r hr
    have hab2' : a ≠ 2 * b := fun h ↦
      hab2 (by
        simpa only [PNat.mul_coe, PNat.val_ofNat] using
          congr_arg (fun p : ℕ+ ↦ (p : ℕ)) h)
    have h1 := partitionProb_two_self_add_head hab hab2'
    simp only [hc] at h1
    exact h1.trans hr
  refine ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1]; dsimp [p]
    exact hprob 6 4 10 (by decide) (by decide) (by decide) rfl (6 / 40)
      (by simp only [PNat.val_ofNat, Nat.cast_ofNat]; norm_num)
  · rw [hs1, hs2]; dsimp [p]
    exact hprob 10 6 16 (by decide) (by decide) (by decide) rfl (10 / 64)
      (by simp only [PNat.val_ofNat, Nat.cast_ofNat]; norm_num)
  · rw [hs2, hs3]; dsimp [p]
    exact hprob 16 10 26 (by decide) (by decide) (by decide) rfl (14 / 104)
      (by simp only [PNat.val_ofNat, Nat.cast_ofNat]; norm_num)
  · rw [hs3, hs4]; dsimp [p]
    exact hprob 26 16 42 (by decide) (by decide) (by decide) rfl (22 / 168)
      (by simp only [PNat.val_ofNat, Nat.cast_ofNat]; norm_num)
  · rw [hs4, hs5]; dsimp [p]
    exact hprob 42 26 68 (by decide) (by decide) (by decide) rfl (34 / 272)
      (by simp only [PNat.val_ofNat, Nat.cast_ofNat]; norm_num)
  · rw [hs5, hs6]; dsimp [p]
    exact hprob 68 42 110 (by decide) (by decide) (by decide) rfl (54 / 440)
      (by simp only [PNat.val_ofNat, Nat.cast_ofNat]; norm_num)
  · rw [hs6, hs7]; dsimp [p]
    exact hprob 110 68 178 (by decide) (by decide) (by decide) rfl (86 / 712)
      (by simp only [PNat.val_ofNat, Nat.cast_ofNat]; norm_num)
  · rw [hs7, hs8]; dsimp [p]
    exact hprob 178 110 288 (by decide) (by decide) (by decide) rfl (138 / 1152)
      (by simp only [PNat.val_ofNat, Nat.cast_ofNat]; norm_num)
  · rw [hs8, hs9]; dsimp [p]
    exact hprob 288 178 466 (by decide) (by decide) (by decide) rfl (222 / 1864)
      (by simp only [PNat.val_ofNat, Nat.cast_ofNat]; norm_num)

end TwoDimSelfAgg

/-! ### Three-dimensional self-aggregations and cube tie multiplicities (Section 7.3) -/

section ThreeDimSelfAgg

/-- The three-dimensional cubic partition $[a, a, a]$. -/
def cube3 (a : ℕ+) : LengthPartition 3 :=
  mkPart3 a a a le_rfl le_rfl

@[simp, grind =]
theorem cube3_parts (a : ℕ+) : (cube3 a).parts = fun _ ↦ a := by
  ext i; fin_cases i <;> simp [cube3, mkPart3_parts_zero, mkPart3_parts_one, mkPart3_parts_two]

/-- Total number of attachments in $[a, a, a] + [a, a, a]$ is $24 a^2 + 2$. -/
theorem partitionTotalAttachments_cube3_self (a : ℕ+) :
    partitionTotalAttachments (cube3 a) (cube3 a) = 24 * (a : ℕ) ^ 2 + 2 := by
  have horb : partitionOrbit (cube3 a) = {fun _ ↦ a} := by
    have heq : cube3 a = ⟨fun _ ↦ a, fun _ _ _ ↦ le_rfl⟩ := by ext i; simp
    rw [heq, partitionOrbit_const]
  rw [partitionTotalAttachments_def, horb, Finset.sum_singleton, cube3_parts,
    totalAttachments_three]
  ring

/-- For every cubic partition $[a, a, a]$ with $3 \le a$, every strictly decreasing partition
$\nu = [2a, z_2, z_3]$ with $a < z_3 < z_2 < 2a$ is a highest probability weight result of
$[a, a, a] + [a, a, a]$ with probability $\frac{24}{12 a^2 + 1}$. -/
theorem isHighestWeightResult_cube3_self {a z₂ z₃ : ℕ+}
    (hz₃ : a < z₃) (hz₂₃ : z₃ < z₂) (hz₂ : z₂ < 2 * a) :
    let lam := cube3 a
    let nu := mkPart3 (2 * a) z₂ z₃ hz₂.le hz₂₃.le
    IsHighestWeightResult lam lam nu ∧
      partitionProb lam lam nu = 24 / (12 * (a : ℝ) ^ 2 + 1) := by
  intro lam nu
  have h2a : (2 : ℕ+) * a = a + a := by
    rw [← PNat.coe_inj]
    simp; omega
  have horb_lam : partitionOrbit lam = {fun _ ↦ a} := by
    have heq : lam = ⟨fun _ ↦ a, fun _ _ _ ↦ le_rfl⟩ := by ext i; simp [lam]
    rw [heq, partitionOrbit_const]
  have hcnt_le8 : ∀ z : Fin 3 → ℕ+, attachmentCount (fun _ ↦ a) (fun _ ↦ a) z ≤ 8 := by
    intro z
    rw [attachmentCount_eq_prod_coord]
    split_ifs with hex
    · by_cases hb : ∀ i, a ≤ z i ∧ z i ≤ 2 * a
      · rw [Fin.prod_univ_three]
        have hle2 : ∀ i, coordAttachmentCount a a (z i) ≤ 2 := by
          intro i
          have hbi : max a a ≤ z i ∧ z i ≤ a + a := by
            simpa [h2a] using hb i
          rw [coordAttachmentCount_of_bounds_local hbi]
          split_ifs <;> simp
        have h0 := hle2 0; have h1 := hle2 1; have h2 := hle2 2
        calc
          coordAttachmentCount a a (z 0) * coordAttachmentCount a a (z 1) *
              coordAttachmentCount a a (z 2)
              ≤ 2 * 2 * 2 := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
          _ = 8 := by norm_num
      · obtain ⟨i₀, hi₀⟩ := not_forall.mp hb
        have hi₀' : ¬(max a a ≤ z i₀ ∧ z i₀ ≤ a + a) := by
          simpa [h2a] using hi₀
        have hi₀_cnt : coordAttachmentCount a a (z i₀) = 0 :=
          coordAttachmentCount_of_not_bounds_local hi₀'
        simp only [Fin.prod_univ_three]
        fin_cases i₀ <;> simp_all
    · exact Nat.zero_le 8
  have hcnt_eq8 : ∀ z ∈ partitionOrbit nu, attachmentCount (fun _ ↦ a) (fun _ ↦ a) z = 8 := by
    intro z hz
    obtain ⟨σ, rfl⟩ := (boxToLengthPartition_eq_iff z nu).mp (mem_partitionOrbit_iff.mp hz)
    have hcond : (∀ i, a ≤ (nu.parts ∘ σ) i ∧ (nu.parts ∘ σ) i ≤ 2 * a) ∧
        (∃ j, (nu.parts ∘ σ) j = a + a) ∧ (∀ i, a < (nu.parts ∘ σ) i) := by
      refine ⟨fun i ↦ ?_, ⟨σ.symm 0, by simp [Function.comp_apply, nu, h2a]⟩, fun i ↦ ?_⟩
      · simp only [Function.comp_apply]
        generalize hk : σ i = k
        fin_cases k <;>
          simp [nu, mkPart3_parts_zero, mkPart3_parts_one, mkPart3_parts_two,
            hz₃.le, (hz₃.trans hz₂₃).le, (hz₂₃.trans hz₂).le,
            (hz₃.trans (hz₂₃.trans hz₂)).le, hz₂.le]
      · simp only [Function.comp_apply]
        generalize hk : σ i = k
        fin_cases k <;>
          simp [nu, mkPart3_parts_zero, mkPart3_parts_one, mkPart3_parts_two,
            hz₃, hz₃.trans hz₂₃, hz₃.trans (hz₂₃.trans hz₂)]
    rw [attachmentCount_eq_prod_coord]
    split_ifs
    swap
    · exact False.elim (‹¬ ∃ j, (nu.parts ∘ σ) j = a + a› hcond.2.1)
    rw [Fin.prod_univ_three]
    have h0 : coordAttachmentCount a a ((nu.parts ∘ σ) 0) = 2 := by
      have hb0 : max a a ≤ (nu.parts ∘ σ) 0 ∧ (nu.parts ∘ σ) 0 ≤ a + a := by
        simpa [h2a] using hcond.1 0
      rw [coordAttachmentCount_of_bounds_local hb0]
      split_ifs with heq
      · exact False.elim ((hcond.2.2 0).ne' (heq.trans (max_self a)))
      · rfl
    have h1 : coordAttachmentCount a a ((nu.parts ∘ σ) 1) = 2 := by
      have hb1 : max a a ≤ (nu.parts ∘ σ) 1 ∧ (nu.parts ∘ σ) 1 ≤ a + a := by
        simpa [h2a] using hcond.1 1
      rw [coordAttachmentCount_of_bounds_local hb1]
      split_ifs with heq
      · exact False.elim ((hcond.2.2 1).ne' (heq.trans (max_self a)))
      · rfl
    have h2 : coordAttachmentCount a a ((nu.parts ∘ σ) 2) = 2 := by
      have hb2 : max a a ≤ (nu.parts ∘ σ) 2 ∧ (nu.parts ∘ σ) 2 ≤ a + a := by
        simpa [h2a] using hcond.1 2
      rw [coordAttachmentCount_of_bounds_local hb2]
      split_ifs with heq
      · exact False.elim ((hcond.2.2 2).ne' (heq.trans (max_self a)))
      · rfl
    rw [h0, h1, h2]
    norm_num
  have hcard_nu : (partitionOrbit nu).card = 6 := by
    have hinj_parts : Function.Injective nu.parts := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp only [nu, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          mkPart3_parts_zero, mkPart3_parts_one, mkPart3_parts_two] at hij
      all_goals try rfl
      · exact False.elim (hz₂.ne' hij)
      · exact False.elim ((hz₂₃.trans hz₂).ne' hij)
      · exact False.elim (hz₂.ne hij)
      · exact False.elim (hz₂₃.ne' hij)
      · exact False.elim ((hz₂₃.trans hz₂).ne hij)
      · exact False.elim (hz₂₃.ne hij)
    have hinj : Function.Injective (fun σ : Equiv.Perm (Fin 3) ↦ nu.parts ∘ σ) := by
      intro σ₁ σ₂ h
      exact Equiv.ext fun i ↦ hinj_parts (congr_fun h i)
    rw [partitionOrbit_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    decide
  have hprob_nu : partitionProb lam lam nu = 24 / (12 * (a : ℝ) ^ 2 + 1) := by
    rw [partitionProb_def, partitionAttachmentCount_def, horb_lam, Finset.sum_singleton,
      cube3_parts, partitionTotalAttachments_cube3_self]
    rw [Finset.sum_congr rfl hcnt_eq8, Finset.sum_const, hcard_nu, smul_eq_mul]
    push_cast
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr a.pos
    have hd1 : 24 * (a : ℝ) ^ 2 + 2 ≠ 0 := by positivity
    have hd2 : 12 * (a : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    rw [div_eq_div_iff hd1 hd2]
    ring
  have hpos_nu : 0 < partitionProb lam lam nu := by
    rw [hprob_nu]
    positivity
  refine ⟨(isHighestWeightResult_def lam lam nu).mpr
    ⟨(partitionProb_ne_zero_iff lam lam nu).mp hpos_nu.ne', fun rho ↦ ?_⟩, hprob_nu⟩
  rw [hprob_nu, partitionProb_def, partitionAttachmentCount_def, horb_lam, Finset.sum_singleton,
    cube3_parts, partitionTotalAttachments_cube3_self]
  have hcard_rho : (partitionOrbit rho).card ≤ 6 := by
    rw [partitionOrbit_def]
    exact Finset.card_image_le.trans
      (by simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide)
  have hsum_le : ∑ z ∈ partitionOrbit rho, attachmentCount (fun _ ↦ a) (fun _ ↦ a) z ≤ 48 := by
    calc
      ∑ z ∈ partitionOrbit rho, attachmentCount (fun _ ↦ a) (fun _ ↦ a) z ≤
          ∑ _z ∈ partitionOrbit rho, 8 := Finset.sum_le_sum fun z _ ↦ hcnt_le8 z
      _ = (partitionOrbit rho).card * 8 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 6 * 8 := Nat.mul_le_mul_right 8 hcard_rho
  have hsum_r : ((∑ z ∈ partitionOrbit rho, attachmentCount (fun _ ↦ a) (fun _ ↦ a) z : ℕ) : ℝ) ≤
      48 := Nat.cast_le.mpr hsum_le
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr a.pos
  have hd1 : 0 < 24 * (a : ℝ) ^ 2 + 2 := by positivity
  have hd2 : 24 * (a : ℝ) ^ 2 + 2 ≠ 0 := hd1.ne'
  have hd3 : 12 * (a : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  calc
    ((∑ z ∈ partitionOrbit rho, attachmentCount (fun _ ↦ a) (fun _ ↦ a) z : ℕ) : ℝ) /
        ((24 * (a : ℕ) ^ 2 + 2 : ℕ) : ℝ)
        = ((∑ z ∈ partitionOrbit rho, attachmentCount (fun _ ↦ a) (fun _ ↦ a) z : ℕ) : ℝ) /
            (24 * (a : ℝ) ^ 2 + 2) := by push_cast; rfl
    _ ≤ 48 / (24 * (a : ℝ) ^ 2 + 2) := div_le_div_of_nonneg_right hsum_r hd1.le
    _ = 24 / (12 * (a : ℝ) ^ 2 + 1) := by rw [div_eq_div_iff hd2 hd3]; ring

/-- Number of strictly decreasing highest-weight results $[2a, z_2, z_3]$ ($a < z_3 < z_2 < 2a$)
arising in the self-aggregation of a cubic partition $[a, a, a]$ equals $\binom{a - 1}{2}$, which
evaluates to $171$ for $[20, 20, 20]$ (Figure 11) and $465$ for $[32, 32, 32]$ (Figure 13). -/
theorem card_strictAnti_cube3_highestWeight (a : ℕ+) :
    ((Finset.Ioo a (2 * a)).powersetCard 2).card = Nat.choose ((a : ℕ) - 1) 2 := by
  rw [Finset.card_powersetCard]
  congr 1
  have hinj : Function.Injective (fun n : ℕ+ ↦ (n : ℕ)) := PNat.coe_injective
  have himg : (Finset.Ioo a (2 * a)).image (fun n : ℕ+ ↦ (n : ℕ)) =
      Finset.Ioo (a : ℕ) (2 * (a : ℕ)) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
      rw [← PNat.coe_lt_coe] at hn1 hn2
      rw [PNat.mul_coe, PNat.val_ofNat] at hn2
      exact ⟨hn1, hn2⟩
    · rintro ⟨hm1, hm2⟩
      have hm_pos : 0 < m := (a.pos).trans hm1
      refine ⟨⟨m, hm_pos⟩, ⟨hm1, ?_⟩, rfl⟩
      exact (PNat.coe_lt_coe (⟨m, hm_pos⟩ : ℕ+) (2 * a)).mp
        (by simpa [PNat.mul_coe, PNat.val_ofNat] using hm2)
  rw [← Finset.card_image_of_injective _ hinj, himg, Nat.card_Ioo]
  omega

/-- Figure 11 cube tie count: for $[20, 20, 20]$, there are $\binom{19}{2} = 171$ strictly
decreasing highest-weight results $[40, z_2, z_3]$ ($20 < z_3 < z_2 < 40$). -/
theorem card_strictAnti_cube3_twenty :
    ((Finset.Ioo (20 : ℕ+) (2 * 20)).powersetCard 2).card = 171 := by
  rw [card_strictAnti_cube3_highestWeight]
  decide

/-- Figure 13 cube tie count: for $[32, 32, 32]$, there are $\binom{31}{2} = 465$ strictly
decreasing highest-weight results $[64, z_2, z_3]$ ($32 < z_3 < z_2 < 64$). -/
theorem card_strictAnti_cube3_thirty_two :
    ((Finset.Ioo (32 : ℕ+) (2 * 32)).powersetCard 2).card = 465 := by
  rw [card_strictAnti_cube3_highestWeight]
  decide

private lemma cube3_attachmentCount_le_eight (a : ℕ+) (z : Fin 3 → ℕ+) :
    attachmentCount (fun _ ↦ a) (fun _ ↦ a) z ≤ 8 := by
  have h2a : (2 : ℕ+) * a = a + a := by rw [← PNat.coe_inj]; simp; omega
  rw [attachmentCount_eq_prod_coord]
  split_ifs with hex
  · by_cases hb : ∀ i, a ≤ z i ∧ z i ≤ 2 * a
    · rw [Fin.prod_univ_three]
      have hle2 : ∀ i, coordAttachmentCount a a (z i) ≤ 2 := by
        intro i
        have hbi : max a a ≤ z i ∧ z i ≤ a + a := by simpa [h2a] using hb i
        rw [coordAttachmentCount_of_bounds_local hbi]
        split_ifs <;> simp
      exact Nat.mul_le_mul (Nat.mul_le_mul (hle2 0) (hle2 1)) (hle2 2)
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp hb
      have hi₀' : ¬(max a a ≤ z i₀ ∧ z i₀ ≤ a + a) := by simpa [h2a] using hi₀
      have hi₀_cnt : coordAttachmentCount a a (z i₀) = 0 :=
        coordAttachmentCount_of_not_bounds_local hi₀'
      simp only [Fin.prod_univ_three]
      fin_cases i₀ <;> simp_all
  · exact Nat.zero_le 8

/-- Exact characterization of all highest probability weight results of $[a, a, a] + [a, a, a]$
when $3 \le a$: a partition $\nu$ is a highest-weight result if and only if $\nu = [2a, z_2, z_3]$
with $a < z_3 < z_2 < 2a$. -/
theorem isHighestWeightResult_cube3_self_iff {a : ℕ+} (ha : 3 ≤ (a : ℕ))
    (nu : LengthPartition 3) :
    IsHighestWeightResult (cube3 a) (cube3 a) nu ↔
      nu.parts 0 = 2 * a ∧ a < nu.parts 2 ∧ nu.parts 2 < nu.parts 1 ∧ nu.parts 1 < 2 * a := by
  constructor
  · intro hnu
    have h2a : (2 : ℕ+) * a = a + a := by rw [← PNat.coe_inj]; simp; omega
    have hz₃ : a < a + 1 := by rw [← PNat.coe_lt_coe, PNat.add_coe]; simp
    have hz₂₃ : a + 1 < a + 2 := by rw [← PNat.coe_lt_coe, PNat.add_coe, PNat.add_coe]; simp
    have hz₂ : a + 2 < 2 * a := by
      rw [← PNat.coe_lt_coe, PNat.add_coe, PNat.mul_coe]; simp; omega
    obtain ⟨_, hprob0⟩ := isHighestWeightResult_cube3_self hz₃ hz₂₃ hz₂
    have hle := ((isHighestWeightResult_def _ _ _).mp hnu).2
      (mkPart3 (2 * a) (a + 2) (a + 1) hz₂.le hz₂₃.le)
    rw [hprob0] at hle
    have horb_lam : partitionOrbit (cube3 a) = {fun _ ↦ a} := by
      have heq : cube3 a = ⟨fun _ ↦ a, fun _ _ _ ↦ le_rfl⟩ := by ext i; simp
      rw [heq, partitionOrbit_const]
    rw [partitionProb_def, partitionAttachmentCount_def, horb_lam, Finset.sum_singleton,
      cube3_parts, partitionTotalAttachments_cube3_self] at hle
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr a.pos
    have hd1 : (0 : ℝ) < 24 * (a : ℝ) ^ 2 + 2 := by positivity
    have h48_real : (48 : ℝ) ≤
        ((∑ z ∈ partitionOrbit nu, attachmentCount (fun _ ↦ a) (fun _ ↦ a) z : ℕ) : ℝ) := by
      have hdiv : 48 / (24 * (a : ℝ) ^ 2 + 2) = 24 / (12 * (a : ℝ) ^ 2 + 1) := by
        have h1 : 24 * (a : ℝ) ^ 2 + 2 ≠ 0 := hd1.ne'
        have h2 : 12 * (a : ℝ) ^ 2 + 1 ≠ 0 := by positivity
        rw [div_eq_div_iff h1 h2]; ring
      rw [← hdiv] at hle
      have hle' : 48 / (24 * (a : ℝ) ^ 2 + 2) ≤
          ((∑ z ∈ partitionOrbit nu, attachmentCount (fun _ ↦ a) (fun _ ↦ a) z : ℕ) : ℝ) /
            (24 * (a : ℝ) ^ 2 + 2) := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hle
      exact (div_le_div_iff_of_pos_right hd1).mp hle'
    have h48 : 48 ≤ ∑ z ∈ partitionOrbit nu, attachmentCount (fun _ ↦ a) (fun _ ↦ a) z := by
      exact_mod_cast h48_real
    have hcard_le : (partitionOrbit nu).card ≤ 6 := by
      rw [partitionOrbit_def]
      exact Finset.card_image_le.trans
        (by simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide)
    have hsum_le : ∑ z ∈ partitionOrbit nu, attachmentCount (fun _ ↦ a) (fun _ ↦ a) z ≤
        (partitionOrbit nu).card * 8 := by
      calc
        ∑ z ∈ partitionOrbit nu, attachmentCount (fun _ ↦ a) (fun _ ↦ a) z ≤
            ∑ _z ∈ partitionOrbit nu, 8 :=
          Finset.sum_le_sum fun z _ ↦ cube3_attachmentCount_le_eight a z
        _ = (partitionOrbit nu).card * 8 := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_eq : (partitionOrbit nu).card = 6 := by omega
    have hinj_perm : Function.Injective (fun σ : Equiv.Perm (Fin 3) ↦ nu.parts ∘ σ) := by
      rw [← Set.injOn_univ, ← Finset.coe_univ]
      apply Finset.injOn_of_card_image_eq
      rw [← partitionOrbit_def, hcard_eq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      decide
    have hinj_parts : Function.Injective nu.parts := by
      intro i j hij
      by_contra hne
      have hcomp : nu.parts ∘ Equiv.swap i j = nu.parts ∘ (1 : Equiv.Perm (Fin 3)) := by
        ext k
        simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hij]
          · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
      have hswap := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ i) (hinj_perm hcomp)
      simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at hswap
      exact hne hswap.symm
    have hparts_lt21 : nu.parts 2 < nu.parts 1 :=
      lt_of_le_of_ne (nu.antitone (by decide)) (fun h ↦ absurd (hinj_parts h) (by decide))
    have hparts_lt10 : nu.parts 1 < nu.parts 0 :=
      lt_of_le_of_ne (nu.antitone (by decide)) (fun h ↦ absurd (hinj_parts h) (by decide))
    have hcnt_parts : attachmentCount (fun _ ↦ a) (fun _ ↦ a) nu.parts = 8 := by
      have hmem : nu.parts ∈ partitionOrbit nu := parts_mem_partitionOrbit nu
      have hsplit := Finset.add_sum_erase (partitionOrbit nu)
        (fun z ↦ attachmentCount (fun _ ↦ a) (fun _ ↦ a) z) hmem
      have hrest : ∑ z ∈ (partitionOrbit nu).erase nu.parts,
          attachmentCount (fun _ ↦ a) (fun _ ↦ a) z ≤ 40 := by
        calc
          ∑ z ∈ (partitionOrbit nu).erase nu.parts,
              attachmentCount (fun _ ↦ a) (fun _ ↦ a) z ≤
              ∑ _z ∈ (partitionOrbit nu).erase nu.parts, 8 :=
            Finset.sum_le_sum fun z _ ↦ cube3_attachmentCount_le_eight a z
          _ = 5 * 8 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hmem, hcard_eq]
      have hle8 := cube3_attachmentCount_le_eight a nu.parts
      omega
    rw [attachmentCount_eq_prod_coord] at hcnt_parts
    have hex : ∃ j, nu.parts j = a + a := by by_contra hnex; simp [hnex] at hcnt_parts
    simp only [hex, ↓reduceIte, Fin.prod_univ_three] at hcnt_parts
    have hcoord_gt : ∀ i : Fin 3, a < nu.parts i ∧ nu.parts i ≤ 2 * a := by
      intro i
      by_cases hb : max a a ≤ nu.parts i ∧ nu.parts i ≤ a + a
      · have heq := coordAttachmentCount_of_bounds_local hb
        by_cases hmax : nu.parts i = max a a
        · simp only [hmax, ↓reduceIte, Int.sub_self, Int.natAbs_zero, zero_add] at heq
          rw [← hmax] at heq
          have hle2 : ∀ k, coordAttachmentCount a a (nu.parts k) ≤ 2 := fun k ↦ by
            by_cases hbk : max a a ≤ nu.parts k ∧ nu.parts k ≤ a + a
            · rw [coordAttachmentCount_of_bounds_local hbk]; split_ifs <;> simp
            · rw [coordAttachmentCount_of_not_bounds_local hbk]; simp
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at heq
          · rw [heq] at hcnt_parts
            have := Nat.mul_le_mul (Nat.mul_le_mul_left 1 (hle2 1)) (hle2 2); omega
          · rw [heq] at hcnt_parts
            have := Nat.mul_le_mul (Nat.mul_le_mul_right 1 (hle2 0)) (hle2 2); omega
          · rw [heq] at hcnt_parts
            have := Nat.mul_le_mul (Nat.mul_le_mul (hle2 0) (hle2 1)) (le_refl 1); omega
        · rw [max_self] at hb hmax
          exact ⟨lt_of_le_of_ne hb.1 (Ne.symm hmax), by simpa [h2a] using hb.2⟩
      · have h0 := coordAttachmentCount_of_not_bounds_local hb
        fin_cases i <;> simp_all
    obtain ⟨j, hj⟩ := hex
    have hj_le : nu.parts j ≤ nu.parts 0 := nu.antitone (Fin.zero_le j)
    have h0_le : nu.parts 0 ≤ 2 * a := (hcoord_gt 0).2
    have h0_eq : nu.parts 0 = 2 * a := le_antisymm h0_le (by simpa [h2a, hj] using hj_le)
    refine ⟨h0_eq, (hcoord_gt 2).1, hparts_lt21, h0_eq ▸ hparts_lt10⟩
  · rintro ⟨h0, h2, h21, h1⟩
    have hnu_eq : nu = mkPart3 (2 * a) (nu.parts 1) (nu.parts 2) h1.le h21.le := by
      ext i; fin_cases i <;> simp [h0]
    rw [hnu_eq]
    exact (isHighestWeightResult_cube3_self h2 h21 h1).1

private lemma finset_card_two_min_lt_max {s : Finset ℕ+} (hs : s.card = 2)
    (hne : s.Nonempty := Finset.card_pos.mp (by omega)) : s.min' hne < s.max' hne := by
  refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ hne)) fun heq ↦ ?_
  have hsub1 : s ⊆ {s.min' hne} := fun x hx ↦ Finset.mem_singleton.mpr
    (le_antisymm ((Finset.le_max' _ x hx).trans heq.symm.le) (Finset.min'_le _ x hx))
  have := Finset.card_le_card hsub1
  simp [hs] at this

/-- Explicit bijection between the highest probability weight results of $[a, a, a] + [a, a, a]$
(for $3 \le a$) and the $2$-element subsets of $\{a + 1, \dots, 2a - 1\}$. -/
def cube3HighestWeightEquiv {a : ℕ+} (ha : 3 ≤ (a : ℕ)) :
    {nu : LengthPartition 3 // IsHighestWeightResult (cube3 a) (cube3 a) nu} ≃
      ↥((Finset.Ioo a (2 * a)).powersetCard 2) where
  toFun nu :=
    ⟨{nu.1.parts 1, nu.1.parts 2}, by
      have h := (isHighestWeightResult_cube3_self_iff ha nu.1).mp nu.2
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair h.2.2.1.ne'⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_Ioo.mpr ⟨h.2.1.trans h.2.2.1, h.2.2.2⟩
      · exact Finset.mem_Ioo.mpr ⟨h.2.1, h.2.2.1.trans h.2.2.2⟩⟩
  invFun s :=
    have hs := Finset.mem_powersetCard.mp s.2
    have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    have hlt : s.1.min' hne < s.1.max' hne := finset_card_two_min_lt_max hs.2 hne
    have hmin_gt : a < s.1.min' hne := (Finset.mem_Ioo.mp (hs.1 (Finset.min'_mem _ hne))).1
    have hmax_lt : s.1.max' hne < 2 * a := (Finset.mem_Ioo.mp (hs.1 (Finset.max'_mem _ hne))).2
    ⟨mkPart3 (2 * a) (s.1.max' hne) (s.1.min' hne) hmax_lt.le hlt.le,
      (isHighestWeightResult_cube3_self hmin_gt hlt hmax_lt).1⟩
  left_inv nu := by
    apply Subtype.ext; ext i
    have h := (isHighestWeightResult_cube3_self_iff ha nu.1).mp nu.2
    have hne : ({nu.1.parts 1, nu.1.parts 2} : Finset ℕ+).Nonempty := by simp
    have hmin : ({nu.1.parts 1, nu.1.parts 2} : Finset ℕ+).min' hne = nu.1.parts 2 :=
      le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact h.2.2.1.le
        · rw [Finset.mem_singleton.mp hy])
    have hmax : ({nu.1.parts 1, nu.1.parts 2} : Finset ℕ+).max' hne = nu.1.parts 1 :=
      le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact le_rfl
        · rw [Finset.mem_singleton.mp hy]; exact h.2.2.1.le) (Finset.le_max' _ _ (by simp))
    dsimp only; fin_cases i
    · simp only [Fin.zero_eta, mkPart3_parts_zero]; exact h.1.symm
    · simp only [Fin.mk_one, mkPart3_parts_one]; exact hmax
    · simp only [Fin.reduceFinMk, mkPart3_parts_two]; exact hmin
  right_inv s := by
    apply Subtype.ext
    have hcard : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
    have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    have hlt := finset_card_two_min_lt_max hcard hne
    dsimp only; simp only [mkPart3_parts_one, mkPart3_parts_two]
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.max'_mem _ hne
      · exact Finset.min'_mem _ hne
    · rw [Finset.card_pair hlt.ne', hcard]

/-- Exact number of highest probability weight results of $[a, a, a] + [a, a, a]$ for $3 \le a$:
$|\{\nu \mid \mathrm{IsHighestWeightResult}([a, a, a], [a, a, a], \nu)\}| = \binom{a - 1}{2}$. -/
theorem ncard_isHighestWeightResult_cube3_self {a : ℕ+} (ha : 3 ≤ (a : ℕ)) :
    ({nu : LengthPartition 3 | IsHighestWeightResult (cube3 a) (cube3 a) nu}).ncard =
      Nat.choose ((a : ℕ) - 1) 2 := by
  have heq : ({nu : LengthPartition 3 | IsHighestWeightResult (cube3 a) (cube3 a) nu}).ncard =
      ((Finset.Ioo a (2 * a)).powersetCard 2).card := by
    rw [Set.ncard_def, ← Set.ncard_coe_finset ((Finset.Ioo a (2 * a)).powersetCard 2),
      Set.ncard_def]
    exact Nat.card_congr (cube3HighestWeightEquiv ha)
  rw [heq, card_strictAnti_cube3_highestWeight]

/-- Figure 11 cube tie count: $[20, 20, 20] + [20, 20, 20]$ has exactly $\binom{19}{2} = 171$
highest probability weight results. -/
theorem ncard_isHighestWeightResult_cube3_twenty :
    ({nu : LengthPartition 3 | IsHighestWeightResult (cube3 20) (cube3 20) nu}).ncard = 171 := by
  rw [ncard_isHighestWeightResult_cube3_self (by decide)]
  decide

/-- Figure 13 cube tie count: $[32, 32, 32] + [32, 32, 32]$ has exactly $\binom{31}{2} = 465$
highest probability weight results. -/
theorem ncard_isHighestWeightResult_cube3_thirty_two :
    ({nu : LengthPartition 3 | IsHighestWeightResult (cube3 32) (cube3 32) nu}).ncard = 465 := by
  rw [ncard_isHighestWeightResult_cube3_self (by decide)]
  decide

end ThreeDimSelfAgg

end Papers.arxiv_2312_03168

end
