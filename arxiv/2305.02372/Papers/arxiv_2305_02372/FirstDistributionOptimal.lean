module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gomez, Haily Martinez, Mrinal K.
   Roychowdhury, Alexis Salazar, Daniel J. Vallez, "Quantization for a set of discrete
   distributions on the set of natural numbers", arXiv:2305.02372,
   https://arxiv.org/abs/2305.02372. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02372.DyadicTailClassification
public import Papers.arxiv_2305_02372.FirstDistribution

/-!
# Optimal `n`-Means Classification for the First Distribution (`arXiv:2305.02372`)

Determines the unique optimal sets of `n`-means and exact `n`-th quantization errors for
`n = 2, 3, 4` and classifies all optimal sets of `n`-means for all `n ≥ 5` for the first
dyadic prefix-permutation distribution `distOnePMF` (`(p 1, p 2) = (1 / 4, 1 / 2)`).

## Main declarations

- `Papers.arxiv_2305_02372.prop_distOne_two_means`: Proposition 4.1.1 (`\label{prop43}`) giving
  unique optimal `2`-means `{13 / 7, 5}` and `V₂ = 17 / 28`.
- `Papers.arxiv_2305_02372.prop_distOne_three_means`: Proposition 4.1.2 (`\label{prop111}`) giving
  unique optimal `3`-means `{5 / 3, 10 / 3, 6}` and `V₃ = 1 / 3`.
- `Papers.arxiv_2305_02372.prop_distOne_four_means`: Proposition 4.1.3 (`\label{prop1121}`) giving
  unique optimal `4`-means `{1, 2, 10 / 3, 6}` and `V₄ = 1 / 6`.
- `Papers.arxiv_2305_02372.prop_distOne_all_n_ge_five`: Proposition 4.1.4 unconditionally
  classifying all optimal sets of `n`-means and `V_n = (4 / 3) * 2⁻¹ ^ (n - 1)` for `n ≥ 5`.

## Source correspondence

- `main.tex`, Section 4.1 (`\label{subsection2}`,
  `\label{prop43}`, `\label{prop111}`, `\label{prop1121}`, lines 473–565).
-/

public section

namespace Papers.arxiv_2305_02372

open MeasureTheory ProbabilityTheory Filter Topology

private lemma opt_distOne_er_1_2 : natIntervalEr distOnePMF 1 2 = 1 / 6 := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hav : natIntervalAv distOnePMF 1 2 = 5 / 3 := by
    rw [natIntervalAv_def, hIcc]
    simp only [Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), distOnePMF_one, distOnePMF_two]
    norm_num
  rw [natIntervalEr_def, hav, hIcc]
  simp only [Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), distOnePMF_one, distOnePMF_two]
  norm_num

private lemma opt_distOne_av_1_3 : natIntervalAv distOnePMF 1 3 = 13 / 7 := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [natIntervalAv_def, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, distOnePMF_one,
    distOnePMF_two, distOnePMF_ge_three (by omega : 3 ≤ 3)]
  norm_num

private lemma opt_distOne_er_1_3 : natIntervalEr distOnePMF 1 3 = 5 / 14 := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [natIntervalEr_def, opt_distOne_av_1_3, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, distOnePMF_one,
    distOnePMF_two, distOnePMF_ge_three (by omega : 3 ≤ 3)]
  norm_num

private lemma opt_distOne_er_1_4 : natIntervalEr distOnePMF 1 4 = 5 / 8 := by
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hav : natIntervalAv distOnePMF 1 4 = 2 := by
    rw [natIntervalAv_def, hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, distOnePMF_one,
      distOnePMF_two, distOnePMF_ge_three (by omega : 3 ≤ 3),
      distOnePMF_ge_three (by omega : 3 ≤ 4)]
    norm_num
  rw [natIntervalEr_def, hav, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, distOnePMF_one,
    distOnePMF_two, distOnePMF_ge_three (by omega : 3 ≤ 3), distOnePMF_ge_three (by omega : 3 ≤ 4)]
  norm_num

private lemma opt_distOne_er_2_3 : natIntervalEr distOnePMF 2 3 = 1 / 10 := by
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  have hav : natIntervalAv distOnePMF 2 3 = 11 / 5 := by
    rw [natIntervalAv_def, hIcc]
    simp only [Finset.sum_pair (by omega : (2 : ℕ) ≠ 3), distOnePMF_two,
      distOnePMF_ge_three (by omega : 3 ≤ 3)]
    norm_num
  rw [natIntervalEr_def, hav, hIcc]
  simp only [Finset.sum_pair (by omega : (2 : ℕ) ≠ 3), distOnePMF_two,
    distOnePMF_ge_three (by omega : 3 ≤ 3)]
  norm_num

private lemma opt_distOne_er_2_4 : natIntervalEr distOnePMF 2 4 = 25 / 88 := by
  have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by decide
  have hav : natIntervalAv distOnePMF 2 4 = 26 / 11 := by
    rw [natIntervalAv_def, hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, distOnePMF_two,
      distOnePMF_ge_three (by omega : 3 ≤ 3), distOnePMF_ge_three (by omega : 3 ≤ 4)]
    norm_num
  rw [natIntervalEr_def, hav, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, distOnePMF_two,
    distOnePMF_ge_three (by omega : 3 ≤ 3), distOnePMF_ge_three (by omega : 3 ≤ 4)]
  norm_num

private lemma opt_distOne_er_2_5 : natIntervalEr distOnePMF 2 5 = 181 / 368 := by
  have hIcc : Finset.Icc 2 5 = {2, 3, 4, 5} := by decide
  have hav : natIntervalAv distOnePMF 2 5 = 57 / 23 := by
    rw [natIntervalAv_def, hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, distOnePMF_two,
      distOnePMF_ge_three (by omega : 3 ≤ 3), distOnePMF_ge_three (by omega : 3 ≤ 4),
      distOnePMF_ge_three (by omega : 3 ≤ 5)]
    norm_num
  rw [natIntervalEr_def, hav, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, distOnePMF_two,
    distOnePMF_ge_three (by omega : 3 ≤ 3), distOnePMF_ge_three (by omega : 3 ≤ 4),
    distOnePMF_ge_three (by omega : 3 ≤ 5)]
  norm_num

private lemma opt_distOne_tail_er_two : natTailEr distOnePMF 2 = 7 / 6 := by
  have hp := isDyadicPrefixPermPMF_distOnePMF.isPosNatPMF
  have hsq := isDyadicPrefixPermPMF_distOnePMF.summable_mul_sq
  have hdy : ∀ j : ℕ, 3 ≤ j → distOnePMF j = (2 : ℝ)⁻¹ ^ j := fun _ hj ↦ distOnePMF_ge_three hj
  have hmass3 : (∑' j : {j : ℕ // 3 ≤ j}, distOnePMF j.1) = 1 / 4 := by
    have hsplit := (hp.summable.tsum_subtype_add_tsum_subtype_compl {j : ℕ | 3 ≤ j})
    have hcompl : (∑' j : {j : ℕ // j ∈ ({j : ℕ | 3 ≤ j}ᶜ : Set ℕ)}, distOnePMF j.1) =
        ∑ j ∈ Finset.range 3, distOnePMF j :=
      (Equiv.tsum_eq (Equiv.subtypeEquivRight fun j ↦ by simp)
        (fun j : {j : ℕ // j ∈ (Finset.range 3 : Set ℕ)} ↦ distOnePMF j.1)).trans
        (Finset.tsum_subtype' (Finset.range 3) distOnePMF)
    have hrange3 : ∑ j ∈ Finset.range 3, distOnePMF j = 3 / 4 := by
      simp only [Finset.sum_range_succ, distOnePMF_zero, distOnePMF_one, distOnePMF_two]
      norm_num
    rw [hcompl, hrange3, hp.tsum_eq_one] at hsplit
    change (∑' j : {j : ℕ // 3 ≤ j}, distOnePMF j.1) + 3 / 4 = 1 at hsplit
    linarith
  have hmom3 : (∑' j : {j : ℕ // 3 ≤ j}, distOnePMF j.1 * (j.1 : ℝ)) = 1 := by
    have hav3 := natTailAv_dyadic hdy le_rfl
    rw [natTailAv_def, hmass3] at hav3
    linarith
  have hmass2 : (∑' j : {j : ℕ // 2 ≤ j}, distOnePMF j.1) = 3 / 4 := by
    have hsplit := (hp.summable.tsum_subtype_add_tsum_subtype_compl {j : ℕ | 2 ≤ j})
    have hcompl : (∑' j : {j : ℕ // j ∈ ({j : ℕ | 2 ≤ j}ᶜ : Set ℕ)}, distOnePMF j.1) =
        ∑ j ∈ Finset.range 2, distOnePMF j :=
      (Equiv.tsum_eq (Equiv.subtypeEquivRight fun j ↦ by simp)
        (fun j : {j : ℕ // j ∈ (Finset.range 2 : Set ℕ)} ↦ distOnePMF j.1)).trans
        (Finset.tsum_subtype' (Finset.range 2) distOnePMF)
    have hrange2 : ∑ j ∈ Finset.range 2, distOnePMF j = 1 / 4 := by
      simp only [Finset.sum_range_succ, distOnePMF_zero, distOnePMF_one]
      norm_num
    rw [hcompl, hrange2, hp.tsum_eq_one] at hsplit
    change (∑' j : {j : ℕ // 2 ≤ j}, distOnePMF j.1) + 1 / 4 = 1 at hsplit
    linarith
  have hmom2 : (∑' j : {j : ℕ // 2 ≤ j}, distOnePMF j.1 * (j.1 : ℝ)) = 2 := by
    have hs := hp.summable_mul_natCast_of_sq hsq
    have hsplit := hs.tsum_subtype_add_tsum_subtype_compl {j : ℕ | 2 ≤ j}
    have hsplit3 := hs.tsum_subtype_add_tsum_subtype_compl {j : ℕ | 3 ≤ j}
    have hcompl2 :
        (∑' j : {j : ℕ // j ∈ ({j : ℕ | 2 ≤ j}ᶜ : Set ℕ)}, distOnePMF j.1 * (j.1 : ℝ)) =
          ∑ j ∈ Finset.range 2, distOnePMF j * (j : ℝ) :=
      (Equiv.tsum_eq (Equiv.subtypeEquivRight fun j ↦ by simp)
        (fun j : {j : ℕ // j ∈ (Finset.range 2 : Set ℕ)} ↦ distOnePMF j.1 * (j.1 : ℝ))).trans
        (Finset.tsum_subtype' (Finset.range 2) fun j ↦ distOnePMF j * (j : ℝ))
    have hcompl3 :
        (∑' j : {j : ℕ // j ∈ ({j : ℕ | 3 ≤ j}ᶜ : Set ℕ)}, distOnePMF j.1 * (j.1 : ℝ)) =
          ∑ j ∈ Finset.range 3, distOnePMF j * (j : ℝ) :=
      (Equiv.tsum_eq (Equiv.subtypeEquivRight fun j ↦ by simp)
        (fun j : {j : ℕ // j ∈ (Finset.range 3 : Set ℕ)} ↦ distOnePMF j.1 * (j.1 : ℝ))).trans
        (Finset.tsum_subtype' (Finset.range 3) fun j ↦ distOnePMF j * (j : ℝ))
    have hr2 : ∑ j ∈ Finset.range 2, distOnePMF j * (j : ℝ) = 1 / 4 := by
      simp only [Finset.sum_range_succ, distOnePMF_zero, distOnePMF_one]
      norm_num
    have hr3 : ∑ j ∈ Finset.range 3, distOnePMF j * (j : ℝ) = 5 / 4 := by
      simp only [Finset.sum_range_succ, distOnePMF_zero, distOnePMF_one, distOnePMF_two]
      norm_num
    rw [hcompl2, hr2] at hsplit
    change (∑' j : {j : ℕ // 2 ≤ j}, distOnePMF j.1 * (j.1 : ℝ)) + 1 / 4 = _ at hsplit
    rw [hcompl3, hr3] at hsplit3
    change (∑' j : {j : ℕ // 3 ≤ j}, distOnePMF j.1 * (j.1 : ℝ)) + 5 / 4 = _ at hsplit3
    rw [hmom3] at hsplit3
    linarith
  have hav2 : natTailAv distOnePMF 2 = 8 / 3 := by
    rw [natTailAv_def, hmom2, hmass2]
    norm_num
  have hsq_tail3 := tsum_sq_eq_natTailEr_add hp hsq 3 (natTailAv distOnePMF 2)
  rw [natTailEr_dyadic hdy le_rfl, natTailAv_dyadic hdy le_rfl, hmass3, hav2] at hsq_tail3
  have hquad_summable :
      Summable fun j : ℕ ↦ distOnePMF j * ((j : ℝ) - natTailAv distOnePMF 2) ^ 2 := by
    refine ((hsq.mul_left 2).add
      (hp.summable.mul_left (2 * (natTailAv distOnePMF 2) ^ 2))).of_nonneg_of_le
      (fun j ↦ mul_nonneg (hp.nonneg j) (sq_nonneg _)) fun j ↦ ?_
    have hle : ((j : ℝ) - natTailAv distOnePMF 2) ^ 2 ≤
        2 * (j : ℝ) ^ 2 + 2 * (natTailAv distOnePMF 2) ^ 2 := by
      nlinarith [sq_nonneg ((j : ℝ) + natTailAv distOnePMF 2)]
    nlinarith [hp.nonneg j]
  have hs2 := hquad_summable.tsum_subtype_add_tsum_subtype_compl {j : ℕ | 2 ≤ j}
  have hs3 := hquad_summable.tsum_subtype_add_tsum_subtype_compl {j : ℕ | 3 ≤ j}
  have hc2 : (∑' j : {j : ℕ // j ∈ ({j : ℕ | 2 ≤ j}ᶜ : Set ℕ)},
      distOnePMF j.1 * ((j.1 : ℝ) - natTailAv distOnePMF 2) ^ 2) =
      ∑ j ∈ Finset.range 2, distOnePMF j * ((j : ℝ) - natTailAv distOnePMF 2) ^ 2 :=
    (Equiv.tsum_eq (Equiv.subtypeEquivRight fun j ↦ by simp)
      (fun j : {j : ℕ // j ∈ (Finset.range 2 : Set ℕ)} ↦
        distOnePMF j.1 * ((j.1 : ℝ) - natTailAv distOnePMF 2) ^ 2)).trans
      (Finset.tsum_subtype' (Finset.range 2)
        fun j ↦ distOnePMF j * ((j : ℝ) - natTailAv distOnePMF 2) ^ 2)
  have hc3 : (∑' j : {j : ℕ // j ∈ ({j : ℕ | 3 ≤ j}ᶜ : Set ℕ)},
      distOnePMF j.1 * ((j.1 : ℝ) - natTailAv distOnePMF 2) ^ 2) =
      ∑ j ∈ Finset.range 3, distOnePMF j * ((j : ℝ) - natTailAv distOnePMF 2) ^ 2 :=
    (Equiv.tsum_eq (Equiv.subtypeEquivRight fun j ↦ by simp)
      (fun j : {j : ℕ // j ∈ (Finset.range 3 : Set ℕ)} ↦
        distOnePMF j.1 * ((j.1 : ℝ) - natTailAv distOnePMF 2) ^ 2)).trans
      (Finset.tsum_subtype' (Finset.range 3)
        fun j ↦ distOnePMF j * ((j : ℝ) - natTailAv distOnePMF 2) ^ 2)
  rw [hc2, hav2] at hs2
  rw [hc3, hav2] at hs3
  change (∑' j : {j : ℕ // 2 ≤ j}, distOnePMF j.1 * ((j.1 : ℝ) - 8 / 3) ^ 2) +
    ∑ j ∈ Finset.range 2, distOnePMF j * ((j : ℝ) - 8 / 3) ^ 2 = _ at hs2
  change (∑' j : {j : ℕ // 3 ≤ j}, distOnePMF j.1 * ((j.1 : ℝ) - 8 / 3) ^ 2) +
    ∑ j ∈ Finset.range 3, distOnePMF j * ((j : ℝ) - 8 / 3) ^ 2 = _ at hs3
  rw [natTailEr_def, hav2]
  have hdiff :
      (∑ j ∈ Finset.range 3, distOnePMF j * ((j : ℝ) - 8 / 3) ^ 2) -
        (∑ j ∈ Finset.range 2, distOnePMF j * ((j : ℝ) - 8 / 3) ^ 2) =
      distOnePMF 2 * ((2 : ℝ) - 8 / 3) ^ 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Finset.sum_range_succ]
    ring
  rw [distOnePMF_two] at hdiff
  push_cast at hsq_tail3 hdiff
  norm_num at hsq_tail3 hdiff
  linarith

private lemma opt_natIntervalEr_lt_natCutpointError {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℕ)
    (hc1 : ∀ i : Fin n, 1 ≤ c i) (i : Fin (n - 1)) :
    natIntervalEr p (c ⟨i.1, by omega⟩) (c ⟨i.1 + 1, by omega⟩ - 1) <
      natCutpointError p n c := by
  rw [natCutpointError_eq hn]
  have hle : natIntervalEr p (c ⟨i.1, by omega⟩) (c ⟨i.1 + 1, by omega⟩ - 1) ≤
      ∑ k : Fin (n - 1), natIntervalEr p (c ⟨k.1, by omega⟩) (c ⟨k.1 + 1, by omega⟩ - 1) :=
    Finset.single_le_sum
      (f := fun k : Fin (n - 1) ↦ natIntervalEr p (c ⟨k.1, by omega⟩) (c ⟨k.1 + 1, by omega⟩ - 1))
      (fun k _ ↦ natIntervalEr_nonneg hp _ _) (Finset.mem_univ i)
  have htail := natTailEr_pos hp hsq (hc1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
  linarith

/-- **Proposition 4.1.1 (`\label{prop43}`)**: for `P := natPosMeasure distOnePMF`, the unique
optimal set of `2`-means is `{13 / 7, 5}` (`{Av[1, 3], Av[4, ∞)}`) with quantization error
`V₂ = 17 / 28`. -/
theorem prop_distOne_two_means :
    quantizationError 2 (natPosMeasure distOnePMF) = 17 / 28 ∧
      IsOptimalNMeans 2 (natPosMeasure distOnePMF) ({13 / 7, 5} : Finset ℝ) ∧
      (∀ {α : Finset ℝ}, IsOptimalNMeans 2 (natPosMeasure distOnePMF) α →
        α = ({13 / 7, 5} : Finset ℝ)) ∧
      (∀ {α : Finset ℝ} {a : Fin 2 → ℝ},
        IsOptimalNMeans 2 (natPosMeasure distOnePMF) α → StrictMono a →
        Finset.univ.image a = α → a 0 = 13 / 7 ∧ a 1 = 5) := by
  have hp := isDyadicPrefixPermPMF_distOnePMF.isPosNatPMF
  have hsq := isDyadicPrefixPermPMF_distOnePMF.summable_mul_sq
  have hdy : ∀ j : ℕ, 3 ≤ j → distOnePMF j = (2 : ℝ)⁻¹ ^ j := fun _ hj ↦ distOnePMF_ge_three hj
  have hub : quantizationError 2 (natPosMeasure distOnePMF) ≤ 17 / 28 := by
    let c₀ : Fin 2 → ℕ := ![1, 4]
    have hle := quantizationError_le_natCutpointError hp hsq (by omega : 1 ≤ 2)
      (rfl : c₀ ⟨0, by omega⟩ = 1)
      (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i; norm_num [c₀])
    have herr : natCutpointError distOnePMF 2 c₀ = 17 / 28 := by
      rw [natCutpointError_eq (by omega : 1 ≤ 2), Fin.sum_univ_one]
      change natIntervalEr distOnePMF (c₀ ⟨0, by omega⟩) (c₀ ⟨1, by omega⟩ - 1) +
        natTailEr distOnePMF (c₀ ⟨1, by omega⟩) = 17 / 28
      rw [show c₀ ⟨0, by omega⟩ = 1 from rfl, show c₀ ⟨1, by omega⟩ = 4 from rfl,
        show (4 : ℕ) - 1 = 3 by rfl, opt_distOne_er_1_3, natTailEr_dyadic hdy (by omega : 3 ≤ 4)]
      norm_num
    linarith
  have hclass : ∀ {α : Finset ℝ} {a : Fin 2 → ℝ},
      IsOptimalNMeans 2 (natPosMeasure distOnePMF) α → StrictMono a →
      Finset.univ.image a = α →
      quantizationError 2 (natPosMeasure distOnePMF) = 17 / 28 ∧
        a 0 = 13 / 7 ∧ a 1 = 5 ∧ α = ({13 / 7, 5} : Finset ℝ) := by
    intro α a hopt ha hα
    obtain ⟨c, ⟨hc0, hc_strict, _, _, hmeans_block, hmeans_tail, _, hq_eq, _⟩, _⟩ :=
      exists_cutpoints_of_isOptimalNMeans_natPosMeasure hp hsq (by omega : 1 ≤ 2) hopt ha hα
    have hce : natCutpointError distOnePMF 2 c =
        natIntervalEr distOnePMF 1 (c 1 - 1) + natTailEr distOnePMF (c 1) := by
      rw [natCutpointError_eq (by omega : 1 ≤ 2), Fin.sum_univ_one]
      change natIntervalEr distOnePMF (c ⟨0, by omega⟩) (c ⟨1, by omega⟩ - 1) +
        natTailEr distOnePMF (c ⟨1, by omega⟩) = _
      rw [hc0]
      rfl
    have hc1_gt : 1 < c 1 := by
      have h := hc_strict (show (0 : Fin 2) < 1 from Fin.lt_def.2 (by simp))
      rwa [show (0 : Fin 2) = ⟨0, by omega⟩ from rfl, hc0] at h
    have hc1_eq : c 1 = 4 := by
      rcases (show c 1 = 2 ∨ c 1 = 3 ∨ c 1 = 4 ∨ 5 ≤ c 1 by omega) with h2 | h3 | h4 | hge5
      · rw [h2, show (2 : ℕ) - 1 = 1 by rfl, natIntervalEr_self, opt_distOne_tail_er_two] at hce
        linarith
      · rw [h3, show (3 : ℕ) - 1 = 2 by rfl, opt_distOne_er_1_2,
          natTailEr_dyadic hdy (by omega : 3 ≤ 3)] at hce
        norm_num at hce
        linarith
      · exact h4
      · have hmono := natIntervalEr_mono hp le_rfl le_rfl
          (by omega : 1 ≤ 4) (by omega : 4 ≤ c 1 - 1)
        rw [opt_distOne_er_1_4] at hmono
        have hnonneg := natTailEr_nonneg hp (c 1)
        linarith
    have hq_val : quantizationError 2 (natPosMeasure distOnePMF) = 17 / 28 := by
      rw [hq_eq, hce, hc1_eq, show (4 : ℕ) - 1 = 3 by rfl, opt_distOne_er_1_3,
        natTailEr_dyadic hdy (by omega : 3 ≤ 4)]
      norm_num
    have ha0 : a 0 = 13 / 7 := by
      have hm := (hmeans_block 0 (by simp)).1
      rw [show c 0 = 1 from hc0,
        show (⟨(0 : Fin 2).1 + 1, by simp⟩ : Fin 2) = 1 from Fin.ext rfl,
        hc1_eq, show (4 : ℕ) - 1 = 3 by rfl, opt_distOne_av_1_3] at hm
      exact hm
    have ha1 : a 1 = 5 := by
      have hm := hmeans_tail
      rw [show (⟨2 - 1, Nat.sub_lt (by omega : 1 ≤ 2) zero_lt_one⟩ : Fin 2) = 1 from rfl,
        hc1_eq, natTailAv_dyadic hdy (by omega : 3 ≤ 4)] at hm
      norm_num at hm
      exact hm
    have hset : α = ({13 / 7, 5} : Finset ℝ) := by
      rw [← hα]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two, ha0, ha1,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact ⟨hq_val, ha0, ha1, hset⟩
  have := isProbabilityMeasure_natPosMeasure hp
  obtain ⟨α₀, hopt₀⟩ := exists_isOptimalNMeans
    ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq) (by omega : 1 ≤ 2)
  obtain ⟨a₀, ha₀, hα₀⟩ := exists_strictMono_enum_of_isOptimalNMeans hp hsq hopt₀
  obtain ⟨hq_val, _, _, hset₀⟩ := hclass hopt₀ ha₀ hα₀
  refine ⟨hq_val, hset₀ ▸ hopt₀, fun {α} hopt ↦ ?_, fun {α a} hopt ha hα ↦ ?_⟩
  · obtain ⟨a, ha, hα⟩ := exists_strictMono_enum_of_isOptimalNMeans hp hsq hopt
    exact (hclass hopt ha hα).2.2.2
  · obtain ⟨_, h0, h1, _⟩ := hclass hopt ha hα
    exact ⟨h0, h1⟩

/-- **Proposition 4.1.2 (`\label{prop111}`)**: for `P := natPosMeasure distOnePMF`, the unique
optimal set of `3`-means is `{5 / 3, 10 / 3, 6}` (`{Av[1, 2], Av[3, 4], Av[5, ∞)}`) with
quantization error `V₃ = 1 / 3`. -/
theorem prop_distOne_three_means :
    quantizationError 3 (natPosMeasure distOnePMF) = 1 / 3 ∧
      IsOptimalNMeans 3 (natPosMeasure distOnePMF) ({5 / 3, 10 / 3, 6} : Finset ℝ) ∧
      (∀ {α : Finset ℝ}, IsOptimalNMeans 3 (natPosMeasure distOnePMF) α →
        α = ({5 / 3, 10 / 3, 6} : Finset ℝ)) ∧
      (∀ {α : Finset ℝ} {a : Fin 3 → ℝ},
        IsOptimalNMeans 3 (natPosMeasure distOnePMF) α → StrictMono a →
        Finset.univ.image a = α → a 0 = 5 / 3 ∧ a 1 = 10 / 3 ∧ a 2 = 6) := by
  have hp := isDyadicPrefixPermPMF_distOnePMF.isPosNatPMF
  have hsq := isDyadicPrefixPermPMF_distOnePMF.summable_mul_sq
  have hdy : ∀ j : ℕ, 3 ≤ j → distOnePMF j = (2 : ℝ)⁻¹ ^ j := fun _ hj ↦ distOnePMF_ge_three hj
  have hub : quantizationError 3 (natPosMeasure distOnePMF) ≤ 1 / 3 := by
    let c₀ : Fin 3 → ℕ := ![1, 3, 5]
    have hle := quantizationError_le_natCutpointError hp hsq (by omega : 1 ≤ 3)
      (rfl : c₀ ⟨0, by omega⟩ = 1)
      (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i <;> norm_num [c₀])
    have herr : natCutpointError distOnePMF 3 c₀ = 1 / 3 := by
      rw [natCutpointError_eq (by omega : 1 ≤ 3), Fin.sum_univ_two]
      change natIntervalEr distOnePMF (c₀ 0) (c₀ 1 - 1) +
        natIntervalEr distOnePMF (c₀ 1) (c₀ 2 - 1) + natTailEr distOnePMF (c₀ 2) = 1 / 3
      rw [show c₀ 0 = 1 from rfl, show c₀ 1 = 3 from rfl, show c₀ 2 = 5 from rfl,
        show (3 : ℕ) - 1 = 2 by rfl, show (5 : ℕ) - 1 = 3 + 1 by rfl,
        opt_distOne_er_1_2, natIntervalEr_pair_dyadic hdy le_rfl,
        natTailEr_dyadic hdy (by omega : 3 ≤ 5)]
      norm_num
    linarith
  have hclass : ∀ {α : Finset ℝ} {a : Fin 3 → ℝ},
      IsOptimalNMeans 3 (natPosMeasure distOnePMF) α → StrictMono a →
      Finset.univ.image a = α →
      quantizationError 3 (natPosMeasure distOnePMF) = 1 / 3 ∧
        a 0 = 5 / 3 ∧ a 1 = 10 / 3 ∧ a 2 = 6 ∧ α = ({5 / 3, 10 / 3, 6} : Finset ℝ) := by
    intro α a hopt ha hα
    obtain ⟨c, ⟨hc0, hc_strict, _, _, hmeans_block, hmeans_tail, _, hq_eq, _⟩, _⟩ :=
      exists_cutpoints_of_isOptimalNMeans_natPosMeasure hp hsq (by omega : 1 ≤ 3) hopt ha hα
    have hce : natCutpointError distOnePMF 3 c =
        natIntervalEr distOnePMF 1 (c 1 - 1) +
          natIntervalEr distOnePMF (c 1) (c 2 - 1) + natTailEr distOnePMF (c 2) := by
      rw [natCutpointError_eq (by omega : 1 ≤ 3), Fin.sum_univ_two]
      change natIntervalEr distOnePMF (c ⟨0, by omega⟩) (c ⟨1, by omega⟩ - 1) +
        natIntervalEr distOnePMF (c ⟨1, by omega⟩) (c ⟨2, by omega⟩ - 1) +
        natTailEr distOnePMF (c ⟨2, by omega⟩) = _
      rw [hc0]
      rfl
    have hc01 : 1 < c 1 := by
      have h := hc_strict (show (0 : Fin 3) < 1 from Fin.lt_def.2 (by simp))
      rwa [show (0 : Fin 3) = ⟨0, by omega⟩ from rfl, hc0] at h
    have hc12 : c 1 < c 2 := hc_strict (show (1 : Fin 3) < 2 from Fin.lt_def.2 (by simp))
    have hc1_le3 : c 1 ≤ 3 := by
      by_contra hgt
      have hmono := natIntervalEr_mono hp le_rfl le_rfl (by omega : 1 ≤ 3) (by omega : 3 ≤ c 1 - 1)
      rw [opt_distOne_er_1_3] at hmono
      have h2 := natIntervalEr_nonneg hp (c 1) (c 2 - 1)
      have h3 := natTailEr_nonneg hp (c 2)
      linarith
    have hc1_ne2 : c 1 ≠ 2 := by
      intro h2
      rw [h2, show (2 : ℕ) - 1 = 1 by rfl, natIntervalEr_self, zero_add] at hce
      by_cases hc2_3 : c 2 = 3
      · rw [hc2_3, show (3 : ℕ) - 1 = 2 by rfl, natIntervalEr_self,
          natTailEr_dyadic hdy le_rfl] at hce
        norm_num at hce
        linarith
      · by_cases hc2_4 : c 2 = 4
        · rw [hc2_4, show (4 : ℕ) - 1 = 3 by rfl, opt_distOne_er_2_3,
            natTailEr_dyadic hdy (by omega : 3 ≤ 4)] at hce
          norm_num at hce
          linarith
        · by_cases hc2_5 : c 2 = 5
          · rw [hc2_5, show (5 : ℕ) - 1 = 4 by rfl, opt_distOne_er_2_4,
              natTailEr_dyadic hdy (by omega : 3 ≤ 5)] at hce
            norm_num at hce
            linarith
          · have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 2) le_rfl
              (by omega : 2 ≤ 5) (by omega : 5 ≤ c 2 - 1)
            rw [opt_distOne_er_2_5] at hmono
            have h3 := natTailEr_nonneg hp (c 2)
            linarith
    have hc1_eq : c 1 = 3 := by omega
    rw [hc1_eq, show (3 : ℕ) - 1 = 2 by rfl, opt_distOne_er_1_2] at hce
    have hc2_eq : c 2 = 5 := by
      rcases (show c 2 = 4 ∨ c 2 = 5 ∨ c 2 = 6 ∨ 7 ≤ c 2 by omega) with hc2_4 | hc2_5 | hc2_6 | hge7
      · rw [hc2_4, show (4 : ℕ) - 1 = 3 by rfl, natIntervalEr_self,
          natTailEr_dyadic hdy (by omega : 3 ≤ 4)] at hce
        norm_num at hce
        linarith
      · exact hc2_5
      · rw [hc2_6, show (6 : ℕ) - 1 = 3 + 2 by rfl, natIntervalEr_triple_dyadic hdy le_rfl,
          natTailEr_dyadic hdy (by omega : 3 ≤ 6)] at hce
        norm_num at hce
        linarith
      · have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 3) le_rfl
          (by omega : 3 ≤ 3 + 3) (by omega : 3 + 3 ≤ c 2 - 1)
        rw [natIntervalEr_quad_dyadic hdy le_rfl] at hmono
        norm_num at hmono
        have h3 := natTailEr_nonneg hp (c 2)
        linarith
    have hq_val : quantizationError 3 (natPosMeasure distOnePMF) = 1 / 3 := by
      rw [hq_eq, hce, hc2_eq, show (5 : ℕ) - 1 = 3 + 1 by rfl,
        natIntervalEr_pair_dyadic hdy le_rfl, natTailEr_dyadic hdy (by omega : 3 ≤ 5)]
      norm_num
    have ha0 : a 0 = 5 / 3 := by
      have hm := (hmeans_block 0 (by simp)).1
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [show c 0 = 1 from hc0,
        show (⟨(0 : Fin 3).1 + 1, by simp⟩ : Fin 3) = 1 from Fin.ext rfl,
        hc1_eq, show (3 : ℕ) - 1 = 2 by rfl, natIntervalAv_def, hIcc] at hm
      simp only [Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), distOnePMF_one, distOnePMF_two] at hm
      norm_num at hm
      exact hm
    have ha1 : a 1 = 10 / 3 := by
      have hm := (hmeans_block 1 (by simp)).1
      rw [hc1_eq, show (⟨(1 : Fin 3).1 + 1, by simp⟩ : Fin 3) = 2 from Fin.ext rfl,
        hc2_eq, show (5 : ℕ) - 1 = 3 + 1 by rfl, natIntervalAv_pair_dyadic hdy le_rfl] at hm
      norm_num at hm
      exact hm
    have ha2 : a 2 = 6 := by
      have hm := hmeans_tail
      rw [show (⟨3 - 1, Nat.sub_lt (by omega : 1 ≤ 3) zero_lt_one⟩ : Fin 3) = 2 from rfl,
        hc2_eq, natTailAv_dyadic hdy (by omega : 3 ≤ 5)] at hm
      norm_num at hm
      exact hm
    have hset : α = ({5 / 3, 10 / 3, 6} : Finset ℝ) := by
      rw [← hα]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
        IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton]
      change (a 0 = x ∨ a 1 = x ∨ a 2 = x) ↔ _
      rw [ha0, ha1, ha2]
      tauto
    exact ⟨hq_val, ha0, ha1, ha2, hset⟩
  have := isProbabilityMeasure_natPosMeasure hp
  obtain ⟨α₀, hopt₀⟩ := exists_isOptimalNMeans
    ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq) (by omega : 1 ≤ 3)
  obtain ⟨a₀, ha₀, hα₀⟩ := exists_strictMono_enum_of_isOptimalNMeans hp hsq hopt₀
  obtain ⟨hq_val, _, _, _, hset₀⟩ := hclass hopt₀ ha₀ hα₀
  refine ⟨hq_val, hset₀ ▸ hopt₀, fun {α} hopt ↦ ?_, fun {α a} hopt ha hα ↦ ?_⟩
  · obtain ⟨a, ha, hα⟩ := exists_strictMono_enum_of_isOptimalNMeans hp hsq hopt
    exact (hclass hopt ha hα).2.2.2.2
  · obtain ⟨_, h0, h1, h2, _⟩ := hclass hopt ha hα
    exact ⟨h0, h1, h2⟩

/-- **Proposition 4.1.3 (`\label{prop1121}`)**: for `P := natPosMeasure distOnePMF`, the unique
optimal set of `4`-means is `{1, 2, 10 / 3, 6}` (`{1, 2, Av[3, 4], Av[5, ∞)}`) with quantization
error `V₄ = 1 / 6`. -/
theorem prop_distOne_four_means :
    quantizationError 4 (natPosMeasure distOnePMF) = 1 / 6 ∧
      IsOptimalNMeans 4 (natPosMeasure distOnePMF) ({1, 2, 10 / 3, 6} : Finset ℝ) ∧
      (∀ {α : Finset ℝ}, IsOptimalNMeans 4 (natPosMeasure distOnePMF) α →
        α = ({1, 2, 10 / 3, 6} : Finset ℝ)) ∧
      (∀ {α : Finset ℝ} {a : Fin 4 → ℝ},
        IsOptimalNMeans 4 (natPosMeasure distOnePMF) α → StrictMono a →
        Finset.univ.image a = α → a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 10 / 3 ∧ a 3 = 6) := by
  have hp := isDyadicPrefixPermPMF_distOnePMF.isPosNatPMF
  have hsq := isDyadicPrefixPermPMF_distOnePMF.summable_mul_sq
  have hdy : ∀ j : ℕ, 3 ≤ j → distOnePMF j = (2 : ℝ)⁻¹ ^ j := fun _ hj ↦ distOnePMF_ge_three hj
  have hub : quantizationError 4 (natPosMeasure distOnePMF) ≤ 1 / 6 := by
    let c₀ : Fin 4 → ℕ := ![1, 2, 3, 5]
    have hle := quantizationError_le_natCutpointError hp hsq (by omega : 1 ≤ 4)
      (rfl : c₀ ⟨0, by omega⟩ = 1)
      (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i <;> norm_num [c₀])
    have herr : natCutpointError distOnePMF 4 c₀ = 1 / 6 := by
      rw [natCutpointError_eq (by omega : 1 ≤ 4), Fin.sum_univ_three]
      change natIntervalEr distOnePMF (c₀ 0) (c₀ 1 - 1) +
        natIntervalEr distOnePMF (c₀ 1) (c₀ 2 - 1) +
        natIntervalEr distOnePMF (c₀ 2) (c₀ 3 - 1) + natTailEr distOnePMF (c₀ 3) = 1 / 6
      rw [show c₀ 0 = 1 from rfl, show c₀ 1 = 2 from rfl, show c₀ 2 = 3 from rfl,
        show c₀ 3 = 5 from rfl, show (2 : ℕ) - 1 = 1 by rfl, show (3 : ℕ) - 1 = 2 by rfl,
        show (5 : ℕ) - 1 = 3 + 1 by rfl, natIntervalEr_self, natIntervalEr_self,
        natIntervalEr_pair_dyadic hdy le_rfl, natTailEr_dyadic hdy (by omega : 3 ≤ 5)]
      norm_num
    linarith
  have hclass : ∀ {α : Finset ℝ} {a : Fin 4 → ℝ},
      IsOptimalNMeans 4 (natPosMeasure distOnePMF) α → StrictMono a →
      Finset.univ.image a = α →
      quantizationError 4 (natPosMeasure distOnePMF) = 1 / 6 ∧
        a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 10 / 3 ∧ a 3 = 6 ∧
        α = ({1, 2, 10 / 3, 6} : Finset ℝ) := by
    intro α a hopt ha hα
    obtain ⟨c, ⟨hc0, hc_strict, _, _, hmeans_block, hmeans_tail, _, hq_eq, _⟩, _⟩ :=
      exists_cutpoints_of_isOptimalNMeans_natPosMeasure hp hsq (by omega : 1 ≤ 4) hopt ha hα
    have hc1_pos : ∀ k : Fin 4, 1 ≤ c k := fun k ↦ by
      have h := hc_strict.monotone (Fin.zero_le k)
      rwa [show (0 : Fin 4) = ⟨0, by omega⟩ from rfl, hc0] at h
    have hce : natCutpointError distOnePMF 4 c =
        natIntervalEr distOnePMF 1 (c 1 - 1) +
          natIntervalEr distOnePMF (c 1) (c 2 - 1) +
          natIntervalEr distOnePMF (c 2) (c 3 - 1) + natTailEr distOnePMF (c 3) := by
      rw [natCutpointError_eq (by omega : 1 ≤ 4), Fin.sum_univ_three]
      change natIntervalEr distOnePMF (c ⟨0, by omega⟩) (c ⟨1, by omega⟩ - 1) +
        natIntervalEr distOnePMF (c ⟨1, by omega⟩) (c ⟨2, by omega⟩ - 1) +
        natIntervalEr distOnePMF (c ⟨2, by omega⟩) (c ⟨3, by omega⟩ - 1) +
        natTailEr distOnePMF (c ⟨3, by omega⟩) = _
      rw [hc0]
      rfl
    have hc01 : 1 < c 1 := by
      have h := hc_strict (show (0 : Fin 4) < 1 from Fin.lt_def.2 (by simp))
      rwa [show (0 : Fin 4) = ⟨0, by omega⟩ from rfl, hc0] at h
    have hc12 : c 1 < c 2 := hc_strict (show (1 : Fin 4) < 2 from Fin.lt_def.2 (by simp))
    have hc23 : c 2 < c 3 := hc_strict (show (2 : Fin 4) < 3 from Fin.lt_def.2 (by simp))
    have hc1_le3 : c 1 ≤ 3 := by
      by_contra hgt
      have hmono := natIntervalEr_mono hp le_rfl le_rfl (by omega : 1 ≤ 3) (by omega : 3 ≤ c 1 - 1)
      rw [opt_distOne_er_1_3] at hmono
      have h2 := natIntervalEr_nonneg hp (c 1) (c 2 - 1)
      have h3 := natIntervalEr_nonneg hp (c 2) (c 3 - 1)
      have h4 := natTailEr_nonneg hp (c 3)
      linarith
    have hc1_ne3 : c 1 ≠ 3 := by
      intro h3
      have hlt := opt_natIntervalEr_lt_natCutpointError hp hsq (by omega : 1 ≤ 4) c hc1_pos
        ⟨0, by omega⟩
      change natIntervalEr distOnePMF (c ⟨0, by omega⟩) (c 1 - 1) < _ at hlt
      rw [hc0, h3, show (3 : ℕ) - 1 = 2 by rfl, opt_distOne_er_1_2, ← hq_eq] at hlt
      linarith
    have hc1_eq : c 1 = 2 := by omega
    rw [hc1_eq, show (2 : ℕ) - 1 = 1 by rfl, natIntervalEr_self, zero_add] at hce
    have hc2_le4 : c 2 ≤ 4 := by
      by_contra hgt
      have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 2) le_rfl
        (by omega : 2 ≤ 4) (by omega : 4 ≤ c 2 - 1)
      rw [opt_distOne_er_2_4] at hmono
      have h3 := natIntervalEr_nonneg hp (c 2) (c 3 - 1)
      have h4 := natTailEr_nonneg hp (c 3)
      linarith
    have hc2_ne4 : c 2 ≠ 4 := by
      intro h4
      rw [h4, show (4 : ℕ) - 1 = 3 by rfl, opt_distOne_er_2_3] at hce
      by_cases hc3_5 : c 3 = 5
      · rw [hc3_5, show (5 : ℕ) - 1 = 4 by rfl, natIntervalEr_self,
          natTailEr_dyadic hdy (by omega : 3 ≤ 5)] at hce
        norm_num at hce
        linarith
      · by_cases hc3_6 : c 3 = 6
        · rw [hc3_6, show (6 : ℕ) - 1 = 4 + 1 by rfl,
            natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 4),
            natTailEr_dyadic hdy (by omega : 3 ≤ 6)] at hce
          norm_num at hce
          linarith
        · by_cases hc3_7 : c 3 = 7
          · rw [hc3_7, show (7 : ℕ) - 1 = 4 + 2 by rfl,
              natIntervalEr_triple_dyadic hdy (by omega : 3 ≤ 4),
              natTailEr_dyadic hdy (by omega : 3 ≤ 7)] at hce
            norm_num at hce
            linarith
          · have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 4) le_rfl
              (by omega : 4 ≤ 4 + 3) (by omega : 4 + 3 ≤ c 3 - 1)
            rw [natIntervalEr_quad_dyadic hdy (by omega : 3 ≤ 4)] at hmono
            norm_num at hmono
            have h4t := natTailEr_nonneg hp (c 3)
            linarith
    have hc2_eq : c 2 = 3 := by omega
    rw [hc2_eq] at hc23
    rw [hc2_eq, show (3 : ℕ) - 1 = 2 by rfl, natIntervalEr_self, zero_add] at hce
    have hc3_eq : c 3 = 5 := by
      rcases (show c 3 = 4 ∨ c 3 = 5 ∨ c 3 = 6 ∨ 7 ≤ c 3 by omega) with hc3_4 | hc3_5 | hc3_6 | hge7
      · rw [hc3_4, show (4 : ℕ) - 1 = 3 by rfl, natIntervalEr_self,
          natTailEr_dyadic hdy (by omega : 3 ≤ 4)] at hce
        norm_num at hce
        linarith
      · exact hc3_5
      · rw [hc3_6, show (6 : ℕ) - 1 = 3 + 2 by rfl, natIntervalEr_triple_dyadic hdy le_rfl,
          natTailEr_dyadic hdy (by omega : 3 ≤ 6)] at hce
        norm_num at hce
        linarith
      · have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 3) le_rfl
          (by omega : 3 ≤ 3 + 3) (by omega : 3 + 3 ≤ c 3 - 1)
        rw [natIntervalEr_quad_dyadic hdy le_rfl] at hmono
        norm_num at hmono
        have h4t := natTailEr_nonneg hp (c 3)
        linarith
    have hq_val : quantizationError 4 (natPosMeasure distOnePMF) = 1 / 6 := by
      rw [hq_eq, hce, hc3_eq, show (5 : ℕ) - 1 = 3 + 1 by rfl,
        natIntervalEr_pair_dyadic hdy le_rfl, natTailEr_dyadic hdy (by omega : 3 ≤ 5)]
      norm_num
    have ha0 : a 0 = 1 := by
      have hm := (hmeans_block 0 (by simp)).1
      rw [show c 0 = 1 from hc0,
        show (⟨(0 : Fin 4).1 + 1, by simp⟩ : Fin 4) = 1 from Fin.ext rfl,
        hc1_eq, show (2 : ℕ) - 1 = 1 by rfl, natIntervalAv_self hp le_rfl] at hm
      norm_num at hm
      exact hm
    have ha1 : a 1 = 2 := by
      have hm := (hmeans_block 1 (by simp)).1
      rw [hc1_eq, show (⟨(1 : Fin 4).1 + 1, by simp⟩ : Fin 4) = 2 from Fin.ext rfl,
        hc2_eq, show (3 : ℕ) - 1 = 2 by rfl, natIntervalAv_self hp (by omega)] at hm
      norm_num at hm
      exact hm
    have ha2 : a 2 = 10 / 3 := by
      have hm := (hmeans_block 2 (by simp)).1
      rw [hc2_eq, show (⟨(2 : Fin 4).1 + 1, by simp⟩ : Fin 4) = 3 from Fin.ext rfl,
        hc3_eq, show (5 : ℕ) - 1 = 3 + 1 by rfl, natIntervalAv_pair_dyadic hdy le_rfl] at hm
      norm_num at hm
      exact hm
    have ha3 : a 3 = 6 := by
      have hm := hmeans_tail
      rw [show (⟨4 - 1, Nat.sub_lt (by omega : 1 ≤ 4) zero_lt_one⟩ : Fin 4) = 3 from rfl,
        hc3_eq, natTailAv_dyadic hdy (by omega : 3 ≤ 5)] at hm
      norm_num at hm
      exact hm
    have hset : α = ({1, 2, 10 / 3, 6} : Finset ℝ) := by
      rw [← hα]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
        IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton]
      change (a 0 = x ∨ a 1 = x ∨ a 2 = x ∨ a 3 = x) ↔ _
      rw [ha0, ha1, ha2, ha3]
      tauto
    exact ⟨hq_val, ha0, ha1, ha2, ha3, hset⟩
  have := isProbabilityMeasure_natPosMeasure hp
  obtain ⟨α₀, hopt₀⟩ := exists_isOptimalNMeans
    ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq) (by omega : 1 ≤ 4)
  obtain ⟨a₀, ha₀, hα₀⟩ := exists_strictMono_enum_of_isOptimalNMeans hp hsq hopt₀
  obtain ⟨hq_val, _, _, _, _, hset₀⟩ := hclass hopt₀ ha₀ hα₀
  refine ⟨hq_val, hset₀ ▸ hopt₀, fun {α} hopt ↦ ?_, fun {α a} hopt ha hα ↦ ?_⟩
  · obtain ⟨a, ha, hα⟩ := exists_strictMono_enum_of_isOptimalNMeans hp hsq hopt
    exact (hclass hopt ha hα).2.2.2.2.2
  · obtain ⟨_, h0, h1, h2, h3, _⟩ := hclass hopt ha hα
    exact ⟨h0, h1, h2, h3⟩

/-- **Proposition 4.1.4**: unconditional classification of all optimal sets of `n`-means and the
exact `n`-th quantization error `V_n = (4 / 3) * 2⁻¹ ^ (n - 1)` for `natPosMeasure distOnePMF`
for every `n ≥ 5`. Both dyadic-tail candidates `dyadicTailCutpointsA n` and
`dyadicTailCutpointsB n` are optimal, and every optimal set of `n`-means equals one of them. -/
theorem prop_distOne_all_n_ge_five {n : ℕ} (hn : 5 ≤ n) :
    quantizationError n (natPosMeasure distOnePMF) = (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) ∧
      IsOptimalNMeans n (natPosMeasure distOnePMF)
        (Finset.univ.image (natCutpointMeans distOnePMF n (dyadicTailCutpointsA n))) ∧
      IsOptimalNMeans n (natPosMeasure distOnePMF)
        (Finset.univ.image (natCutpointMeans distOnePMF n (dyadicTailCutpointsB n))) ∧
      (∀ {α : Finset ℝ} {a : Fin n → ℝ},
        IsOptimalNMeans n (natPosMeasure distOnePMF) α →
        StrictMono a →
        Finset.univ.image a = α →
        (∀ i : Fin n, i.1 < n - 3 → a i = (i.1 + 1 : ℝ)) ∧
          ((a ⟨n - 3, by omega⟩ = (n - 2 : ℝ) ∧
              a ⟨n - 2, by omega⟩ = natIntervalAv distOnePMF (n - 1) n ∧
              a ⟨n - 1, by omega⟩ = natTailAv distOnePMF (n + 1)) ∨
            (a ⟨n - 3, by omega⟩ = natIntervalAv distOnePMF (n - 2) (n - 1) ∧
              a ⟨n - 2, by omega⟩ = natIntervalAv distOnePMF n (n + 1) ∧
              a ⟨n - 1, by omega⟩ = natTailAv distOnePMF (n + 2))) ∧
          (α = Finset.univ.image (natCutpointMeans distOnePMF n (dyadicTailCutpointsA n)) ∨
            α = Finset.univ.image (natCutpointMeans distOnePMF n (dyadicTailCutpointsB n)))) := by
  have hp := isDyadicPrefixPermPMF_distOnePMF.isPosNatPMF
  have hsq := isDyadicPrefixPermPMF_distOnePMF.summable_mul_sq
  have hdy : ∀ j : ℕ, 3 ≤ j → distOnePMF j = (2 : ℝ)⁻¹ ^ j := fun _ hj ↦ distOnePMF_ge_three hj
  have hclass := @(tail_dyadic_optimal_classification hp (by omega : 1 ≤ 3) hdy
    (by omega : 3 + 2 ≤ n)).2
  have := isProbabilityMeasure_natPosMeasure hp
  obtain ⟨α₀, hopt₀⟩ := exists_isOptimalNMeans
    ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq) (by omega : 1 ≤ n)
  obtain ⟨a₀, ha₀, hα₀⟩ := exists_strictMono_enum_of_isOptimalNMeans hp hsq hopt₀
  have hpref₀ := prop_distOne_prefix_fixed hn hopt₀ ha₀ hα₀
  have hq : quantizationError n (natPosMeasure distOnePMF) =
      (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) :=
    (hclass hopt₀ ha₀ hα₀ hpref₀).1
  obtain ⟨hoptA, hoptB⟩ := isOptimalNMeans_dyadicTailCandidates hp (by omega : 1 ≤ 3) hdy
    (by omega : 3 + 2 ≤ n) hq
  refine ⟨hq, hoptA, hoptB, fun {α a} hopt ha hα ↦ ?_⟩
  have hpref := prop_distOne_prefix_fixed hn hopt ha hα
  obtain ⟨_, hmeans, hsets⟩ := hclass hopt ha hα hpref
  exact ⟨hpref, hmeans, hsets⟩

end Papers.arxiv_2305_02372
