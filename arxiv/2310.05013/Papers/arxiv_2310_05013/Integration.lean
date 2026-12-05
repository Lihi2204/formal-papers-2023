module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Hanxiang Shen, Weiguo Gao,
   Yingzhou Li, "Resource Efficient Boolean Function Solver on Quantum Computer",
   arXiv:2310.05013 (v1), https://arxiv.org/abs/2310.05013, DOI:
   https://doi.org/10.22331/q-2024-10-10-1500. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05013.ResourceAnalysis
public import Papers.arxiv_2310_05013.RandomizedGroverModel
public import Papers.arxiv_2310_05013.WCycleExamples
public import Papers.arxiv_2310_05013.OracleCompression
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Finset.Powerset

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Integration, Sampling, and Benchmark Parameter Verification

Final integration module uniting the W-cycle oracle, greedy segment compression, Grover
framework, and randomized Grover analysis of `arXiv:2310.05013v1` under standard Lean axioms:
1. Exact rounded Grover optimal iteration counts for `M = 1` and `N = 2^20, 2^25, 2^30`
   (Section 4, recording the exact rounded values `804, 4549, 25735` vs. `568, 3217, 12198`).
2. Uniform `q`-equation subset sampling as a `PMF` over `q`-element subsets and proof that every
   equation has identical marginal selection probability `q / R` (Section 4.1).
3. Boolean quadratic equation (BQE) term counts (`n (n + 1) / 2`), full parameter verification
   of Table 2 and the 25-qubit, 20-variable, 21-equation benchmark, the `< 16`-shot ceiling for
   an `80%` success threshold (Section 5), and the Section 6 `2^{m - 1}` saturation cap.
4. End-to-end compressed W-cycle Grover theorem on `QubitSpace (n + m)` and concrete 4-variable
   BQE solver verification with exact 1-step unit success probability.

## Main declarations

- **Section 4 optimal `K` bounds**: `groverOptimalIters_20_one`, `groverOptimalIters_25_one`,
  `groverOptimalIters_30_one`.
- **Uniform `q`-subset sampling**: `uniformGroupSamplingPMF`,
  `uniformGroupSamplingPMF_marginal_eq`, `uniformGroupSamplingPMF_unbiased`.
- **BQE, Table 2, shot ceiling, and Section 6 cap**: `bqeMaxTermCount`, `bqeMaxTermCount_eq`,
  `bqeMeanTermCount_eq`, `table2_params_verified`, `sec52_eighty_percent_shot_ceiling`,
  `sec52_eighty_percent_shot_ceiling_witness`, `oracleCapacity_max_erratum`.
- **End-to-end compressed W-cycle Grover solver**: `compressed_wCycleOracle_correct`,
  `compressed_wCycleOracle_grover_pow`, `compressed_wCycleOracle_grover_solve`,
  `example4VarBQE_end_to_end`.

## Source correspondence

From `main.tex`:
- Section 1 (`main.tex:216-219`), Section 5 (`main.tex:1573-1578`), Table 2 (`main.tex:1654-1684`):
  `bqeMaxTermCount`, `bqeMaxTermCount_eq`, `bqeMeanTermCount_eq`, `table2_params_verified`.
- Section 4 (`main.tex:1247-1249`, `1302-1308`): `groverOptimalIters_20_one`,
  `groverOptimalIters_25_one`, `groverOptimalIters_30_one`, `uniformGroupSamplingPMF`,
  `uniformGroupSamplingPMF_marginal_eq`, `uniformGroupSamplingPMF_unbiased`.
- Section 5.2 (`main.tex:1797-1799`): `sec52_eighty_percent_shot_ceiling`,
  `sec52_eighty_percent_shot_ceiling_witness`.
- Section 6 (`main.tex:1819-1822`): `oracleCapacity_max_erratum`.
- End-to-end pipeline (`main.tex:671-685, 803-919, 1144-1199`):
  `compressed_wCycleOracle_correct`, `compressed_wCycleOracle_grover_pow`,
  `compressed_wCycleOracle_grover_solve`, `example4VarBQE_end_to_end`.
-/

public section

namespace Papers.arxiv_2310_05013

open QuantumInformation

/-! ### Section 4: Exact Rounded Optimal Iteration Counts for `M = 1` -/

private lemma arcsin_gt_of_pos_lt_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    s < Real.arcsin s := by
  have hpos : 0 < Real.arcsin s := Real.arcsin_pos.mpr hs0
  simpa [Real.sin_arcsin (by linarith : -1 ≤ s) hs1.le] using Real.sin_lt hpos

private lemma arcsin_lt_of_sin_cube {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu0 : 0 < u)
    (hu_pi : u ≤ Real.pi / 2) (hsu : s ≤ u - u ^ 3 / 6) :
    Real.arcsin s < u := by
  have hsin_lt : Real.sin (Real.arcsin s) < Real.sin u := by
    rw [Real.sin_arcsin (by linarith) hs1]
    exact hsu.trans_lt (Real.sin_gt_sub_cube hu0)
  by_contra hle
  rw [not_lt] at hle
  have hmem1 : u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hu_pi⟩
  have hmem2 : Real.arcsin s ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    Real.arcsin_mem_Icc s
  have hmono := Real.strictMonoOn_sin.monotoneOn hmem1 hmem2 hle
  linarith

private lemma groverOptimalIters_eq_of_bounds {n M K : ℕ} (hM : 0 < M) (hMN : M < 2 ^ n)
    (hlo : 4 * (K : ℝ) * Real.arcsin (Real.sqrt ((M : ℝ) / (2 ^ n : ℝ))) ≤ Real.pi)
    (hhi : Real.pi < 4 * ((K : ℝ) + 1) * Real.arcsin (Real.sqrt ((M : ℝ) / (2 ^ n : ℝ)))) :
    groverOptimalIters n M = K := by
  set s : ℝ := Real.sqrt ((M : ℝ) / (2 ^ n : ℝ))
  set α : ℝ := Real.arcsin s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_lt1 : s < 1 := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [div_lt_one (by positivity)]
    exact_mod_cast hMN
  have hα_pos : 0 < α := Real.arcsin_pos.mpr hs_pos
  have harccos : Real.arccos s = Real.pi / 2 - α := Real.arccos_eq_pi_div_two_sub_arcsin s
  have hθ : groverAngle n M = 2 * α := by simp [groverAngle_def, s, α]
  set q : ℝ := Real.arccos s / groverAngle n M
  have hq_ge : (K : ℝ) - 1 / 2 ≤ q := by
    dsimp [q]; rw [harccos, hθ, le_div_iff₀ (by linarith)]; linarith
  have hq_lt : q < (K : ℝ) + 1 / 2 := by
    dsimp [q]; rw [harccos, hθ, div_lt_iff₀ (by linarith)]; linarith
  have hround : round q = (K : ℤ) :=
    round_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [groverOptimalIters_def]
  change Int.toNat (round q) = K
  rw [hround]
  rfl

/-- Exact optimal Grover iteration count for `N = 2^20` and `M = 1`: `K = 804 ≠ 568`. -/
theorem groverOptimalIters_20_one :
    groverOptimalIters 20 1 = 804 ∧ groverOptimalIters 20 1 ≠ 568 := by
  have hs_eq : Real.sqrt ((1 : ℝ) / (2 ^ 20 : ℝ)) = 1 / 1024 := by
    rw [show (1 : ℝ) / (2 ^ 20 : ℝ) = (1 / 1024 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set u : ℝ := (1 / 1024 : ℝ) + 1 / 10 ^ 9
  have hα_lt : Real.arcsin (Real.sqrt ((1 : ℝ) / (2 ^ 20 : ℝ))) < u := by
    rw [hs_eq]
    exact arcsin_lt_of_sin_cube (by norm_num) (by norm_num) (by norm_num)
      (by linarith [Real.pi_gt_d6]) (by dsimp [u]; norm_num)
  have hα_gt : (1 / 1024 : ℝ) < Real.arcsin (Real.sqrt ((1 : ℝ) / (2 ^ 20 : ℝ))) := by
    rw [hs_eq]
    exact arcsin_gt_of_pos_lt_one (by norm_num) (by norm_num)
  have hlo : 4 * (804 : ℝ) * Real.arcsin (Real.sqrt ((1 : ℝ) / (2 ^ 20 : ℝ))) ≤ Real.pi := by
    have h1 : 4 * (804 : ℝ) * u < 3.141592 := by dsimp [u]; norm_num
    nlinarith [hα_lt, Real.pi_gt_d6]
  have hhi : Real.pi < 4 * ((804 : ℝ) + 1) *
      Real.arcsin (Real.sqrt ((1 : ℝ) / (2 ^ 20 : ℝ))) := by
    have h1 : (3.141593 : ℝ) < 4 * ((804 : ℝ) + 1) * (1 / 1024) := by norm_num
    nlinarith [hα_gt, Real.pi_lt_d6]
  have hK : groverOptimalIters 20 1 = 804 :=
    groverOptimalIters_eq_of_bounds (by norm_num) (by norm_num)
      (by simpa using hlo) (by simpa using hhi)
  exact ⟨hK, by omega⟩

/-- Exact optimal Grover iteration count for `N = 2^25` and `M = 1`: `K = 4549 ≠ 3217`. -/
theorem groverOptimalIters_25_one :
    groverOptimalIters 25 1 = 4549 ∧ groverOptimalIters 25 1 ≠ 3217 := by
  have hs_eq : Real.sqrt ((1 : ℝ) / (2 ^ 25 : ℝ)) = 1 / (4096 * Real.sqrt 2) := by
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity), div_pow,
      one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt2_lo : (1.414213 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_hi : Real.sqrt 2 < (1.414214 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs_hi : Real.sqrt ((1 : ℝ) / (2 ^ 25 : ℝ)) < 1 / (4096 * 1.414213) := by
    rw [hs_eq]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hs_lo : 1 / (4096 * 1.414214) < Real.sqrt ((1 : ℝ) / (2 ^ 25 : ℝ)) := by
    rw [hs_eq]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hs_lt1 : Real.sqrt ((1 : ℝ) / (2 ^ 25 : ℝ)) < 1 :=
    hs_hi.trans (by norm_num)
  set u : ℝ := (1 / (4096 * 1.414213) : ℝ) + 1 / 10 ^ 9
  have hu_ineq : (1 / (4096 * 1.414213) : ℝ) ≤ u - u ^ 3 / 6 := by
    dsimp [u]
    norm_num
  have hα_lt : Real.arcsin (Real.sqrt ((1 : ℝ) / (2 ^ 25 : ℝ))) < u :=
    arcsin_lt_of_sin_cube (Real.sqrt_nonneg _) hs_lt1.le (by norm_num)
      (by linarith [Real.pi_gt_d6]) (by linarith [hs_hi, hu_ineq])
  have hα_gt : 1 / (4096 * 1.414214) < Real.arcsin (Real.sqrt ((1 : ℝ) / (2 ^ 25 : ℝ))) :=
    hs_lo.trans (arcsin_gt_of_pos_lt_one (Real.sqrt_pos.mpr (by positivity)) hs_lt1)
  have hlo : 4 * (4549 : ℝ) * Real.arcsin (Real.sqrt ((1 : ℝ) / (2 ^ 25 : ℝ))) ≤ Real.pi := by
    have h1 : 4 * (4549 : ℝ) * u < 3.141592 := by dsimp [u]; norm_num
    nlinarith [hα_lt, Real.pi_gt_d6]
  have hhi : Real.pi < 4 * ((4549 : ℝ) + 1) *
      Real.arcsin (Real.sqrt ((1 : ℝ) / (2 ^ 25 : ℝ))) := by
    have h1 : (3.141593 : ℝ) < 4 * ((4549 : ℝ) + 1) * (1 / (4096 * 1.414214)) := by norm_num
    nlinarith [hα_gt, Real.pi_lt_d6]
  have hK : groverOptimalIters 25 1 = 4549 :=
    groverOptimalIters_eq_of_bounds (by norm_num) (by norm_num)
      (by simpa using hlo) (by simpa using hhi)
  exact ⟨hK, by omega⟩

/-- Exact optimal Grover iteration count for `N = 2^30` and `M = 1`: `K = 25735 ≠ 12198`. -/
theorem groverOptimalIters_30_one :
    groverOptimalIters 30 1 = 25735 ∧ groverOptimalIters 30 1 ≠ 12198 := by
  have hs_eq : Real.sqrt ((1 : ℝ) / (2 ^ 30 : ℝ)) = 1 / 32768 := by
    rw [show (1 : ℝ) / (2 ^ 30 : ℝ) = (1 / 32768 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set u : ℝ := (1 / 32768 : ℝ) + 1 / 10 ^ 13
  have hα_lt : Real.arcsin (Real.sqrt ((1 : ℝ) / (2 ^ 30 : ℝ))) < u := by
    rw [hs_eq]
    exact arcsin_lt_of_sin_cube (by norm_num) (by norm_num) (by norm_num)
      (by linarith [Real.pi_gt_d6]) (by dsimp [u]; norm_num)
  have hα_gt : (1 / 32768 : ℝ) < Real.arcsin (Real.sqrt ((1 : ℝ) / (2 ^ 30 : ℝ))) := by
    rw [hs_eq]
    exact arcsin_gt_of_pos_lt_one (by norm_num) (by norm_num)
  have hlo : 4 * (25735 : ℝ) * Real.arcsin (Real.sqrt ((1 : ℝ) / (2 ^ 30 : ℝ))) ≤ Real.pi := by
    have h1 : 4 * (25735 : ℝ) * u < 3.141592 := by dsimp [u]; norm_num
    nlinarith [hα_lt, Real.pi_gt_d6]
  have hhi : Real.pi < 4 * ((25735 : ℝ) + 1) *
      Real.arcsin (Real.sqrt ((1 : ℝ) / (2 ^ 30 : ℝ))) := by
    have h1 : (3.141593 : ℝ) < 4 * ((25735 : ℝ) + 1) * (1 / 32768) := by norm_num
    nlinarith [hα_gt, Real.pi_lt_d6]
  have hK : groverOptimalIters 30 1 = 25735 :=
    groverOptimalIters_eq_of_bounds (by norm_num) (by norm_num)
      (by simpa using hlo) (by simpa using hhi)
  exact ⟨hK, by omega⟩

/-! ### Section 4.1: Uniform `q`-Equation Subset Sampling -/

private noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) : PMF α :=
  ⟨fun a ↦ if a ∈ s then (s.card : ENNReal)⁻¹ else 0, by
    have htsum : (∑' a : α, if a ∈ s then (s.card : ENNReal)⁻¹ else 0) = 1 := by
      rw [tsum_eq_sum (s := s) (fun a ha ↦ by simp [ha])]
      have hcongr : (∑ a ∈ s, if a ∈ s then (s.card : ENNReal)⁻¹ else 0) =
          ∑ _a ∈ s, (s.card : ENNReal)⁻¹ :=
        Finset.sum_congr rfl fun a ha ↦ by simp [ha]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (by simp [Nat.ne_of_gt hs.card_pos]) (by simp)]
    have hsum : HasSum (fun a : α ↦ if a ∈ s then (s.card : ENNReal)⁻¹ else 0)
        (∑' a : α, if a ∈ s then (s.card : ENNReal)⁻¹ else 0) :=
      Summable.hasSum CompleteLattice.summable
    rwa [htsum] at hsum⟩

private lemma uniformFinsetPMF_apply {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformFinsetPMF s hs a = if a ∈ s then (s.card : ENNReal)⁻¹ else 0 := rfl

/-- Uniform `PMF` over all `q`-element subsets of `{0, …, R - 1}` for selecting `q` distinct
equations per randomized Grover iteration. -/
noncomputable def uniformGroupSamplingPMF {R q : ℕ} (hq : q ≤ R) : PMF (Finset (Fin R)) :=
  uniformFinsetPMF ((Finset.univ : Finset (Fin R)).powersetCard q) (by
    obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq (by simpa using hq :
      q ≤ (Finset.univ : Finset (Fin R)).card)
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩⟩)

private lemma toReal_map_uniformFinsetPMF {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (hs : s.Nonempty) (f : α → β) (b : β) :
    ((uniformFinsetPMF s hs).map f b).toReal =
      ((s.filter (fun a ↦ f a = b)).card : ℝ) / (s.card : ℝ) := by
  have hmap : (uniformFinsetPMF s hs).map f b =
      ((s.filter (fun a ↦ f a = b)).card : ENNReal) * (s.card : ENNReal)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_sum (s := s)]
    · trans (∑ a ∈ s, if f a = b then (s.card : ENNReal)⁻¹ else 0)
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [uniformFinsetPMF_apply]
        by_cases h : f a = b
        · simp [ha, h]
        · have h' : b ≠ f a := Ne.symm h
          simp [h, h']
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · intro a ha
      rw [uniformFinsetPMF_apply]
      simp [ha]
  rw [hmap, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
  simp

/-- Exact marginal selection probability: under `uniformGroupSamplingPMF hq`, each equation index
`i : Fin R` is selected with probability `q / R`. -/
theorem uniformGroupSamplingPMF_marginal_eq {R q : ℕ} (hq : q ≤ R) (i : Fin R) :
    ((uniformGroupSamplingPMF hq).map (fun S : Finset (Fin R) ↦ decide (i ∈ S)) true).toReal =
      (q : ℝ) / (R : ℝ) := by
  rw [uniformGroupSamplingPMF, toReal_map_uniformFinsetPMF]
  have hden : ((Finset.univ : Finset (Fin R)).powersetCard q).card = R.choose q := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · have hnum : (((Finset.univ : Finset (Fin R)).powersetCard 0).filter
        (fun S ↦ decide (i ∈ S) = true)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      rw [Finset.card_eq_zero.mp hS.2]
      simp
    rw [hnum, hden]
    simp
  · have hbij : (((Finset.univ : Finset (Fin R)).powersetCard q).filter
        (fun S ↦ decide (i ∈ S) = true)).card =
        ((Finset.univ.erase i).powersetCard (q - 1)).card := by
      refine Finset.card_bij (fun S _ ↦ S.erase i) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powersetCard, decide_eq_true_eq] at hS ⊢
        exact ⟨Finset.erase_subset_erase i hS.1.1, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter, decide_eq_true_eq] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
      · intro T hT
        simp only [Finset.mem_powersetCard, Finset.subset_erase] at hT
        refine ⟨insert i T, ?_, Finset.erase_insert hT.1.2⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard, decide_eq_true_eq]
        exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hT.1.2, hT.2]; omega⟩,
          Finset.mem_insert_self i T⟩
    have hnum : (((Finset.univ : Finset (Fin R)).powersetCard q).filter
        (fun S ↦ decide (i ∈ S) = true)).card = (R - 1).choose (q - 1) := by
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    have hR_pos : 0 < R := Fin.pos i
    have hid_nat : R * (R - 1).choose (q - 1) = q * R.choose q := by
      obtain ⟨R', hR'⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
      obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      rw [hR', hq']
      simpa [Nat.add_sub_cancel, mul_comm] using (Nat.add_one_mul_choose_eq R' q')
    have hid : (R : ℝ) * ((R - 1).choose (q - 1) : ℝ) = (q : ℝ) * (R.choose q : ℝ) := by
      exact_mod_cast hid_nat
    have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
    have hch_ne : (R.choose q : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hq))
    rw [hnum, hden]
    field_simp [hR_ne, hch_ne]
    linarith [hid]

/-- Unbiasedness of `uniformGroupSamplingPMF`: every two equations `i, j : Fin R` have equal
selection probability in each iteration. -/
theorem uniformGroupSamplingPMF_unbiased {R q : ℕ} (hq : q ≤ R) (i j : Fin R) :
    ((uniformGroupSamplingPMF hq).map (fun S : Finset (Fin R) ↦ decide (i ∈ S)) true).toReal =
      ((uniformGroupSamplingPMF hq).map (fun S : Finset (Fin R) ↦ decide (j ∈ S)) true).toReal := by
  rw [uniformGroupSamplingPMF_marginal_eq hq i, uniformGroupSamplingPMF_marginal_eq hq j]

/-! ### Sections 1, 5, and 6: BQE Term Counts, Table 2, Shot Ceiling, and Capacity Cap -/

/-- Total number of linear and quadratic product terms in an `n`-variable Boolean quadratic
equation: `n + \binom{n}{2}`. -/
def bqeMaxTermCount (n : ℕ) : ℕ :=
  n + n.choose 2

theorem bqeMaxTermCount_def (n : ℕ) : bqeMaxTermCount n = n + n.choose 2 := by
  rfl

/-- Closed form `n + \binom{n}{2} = n(n + 1)/2` for the maximum BQE monomial count. -/
theorem bqeMaxTermCount_eq (n : ℕ) : bqeMaxTermCount n = n * (n + 1) / 2 := by
  have h : n + n.choose 2 = (n + 1).choose 2 := by
    simpa [Nat.choose_one_right] using (Nat.choose_succ_succ n 1).symm
  rw [bqeMaxTermCount_def, h, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Mean number of BQE product terms `(1/4) n (n + 1)` equals half of `bqeMaxTermCount n`. -/
theorem bqeMeanTermCount_eq (n : ℕ) :
    ((1 / 4 : ℝ) * (n : ℝ) * ((n : ℝ) + 1)) = (bqeMaxTermCount n : ℝ) / 2 := by
  rw [bqeMaxTermCount_eq]
  have hdvd : 2 ∣ n * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  rw [Nat.cast_div hdvd (by norm_num)]
  push_cast
  ring

/-- Verification of all `9` Table 2 parameter configurations `(n, m, ℓ, q)` and the Section 1
`25`-qubit (`n = 20, m = 5`) `21`-equation solver capacity (`F_5^{(2)} = 11`, `2 F_5^{(2)} ≥ 21`,
`F_5^{(3)} = 15`, `F_5^{(4)} = 16`). -/
theorem table2_params_verified :
    oracleCapacity 1 7 = 7 ∧
      oracleCapacity 2 4 = 7 ∧
      7 ≤ oracleCapacity 2 5 ∧
      oracleCapacity 2 5 = 11 ∧
      oracleCapacity 3 5 = 15 ∧
      oracleCapacity 2 6 = 16 ∧
      oracleCapacity 4 5 = 16 ∧
      20 + 5 = 25 ∧
      21 ≤ 2 * oracleCapacity 2 5 := by
  rw [cor_oraclecapacity (by decide) (by decide),
    cor_oraclecapacity (by decide) (by decide),
    cor_oraclecapacity (by decide) (by decide),
    cor_oraclecapacity (by decide) (by decide),
    cor_oraclecapacity (by decide) (by decide),
    cor_oraclecapacity (by decide) (by decide)]
  decide

/-- Section 5.2 `80%` shot-count ceiling (`\varepsilon = 1/5`): if single-shot success probability
is bounded by `p ≤ p_max` satisfying `1/5 ≤ (1 - p_max) ^ 15`, then achieving `> 80%`
multi-shot success requires `16 ≤ J` shots. -/
theorem sec52_eighty_percent_shot_ceiling {p p_max : ℝ} {J : ℕ}
    (hp_max0 : 0 ≤ p_max) (hp : p ≤ p_max) (hp_max1 : p_max ≤ 1)
    (hfail15 : (1 / 5 : ℝ) ≤ (1 - p_max) ^ 15)
    (hsucc : multiShotSuccessProb p J > 1 - (1 / 5 : ℝ)) :
    16 ≤ J :=
  lt_shots_of_le_ceiling_of_multiShotSuccessProb_gt hp_max0 hp hp_max1 hfail15 hsucc

/-- Concrete Section 5.2 witness at `p_max = 1 / 10` (`(9 / 10) ^ 15 > 1 / 5`): any shot count
`J < 16` fails to exceed `80%` success (`4 / 5`). -/
theorem sec52_eighty_percent_shot_ceiling_witness {p : ℝ} {J : ℕ}
    (hp : p ≤ 1 / 10) (hJ : J < 16) :
    ¬ (multiShotSuccessProb p J > 1 - (1 / 5 : ℝ)) := by
  intro hsucc
  have h16 := sec52_eighty_percent_shot_ceiling (by norm_num) hp (by norm_num)
    (by norm_num : (1 / 5 : ℝ) ≤ (1 - (1 / 10 : ℝ)) ^ 15) hsucc
  omega

/-- Section 6 capacity upper bound: for `m ≥ 1`, `oracleCapacity ℓ m ≤ 2 ^ (m - 1) < 2 ^ m` for
every recursion level `ℓ : ℕ`, refuting the overstated `2^m` maximum in Section 6. -/
theorem oracleCapacity_max_erratum {ℓ m : ℕ} (hm : 1 ≤ m) :
    oracleCapacity ℓ m ≤ 2 ^ (m - 1) ∧ 2 ^ (m - 1) < 2 ^ m := by
  refine ⟨?_, Nat.pow_lt_pow_right (by decide) (by omega)⟩
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · rw [cor_oraclecapacity hℓ hm]
    split_ifs
    · exact le_rfl
    · rw [← Nat.sum_range_choose (m - 1)]
      exact Finset.sum_le_sum_of_subset fun x hx ↦
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)

/-! ### End-to-End Compressed W-Cycle Grover Solver and 4-Variable BQE Verification -/

private lemma bornProb_ancillaZeroEmbed_append {n m : ℕ} (v : QubitSpace n) (x : Fin n → Bool) :
    bornProb (ancillaZeroEmbed n m v) (Fin.append x (fun _ ↦ false)) = bornProb v x := by
  rw [bornProb_apply, bornProb_apply, ancillaZeroEmbed_apply]
  have hsp : splitBitsEquiv n m (Fin.append x (fun _ ↦ false)) = (x, fun _ ↦ false) := by
    rw [← splitBitsEquiv_symm_apply, Equiv.apply_symm_apply]
  simp [hsp]

/-- Segment-compressed `wCycleOracle` preserves exact phase-oracle semantics and never increases
gate count. -/
theorem compressed_wCycleOracle_correct {n m ℓ R : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (hR : R ≤ oracleCapacity ℓ m) :
    let c := compressOracleSegments n m (wCycleOracle n m ℓ (List.ofFn fs))
    c.length ≤ (wCycleOracle n m ℓ (List.ofFn fs)).length ∧
      ∀ x : Fin n → Bool,
        evalCircuit c (jointKet x (fun _ ↦ false)) =
          (if x ∈ solutionSet fs then (-1 : ℂ) else 1) • jointKet x (fun _ ↦ false) := by
  intro c
  refine ⟨length_compressOracleSegments_le n m _, fun x ↦ ?_⟩
  dsimp [c]
  rw [evalCircuit_compressOracleSegments, wCycleOracle_correct hℓ hm fs hR x]

/-- Iterating Grover's algorithm on `QubitSpace (n + m)` using the compressed W-cycle oracle
`compressOracleSegments n m (wCycleOracle n m ℓ (List.ofFn fs))` preserves the clean ancilla
state `|0^m⟩` and tracks `groverOperator (solutionSet fs)` on `QubitSpace n`. -/
theorem compressed_wCycleOracle_grover_pow {n m ℓ R : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (hR : R ≤ oracleCapacity ℓ m) (k : ℕ)
    (v : QubitSpace n) :
    let c := compressOracleSegments n m (wCycleOracle n m ℓ (List.ofFn fs))
    (((evalCircuit c).trans (liftVariableUnitary n m (diffusionOp n))) ^ k)
        (ancillaZeroEmbed n m v) =
      ancillaZeroEmbed n m (((groverOperator (solutionSet fs)) ^ k) v) := by
  intro c
  dsimp [c]
  rw [evalCircuit_compressOracleSegments]
  exact wCycleOracle_grover_pow hℓ hm fs hR k v

/-- End-to-end compressed W-cycle Grover solver theorem: initializing `QubitSpace (n + m)` in
`ancillaZeroEmbed n m (uniformState n)` and applying `groverOptimalIters n (solutionSet fs).card`
iterations using the compressed W-cycle oracle achieves total solution measurement probability at
least `1 - |(solutionSet fs)| / 2^n` with clean `|0^m⟩` ancillae. -/
theorem compressed_wCycleOracle_grover_solve {n m ℓ R : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (hR : R ≤ oracleCapacity ℓ m)
    (hpos : 0 < (solutionSet fs).card) (hlt : (solutionSet fs).card < 2 ^ n) :
    let c := compressOracleSegments n m (wCycleOracle n m ℓ (List.ofFn fs))
    let K := groverOptimalIters n (solutionSet fs).card
    1 - ((solutionSet fs).card : ℝ) / (2 ^ n : ℝ) ≤
      ∑ x ∈ solutionSet fs,
        bornProb ((((evalCircuit c).trans (liftVariableUnitary n m (diffusionOp n))) ^ K)
          (ancillaZeroEmbed n m (uniformState n))) (Fin.append x (fun _ ↦ false)) := by
  intro c K
  have hpow := compressed_wCycleOracle_grover_pow hℓ hm fs hR K (uniformState n)
  dsimp only [c, K] at hpow ⊢
  rw [hpow]
  simp_rw [bornProb_ancillaZeroEmbed_append]
  rw [grover_solution_prob hpos hlt]
  exact groverOptimalIters_prob_ge hpos hlt

/-- End-to-end concrete verification on `example4VarBQE` (`n = 4, R = 4`): a level-`2` W-cycle
oracle uses only `m = 3` ancillae (`oracleCapacity 2 3 = 4`, `14` function-controlled blocks),
identifies the `4`-element solution set `{0000, 0101, 0110, 1110}`, requires `K = 1` optimal
Grover iteration, and succeeds with exact probability `1` under `compressOracleSegments`. -/
theorem example4VarBQE_end_to_end :
    let S := solutionSet example4VarBQE
    let c := compressOracleSegments 4 3 (wCycleOracle 4 3 2 (List.ofFn example4VarBQE))
    oracleCapacity 2 3 = 4 ∧
      (wCycleOracleBlocks 4 3 2 (List.ofFn example4VarBQE)).countP WCycleBlock.isFuncCtrlNot =
        14 ∧
      S = {![false, false, false, false], ![false, true, false, true],
        ![false, true, true, false], ![true, true, true, false]} ∧
      S.card = 4 ∧
      groverOptimalIters 4 S.card = 1 ∧
      (∑ x ∈ S, bornProb (((evalCircuit c).trans (liftVariableUnitary 4 3 (diffusionOp 4)))
        (ancillaZeroEmbed 4 3 (uniformState 4))) (Fin.append x (fun _ ↦ false))) = 1 := by
  intro S c
  have hcap : oracleCapacity 2 3 = 4 := by
    rw [cor_oraclecapacity (by decide) (by decide)]; decide
  have hblocks :
      (wCycleOracleBlocks 4 3 2 (List.ofFn example4VarBQE)).countP WCycleBlock.isFuncCtrlNot = 14 :=
    by rw [wCycleOracleBlocks_count, cor_oracledepth_repaired (by decide) (by decide)]; decide
  have hS_eq : S = {![false, false, false, false], ![false, true, false, true],
      ![false, true, true, false], ![true, true, true, false]} := by
    have hall4 : ∀ P : Fin 4 → Prop, (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P ↦
      ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ j ↦ by
        fin_cases j <;> assumption⟩
    ext x
    have hx : x = ![x 0, x 1, x 2, x 3] := by ext i; fin_cases i <;> rfl
    rw [hx]
    simp only [S, mem_solutionSet_iff, isSystemSolution_iff, hall4,
      example4VarBQE_def, evalBoolPoly_add, evalBoolPoly_mul, evalBoolPoly_X,
      BooleanFunction.boolEquivZMod2_apply, Finset.mem_insert, Finset.mem_singleton]
    generalize x 0 = b0; generalize x 1 = b1; generalize x 2 = b2; generalize x 3 = b3
    revert b0 b1 b2 b3
    decide
  have hcard : S.card = 4 := by rw [hS_eq]; decide
  have hangle : groverAngle 4 4 = Real.pi / 3 := by
    rw [groverAngle_def, show ((4 : ℕ) : ℝ) / (2 ^ 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), ← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  have hK : groverOptimalIters 4 S.card = 1 := by
    rw [hcard, groverOptimalIters_def,
      show ((4 : ℕ) : ℝ) / (2 ^ 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.arccos_eq_pi_div_two_sub_arcsin,
      ← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]), hangle]
    have hq : (Real.pi / 2 - Real.pi / 6) / (Real.pi / 3) = 1 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      ring
    rw [hq]
    simp
  have hprob :
      (∑ x ∈ S, bornProb (((evalCircuit c).trans (liftVariableUnitary 4 3 (diffusionOp 4)))
        (ancillaZeroEmbed 4 3 (uniformState 4))) (Fin.append x (fun _ ↦ false))) = 1 := by
    have hpow1 := compressed_wCycleOracle_grover_pow (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)
      example4VarBQE (by rw [hcap]) 1 (uniformState 4)
    simp only [pow_one] at hpow1
    dsimp only [c, S] at hpow1 ⊢
    rw [hpow1]
    simp_rw [bornProb_ancillaZeroEmbed_append]
    rw [← pow_one (groverOperator (solutionSet example4VarBQE)),
      grover_solution_prob (by rw [hcard]; norm_num) (by rw [hcard]; norm_num) 1, hcard, hangle]
    have hpi2 : (2 * ((1 : ℕ) : ℝ) + 1) / 2 * (Real.pi / 3) = Real.pi / 2 := by
      norm_num
    rw [hpi2, Real.sin_pi_div_two]
    norm_num
  exact ⟨hcap, hblocks, hS_eq, hcard, hK, hprob⟩

end Papers.arxiv_2310_05013
