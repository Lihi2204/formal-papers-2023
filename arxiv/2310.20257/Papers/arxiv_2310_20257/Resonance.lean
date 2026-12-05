module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Aistleitner, Lorenz Frühwirth,
   Joscha Prochno, "Diophantine conditions in the law of the iterated logarithm for lacunary
   systems", arXiv:2310.20257, https://arxiv.org/abs/2310.20257, DOI:
   https://doi.org/10.1007/s00440-024-01272-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20257.BlockMartingale
public import Papers.arxiv_2310_20257.SlowPhaseDiscretization

public import PaperLib.Probability.CentralLimitTheorem.DyadicBerryEsseen
import PaperLib.Probability.GaussianTail.GordonBirnbaum
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Resonant Gaussian Tail Bounds and Borel–Cantelli Divergence

This module formalizes the near-zero resonant interval analysis, main-term Berry–Esseen Gaussian
lower bound, `i^{-2}` slow-phase defect tail bounds, and second Borel–Cantelli divergence in
Section 4 of Christoph Aistleitner, Lorenz Frühwirth, and Joscha Prochno, *Diophantine conditions
in the law of the iterated logarithm for lacunary systems*
(`arXiv:2310.20257`, `LiL_Lacunary.tex`, lines 593–692) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20257.image_sub_blockEnd_block`,
  `Papers.arxiv_2310_20257.volumeReal_Icc_cutoffExp_cosSum_block_eq_image`,
  `Papers.arxiv_2310_20257.volumeReal_Icc_one_cosSum_block_eq_Icc`,
  `Papers.arxiv_2310_20257.volumeReal_Icc_cutoffExp_cosSum_block_eq_sum_cells`,
  `Papers.arxiv_2310_20257.volumeReal_Icc_cutoffExp_cosSum_block_eq_Icc`: dyadic periodicity
  identities reducing the exceedance measure of `∑_{k ∈ Δ_i} cos(2π 2^k x)` on `[0, 2^{-h_i}]`
  to `2^{-h_i}` times the `[0, 1]` exceedance measure of `∑_{k=1}^{R^i} cos(2π 2^k x)`.
* `Papers.arxiv_2310_20257.eventually_mainCosine_tail_lt_literal_bound`,
  `Papers.arxiv_2310_20257.not_eventually_literal_lower_bound_p`,
  `Papers.arxiv_2310_20257.exists_counterexample_literal_lower_bound_p`,
  `Papers.arxiv_2310_20257.eventually_mainCosine_tail_ge`: asymptotic reversal and explicit
  counterexample on `(ε = 1 / 2, K = 1, d = chooseD (1 / 2) 1, R = chooseR (1 / 2))` for the
  literal `i^{-1 + ε / 2}` bound, paired with the repaired lower bound
  `1 / (i : ℝ) ^ (1 - ε / 4)`.
* `Papers.arxiv_2310_20257.eventually_cosDefect_tail_le`,
  `Papers.arxiv_2310_20257.eventually_sinDefect_tail_le`: `1 / (i : ℝ) ^ 2` upper bounds on
  `[0, 2^{-h_i}]` for the repaired factor-`2` cosine-squared defect sum and the sine defect sum.
* `Papers.arxiv_2310_20257.blockSumNu_eq_decomp`,
  `Papers.arxiv_2310_20257.eventually_volumeReal_blockSumNu_ge`,
  `Papers.arxiv_2310_20257.eventually_volumeReal_blockEventA_ge`,
  `Papers.arxiv_2310_20257.not_summable_volumeReal_blockEventA_succ`,
  `Papers.arxiv_2310_20257.tsum_volume_blockEventA_succ_eq_top`,
  `Papers.arxiv_2310_20257.ae_frequently_mem_blockEventA`,
  `Papers.arxiv_2310_20257.ae_limsup_abs_blockCondExpZ_ge`,
  `Papers.arxiv_2310_20257.ae_frequently_abs_blockCondExpZ_ge`,
  `Papers.arxiv_2310_20257.ae_limsup_abs_blockSumY_ge`,
  `Papers.arxiv_2310_20257.ae_frequently_abs_blockSumY_ge`,
  `Papers.arxiv_2310_20257.exists_resonance_witness_half`: tail-probability lower bounds
  `1 / i^{1 - ε / 4} - 2 / i^2`, series divergence `∑_i λ(A_{i+1}) = ∞`, unconditional
  almost-everywhere iterated-logarithm lower bounds for `Z_i` and `Y_i`, and active witness.

## Source correspondence

* `arXiv:2310.20257`, `LiL_Lacunary.tex`, Section 4
  (`\label{sec_LIL}`):
  - Periodicity reduction on `[0, 2^{-h_i}]` (lines 601–609):
    `Papers.arxiv_2310_20257.volumeReal_Icc_cutoffExp_cosSum_block_eq_image`,
    `Papers.arxiv_2310_20257.volumeReal_Icc_cutoffExp_cosSum_block_eq_sum_cells`,
    `Papers.arxiv_2310_20257.volumeReal_Icc_cutoffExp_cosSum_block_eq_Icc`.
  - Main-term Berry–Esseen lower bound `\label{lower_bound_p}` (lines 610–617):
    `Papers.arxiv_2310_20257.eventually_mainCosine_tail_lt_literal_bound`,
    `Papers.arxiv_2310_20257.exists_counterexample_literal_lower_bound_p`,
    `Papers.arxiv_2310_20257.eventually_mainCosine_tail_ge`.
  - Defect tail bounds on `[0, 2^{-h_i}]` (lines 659–683):
    `Papers.arxiv_2310_20257.eventually_cosDefect_tail_le`,
    `Papers.arxiv_2310_20257.eventually_sinDefect_tail_le`.
  - Block tail lower bound, divergence `\label{measure_diverges}`, and `\label{to_show_2}` /
    `\label{to_show}` (lines 684–692):
    `Papers.arxiv_2310_20257.eventually_volumeReal_blockSumNu_ge`,
    `Papers.arxiv_2310_20257.eventually_volumeReal_blockEventA_ge`,
    `Papers.arxiv_2310_20257.not_summable_volumeReal_blockEventA_succ`,
    `Papers.arxiv_2310_20257.tsum_volume_blockEventA_succ_eq_top`,
    `Papers.arxiv_2310_20257.ae_limsup_abs_blockCondExpZ_ge`,
    `Papers.arxiv_2310_20257.ae_limsup_abs_blockSumY_ge`.

## Formalization notes

* `arXiv:2310.20257`, `LiL_Lacunary.tex`, Section 4, lines 612–616
  (`\label{lower_bound_p}`): Normalizing
  `∑_{k=1}^{R^i} cos(2π 2^k x) ≥ (√ε / 2) √(2 R^i log log R^i)` into unit-variance form
  `√2 ∑_{k=1}^{R^i} R^{-i / 2} cos(2π 2^k x) ≥ y_i` yields `y_i = √(ε log log R^i)`, whereas
  line 613 omits the factor `2` inside `Φ` and writes `(√ε / 2) √(log log R^i)`. Since
  `exp(-y_i^2 / 2) = (i log R)^{-ε / 2}` and `2^{-h_i} ≤ (10 d 2^d ⌈i^{1-ε}⌉)⁻¹ ≤ i^{-1 + ε}`,
  Gordon's upper bound implies that the left-hand side of `\label{lower_bound_p}` is
  `O(i^{-(1 - ε / 2)} / √(log i)) = o(i^{-(1 - ε / 2)})`, strictly smaller than
  `i^{-(1 - ε / 2)}` for all sufficiently large `i`
  (`Papers.arxiv_2310_20257.eventually_mainCosine_tail_lt_literal_bound` and
  `Papers.arxiv_2310_20257.exists_counterexample_literal_lower_bound_p`). Using
  `2^{-h_i} ≥ i^{-1 + 5ε / 6}` together with
  `1 - Φ(y_i) ≥ (4 y_i exp(y_i^2 / 2))⁻¹ ≥ 2 i^{-7ε / 12}` yields the divergence-preserving
  lower bound `1 / i^{1 - ε / 4}` (`Papers.arxiv_2310_20257.eventually_mainCosine_tail_ge`).
* Incorporates the restored factor `2` in the cosine-squared defect sum from
  `Papers.arxiv_2310_20257.sum_block_dyadicCosinePoly_nu_decomp` inside
  `Papers.arxiv_2310_20257.eventually_cosDefect_tail_le`, since `10 d ≥ 3` absorbs the factor
  `2` into the `O(i^{-9 / 2})` Gaussian tail.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2310_20257

export ProbabilityTheory (sSup_abs_volumeReal_Ioo_dyadicCosSum_lt_sub_cdf_le)

/-! ### 1. Periodicity Identities on `[0, 2^{-h_i}]` -/

private lemma dyadicCosSum_inv_sqrt_two (s : Finset ℕ) (x : ℝ) :
    dyadicCosSum (fun _ ↦ (Real.sqrt 2)⁻¹) s x =
      ∑ k ∈ s, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x) := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  simp only [dyadicCosSum_apply, ← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ hs2, one_mul]

private lemma dyadicTrigSum_inv_sqrt_two (s : Finset ℕ) (x : ℝ) :
    dyadicTrigSum (fun _ ↦ (Real.sqrt 2)⁻¹) 0 s x =
      ∑ k ∈ s, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x) := by
  rw [dyadicTrigSum_zero_phase, dyadicCosSum_inv_sqrt_two]

private lemma volumeReal_Icc_one_cosSum_eq_image {s : Finset ℕ} (m : ℕ)
    (hm : ∀ k ∈ s, m ≤ k) (t : ℝ) :
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
        t ≤ ∑ k ∈ s, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} =
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
        t ≤ ∑ k ∈ s.image (· - m), Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} := by
  let c₀ : ℕ → ℝ := fun _ ↦ (Real.sqrt 2)⁻¹
  let g : ℝ → ℝ := dyadicTrigSum c₀ 0 (s.image (· - m))
  have hshift : dyadicTrigSum c₀ 0 s = fun x : ℝ ↦ g (((2 ^ m : ℕ) : ℝ) * x) := by
    ext x; dsimp [g, c₀]; rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (dyadicTrigSum_shift_mul_two_pow c₀ 0 m hm x).symm
  have hid : IdentDistrib (dyadicTrigSum c₀ 0 s) g
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [hshift]
    exact identDistrib_mul_restrict_Icc_of_periodic_one
      (continuous_dyadicTrigSum _ _ _).aemeasurable
      (periodic_one_dyadicTrigSum _ _ _) (Nat.two_pow_pos m)
  have hmeas_eq := hid.measure_mem_eq (s := Set.Ici t) measurableSet_Ici
  rw [Measure.restrict_apply' measurableSet_Icc,
    Measure.restrict_apply' measurableSet_Icc] at hmeas_eq
  have hset1 : (dyadicTrigSum c₀ 0 s ⁻¹' Set.Ici t ∩ Set.Icc (0 : ℝ) 1) =
      {x ∈ Set.Icc (0 : ℝ) 1 | t ≤ ∑ k ∈ s, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} := by
    ext x; simp [c₀, dyadicCosSum_inv_sqrt_two, and_comm]
  have hset2 : (g ⁻¹' Set.Ici t ∩ Set.Icc (0 : ℝ) 1) =
      {x ∈ Set.Icc (0 : ℝ) 1 |
        t ≤ ∑ k ∈ s.image (· - m), Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} := by
    ext x; simp [g, c₀, dyadicCosSum_inv_sqrt_two, and_comm]
  rw [hset1, hset2] at hmeas_eq
  exact congrArg ENNReal.toReal hmeas_eq

/-- Shifting `block R i` down by `blockEnd R (i - 1)` produces `Finset.Icc 1 (R ^ i)` whenever
`1 ≤ i`. -/
theorem image_sub_blockEnd_block (R : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (block R i).image (· - blockEnd R (i - 1)) = Finset.Icc 1 (R ^ i) := by
  have hend : blockEnd R i = blockEnd R (i - 1) + R ^ i := by
    conv_lhs => rw [← Nat.sub_add_cancel hi, blockEnd_succ, Nat.sub_add_cancel hi]
  ext j; simp only [Finset.mem_image, mem_block_iff, Finset.mem_Icc, hend]
  refine ⟨fun ⟨k, ⟨_, hk1, hk2⟩, hjk⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hj1, hj2⟩ ↦ ?_⟩
  exact ⟨blockEnd R (i - 1) + j, ⟨hi, by omega, by omega⟩, by omega⟩

/-- Dyadic periodicity identity on `[0, 2^{-h_i}]`: when `2 ≤ R` and
`cutoffExp d ε i ≤ R ^ (i - 1)`, the exceedance measure of `∑_{k ∈ Δ_i} cos(2π 2^k x)` on
`[0, 2^{-h_i}]` equals `2^{-h_i}` times the `[0, 1]` measure of the shifted block sum. -/
theorem volumeReal_Icc_cutoffExp_cosSum_block_eq_image {R : ℕ} (hR : 2 ≤ R) {d i : ℕ} {ε : ℝ}
    (hle : cutoffExp d ε i ≤ R ^ (i - 1)) (t : ℝ) :
    volume.real {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) |
        t ≤ ∑ k ∈ block R i, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} =
      (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) *
        volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
          t ≤ ∑ k ∈ (block R i).image (· - cutoffExp d ε i),
            Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} := by
  have hh : ∀ k ∈ block R i, cutoffExp d ε i ≤ k := fun k hk ↦
    hle.trans (pow_sub_one_le_of_mem_block hR hk)
  have hper := volumeReal_Icc_zero_inv_two_pow_dyadicTrigSum
    (fun _ ↦ (Real.sqrt 2)⁻¹) 0 (cutoffExp d ε i) hh (fun y ↦ t ≤ y)
  simp only [dyadicTrigSum_inv_sqrt_two] at hper
  rwa [zpow_neg, zpow_natCast]

/-- On `[0, 1]`, the exceedance measure of `∑_{k ∈ Δ_i} cos(2π 2^k x)` equals that of
`∑_{k=1}^{R^i} cos(2π 2^k x)` for every `1 ≤ i`. -/
theorem volumeReal_Icc_one_cosSum_block_eq_Icc (R : ℕ) {i : ℕ} (hi : 1 ≤ i) (t : ℝ) :
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
        t ≤ ∑ k ∈ block R i, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} =
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
        t ≤ ∑ k ∈ Finset.Icc 1 (R ^ i), Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} := by
  have hm : ∀ k ∈ block R i, blockEnd R (i - 1) ≤ k := fun k hk ↦ (mem_block_iff.mp hk).2.1.le
  rw [volumeReal_Icc_one_cosSum_eq_image (blockEnd R (i - 1)) hm t, image_sub_blockEnd_block R hi]

private lemma sum_volumeReal_dyadicCells_eq_Icc {M : ℕ} (hM : 1 ≤ M) {Q : ℝ → Prop}
    (hQ : MeasurableSet {x : ℝ | Q x}) :
    ∑ a ∈ Finset.range M, volume.real
        {x ∈ Set.Icc ((a : ℝ) / (M : ℝ)) (((a : ℝ) + 1) / (M : ℝ)) | Q x} =
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 | Q x} := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hIco_eq (u v : ℝ) : volume {x ∈ Set.Ico u v | Q x} = volume {x ∈ Set.Icc u v | Q x} :=
    measure_congr ((MeasureTheory.Ico_ae_eq_Icc (a := u) (b := v)).inter .rfl)
  let F : ℕ → Set ℝ := fun a ↦
    {x ∈ Set.Ico ((a : ℝ) / (M : ℝ)) (((a : ℝ) + 1) / (M : ℝ)) | Q x}
  have hdisj : (↑(Finset.range M) : Set ℕ).PairwiseDisjoint F := fun a _ b _ hab ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · linarith [hxa.1.2, hxb.1.1, div_le_div_of_nonneg_right (by exact_mod_cast hlt :
        (a : ℝ) + 1 ≤ (b : ℝ)) hMR.le]
    · linarith [hxb.1.2, hxa.1.1, div_le_div_of_nonneg_right (by exact_mod_cast hgt :
        (b : ℝ) + 1 ≤ (a : ℝ)) hMR.le]
  have hunion : (⋃ a ∈ Finset.range M, F a) = {x ∈ Set.Ico (0 : ℝ) 1 | Q x} := by
    ext x; simp only [Set.mem_iUnion, Finset.mem_range, F, Set.mem_Ico]
    refine ⟨fun ⟨a, ha, ⟨h1, h2⟩, hq⟩ ↦ ⟨⟨(div_nonneg (Nat.cast_nonneg a) hMR.le).trans h1,
      h2.trans_le ((div_le_one hMR).mpr (by exact_mod_cast ha))⟩, hq⟩, fun ⟨⟨hx0, hx1⟩, hq⟩ ↦ ?_⟩
    refine ⟨⌊(M : ℝ) * x⌋₊, (Nat.floor_lt (by positivity)).mpr (by nlinarith), ⟨?_, ?_⟩, hq⟩
    · rw [div_le_iff₀ hMR, mul_comm]; exact Nat.floor_le (by positivity)
    · rw [lt_div_iff₀ hMR, mul_comm]; exact Nat.lt_floor_add_one _
  have hfin (a : ℕ) : volume (F a) ≠ ∞ := by
    have hsub : F a ⊆ Set.Ico ((a : ℝ) / (M : ℝ)) (((a : ℝ) + 1) / (M : ℝ)) := fun _ hx ↦ hx.1
    exact lt_top_iff_ne_top.mp ((measure_mono hsub).trans_lt measure_Ico_lt_top)
  have hsum_vol : ∑ a ∈ Finset.range M, volume (F a) = volume {x ∈ Set.Ico (0 : ℝ) 1 | Q x} := by
    rw [← hunion, measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ico.inter hQ]
  simp_rw [measureReal_def, ← hIco_eq]
  change ∑ a ∈ Finset.range M, (volume (F a)).toReal = (volume {x ∈ Set.Ico 0 1 | Q x}).toReal
  rw [← ENNReal.toReal_sum fun a _ ↦ hfin a, hsum_vol]

/-- Periodicity reduction on `[0, 2^{-h_i}]` to `Finset.Icc 1 (R ^ i)`: for `2 ≤ R`, `1 ≤ i`,
and `cutoffExp d ε i ≤ R ^ (i - 1)`, the exceedance measure on `[0, 2^{-h_i}]` equals `2^{-h_i}`
times the `[0, 1]` exceedance measure of `∑_{k=1}^{R^i} cos(2π 2^k x)`. -/
theorem volumeReal_Icc_cutoffExp_cosSum_block_eq_Icc {R i : ℕ} (hR : 2 ≤ R) (hi : 1 ≤ i)
    {d : ℕ} {ε : ℝ} (hle : cutoffExp d ε i ≤ R ^ (i - 1)) (t : ℝ) :
    volume.real {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) |
        t ≤ ∑ k ∈ block R i, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} =
      (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) *
        volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
          t ≤ ∑ k ∈ Finset.Icc 1 (R ^ i), Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} := by
  have hh : ∀ k ∈ block R i, cutoffExp d ε i ≤ k := fun k hk ↦
    hle.trans (pow_sub_one_le_of_mem_block hR hk)
  rw [volumeReal_Icc_cutoffExp_cosSum_block_eq_image hR hle t,
    ← volumeReal_Icc_one_cosSum_eq_image (cutoffExp d ε i) hh t,
    volumeReal_Icc_one_cosSum_block_eq_Icc R hi t]

/-- Equipartition cell-sum form of the `[0, 2^{-h_i}]` periodicity identity across the `2^{h_i}`
dyadic intervals `[a / 2^{h_i}, (a + 1) / 2^{h_i}]`. -/
theorem volumeReal_Icc_cutoffExp_cosSum_block_eq_sum_cells {R i : ℕ} (hR : 2 ≤ R) (hi : 1 ≤ i)
    {d : ℕ} {ε : ℝ} (hle : cutoffExp d ε i ≤ R ^ (i - 1)) (t : ℝ) :
    volume.real {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) |
        t ≤ ∑ k ∈ block R i, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} =
      (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) *
        ∑ a ∈ Finset.range (2 ^ cutoffExp d ε i),
          volume.real {x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ cutoffExp d ε i)
              (((a : ℝ) + 1) / (2 : ℝ) ^ cutoffExp d ε i) |
            t ≤ ∑ k ∈ Finset.Icc 1 (R ^ i), Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} := by
  rw [volumeReal_Icc_cutoffExp_cosSum_block_eq_Icc hR hi hle t]; congr 1
  have hcont : Continuous
      (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 (R ^ i), Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)) := by
    fun_prop
  have hsum := sum_volumeReal_dyadicCells_eq_Icc
    (Q := fun x ↦ t ≤ ∑ k ∈ Finset.Icc 1 (R ^ i), Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x))
    (Nat.one_le_two_pow (n := cutoffExp d ε i)) (hcont.measurable measurableSet_Ici)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hsum
  exact hsum.symm

/-! ### 2. Main-Term Berry–Esseen Bounds and Erratum Refutation -/

private lemma cosSum_ge_threshold_iff {R : ℕ} (hR : 1 ≤ R) (i : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (L : ℝ) (s : Finset ℕ) (x : ℝ) :
    (Real.sqrt ε / 2) * Real.sqrt (2 * (R : ℝ) ^ i * L) ≤
        ∑ k ∈ s, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x) ↔
      Real.sqrt (ε * L) ≤ dyadicCosSum (fun _ ↦ (Real.sqrt ((R : ℝ) ^ i))⁻¹) s x := by
  have hRi_pos : (0 : ℝ) < (R : ℝ) ^ i := by positivity
  have hsqRi_pos : 0 < Real.sqrt ((R : ℝ) ^ i) := Real.sqrt_pos.mpr hRi_pos
  have hfac_pos : 0 < Real.sqrt 2 * (Real.sqrt ((R : ℝ) ^ i))⁻¹ := by positivity
  have hlhs : (Real.sqrt 2 * (Real.sqrt ((R : ℝ) ^ i))⁻¹) *
      ((Real.sqrt ε / 2) * Real.sqrt (2 * (R : ℝ) ^ i * L)) = Real.sqrt (ε * L) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (R : ℝ) ^ i), Real.sqrt_mul zero_le_two,
      Real.sqrt_mul hε]
    calc
      (Real.sqrt 2 * (Real.sqrt ((R : ℝ) ^ i))⁻¹) *
          (Real.sqrt ε / 2 * (Real.sqrt 2 * Real.sqrt ((R : ℝ) ^ i) * Real.sqrt L))
          = ((Real.sqrt 2 * Real.sqrt 2) / 2) *
              ((Real.sqrt ((R : ℝ) ^ i))⁻¹ * Real.sqrt ((R : ℝ) ^ i)) *
              (Real.sqrt ε * Real.sqrt L) := by ring
      _ = Real.sqrt ε * Real.sqrt L := by
            rw [Real.mul_self_sqrt zero_le_two, inv_mul_cancel₀ hsqRi_pos.ne']; ring
  have hrhs : (Real.sqrt 2 * (Real.sqrt ((R : ℝ) ^ i))⁻¹) *
      ∑ k ∈ s, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x) =
        dyadicCosSum (fun _ ↦ (Real.sqrt ((R : ℝ) ^ i))⁻¹) s x := by
    rw [dyadicCosSum_apply, ← Finset.mul_sum, mul_assoc]
  rw [← mul_le_mul_iff_of_pos_left hfac_pos, hlhs, hrhs]

private lemma equal_weights_props {R : ℕ} (hR : 1 ≤ R) (i : ℕ) {s : Finset ℕ}
    (hcard : s.card = R ^ i) :
    (∑ _k ∈ s, ((Real.sqrt ((R : ℝ) ^ i))⁻¹) ^ 2 = 1) ∧
      (∀ _k ∈ s, |(Real.sqrt ((R : ℝ) ^ i))⁻¹| ≤ (R : ℝ) ^ (-(i : ℝ) / 2)) ∧
      ((R : ℝ) ^ (-(i : ℝ) / 2)) ^ (1 / 4 : ℝ) = (R : ℝ) ^ (-(i : ℝ) / 8) := by
  have hRi_pos : (0 : ℝ) < (R : ℝ) ^ i := by positivity
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  refine ⟨?_, fun _ _ ↦ ?_, ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, inv_pow,
      Real.sq_sqrt hRi_pos.le, mul_inv_cancel₀ hRi_pos.ne']
  · rw [abs_of_pos (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast (R : ℝ) i,
      ← Real.rpow_mul hR_nn, ← Real.rpow_neg hR_nn]
    exact le_of_eq (by congr 1; ring)
  · rw [← Real.rpow_mul hR_nn]; congr 1; ring

private lemma exp_mul_log_log_pow {R i : ℕ} (hR : 2 ≤ R) (hi : 1 ≤ i) (a : ℝ) :
    Real.exp (a * Real.log (Real.log ((R : ℝ) ^ i))) = (Real.log (R : ℝ)) ^ a * (i : ℝ) ^ a := by
  have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos hR1
  have hpos : 0 < (i : ℝ) * Real.log (R : ℝ) := mul_pos hi_pos hlogR_pos
  rw [Real.log_pow (R : ℝ) i, mul_comm a, ← Real.rpow_def_of_pos hpos,
    Real.mul_rpow hi_pos.le hlogR_pos.le, mul_comm]

private lemma tendsto_log_log_pow_atTop {R : ℕ} (hR : 2 ≤ R) :
    Tendsto (fun i : ℕ ↦ Real.log (Real.log ((R : ℝ) ^ i))) atTop atTop := by
  have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
  exact Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hR1))

private lemma eventually_const_mul_rpow_neg_lt {R : ℕ} (hR : 2 ≤ R) {c : ℝ} (hc : 0 < c)
    (C s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i : ℕ in atTop, C * (R : ℝ) ^ (-(c * (i : ℝ))) < δ * (i : ℝ) ^ (-s) := by
  have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
  have hR0 : (0 : ℝ) < (R : ℝ) := by positivity
  have hb : 0 < c * Real.log (R : ℝ) := mul_pos hc (Real.log_pos hR1)
  set M : ℝ := max C 1
  have htend : Tendsto
      (fun i : ℕ ↦ M * ((i : ℝ) ^ s * Real.exp (-(c * Real.log (R : ℝ)) * (i : ℝ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (c * Real.log (R : ℝ)) hb).comp
        tendsto_natCast_atTop_atTop).const_mul M
  filter_upwards [eventually_ge_atTop 1, htend.eventually (gt_mem_nhds hδ)] with i hi hlt
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hexp : Real.exp (-(c * Real.log (R : ℝ)) * (i : ℝ)) = (R : ℝ) ^ (-(c * (i : ℝ))) := by
    rw [Real.rpow_def_of_pos hR0]; congr 1; ring
  rw [hexp] at hlt
  have hmul := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hi_pos (-s))
  have hcancel : M * ((i : ℝ) ^ s * (R : ℝ) ^ (-(c * (i : ℝ)))) * (i : ℝ) ^ (-s) =
      M * (R : ℝ) ^ (-(c * (i : ℝ))) := by
    rw [show M * ((i : ℝ) ^ s * (R : ℝ) ^ (-(c * (i : ℝ)))) * (i : ℝ) ^ (-s) =
      M * (R : ℝ) ^ (-(c * (i : ℝ))) * ((i : ℝ) ^ s * (i : ℝ) ^ (-s)) by ring,
      ← Real.rpow_add hi_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [hcancel] at hmul
  exact (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hR0.le _)).trans_lt hmul

/-- Asymptotic reversal of the literal `1 / i^{1 - ε / 2}` lower bound: for every `1 ≤ d`,
`2 ≤ R`, and `0 < ε`, eventually in `i`, the `[0, 2^{-h_i}]` exceedance measure of
`∑_{k ∈ Δ_i} cos(2π 2^k x)` above `(√ε / 2) √(2 R^i log log R^i)` is strictly smaller than
`1 / (i : ℝ) ^ (1 - ε / 2)`. -/
theorem eventually_mainCosine_tail_lt_literal_bound {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      volume.real {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) |
          (Real.sqrt ε / 2) * Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) ≤
            ∑ k ∈ block R i, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} <
        1 / (i : ℝ) ^ (1 - ε / 2) := by
  have hR1 : 1 ≤ R := by omega
  set C₁ : ℝ := (Real.log (R : ℝ)) ^ (-ε / 2)
  have hy_atTop : Tendsto
      (fun i : ℕ ↦ Real.sqrt (ε * Real.log (Real.log ((R : ℝ) ^ i)))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_log_log_pow_atTop hR).const_mul_atTop hε)
  have hrat_zero : Tendsto
      (fun i : ℕ ↦ C₁ / Real.sqrt (ε * Real.log (Real.log ((R : ℝ) ^ i)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hy_atTop
  have hbe := eventually_const_mul_rpow_neg_lt hR (by norm_num : (0 : ℝ) < 1 / 8)
    gaposhkinDyadicConst (ε / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_ge_atTop 1, eventually_cutoffExp_le_pow_sub_one d hR hε.le,
    hy_atTop.eventually_gt_atTop 0,
    hrat_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hbe]
    with i hi hcut hy_pos hrat hbe_i
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  set L : ℝ := Real.log (Real.log ((R : ℝ) ^ i))
  set y : ℝ := Real.sqrt (ε * L)
  rw [volumeReal_Icc_cutoffExp_cosSum_block_eq_Icc hR hi hcut]
  have hset : {x ∈ Set.Icc (0 : ℝ) 1 |
        (Real.sqrt ε / 2) * Real.sqrt (2 * (R : ℝ) ^ i * L) ≤
          ∑ k ∈ Finset.Icc 1 (R ^ i), Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} =
      {x ∈ Set.Icc (0 : ℝ) 1 |
        y ≤ dyadicTrigSum (fun _ ↦ (Real.sqrt ((R : ℝ) ^ i))⁻¹) 0 (Finset.Icc 1 (R ^ i)) x} := by
    ext x; simp only [Set.mem_sep_iff, dyadicTrigSum_zero_phase]
    exact and_congr_right fun _ ↦ cosSum_ge_threshold_iff hR1 i hε.le L _ x
  rw [hset]
  obtain ⟨hsum, hΛ, hΛ4⟩ := equal_weights_props hR1 i (s := Finset.Icc 1 (R ^ i)) (by simp)
  have hub := (abs_le.mp (abs_volumeReal_Icc_dyadicTrigSum_ge_sub_gaussianQ_le
    (φ := 0) (fun k hk ↦ (Finset.mem_Icc.mp hk).1) hsum hΛ y)).2
  rw [hΛ4] at hub
  have h2h_le : (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) ≤ (i : ℝ) ^ (-1 + ε) := by
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2dR : (1 : ℝ) ≤ (2 ^ d : ℝ) := one_le_pow₀ (by norm_num)
    have hM_ge : (i : ℝ) ^ (1 - ε) ≤
        10 * (d : ℝ) * (2 ^ d : ℝ) * (subBlockCount ε i : ℝ) := calc
      (i : ℝ) ^ (1 - ε) = 1 * (i : ℝ) ^ (1 - ε) := (one_mul _).symm
      _ ≤ (10 * (d : ℝ) * (2 ^ d : ℝ)) * (subBlockCount ε i : ℝ) :=
        mul_le_mul (by nlinarith) (rpow_le_subBlockCount ε i)
          (Real.rpow_nonneg hi_pos.le _) (by positivity)
    exact (cutoffExp_bounds hd ε hi).2.trans
      ((one_div_le_one_div_of_le (Real.rpow_pos_of_pos hi_pos _) hM_ge).trans_eq
        (by rw [one_div, ← Real.rpow_neg hi_pos.le]; congr 1; ring))
  have hεL_nn : 0 ≤ ε * L := by
    by_contra hneg; push Not at hneg; linarith [Real.sqrt_eq_zero_of_nonpos hneg.le]
  have hQ_lt : gaussianQ y < (C₁ / y) * (i : ℝ) ^ (-ε / 2) := by
    have hgord : gaussianQ y < gaussianPDFReal 0 1 y / y :=
      (lt_div_iff₀' hy_pos).mpr (mul_gaussianQ_lt_gaussianPDFReal y)
    have hsp_ge : 1 ≤ Real.sqrt (2 * Real.pi) :=
      Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    have hpdf_le : gaussianPDFReal 0 1 y ≤ Real.exp (-(y ^ 2 / 2)) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ hsp_ge)
    have hexp_eq : Real.exp (-(y ^ 2 / 2)) = C₁ * (i : ℝ) ^ (-ε / 2) := by
      rw [Real.sq_sqrt hεL_nn, show -(ε * L / 2) = (-ε / 2) * L by ring]
      exact exp_mul_log_log_pow hR hi (-ε / 2)
    exact hgord.trans_le
      ((div_le_div_of_nonneg_right (hpdf_le.trans_eq hexp_eq) hy_pos.le).trans_eq (by ring))
  have hterm1 : (i : ℝ) ^ (-1 + ε) * gaussianQ y < (1 / 2) * (1 / (i : ℝ) ^ (1 - ε / 2)) := calc
    (i : ℝ) ^ (-1 + ε) * gaussianQ y
        < (i : ℝ) ^ (-1 + ε) * ((C₁ / y) * (i : ℝ) ^ (-ε / 2)) :=
          mul_lt_mul_of_pos_left hQ_lt (Real.rpow_pos_of_pos hi_pos _)
    _ = (C₁ / y) * ((i : ℝ) ^ (-1 + ε) * (i : ℝ) ^ (-ε / 2)) := by ring
    _ = (C₁ / y) * (1 / (i : ℝ) ^ (1 - ε / 2)) := by
          rw [← Real.rpow_add hi_pos, show -1 + ε + -ε / 2 = -(1 - ε / 2) by ring,
            Real.rpow_neg hi_pos.le]; ring
    _ < (1 / 2) * (1 / (i : ℝ) ^ (1 - ε / 2)) := mul_lt_mul_of_pos_right hrat (by positivity)
  have hterm2 : (i : ℝ) ^ (-1 + ε) * (gaposhkinDyadicConst * (R : ℝ) ^ (-(i : ℝ) / 8)) <
      (1 / 2) * (1 / (i : ℝ) ^ (1 - ε / 2)) := by
    rw [show -(i : ℝ) / 8 = -(1 / 8 * (i : ℝ)) by ring]
    calc
      (i : ℝ) ^ (-1 + ε) * (gaposhkinDyadicConst * (R : ℝ) ^ (-(1 / 8 * (i : ℝ))))
          < (i : ℝ) ^ (-1 + ε) * ((1 / 2) * (i : ℝ) ^ (-(ε / 2))) :=
            mul_lt_mul_of_pos_left hbe_i (Real.rpow_pos_of_pos hi_pos _)
      _ = (1 / 2) * ((i : ℝ) ^ (-1 + ε) * (i : ℝ) ^ (-(ε / 2))) := by ring
      _ = (1 / 2) * (1 / (i : ℝ) ^ (1 - ε / 2)) := by
            rw [← Real.rpow_add hi_pos, show -1 + ε + -(ε / 2) = -(1 - ε / 2) by ring,
              Real.rpow_neg hi_pos.le]; ring
  have hprod_le := mul_le_mul h2h_le (by linarith : volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
      y ≤ dyadicTrigSum (fun _ ↦ (Real.sqrt ((R : ℝ) ^ i))⁻¹) 0 (Finset.Icc 1 (R ^ i)) x} ≤
      gaussianQ y + gaposhkinDyadicConst * (R : ℝ) ^ (-(i : ℝ) / 8))
    measureReal_nonneg (by positivity)
  linarith

/-- Negation corollary refuting the literal eventual lower bound `1 / (i : ℝ) ^ (1 - ε / 2)` for
all `1 ≤ d`, `2 ≤ R`, and `0 < ε`. -/
theorem not_eventually_literal_lower_bound_p {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) :
    ¬ ∀ᶠ i : ℕ in atTop,
      1 / (i : ℝ) ^ (1 - ε / 2) ≤
        volume.real {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) |
          (Real.sqrt ε / 2) * Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) ≤
            ∑ k ∈ block R i, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} := by
  intro hbad
  obtain ⟨i, hlt, hge⟩ := ((eventually_mainCosine_tail_lt_literal_bound hd hR hε).and hbad).exists
  linarith

/-- Concrete counterexample on the constructed parameters `ε = 1 / 2`, `K = 1`,
`d = chooseD (1 / 2) 1`, and `R = chooseR (1 / 2)` exhibiting a threshold `N₀ ≥ 1` above which
the literal `1 / i^{1 - ε / 2}` bound fails for every block index `i ≥ N₀`. -/
theorem exists_counterexample_literal_lower_bound_p :
    let ε : ℝ := 1 / 2
    let K : ℝ := 1
    let d : ℕ := chooseD ε K
    let R : ℕ := chooseR ε
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ i : ℕ, N₀ ≤ i →
      volume.real {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) |
          (Real.sqrt ε / 2) * Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) ≤
            ∑ k ∈ block R i, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} <
        1 / (i : ℝ) ^ (1 - ε / 2) := by
  intro ε K d R
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_mainCosine_tail_lt_literal_bound (one_le_chooseD ε K) (two_le_chooseR ε)
      (by norm_num [ε] : (0 : ℝ) < ε))
  exact ⟨max N 1, le_max_right N 1, fun i hi ↦ hN i ((le_max_left N 1).trans hi)⟩

/-- Repaired main-term Gaussian lower bound on `[0, 2^{-h_i}]`: for `1 ≤ d`, `2 ≤ R`, `0 < ε`,
and `ε ≤ 1`, eventually in `i`, the `[0, 2^{-h_i}]` exceedance measure of
`∑_{k ∈ Δ_i} cos(2π 2^k x)` above `(√ε / 2) √(2 R^i log log R^i)` is at least
`1 / (i : ℝ) ^ (1 - ε / 4)`. -/
theorem eventually_mainCosine_tail_ge {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ i : ℕ in atTop,
      1 / (i : ℝ) ^ (1 - ε / 4) ≤
        volume.real {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) |
          (Real.sqrt ε / 2) * Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) ≤
            ∑ k ∈ block R i, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} := by
  have hR1 : 1 ≤ R := by omega
  have hcLog_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  set cLog : ℝ := Real.log (R : ℝ)
  set K₀ : ℝ := 8 * cLog ^ (ε / 2) * ε * cLog ^ (ε / 12)
  have hlog_o : Tendsto
      (fun i : ℕ ↦ K₀ * (Real.log ((i : ℝ) * cLog) / ((i : ℝ) * cLog) ^ (ε / 12)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (((isLittleO_log_rpow_atTop (by positivity : 0 < ε / 12)).tendsto_div_nhds_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hcLog_pos)).const_mul K₀
  have hbe := eventually_const_mul_rpow_neg_lt hR (by norm_num : (0 : ℝ) < 1 / 8)
    gaposhkinDyadicConst (7 * ε / 12) zero_lt_one
  filter_upwards [eventually_ge_atTop 1, eventually_cutoffExp_lt_pow_sub_one d hR hε.le,
    eventually_inv_two_pow_cutoffExp_ge hd hε hε1,
    ((tendsto_log_log_pow_atTop hR).const_mul_atTop hε).eventually_ge_atTop 4,
    hlog_o.eventually (ge_mem_nhds zero_lt_one), hbe]
    with i hi hcut_lt h2h_ge hεL4 hlog_le hbe_i
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  set L : ℝ := Real.log (Real.log ((R : ℝ) ^ i))
  set y : ℝ := Real.sqrt (ε * L)
  have hy_ge2 : 2 ≤ y := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hy_pos : 0 < y := by linarith
  have hy_le : y ≤ ε * L := by
    have hsq : y * y = ε * L := Real.mul_self_sqrt (by linarith)
    nlinarith
  have hh_succ : ∀ k ∈ block R i, cutoffExp d ε i + 1 ≤ k := fun k hk ↦ by
    have := pow_sub_one_le_of_mem_block hR hk; omega
  obtain ⟨hsum, hΛ, hΛ4⟩ := equal_weights_props hR1 i (card_block R hi)
  have hset : {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) |
        (Real.sqrt ε / 2) * Real.sqrt (2 * (R : ℝ) ^ i * L) ≤
          ∑ k ∈ block R i, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)} =
      {x ∈ Set.Icc (0 : ℝ) (((2 : ℝ) ^ cutoffExp d ε i)⁻¹) |
        y ≤ dyadicCosSum (fun _ ↦ (Real.sqrt ((R : ℝ) ^ i))⁻¹) (block R i) x} := by
    rw [zpow_neg, zpow_natCast]; ext x; simp only [Set.mem_sep_iff]
    exact and_congr_right fun _ ↦ cosSum_ge_threshold_iff hR1 i hε.le L _ x
  rw [hset]
  have hcell := volumeReal_Icc_zero_inv_two_pow_dyadicCosSum_ge_ge hh_succ hsum hΛ y
  rw [hΛ4] at hcell
  have h8y_le : 8 * cLog ^ (ε / 2) * y ≤ (i : ℝ) ^ (ε / 12) := by
    have hL_eq : Real.log ((i : ℝ) * cLog) = L :=
      congrArg Real.log (Real.log_pow (R : ℝ) i).symm
    rw [hL_eq, Real.mul_rpow hi_pos.le hcLog_pos.le] at hlog_le
    have hsimp : K₀ * (L / ((i : ℝ) ^ (ε / 12) * cLog ^ (ε / 12))) =
        (8 * cLog ^ (ε / 2) * (ε * L)) / (i : ℝ) ^ (ε / 12) := by
      dsimp [K₀]
      field_simp [(by positivity : cLog ^ (ε / 12) ≠ 0),
        (Real.rpow_pos_of_pos hi_pos (ε / 12)).ne']
    rw [hsimp, div_le_one (Real.rpow_pos_of_pos hi_pos _)] at hlog_le
    exact (mul_le_mul_of_nonneg_left hy_le (by positivity)).trans hlog_le
  have hQ_ge : 2 * (i : ℝ) ^ (-7 * ε / 12) ≤ gaussianQ y := by
    have hexp_eq : Real.exp (y ^ 2 / 2) = cLog ^ (ε / 2) * (i : ℝ) ^ (ε / 2) := by
      rw [Real.sq_sqrt (by linarith), show ε * L / 2 = (ε / 2) * L by ring]
      exact exp_mul_log_log_pow hR hi (ε / 2)
    refine le_trans ?_ (one_div_four_mul_exp_le_gaussianQ hy_ge2)
    rw [le_div_iff₀ (by positivity), hexp_eq]
    calc
      2 * (i : ℝ) ^ (-7 * ε / 12) * (4 * y * (cLog ^ (ε / 2) * (i : ℝ) ^ (ε / 2)))
          = (8 * cLog ^ (ε / 2) * y) * ((i : ℝ) ^ (-7 * ε / 12) * (i : ℝ) ^ (ε / 2)) := by ring
      _ ≤ (i : ℝ) ^ (ε / 12) * ((i : ℝ) ^ (-7 * ε / 12) * (i : ℝ) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_right h8y_le (by positivity)
      _ = 1 := by
            rw [← mul_assoc, ← Real.rpow_add hi_pos, ← Real.rpow_add hi_pos,
              show ε / 12 + -7 * ε / 12 + ε / 2 = 0 by ring, Real.rpow_zero]
  have hbe_le : gaposhkinDyadicConst * (R : ℝ) ^ (-(i : ℝ) / 8) ≤ (i : ℝ) ^ (-7 * ε / 12) := by
    rw [show -(i : ℝ) / 8 = -(1 / 8 * (i : ℝ)) by ring,
      show -7 * ε / 12 = -(7 * ε / 12) by ring]
    linarith [hbe_i]
  have h2h_ge' : (i : ℝ) ^ (-1 + 5 * ε / 6) ≤ ((2 : ℝ) ^ cutoffExp d ε i)⁻¹ := by
    rwa [zpow_neg, zpow_natCast] at h2h_ge
  calc
    1 / (i : ℝ) ^ (1 - ε / 4) = (i : ℝ) ^ (-1 + 5 * ε / 6) * (i : ℝ) ^ (-7 * ε / 12) := by
          rw [one_div, ← Real.rpow_neg hi_pos.le, ← Real.rpow_add hi_pos]; congr 1; ring
    _ ≤ ((2 : ℝ) ^ cutoffExp d ε i)⁻¹ *
          (gaussianQ y - gaposhkinDyadicConst * (R : ℝ) ^ (-(i : ℝ) / 8)) :=
          mul_le_mul h2h_ge' (by linarith) (by positivity) (by positivity)
    _ ≤ volume.real {x ∈ Set.Icc (0 : ℝ) (((2 : ℝ) ^ cutoffExp d ε i)⁻¹) |
          y ≤ dyadicCosSum (fun _ ↦ (Real.sqrt ((R : ℝ) ^ i))⁻¹) (block R i) x} := hcell

/-! ### 3. `i^{-2}` Defect Tail Bounds on `[0, 2^{-h_i}]` -/

private lemma sqrt_two_mul_pow_mul (R i : ℕ) (L : ℝ) :
    Real.sqrt (2 * (R : ℝ) ^ i * L) =
      Real.sqrt 2 * (R : ℝ) ^ ((i : ℝ) / 2) * Real.sqrt L := by
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (R : ℝ) ^ i), Real.sqrt_mul zero_le_two,
    Real.sqrt_eq_rpow ((R : ℝ) ^ i), ← Real.rpow_natCast (R : ℝ) i,
    ← Real.rpow_mul (Nat.cast_nonneg R), show (i : ℝ) * (1 / 2) = (i : ℝ) / 2 by ring]

private lemma volumeReal_Icc_cutoffExp_le_of_cell_bound {K h : ℕ} (hle : h ≤ K) {P : ℝ → Prop}
    (F : ℕ → Set ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF_sub : ∀ (a : ℕ), a < 2 ^ (K - h) →
      F a ⊆ Set.Icc ((a : ℝ) / (2 : ℝ) ^ K) (((a : ℝ) + 1) / (2 : ℝ) ^ K))
    (hP_sub : ∀ (a : ℕ), a < 2 ^ (K - h) →
      {x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ K) (((a : ℝ) + 1) / (2 : ℝ) ^ K) | P x} ⊆ F a)
    (hF_vol : ∀ (a : ℕ), a < 2 ^ (K - h) → volume.real (F a) ≤ ((2 : ℝ) ^ K)⁻¹ * B) :
    volume.real {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(h : ℤ))) | P x} ≤ B := by
  let M : ℕ := 2 ^ (K - h)
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hM_div : (M : ℝ) / (2 : ℝ) ^ K = (2 : ℝ) ^ (-(h : ℤ)) := by
    have hpow : (2 : ℝ) ^ K = (M : ℝ) * (2 : ℝ) ^ h := by
      dsimp [M]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel hle]
    have hM_ne : (M : ℝ) ≠ 0 := by dsimp [M]; positivity
    have h2h_ne : (2 : ℝ) ^ h ≠ 0 := by positivity
    rw [zpow_neg, zpow_natCast, hpow]; field_simp [hM_ne, h2h_ne]
  have hcover : {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(h : ℤ))) | P x} ⊆
      ⋃ a ∈ Finset.range M, F a := by
    rintro x ⟨⟨hx0, hx1⟩, hpx⟩; rw [← hM_div] at hx1
    rcases lt_or_eq_of_le hx1 with hlt | rfl
    · have hfl_lt : ⌊(2 : ℝ) ^ K * x⌋₊ < 2 ^ (K - h) :=
        (Nat.floor_lt (by positivity)).mpr ((lt_div_iff₀' h2K_pos).mp hlt)
      refine Set.mem_biUnion (Finset.mem_range.mpr hfl_lt) (hP_sub _ hfl_lt ⟨⟨?_, ?_⟩, hpx⟩)
      · rw [div_le_iff₀ h2K_pos, mul_comm]; exact Nat.floor_le (by positivity)
      · rw [le_div_iff₀ h2K_pos, mul_comm]; exact (Nat.lt_floor_add_one _).le
    · have ha_lt : M - 1 < 2 ^ (K - h) := by dsimp [M]; omega
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM_pos
      refine Set.mem_biUnion (Finset.mem_range.mpr ha_lt) (hP_sub _ ha_lt ⟨⟨?_, ?_⟩, hpx⟩)
      · exact div_le_div_of_nonneg_right (by linarith [hcast]) h2K_pos.le
      · rw [hcast]
  have hfin (a : ℕ) (ha : a ∈ Finset.range M) : volume (F a) ≠ ∞ :=
    lt_top_iff_ne_top.mp
      ((measure_mono (hF_sub a (Finset.mem_range.mp ha))).trans_lt measure_Icc_lt_top)
  have hvol_le : volume {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(h : ℤ))) | P x} ≤
      ∑ a ∈ Finset.range M, volume (F a) :=
    (measure_mono hcover).trans (measure_biUnion_finset_le (Finset.range M) F)
  have hsum_ne_top : (∑ a ∈ Finset.range M, volume (F a)) ≠ ∞ :=
    (ENNReal.sum_lt_top.mpr fun a ha ↦ (hfin a ha).lt_top).ne
  have hreal_le : volume.real {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(h : ℤ))) | P x} ≤
      ∑ a ∈ Finset.range M, volume.real (F a) := by
    simp_rw [measureReal_def]; rw [← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono hsum_ne_top hvol_le
  have h2h_le_one : (2 : ℝ) ^ (-(h : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  calc
    volume.real {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(h : ℤ))) | P x}
        ≤ ∑ a ∈ Finset.range M, volume.real (F a) := hreal_le
    _ ≤ ∑ _a ∈ Finset.range M, ((2 : ℝ) ^ K)⁻¹ * B :=
          Finset.sum_le_sum fun a ha ↦ hF_vol a (Finset.mem_range.mp ha)
    _ = ((M : ℝ) / (2 : ℝ) ^ K) * B := by simp [div_eq_mul_inv, mul_assoc]
    _ = (2 : ℝ) ^ (-(h : ℤ)) * B := by rw [hM_div]
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right h2h_le_one hB
    _ = B := one_mul B

private lemma eventually_defect_berryEsseen_rhs_le {R : ℕ} (hR : 2 ≤ R) :
    ∀ᶠ i : ℕ in atTop,
      2 * gaussianQ (3 * Real.sqrt (Real.log (Real.log ((R : ℝ) ^ i)))) +
          2 * gaposhkinDyadicConst * ((R : ℝ) ^ (-(i : ℝ) / 3)) ^ (1 / 4 : ℝ) ≤
        1 / (i : ℝ) ^ 2 := by
  set C₂ : ℝ := (Real.log (R : ℝ)) ^ (-(9 / 2 : ℝ))
  have htail_zero : Tendsto (fun i : ℕ ↦ C₂ * (i : ℝ) ^ (-(5 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul C₂
  have hbe := eventually_const_mul_rpow_neg_lt hR (by norm_num : (0 : ℝ) < 1 / 12)
    (2 * gaposhkinDyadicConst) 2 (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_ge_atTop 1, (tendsto_log_log_pow_atTop hR).eventually_gt_atTop 0,
    htail_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hbe]
    with i hi hL_pos htail hbe_i
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  set L : ℝ := Real.log (Real.log ((R : ℝ) ^ i))
  have hQ_le : 2 * gaussianQ (3 * Real.sqrt L) ≤ (1 / 2) * (1 / (i : ℝ) ^ 2) := by
    have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two (by positivity : 0 ≤ 3 * Real.sqrt L)
    have hsq : -(3 * Real.sqrt L) ^ 2 / 2 = -(9 / 2 : ℝ) * L := by
      rw [mul_pow, Real.sq_sqrt hL_pos.le]; ring
    have hi_m2 : (i : ℝ) ^ (-(2 : ℝ)) = 1 / (i : ℝ) ^ 2 := by
      rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hi_pos.le,
        Real.rpow_natCast, one_div]
    have hexp : Real.exp (-(9 / 2 : ℝ) * L) =
        (C₂ * (i : ℝ) ^ (-(5 / 2 : ℝ))) * (1 / (i : ℝ) ^ 2) := by
      rw [exp_mul_log_log_pow hR hi (-(9 / 2 : ℝ)),
        show (i : ℝ) ^ (-(9 / 2 : ℝ)) = (i : ℝ) ^ (-(5 / 2 : ℝ)) * (i : ℝ) ^ (-(2 : ℝ)) by
          rw [← Real.rpow_add hi_pos]; congr 1; ring, hi_m2]
      dsimp [C₂]; ring
    have h2Q : 2 * gaussianQ (3 * Real.sqrt L) ≤ Real.exp (-(9 / 2 : ℝ) * L) := by
      rw [← hsq]; linarith
    exact h2Q.trans (hexp.trans_le (mul_le_mul_of_nonneg_right htail (by positivity)))
  have hΛ4 : ((R : ℝ) ^ (-(i : ℝ) / 3)) ^ (1 / 4 : ℝ) = (R : ℝ) ^ (-(1 / 12 * (i : ℝ))) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg R)]; congr 1; ring
  have hbe_le : 2 * gaposhkinDyadicConst * ((R : ℝ) ^ (-(i : ℝ) / 3)) ^ (1 / 4 : ℝ) ≤
      (1 / 2) * (1 / (i : ℝ) ^ 2) := by
    rw [hΛ4]; refine hbe_i.le.trans_eq ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hi_pos.le, Real.rpow_natCast]
    ring
  linarith

/-- Slow-phase cosine-squared defect tail bound on `[0, 2^{-h_i}]` (with the restored factor `2`):
for `1 ≤ d`, `2 ≤ R`, and `0 ≤ ε`, eventually in `i`, the `[0, 2^{-h_i}]` measure where
`|2 ∑_{m=1}^{M(i)} slowCosWeight d m x ∑_{k ∈ Δ_i^{(m)}} cos(2π 2^k x)|` exceeds
`√(2 R^i log log R^i) + 1` is at most `1 / (i : ℝ) ^ 2`. -/
theorem eventually_cosDefect_tail_le {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε0 : 0 ≤ ε) :
    ∀ᶠ i : ℕ in atTop,
      volume.real {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) |
          Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) + 1 <
            |2 * ∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
              slowCosWeight d m x *
                ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)|} ≤
        1 / (i : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop 2, eventually_cutoffExp_le_pow_sub_one d hR hε0,
    (tendsto_log_log_pow_atTop hR).eventually_gt_atTop 0,
    eventually_cosNormWeight_le_rpow hR hε0,
    eventually_cos_discretization_error_le_one d hR hε0,
    eventually_defect_berryEsseen_rhs_le hR]
    with i hi2 hcut hL_pos hcos_w hdisc hrhs
  have hi1 : 1 ≤ i := by omega
  set K : ℕ := R ^ (i - 1)
  set L : ℝ := Real.log (Real.log ((R : ℝ) ^ i))
  set D : ℝ := Real.sqrt (2 * (R : ℝ) ^ i * L)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hm_succ : ∀ k ∈ block R i, K + 1 ≤ k := fun _ hk ↦ pow_sub_one_lt_of_mem_block hi2 hk
  let cell (a : ℕ) : Set ℝ := Set.Icc ((a : ℝ) / (2 : ℝ) ^ K) (((a : ℝ) + 1) / (2 : ℝ) ^ K)
  let F (a : ℕ) : Set ℝ := {x ∈ cell a | D < |2 * ∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
    cosSlowSample d R a m i * ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)|}
  refine volumeReal_Icc_cutoffExp_le_of_cell_bound hcut F (by positivity)
    (fun _ _ _ hx ↦ hx.1) (fun a _ x ⟨hx_cell, hx_gt⟩ ↦ ⟨hx_cell, ?_⟩) (fun a ha_lt ↦ ?_)
  · have herr := hdisc a hx_cell
    have hsplit : 2 * ∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
          slowCosWeight d m x * ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x) =
        (2 * ∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
            (slowCosWeight d m x - cosSlowSample d R a m i) *
              ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)) +
          2 * ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), cosSlowSample d R a m i *
            ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x) := by
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit] at hx_gt; linarith [abs_add_le
      (2 * ∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
        (slowCosWeight d m x - cosSlowSample d R a m i) *
          ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x))
      (2 * ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), cosSlowSample d R a m i *
        ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x))]
  · rcases eq_or_ne a 0 with rfl | ha0
    · have hemp : F 0 = ∅ := by
        ext x; simp only [F, cosSlowSample_zero_a, zero_mul, Finset.sum_const_zero, mul_zero,
          abs_zero, Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro _; linarith
      rw [hemp, measureReal_empty]; positivity
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      have ha_le : (a : ℝ) / (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) :=
        (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
          (div_two_pow_succ_le_inv_cutoffExp_of_lt hcut ha_lt)
      let G_a : Set ℝ := {x ∈ cell a |
        3 * Real.sqrt L < |dyadicCosSum (cosNormWeight d R ε a i) (block R i) x|}
      have hsub_t : F a ⊆ G_a := fun x ⟨hx_cell, hx_gt⟩ ↦ ⟨hx_cell, by
        set S_cos : ℝ := ∑ k ∈ block R i,
          cosNormWeight d R ε a i k * Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)
        have hfac : 2 * ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), cosSlowSample d R a m i *
              ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x) =
            (Real.sqrt 2 * cosWeightNorm d R ε a i) *
              dyadicCosSum (cosNormWeight d R ε a i) (block R i) x := by
          rw [sum_cosSlowSample_eq_cosWeightNorm_mul d hR ε a i, dyadicCosSum_apply]
          change 2 * (cosWeightNorm d R ε a i * S_cos) =
            (Real.sqrt 2 * cosWeightNorm d R ε a i) * (Real.sqrt 2 * S_cos)
          linear_combination -(cosWeightNorm d R ε a i * S_cos) * Real.mul_self_sqrt zero_le_two
        rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2)
          (cosWeightNorm_nonneg d R ε a i))] at hx_gt
        set P : ℝ := Real.sqrt 2 * (R : ℝ) ^ ((i : ℝ) / 2)
        have hP_pos : 0 < P := by positivity
        have hD_eq : D = P * Real.sqrt L := sqrt_two_mul_pow_mul R i L
        have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hnorm_le : Real.sqrt 2 * cosWeightNorm d R ε a i ≤ P / 3 := by
          have h1 := mul_le_mul_of_nonneg_left (cosWeightNorm_le hd R ε a hi1 ha_le)
            (Real.sqrt_nonneg 2)
          have h2 : Real.sqrt 2 * ((R : ℝ) ^ ((i : ℝ) / 2) / (10 * (d : ℝ))) =
              P / (10 * (d : ℝ)) := by dsimp [P]; ring
          exact (h1.trans_eq h2).trans
            (div_le_div_of_nonneg_left hP_pos.le (by norm_num) (by linarith))
        have hchain :=
          (hD_eq ▸ hx_gt).trans_le (mul_le_mul_of_nonneg_right hnorm_le (abs_nonneg _))
        nlinarith⟩
      have hGa_sub : G_a ⊆ cell a := fun _ hx ↦ hx.1
      have hmono : volume.real (F a) ≤ volume.real G_a := measureReal_mono hsub_t
        (lt_top_iff_ne_top.mp ((measure_mono hGa_sub).trans_lt measure_Icc_lt_top))
      have hcell_ub := volumeReal_dyadicCell_abs_dyadicCosSum_gt_le hm_succ
        (sum_sq_cosNormWeight_eq_one hd hR ha1 hi1 ha_le) (hcos_w d a) a (3 * Real.sqrt L)
      exact hmono.trans (hcell_ub.trans (mul_le_mul_of_nonneg_left hrhs (by positivity)))

/-- Slow-phase sine defect tail bound on `[0, 2^{-h_i}]`: for `1 ≤ d`, `2 ≤ R`, and `0 ≤ ε`,
eventually in `i`, the `[0, 2^{-h_i}]` measure where
`|∑_{m=1}^{M(i)} slowSinWeight d m x ∑_{k ∈ Δ_i^{(m)}} sin(2π 2^k x)|` exceeds
`√(2 R^i log log R^i) + 1` is at most `1 / (i : ℝ) ^ 2`. -/
theorem eventually_sinDefect_tail_le {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε0 : 0 ≤ ε) :
    ∀ᶠ i : ℕ in atTop,
      volume.real {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) |
          Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) + 1 <
            |∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
              slowSinWeight d m x *
                ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x)|} ≤
        1 / (i : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop 2, eventually_cutoffExp_le_pow_sub_one d hR hε0,
    (tendsto_log_log_pow_atTop hR).eventually_gt_atTop 0,
    eventually_sinNormWeight_le_rpow hR hε0,
    eventually_sin_discretization_error_le_one d hR hε0,
    eventually_defect_berryEsseen_rhs_le hR]
    with i hi2 hcut hL_pos hsin_w hdisc hrhs
  have hi1 : 1 ≤ i := by omega
  set K : ℕ := R ^ (i - 1)
  set L : ℝ := Real.log (Real.log ((R : ℝ) ^ i))
  set D : ℝ := Real.sqrt (2 * (R : ℝ) ^ i * L)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hm_succ : ∀ k ∈ block R i, K + 1 ≤ k := fun _ hk ↦ pow_sub_one_lt_of_mem_block hi2 hk
  let cell (a : ℕ) : Set ℝ := Set.Icc ((a : ℝ) / (2 : ℝ) ^ K) (((a : ℝ) + 1) / (2 : ℝ) ^ K)
  let F (a : ℕ) : Set ℝ := {x ∈ cell a | D < |∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
    sinSlowSample d R a m i * ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x)|}
  refine volumeReal_Icc_cutoffExp_le_of_cell_bound hcut F (by positivity)
    (fun _ _ _ hx ↦ hx.1) (fun a _ x ⟨hx_cell, hx_gt⟩ ↦ ⟨hx_cell, ?_⟩) (fun a ha_lt ↦ ?_)
  · have herr := hdisc a hx_cell
    have hsplit : ∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
          slowSinWeight d m x * ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x) =
        (∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
            (slowSinWeight d m x - sinSlowSample d R a m i) *
              ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x)) +
          ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), sinSlowSample d R a m i *
            ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit] at hx_gt; linarith [abs_add_le
      (∑ m ∈ Finset.Icc 1 (subBlockCount ε i), (slowSinWeight d m x - sinSlowSample d R a m i) *
        ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x))
      (∑ m ∈ Finset.Icc 1 (subBlockCount ε i), sinSlowSample d R a m i *
        ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x))]
  · rcases eq_or_ne a 0 with rfl | ha0
    · have hemp : F 0 = ∅ := by
        ext x; simp only [F, sinSlowSample_zero_a, zero_mul, Finset.sum_const_zero, abs_zero,
          Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]; intro _; linarith
      rw [hemp, measureReal_empty]; positivity
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      have ha_le : (a : ℝ) / (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) :=
        (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
          (div_two_pow_succ_le_inv_cutoffExp_of_lt hcut ha_lt)
      let G_a : Set ℝ := {x ∈ cell a |
        3 * Real.sqrt L < |dyadicSinSum (sinNormWeight d R ε a i) (block R i) x|}
      have hsub_t : F a ⊆ G_a := fun x ⟨hx_cell, hx_gt⟩ ↦ ⟨hx_cell, by
        have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
        set S_sin : ℝ := ∑ k ∈ block R i,
          sinNormWeight d R ε a i k * Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x)
        have hfac : ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), sinSlowSample d R a m i *
              ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x) =
            (sinWeightNorm d R ε a i / Real.sqrt 2) *
              dyadicSinSum (sinNormWeight d R ε a i) (block R i) x := by
          rw [sum_sinSlowSample_eq_sinWeightNorm_mul d hR ε a i, dyadicSinSum_apply]
          change sinWeightNorm d R ε a i * S_sin =
            (sinWeightNorm d R ε a i / Real.sqrt 2) * (Real.sqrt 2 * S_sin)
          field_simp [hs2_pos.ne']
        rw [hfac, abs_mul, abs_of_nonneg (div_nonneg (sinWeightNorm_nonneg d R ε a i)
          hs2_pos.le)] at hx_gt
        set P : ℝ := Real.sqrt 2 * (R : ℝ) ^ ((i : ℝ) / 2)
        have hP_pos : 0 < P := by positivity
        have hD_eq : D = P * Real.sqrt L := sqrt_two_mul_pow_mul R i L
        have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hnorm_le : sinWeightNorm d R ε a i / Real.sqrt 2 ≤ P / 3 := by
          have h1 := div_le_div_of_nonneg_right (sinWeightNorm_le hd R ε a hi1 ha_le) hs2_pos.le
          have h2 : (Real.pi / (5 * (d : ℝ))) * (R : ℝ) ^ ((i : ℝ) / 2) / Real.sqrt 2 =
              (Real.pi / (10 * (d : ℝ))) * P := by
            dsimp [P]; field_simp [hs2_pos.ne']; rw [Real.sq_sqrt zero_le_two]; ring
          have hpi_le : Real.pi / (10 * (d : ℝ)) ≤ 1 / 3 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_lt_d2]
          exact (h1.trans_eq h2).trans
            ((mul_le_mul_of_nonneg_right hpi_le hP_pos.le).trans_eq (by ring))
        have hchain :=
          (hD_eq ▸ hx_gt).trans_le (mul_le_mul_of_nonneg_right hnorm_le (abs_nonneg _))
        nlinarith⟩
      have hGa_sub : G_a ⊆ cell a := fun _ hx ↦ hx.1
      have hmono : volume.real (F a) ≤ volume.real G_a := measureReal_mono hsub_t
        (lt_top_iff_ne_top.mp ((measure_mono hGa_sub).trans_lt measure_Icc_lt_top))
      have hcell_ub := volumeReal_dyadicCell_abs_dyadicSinSum_gt_le hm_succ
        (sum_sq_sinNormWeight_eq_one hd hR ha1 hi1 ha_le) (hsin_w d a) a (3 * Real.sqrt L)
      exact hmono.trans (hcell_ub.trans (mul_le_mul_of_nonneg_left hrhs (by positivity)))

/-! ### 4. Measure Lower Bound for `blockEventA`, Divergence, and Iterated-Logarithm Bounds -/

/-- Exact decomposition of the reduced block sum `blockSumNu d R ε i x` into the resonant main
cosine sum, the factor-`2` `slowCosWeight` cosine defect, the `slowSinWeight` sine defect, and
the boundary index-shift error sum when `2 ≤ R`. -/
theorem blockSumNu_eq_decomp (d : ℕ) {R : ℕ} (hR : 2 ≤ R) (ε : ℝ) (i : ℕ) (x : ℝ) :
    blockSumNu d R ε i x =
      (d : ℝ) * (∑ k ∈ block R i, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)) -
        2 * (∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
          slowCosWeight d m x *
            ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)) -
        (∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
          slowSinWeight d m x *
            ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x)) +
        ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), subBlockShiftError d R ε i m x := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [blockSumNu_zero]
  · have hi : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hlhs_eq : blockSumNu d R ε i x = ∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
        ∑ k ∈ subBlock R ε i m, dyadicCosinePoly d (((2 ^ k + m : ℕ) : ℝ) * x) := by
      rw [blockSumNu_apply, ← biUnion_Icc_subBlock R ε hi,
        Finset.sum_biUnion ((pairwiseDisjoint_subBlock R ε i).subset (Set.subset_univ _))]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hk ↦ by
        rw [nuSeq_eq_of_mem_subBlock hR hk]
    rw [hlhs_eq, sum_block_dyadicCosinePoly_nu_decomp]

/-- Eventual `[0, 1]` tail-probability lower bound for the reduced block sum `blockSumNu`: for
`1 ≤ d`, `2 ≤ R`, `0 < ε`, and `ε ≤ 1`, eventually in `i`,
`1 / (i : ℝ) ^ (1 - ε / 4) - 2 / (i : ℝ) ^ 2 ≤ volume.real {x ∈ [0, 1] | blockThreshold + 1 ≤
|blockSumNu|}`. -/
theorem eventually_volumeReal_blockSumNu_ge {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ i : ℕ in atTop,
      1 / (i : ℝ) ^ (1 - ε / 4) - 2 / (i : ℝ) ^ 2 ≤
        volume.real
          {x ∈ Set.Icc (0 : ℝ) 1 | blockThreshold d R ε i + 1 ≤ |blockSumNu d R ε i x|} := by
  filter_upwards [eventually_mainCosine_tail_ge hd hR hε hε1,
    eventually_cosDefect_tail_le hd hR hε.le,
    eventually_sinDefect_tail_le hd hR hε.le] with i hmain hcos hsin
  set h : ℕ := cutoffExp d ε i
  set D : ℝ := Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i)))
  let G : Set ℝ := {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(h : ℤ))) |
    (Real.sqrt ε / 2) * D ≤ ∑ k ∈ block R i, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)}
  let Bc : Set ℝ := {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(h : ℤ))) |
    D + 1 < |2 * ∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
      slowCosWeight d m x * ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)|}
  let Bs : Set ℝ := {x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (-(h : ℤ))) |
    D + 1 < |∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
      slowSinWeight d m x * ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x)|}
  let T : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | blockThreshold d R ε i + 1 ≤ |blockSumNu d R ε i x|}
  have h2h_le_one : (2 : ℝ) ^ (-(h : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hcover : G ⊆ (T ∪ Bc) ∪ Bs := by
    intro x ⟨⟨hx0, hx1⟩, hxG⟩
    by_cases hxc : x ∈ Bc
    · exact Or.inl (Or.inr hxc)
    · by_cases hxs : x ∈ Bs
      · exact Or.inr hxs
      · refine Or.inl (Or.inl ⟨⟨hx0, hx1.trans h2h_le_one⟩, ?_⟩)
        have hc_ub := (le_abs_self _).trans (not_lt.mp fun hlt ↦ hxc ⟨⟨hx0, hx1⟩, hlt⟩)
        have hs_ub := (le_abs_self _).trans (not_lt.mp fun hlt ↦ hxs ⟨⟨hx0, hx1⟩, hlt⟩)
        have he_lb := (abs_le.mp (abs_sum_subBlockShiftError_le d R hε.le i x)).1
        have hd_mul : ((d : ℝ) * Real.sqrt ε / 2) * D ≤
            (d : ℝ) * ∑ k ∈ block R i, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x) :=
          (by ring : ((d : ℝ) * Real.sqrt ε / 2) * D = (d : ℝ) * ((Real.sqrt ε / 2) * D)).trans_le
            (mul_le_mul_of_nonneg_left hxG (Nat.cast_nonneg d))
        have hdi_nn : 0 ≤ (d : ℝ) ^ 2 * (i : ℝ) := by positivity
        have hnu_ge : blockThreshold d R ε i + 1 ≤ blockSumNu d R ε i x := by
          rw [blockThreshold_def, blockSumNu_eq_decomp d hR ε i x]; linarith
        exact hnu_ge.trans (le_abs_self _)
  have hsub_T : T ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ hx.1
  have hsub_Bc : Bc ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨hx.1.1, hx.1.2.trans h2h_le_one⟩
  have hsub_Bs : Bs ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨hx.1.1, hx.1.2.trans h2h_le_one⟩
  have hT_fin : volume T ≠ ∞ :=
    lt_top_iff_ne_top.mp ((measure_mono hsub_T).trans_lt measure_Icc_lt_top)
  have hBc_fin : volume Bc ≠ ∞ :=
    lt_top_iff_ne_top.mp ((measure_mono hsub_Bc).trans_lt measure_Icc_lt_top)
  have hBs_fin : volume Bs ≠ ∞ :=
    lt_top_iff_ne_top.mp ((measure_mono hsub_Bs).trans_lt measure_Icc_lt_top)
  have hvol_le : volume G ≤ volume T + volume Bc + volume Bs :=
    (measure_mono hcover).trans
      ((measure_union_le (T ∪ Bc) Bs).trans (by gcongr; exact measure_union_le T Bc))
  have hreal_le : volume.real G ≤ volume.real T + volume.real Bc + volume.real Bs := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_add hT_fin hBc_fin,
      ← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hT_fin, hBc_fin⟩) hBs_fin]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hT_fin, hBc_fin⟩, hBs_fin⟩) hvol_le
  linarith [show 1 / (i : ℝ) ^ 2 + 1 / (i : ℝ) ^ 2 = 2 / (i : ℝ) ^ 2 by ring]

/-- Eventual probability lower bound for the discretized block threshold event `blockEventA`:
for `1 ≤ d`, `2 ≤ R`, `0 < ε`, and `ε ≤ 1`, eventually in `i`,
`1 / (i : ℝ) ^ (1 - ε / 4) - 2 / (i : ℝ) ^ 2 ≤ volume.real (blockEventA d R ε i)`. -/
theorem eventually_volumeReal_blockEventA_ge {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ i : ℕ in atTop,
      1 / (i : ℝ) ^ (1 - ε / 4) - 2 / (i : ℝ) ^ 2 ≤ volume.real (blockEventA d R ε i) := by
  filter_upwards [eventually_volumeReal_blockSumNu_ge hd hR hε hε1,
    volumeReal_blockEventA_ge_blockSumNu_Icc d hR hε.le] with _ hnu hbridge
  exact hnu.trans hbridge

/-- Divergence of the real probability series `∑_i volume.real (blockEventA d R ε (i + 1))`
for `1 ≤ d`, `2 ≤ R`, `0 < ε`, and `ε ≤ 1`. -/
theorem not_summable_volumeReal_blockEventA_succ {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ¬ Summable (fun i : ℕ ↦ volume.real (blockEventA d R ε (i + 1))) := by
  intro hsum_succ
  have hsum : Summable (fun i : ℕ ↦ volume.real (blockEventA d R ε i)) :=
    (summable_nat_add_iff 1).mp hsum_succ
  have hev : ∀ᶠ i : ℕ in atTop,
      (1 / 2 : ℝ) * (i : ℝ) ^ (-(1 - ε / 4)) ≤ volume.real (blockEventA d R ε i) := by
    filter_upwards [eventually_ge_atTop 4, eventually_volumeReal_blockEventA_ge hd hR hε hε1]
      with i hi4 hA
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
    have h4_le : (4 : ℝ) ≤ (i : ℝ) ^ (1 + ε / 4) :=
      (by exact_mod_cast hi4 : (4 : ℝ) ≤ (i : ℝ)).trans ((Real.rpow_one (i : ℝ)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le hi1 (by linarith)))
    have h2_le : 2 / (i : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (i : ℝ) ^ (-(1 - ε / 4)) := calc
      2 / (i : ℝ) ^ 2 = 4 * ((1 / 2 : ℝ) * ((i : ℝ) ^ 2)⁻¹) := by ring
      _ ≤ (i : ℝ) ^ (1 + ε / 4) * ((1 / 2 : ℝ) * ((i : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right h4_le (by positivity)
      _ = (1 / 2 : ℝ) * ((i : ℝ) ^ (1 + ε / 4) * (i : ℝ) ^ (-2 : ℝ)) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hi_pos.le,
          Real.rpow_natCast]; ring
      _ = (1 / 2 : ℝ) * (i : ℝ) ^ (-(1 - ε / 4)) := by
        rw [← Real.rpow_add hi_pos]; congr 2; ring
    have h1_eq : 1 / (i : ℝ) ^ (1 - ε / 4) = (i : ℝ) ^ (-(1 - ε / 4)) := by
      rw [one_div, ← Real.rpow_neg hi_pos.le]
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let f : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) * (i : ℝ) ^ (-(1 - ε / 4))
  have hf_shift : Summable (fun k : ℕ ↦ f (k + N)) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun k ↦ hN (k + N) (Nat.le_add_left N k))
      ((summable_nat_add_iff N).mpr hsum)
  have hrpow_sum : Summable (fun i : ℕ ↦ (i : ℝ) ^ (-(1 - ε / 4))) := by
    simpa [f] using ((summable_nat_add_iff N).mp hf_shift).mul_left 2
  linarith [Real.summable_nat_rpow.mp hrpow_sum]

/-- Extended-real series divergence `(∑' i, volume (blockEventA d R ε (i + 1))) = ∞` for `1 ≤ d`,
`2 ≤ R`, `0 < ε`, and `ε ≤ 1`. -/
theorem tsum_volume_blockEventA_succ_eq_top {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∑' i : ℕ, volume (blockEventA d R ε (i + 1))) = ∞ :=
  (tsum_measure_eq_top_iff_not_summable_measureReal _).mpr
    (not_summable_volumeReal_blockEventA_succ hd hR hε hε1)

/-- Second Borel–Cantelli consequence: for `1 ≤ d`, `2 ≤ R`, `0 < ε`, and `ε ≤ 1`, almost every
`x ∈ unitInterval` belongs to `blockEventA d R ε i` for infinitely many `i`. -/
theorem ae_frequently_mem_blockEventA {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : unitInterval ∂volume, ∃ᶠ i : ℕ in atTop, x ∈ blockEventA d R ε i :=
  ae_frequently_mem_blockEventA_of_tsum_eq_top d hR ε
    (tsum_volume_blockEventA_succ_eq_top hd hR hε hε1)

/-- Unconditional almost-everywhere iterated-logarithm lower bound for the discretized conditional
expectations `blockCondExpZ d R ε i` (`1 ≤ d`, `2 ≤ R`, `0 < ε`, `ε ≤ 1`). -/
theorem ae_limsup_abs_blockCondExpZ_ge {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : unitInterval ∂volume, (((d : ℝ) * Real.sqrt ε / 2 - 2 : ℝ) : EReal) ≤
      Filter.limsup (fun i : ℕ ↦ ((|blockCondExpZ d R ε i x| /
        Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) : ℝ) : EReal)) atTop :=
  ae_limsup_abs_blockCondExpZ_ge_of_tsum_eq_top d hR ε
    (tsum_volume_blockEventA_succ_eq_top hd hR hε hε1)

/-- Frequent-exceedance (`∃ᶠ`) form of `ae_limsup_abs_blockCondExpZ_ge` for `1 ≤ d`, `2 ≤ R`,
`0 < ε`, and `ε ≤ 1`. -/
theorem ae_frequently_abs_blockCondExpZ_ge {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : unitInterval ∂volume, ∀ δ : ℝ, 0 < δ → ∃ᶠ i : ℕ in atTop,
      ((d : ℝ) * Real.sqrt ε / 2 - 2) - δ ≤ |blockCondExpZ d R ε i x| /
        Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) :=
  ae_frequently_abs_blockCondExpZ_ge_of_tsum_eq_top d hR ε
    (tsum_volume_blockEventA_succ_eq_top hd hR hε hε1)

/-- Unconditional almost-everywhere iterated-logarithm lower bound for the block sums
`blockSumY d R ε i` (`1 ≤ d`, `2 ≤ R`, `0 < ε`, `ε ≤ 1`). -/
theorem ae_limsup_abs_blockSumY_ge {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : unitInterval ∂volume, (((d : ℝ) * Real.sqrt ε / 2 - 2 : ℝ) : EReal) ≤
      Filter.limsup (fun i : ℕ ↦ ((|blockSumY d R ε i (x : ℝ)| /
        Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) : ℝ) : EReal)) atTop :=
  ae_limsup_abs_blockSumY_ge_of_tsum_eq_top d hR hε.le
    (tsum_volume_blockEventA_succ_eq_top hd hR hε hε1)

/-- Frequent-exceedance (`∃ᶠ`) form of `ae_limsup_abs_blockSumY_ge` for `1 ≤ d`, `2 ≤ R`,
`0 < ε`, and `ε ≤ 1`. -/
theorem ae_frequently_abs_blockSumY_ge {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : unitInterval ∂volume, ∀ δ : ℝ, 0 < δ → ∃ᶠ i : ℕ in atTop,
      ((d : ℝ) * Real.sqrt ε / 2 - 2) - δ ≤ |blockSumY d R ε i (x : ℝ)| /
        Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) :=
  ae_frequently_abs_blockSumY_ge_of_tsum_eq_top d hR hε.le
    (tsum_volume_blockEventA_succ_eq_top hd hR hε hε1)

/-! ### 5. Active Concrete Witness (`ε = 1 / 2`) -/

/-- Active concrete witness at `ε = 1 / 2`, `R = chooseR (1 / 2)`, and `d = chooseD (1 / 2) 1`
establishing divergence of `∑_i volume (blockEventA d R ε (i + 1))`, strict positivity
`2 < d √ε / 2 - 2`, almost-everywhere iterated-logarithm blowup for `blockSumY`, and existence of
a point `x ∈ unitInterval` achieving infinitely many normalized block sums at least `2`. -/
theorem exists_resonance_witness_half :
    let ε : ℝ := 1 / 2
    let R : ℕ := chooseR ε
    let d : ℕ := chooseD ε 1
    (∑' i : ℕ, volume (blockEventA d R ε (i + 1))) = ∞ ∧
      2 < (d : ℝ) * Real.sqrt ε / 2 - 2 ∧
      (∀ᵐ x : unitInterval ∂volume, (((d : ℝ) * Real.sqrt ε / 2 - 2 : ℝ) : EReal) ≤
        Filter.limsup (fun i : ℕ ↦ ((|blockSumY d R ε i (x : ℝ)| /
          Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) : ℝ) : EReal)) atTop) ∧
      ∃ x : unitInterval, ∃ᶠ i : ℕ in atTop,
        2 ≤ |blockSumY d R ε i (x : ℝ)| /
          Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) := by
  intro ε R d
  have hd : 1 ≤ d := one_le_chooseD ε 1
  have hR : 2 ≤ R := two_le_chooseR ε
  have hε : 0 < ε := by norm_num [ε]
  have hε1 : ε ≤ 1 := by norm_num [ε]
  have hgt2 : 2 < (d : ℝ) * Real.sqrt ε / 2 - 2 := by
    linarith [four_lt_chooseD_mul_sqrt_div_two hε 1]
  set δ : ℝ := ((d : ℝ) * Real.sqrt ε / 2 - 2) - 2
  have hae_freq : ∀ᵐ x : unitInterval ∂volume, ∃ᶠ i : ℕ in atTop,
      2 ≤ |blockSumY d R ε i (x : ℝ)| /
        Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) := by
    filter_upwards [ae_frequently_abs_blockSumY_ge hd hR hε hε1] with x hx
    refine (hx δ (by dsimp [δ]; linarith)).mono fun _ hi ↦ ?_
    dsimp [δ] at hi; linarith
  exact ⟨tsum_volume_blockEventA_succ_eq_top hd hR hε hε1, hgt2,
    ae_limsup_abs_blockSumY_ge hd hR hε hε1, hae_freq.exists⟩

end Papers.arxiv_2310_20257
