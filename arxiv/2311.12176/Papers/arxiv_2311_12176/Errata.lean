module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12176.BanditDivergenceTools
public import Papers.arxiv_2311_12176.BanditPolicy
public import Papers.arxiv_2311_12176.SequentialTestingRate

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexample Witnesses for Verified Source Discrepancies

This module formalizes genuine-carrier counterexamples and edge-case witnesses for every verified
mathematical discrepancy in `arXiv:2311.12176v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.12176».erratum_table2_null_support`: Table 2's literal `q_θ^0(1) = 0`
  violates absolute continuity, making every active-arm `χ²`-divergence `∞` and collapsing
  `p1OptValue` to `0`, whereas `0 < q₀ < 3 / 5` recovers `0 < p1OptValue`.
* `Papers.«arxiv-2311.12176».erratum_misspecified_gaussian_alt_formula`: the unparenthesized
  `μ(ν₁) - μ(νₓ)^2` expression turns negative (`-161 / 800 < 0`) on a valid nonnegative bandit
  whose true alternative-bandit value `gaussianAltValue` is strictly positive.
* `Papers.«arxiv-2311.12176».erratum_gaussian_chisq_mixture_formula`: the mixture `χ²`-divergence
  of active Gaussian arms against `𝒩(0, 1)` on Table 3 strictly exceeds
  `exp ((∑ w_x μ(q_x))^2) - 1`.
* `Papers.«arxiv-2311.12176».erratum_klDiv_null_substitution_false`: on a `Fin 3` channel satisfying
  both finite `χ²`-divergence (`hχ`) and the standing no-null-mixture condition (`hno`), replacing
  one active component of a balanced mixture by the null distribution `q 0` strictly increases
  `klDiv (· ‖ q 0)`.
* `Papers.«arxiv-2311.12176».erratum_rawAlpha_gt_one`: for every `η > 0`, `δ ∈ (0, 1)`, and
  `ζ ∈ (0, 1 / 4]`, there is a unit-variance Gaussian bandit `V` with unique best arm `1` on which
  both the literal unregularized `main.tex:969` expression (for every `IsZetaWeights ζ w`) and the
  unclamped `rawAlpha` exceed `1`.
* `Papers.«arxiv-2311.12176».erratum_bandThresholdFun_non_injective`: `bandThresholdFun K` takes
  every value `δ ∈ (0, 1)` twice on `(0, ∞)` (once in `(0, K)` and once in `(K, ∞)`).
* `Papers.«arxiv-2311.12176».erratum_assumption4_not_implies_assumption5`,
  `Papers.«arxiv-2311.12176».erratum_assumption4_not_implies_alpha_lt_one`: the ratio-regularity
  bounds fail to imply either vanishing active probabilities or decay exponent `0 < α < 1`.
* `Papers.«arxiv-2311.12176».erratum_freedman_factor_two`: the Freedman bound missing the factor
  of `2` in the denominator fails on a single fair `{-1, +1}` Rademacher step (`1 / 2 > exp(-3/4)`).
* `Papers.«arxiv-2311.12176».erratum_lattimore_prop33_9_a_lt_K`: the `0 < a` statement of Lemma
  `\ref{lem:bandit_3}` (Lattimore Proposition 33.9) fails for `0 < a < K` on two independent
  `Bernoulli(1 / 3)` constant processes (`K = 2`, `a = 1 / 2`: `5 / 9 > (1 / 16) * exp(3 / 2)`),
  requiring `(K : ℝ) ≤ a` as in `sup_sum_process_tail_le`.

## Source correspondence

* `\label{table:2}` (`main.tex:312-323, 330`): `erratum_table2_null_support`.
* `(375)`, `(384)` (`main.tex:375, 384`): `erratum_misspecified_gaussian_alt_formula`.
* `(380)`, `(384)` (`main.tex:380, 384`): `erratum_gaussian_chisq_mixture_formula`.
* `(863)`, `(1371)` (`main.tex:863, 1371`): `erratum_klDiv_null_substitution_false`.
* `(969)` (`main.tex:969`): `erratum_rawAlpha_gt_one`.
* `(943)`, `(951)` (`main.tex:943, 951`): `erratum_bandThresholdFun_non_injective`.
* `(421)`, `(428-433)`, `(1277)` (`main.tex:421, 428-433, 1277`):
  `erratum_assumption4_not_implies_assumption5`, `erratum_assumption4_not_implies_alpha_lt_one`.
* `(490)` (`main.tex:490`): `erratum_freedman_factor_two`.
* `\label{lem:bandit_3}` (`main.tex:1158-1170`): `erratum_lattimore_prop33_9_a_lt_K`.
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section Table2Erratum

private lemma bernoulliMeasure_true_ne_zero {p : unitInterval} (hp : 0 < (p : ℝ)) :
    bernoulliMeasure true false p {true} ≠ 0 := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
    ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
  exact hp.ne'

private lemma bernoulliTable2_zero_not_ac (θ x : Fin 3) (hx : x ≠ 0) :
    ¬ bernoulliTable2 0 θ x ≪ bernoulliTable2 0 θ 0 := by
  intro hac
  have hnull : bernoulliTable2 0 θ 0 {true} = 0 := by
    rw [bernoulliTable2_apply_0, bernoulliMeasure_zero,
      Measure.dirac_apply' _ (measurableSet_singleton true),
      Set.indicator_of_notMem (by simp)]
  have hzero := hac hnull
  have hfin : x = 1 ∨ x = 2 := by fin_cases x <;> simp_all
  rcases hfin with rfl | rfl
  · rw [bernoulliTable2_apply_1] at hzero
    exact bernoulliMeasure_true_ne_zero (p := ⟨3 / 5, by norm_num, by norm_num⟩)
      (by norm_num) hzero
  · rw [bernoulliTable2_apply_2] at hzero
    exact bernoulliMeasure_true_ne_zero (p := ⟨9 / 10, by norm_num, by norm_num⟩)
      (by norm_num) hzero

private lemma bernoulliTable2_zero_mix_not_ac (θ : Fin 3) {w : Fin 3 → ℝ≥0}
    (hw : IsNonNullWeights w) :
    ¬ nonNullMix w (bernoulliTable2 0 θ) ≪ bernoulliTable2 0 θ 0 := by
  intro hac
  have hnull : bernoulliTable2 0 θ 0 {true} = 0 := by
    rw [bernoulliTable2_apply_0, bernoulliMeasure_zero,
      Measure.dirac_apply' _ (measurableSet_singleton true),
      Set.indicator_of_notMem (by simp)]
  have hzero := hac hnull
  rw [nonNullMix_def, FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_three, hw.1, zero_smul]
    at hzero
  simp only [FunLike.coe_zero, Pi.zero_apply, zero_add, ← Measure.coe_nnreal_smul, smul_apply,
    smul_eq_mul, add_eq_zero, mul_eq_zero] at hzero
  have h1 := bernoulliMeasure_true_ne_zero (p := ⟨3 / 5, by norm_num, by norm_num⟩) (by norm_num)
  have h2 := bernoulliMeasure_true_ne_zero (p := ⟨9 / 10, by norm_num, by norm_num⟩) (by norm_num)
  rw [bernoulliTable2_apply_1] at hzero
  rw [bernoulliTable2_apply_2] at hzero
  have hw1 : w 1 = 0 := by
    rcases hzero.1 with h | h
    · exact ENNReal.coe_eq_zero.mp h
    · exact absurd h h1
  have hw2 : w 2 = 0 := by
    rcases hzero.2 with h | h
    · exact ENNReal.coe_eq_zero.mp h
    · exact absurd h h2
  have hsum := hw.2
  rw [Fin.sum_univ_three, hw.1, hw1, hw2] at hsum
  norm_num at hsum

private lemma binaryKL_pos_of_val_ne {p q : unitInterval} (h : (p : ℝ) ≠ (q : ℝ)) :
    0 < klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) := by
  rw [← binaryKL_def, pos_iff_ne_zero, ne_eq, binaryKL_eq_zero_iff]
  exact fun heq ↦ h (congrArg Subtype.val heq)

/-- On `bernoulliTable2 0`, setting the null parameter `q₀ = 0` violates absolute continuity on
every active arm and active-arm mixture, collapsing `p1OptValue` to `0`, whereas any
`0 < q₀ < 3 / 5` yields `0 < p1OptValue`. -/
theorem erratum_table2_null_support :
    (∀ θ x : Fin 3, x ≠ 0 →
      chiSqDiv (bernoulliTable2 0 θ x) (bernoulliTable2 0 θ 0) = ∞) ∧
    (∀ θ : Fin 3, ∀ w : Fin 3 → ℝ≥0, IsNonNullWeights w →
      chiSqDiv (nonNullMix w (bernoulliTable2 0 θ)) (bernoulliTable2 0 θ 0) = ∞) ∧
    p1OptValue bernoulliTable1 (bernoulliTable2 0) = 0 ∧
    (∀ q₀ : unitInterval, 0 < (q₀ : ℝ) → (q₀ : ℝ) < 3 / 5 →
      0 < p1OptValue bernoulliTable1 (bernoulliTable2 q₀)) := by
  refine ⟨fun θ x hx ↦ chiSqDiv_of_not_ac (bernoulliTable2_zero_not_ac θ x hx),
    fun θ w hw ↦ chiSqDiv_of_not_ac (bernoulliTable2_zero_mix_not_ac θ hw), ?_, ?_⟩
  · have hpair0 : ∀ θ w θ', IsNonNullWeights w →
        pairRatio bernoulliTable1 (bernoulliTable2 0) θ w θ' = 0 := fun θ w θ' hw ↦ by
      rw [pairRatio_def, ite_eq_left_iff.mpr]
      exact absurd (chiSqDiv_of_not_ac (bernoulliTable2_zero_mix_not_ac θ hw))
    have htw0 : ∀ θ w, IsNonNullWeights w →
        thetaWeightVal bernoulliTable1 (bernoulliTable2 0) θ w = 0 := fun θ w hw ↦ by
      rw [thetaWeightVal_def]
      obtain ⟨θ', hθ'⟩ := alt_nonempty (by decide : 2 ≤ Fintype.card (Fin 3)) θ
      have hset : {r : ℝ | ∃ t : Fin 3, t ≠ θ ∧
          r = pairRatio bernoulliTable1 (bernoulliTable2 0) θ w t} = {0} := by
        ext r; constructor
        · rintro ⟨t, _, rfl⟩; simp [hpair0 θ w t hw]
        · rintro rfl; exact ⟨θ', (Finset.mem_filter.mp hθ').2, (hpair0 θ w θ' hw).symm⟩
      rw [hset, csInf_singleton]
    have hopt0 : ∀ θ : Fin 3, thetaOptVal bernoulliTable1 (bernoulliTable2 0) θ = 0 := fun θ ↦ by
      rw [thetaOptVal_def]
      have hset : {r : ℝ | ∃ w : Fin 3 → ℝ≥0, IsNonNullWeights w ∧
          r = thetaWeightVal bernoulliTable1 (bernoulliTable2 0) θ w} = {0} := by
        ext r; constructor
        · rintro ⟨w, hw, rfl⟩; simp [htw0 θ w hw]
        · rintro rfl
          exact ⟨unifNonNullWeights 2, unifNonNullWeights_isNonNullWeights (by decide),
            (htw0 θ _ (unifNonNullWeights_isNonNullWeights (by decide))).symm⟩
      rw [hset, csSup_singleton]
    refine le_antisymm ?_ (p1OptValue_nonneg (by decide) bernoulliTable1 (bernoulliTable2 0))
    rw [p1OptValue_def]
    exact (Finset.inf'_le (fun θ ↦ thetaOptVal bernoulliTable1 (bernoulliTable2 0) θ)
      (Finset.mem_univ (0 : Fin 3))).trans_eq (hopt0 0)
  · intro q₀ hq₀_pos hq₀_lt
    have hq₀_lt1 : (q₀ : ℝ) < 1 := hq₀_lt.trans (by norm_num)
    have hfin3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    have hkl_fin : ∀ θ₁ θ₂ x : Fin 3,
        klDiv (bernoulliTable1 θ₁ x) (bernoulliTable1 θ₂ x) ≠ ∞ := by
      have hbt1_ne : ∀ θ x : Fin 3, x ≠ 0 →
          ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
            bernoulliTable1 θ x = bernoulliMeasure true false p := by
        intro θ x hx
        rcases hfin3 θ with rfl | rfl | rfl <;> rcases hfin3 x with rfl | rfl | rfl
        · exact absurd rfl hx
        · exact ⟨_, by norm_num, by norm_num, bernoulliTable1_0_1⟩
        · exact ⟨_, by norm_num, by norm_num, bernoulliTable1_0_2⟩
        · exact absurd rfl hx
        · exact ⟨_, by norm_num, by norm_num, bernoulliTable1_1_1⟩
        · exact ⟨_, by norm_num, by norm_num, bernoulliTable1_1_2⟩
        · exact absurd rfl hx
        · exact ⟨_, by norm_num, by norm_num, bernoulliTable1_2_1⟩
        · exact ⟨_, by norm_num, by norm_num, bernoulliTable1_2_2⟩
      intro θ₁ θ₂ x
      rcases eq_or_ne x 0 with rfl | hx
      · exact (bernoulliTable1_null_klDiv θ₁ θ₂).symm ▸ ENNReal.zero_ne_top
      · obtain ⟨p₁, _, _, hp₁⟩ := hbt1_ne θ₁ x hx
        obtain ⟨p₂, hp₂0, hp₂1, hp₂⟩ := hbt1_ne θ₂ x hx
        rw [hp₁, hp₂, ← binaryKL_def]
        exact binaryKL_ne_top_of_pos_of_lt_one p₁ hp₂0 hp₂1
    have hdist : ∀ θ₁ θ₂ : Fin 3, θ₁ ≠ θ₂ →
        ∃ x ≠ 0, 0 < klDiv (bernoulliTable1 θ₁ x) (bernoulliTable1 θ₂ x) := by
      intro θ₁ θ₂ hne; fin_cases θ₁ <;> fin_cases θ₂
      · exact absurd rfl hne
      · exact ⟨2, by decide, binaryKL_pos_of_val_ne (by norm_num)⟩
      · exact ⟨1, by decide, binaryKL_pos_of_val_ne (by norm_num)⟩
      · exact ⟨2, by decide, binaryKL_pos_of_val_ne (by norm_num)⟩
      · exact absurd rfl hne
      · exact ⟨1, by decide, binaryKL_pos_of_val_ne (by norm_num)⟩
      · exact ⟨1, by decide, binaryKL_pos_of_val_ne (by norm_num)⟩
      · exact ⟨1, by decide, binaryKL_pos_of_val_ne (by norm_num)⟩
      · exact absurd rfl hne
    have hχ : ∀ θ x : Fin 3, x ≠ 0 →
        chiSqDiv (bernoulliTable2 q₀ θ x) (bernoulliTable2 q₀ θ 0) ≠ ∞ := by
      intro θ x hx
      rw [bernoulliTable2_apply_0]
      rcases hfin3 x with rfl | rfl | rfl
      · exact absurd rfl hx
      · rw [bernoulliTable2_apply_1, chiSqDiv_bernoulliMeasure_of_pos_of_lt_one _ hq₀_pos hq₀_lt1]
        exact ENNReal.ofReal_ne_top
      · rw [bernoulliTable2_apply_2, chiSqDiv_bernoulliMeasure_of_pos_of_lt_one _ hq₀_pos hq₀_lt1]
        exact ENNReal.ofReal_ne_top
    have hno : ∀ θ : Fin 3, ¬ ∃ w : Fin 3 → ℝ≥0,
        IsNonNullWeights w ∧ nonNullMix w (bernoulliTable2 q₀ θ) = bernoulliTable2 q₀ θ 0 := by
      rintro θ ⟨w, hw, heq⟩
      refine bernoulliTable2_no_mixture_eq q₀ hq₀_lt θ ⟨fun i ↦ w i.succ, ?_, ?_⟩
      · rw [Fin.sum_univ_two]
        have hs := hw.2; rw [Fin.sum_univ_three, hw.1, zero_add] at hs; exact hs
      · rw [nonNullMix_def, Fin.sum_univ_three, hw.1, zero_smul, zero_add] at heq; exact heq
    exact p1OptValue_pos (by decide) (by decide) bernoulliTable1 (bernoulliTable2 q₀)
      hkl_fin hdist hχ hno

end Table2Erratum

section GaussianFormulaErrata

/-- On `V = ⟨![0, 2, 19 / 10], rfl⟩` with `w = ![0, 1 / 2, 1 / 2]`, arm `1` is the unique best
arm and all arm means are nonnegative, yet the unparenthesized formula `μ(ν₁) - μ(ν₂)^2` gives
`-161 / 800 < 0 < gaussianAltValue V w`. -/
theorem erratum_misspecified_gaussian_alt_formula :
    let V : GaussianBandit 2 := ⟨![0, 2, 19 / 10], rfl⟩
    let w : Fin 3 → ℝ≥0 := ![0, 1 / 2, 1 / 2]
    UniqueBestArm V 1 ∧ (∀ x : Fin 3, 0 ≤ V.mean x) ∧ IsNonNullWeights w ∧
      (w 2 : ℝ) * (w 1 : ℝ) / ((w 2 : ℝ) + (w 1 : ℝ)) * (V.mean 1 - V.mean 2 ^ 2) / 2 =
        -161 / 800 ∧
      (-161 / 800 : ℝ) < 0 ∧
      0 < gaussianAltValue V w := by
  dsimp only
  let V : GaussianBandit 2 := ⟨![0, 2, 19 / 10], rfl⟩
  let w : Fin 3 → ℝ≥0 := ![0, 1 / 2, 1 / 2]
  have hbest : UniqueBestArm V 1 := by
    intro x hx; fin_cases x
    · norm_num [V]
    · exact absurd rfl hx
    · norm_num [V]
  have hnn : ∀ x : Fin 3, 0 ≤ V.mean x := fun x ↦ by fin_cases x <;> norm_num [V]
  have hw : IsNonNullWeights w := by
    refine ⟨rfl, ?_⟩
    rw [Fin.sum_univ_three]
    norm_num [w]
  have hval : gaussianAltValue V w = 1 / 800 := by
    rw [gaussianAltValue_eq_inf'_of_nonneg (by decide : 2 ≤ 2) hbest (by decide : (1 : Fin 3) ≠ 0)
      hnn w]
    have hset : ((Finset.univ.erase (0 : Fin 3)).erase 1) = {2} := by decide
    rw [Finset.inf'_congr _ hset (fun _ _ ↦ rfl), Finset.inf'_singleton]
    norm_num [V, w]
  refine ⟨hbest, hnn, hw, ?_, by norm_num, by rw [hval]; norm_num⟩
  norm_num [V, w]

/-- On `gaussianTable3` with balanced weights `w = ![0, 1 / 2, 1 / 2]`, the true `χ²`-divergence
of the Gaussian mixture against `𝒩(0, 1)` strictly exceeds `exp ((∑_{x ≠ 0} w x * μ x)^2) - 1`. -/
theorem erratum_gaussian_chisq_mixture_formula :
    let w : Fin 3 → ℝ≥0 := ![0, 1 / 2, 1 / 2]
    IsNonNullWeights w ∧
      Real.exp ((∑ x ∈ Finset.univ.erase (0 : Fin 3), (w x : ℝ) * gaussianTable3.mean x) ^ 2) - 1 <
        (chiSqDiv (nonNullMix w gaussianTable3.armLaw) (gaussianTable3.armLaw 0)).toReal := by
  dsimp only
  let w : Fin 3 → ℝ≥0 := ![0, 1 / 2, 1 / 2]
  have hw : IsNonNullWeights w := ⟨rfl, by rw [Fin.sum_univ_three]; norm_num [w]⟩
  refine ⟨hw, ?_⟩
  have hm0 : gaussianTable3.mean 0 = 0 := gaussianTable3.mean_zero
  have hm1 : gaussianTable3.mean 1 = 1 := by rfl
  have hm2 : gaussianTable3.mean 2 = 1 / 2 := by rfl
  have hmean_eq : (∑ x ∈ Finset.univ.erase (0 : Fin 3),
      (w x : ℝ) * gaussianTable3.mean x) ^ 2 = 9 / 16 := by
    have hset : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [hset, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hm1, hm2]
    norm_num [w]
  have hchi_eq :
      (chiSqDiv (nonNullMix w gaussianTable3.armLaw) (gaussianTable3.armLaw 0)).toReal =
        (1 / 4) * Real.exp 1 + (1 / 2) * Real.exp (1 / 2) + (1 / 4) * Real.exp (1 / 4) - 1 := by
    have hq_eq : gaussianTable3.armLaw = fun x ↦ gaussianReal (gaussianTable3.mean x) 1 :=
      funext fun x ↦ GaussianBandit.armLaw_def _ x
    have h0_eq : (fun x ↦ gaussianReal (gaussianTable3.mean x) 1) 0 = gaussianReal 0 1 := by
      dsimp only; rw [hm0]
    rw [hq_eq, h0_eq, toReal_chiSqDiv_gaussianReal_mix_eq gaussianTable3.mean hw.2,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      hm0, hm1, hm2]
    norm_num [w]
    ring
  rw [hmean_eq, hchi_eq, sub_lt_sub_iff_right]
  let t : ℝ := Real.exp (1 / 16)
  have ht_gt : 1 < t := Real.one_lt_exp_iff.mpr (by norm_num)
  have ht4 : Real.exp (1 / 4) = t ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have ht8 : Real.exp (1 / 2) = t ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have ht9 : Real.exp (9 / 16) = t ^ 9 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have ht16 : Real.exp 1 = t ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [ht4, ht8, ht9, ht16]
  have hid : (1 / 4 : ℝ) * t ^ 16 + (1 / 2) * t ^ 8 + (1 / 4) * t ^ 4 - t ^ 9 =
      (1 / 4) * t ^ 8 * (t ^ 4 - 1) ^ 2 + (1 / 4) * t ^ 4 * (t ^ 2 - 1) ^ 2 +
        (1 / 2) * t ^ 6 * (t ^ 3 - 1) ^ 2 := by ring
  have h1 : 0 < (1 / 4 : ℝ) * t ^ 8 * (t ^ 4 - 1) ^ 2 := by
    have hpow : 1 < t ^ 4 := one_lt_pow₀ ht_gt (by decide)
    positivity
  have h2 : 0 ≤ (1 / 4 : ℝ) * t ^ 4 * (t ^ 2 - 1) ^ 2 := by positivity
  have h3 : 0 ≤ (1 / 2 : ℝ) * t ^ 6 * (t ^ 3 - 1) ^ 2 := by positivity
  linarith

end GaussianFormulaErrata

section NullSubstitutionErratum

private noncomputable def fin3Measure (p : Fin 3 → ℝ≥0) : Measure (Fin 3) :=
  Measure.count.withDensity fun i ↦ (p i : ℝ≥0∞)

private lemma fin3Measure_apply_singleton (p : Fin 3 → ℝ≥0) (i : Fin 3) :
    fin3Measure p {i} = (p i : ℝ≥0∞) := by
  rw [fin3Measure, withDensity_apply _ (measurableSet_singleton i), lintegral_singleton,
    Measure.count_singleton, mul_one]

private lemma fin3Measure_univ (p : Fin 3 → ℝ≥0) :
    fin3Measure p Set.univ = ∑ i : Fin 3, (p i : ℝ≥0∞) := by
  rw [fin3Measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count, tsum_fintype]

private lemma fin3Measure_isFinite (p : Fin 3 → ℝ≥0) : IsFiniteMeasure (fin3Measure p) :=
  ⟨by rw [fin3Measure_univ]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.coe_lt_top⟩

private lemma fin3Measure_isProb (p : Fin 3 → ℝ≥0) (hp : ∑ i : Fin 3, p i = 1) :
    IsProbabilityMeasure (fin3Measure p) := by
  refine ⟨?_⟩
  rw [fin3Measure_univ]
  exact_mod_cast hp

private lemma fin3Measure_half_mix (p₁ p₂ : Fin 3 → ℝ≥0) :
    (1 / 2 : ℝ≥0) • fin3Measure p₁ + (1 / 2 : ℝ≥0) • fin3Measure p₂ =
      fin3Measure (fun i ↦ (1 / 2 : ℝ≥0) * p₁ i + (1 / 2 : ℝ≥0) * p₂ i) := by
  ext s _
  simp only [add_apply, ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul, fin3Measure,
    withDensity_apply _ (MeasurableSet.of_discrete (s := s))]
  rw [← lintegral_const_mul _ Measurable.of_discrete,
    ← lintegral_const_mul _ Measurable.of_discrete,
    ← lintegral_add_left (Measurable.of_discrete.const_mul _)]
  refine lintegral_congr fun i ↦ ?_
  simp only [ENNReal.coe_add, ENNReal.coe_mul]

private lemma fin3Measure_ac_of_pos (a b : Fin 3 → ℝ≥0) (hb : ∀ i, 0 < b i) :
    fin3Measure a ≪ fin3Measure b := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have hs_empty : s = ∅ := by
    ext i
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hi
    have hle : fin3Measure b {i} ≤ fin3Measure b s := measure_mono (Set.singleton_subset_iff.mpr hi)
    rw [hs, fin3Measure_apply_singleton, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at hle
    exact (hb i).ne' hle
  rw [hs_empty, measure_empty]

private lemma fin3Measure_rnDeriv (a b : Fin 3 → ℝ≥0) :
    (fin3Measure a).rnDeriv (fin3Measure b) =ᵐ[fin3Measure b]
      fun i ↦ (a i : ℝ≥0∞) / (b i : ℝ≥0∞) := by
  have : IsFiniteMeasure (fin3Measure a) := fin3Measure_isFinite a
  have : IsFiniteMeasure (fin3Measure b) := fin3Measure_isFinite b
  have ha_ac : fin3Measure a ≪ Measure.count := withDensity_absolutelyContinuous _ _
  have hb_ac : fin3Measure b ≪ Measure.count := withDensity_absolutelyContinuous _ _
  have ha_rn : (fin3Measure a).rnDeriv Measure.count =ᵐ[Measure.count] fun i ↦ (a i : ℝ≥0∞) :=
    Measure.rnDeriv_withDensity Measure.count Measurable.of_discrete
  have hb_rn : (fin3Measure b).rnDeriv Measure.count =ᵐ[Measure.count] fun i ↦ (b i : ℝ≥0∞) :=
    Measure.rnDeriv_withDensity Measure.count Measurable.of_discrete
  filter_upwards [Measure.rnDeriv_eq_div ha_ac hb_ac, hb_ac ha_rn, hb_ac hb_rn] with i h1 h2 h3
  rw [h1, h2, h3]

private lemma fin3Measure_chiSqDiv_ne_top (a b : Fin 3 → ℝ≥0) (hb : ∀ i, 0 < b i) :
    chiSqDiv (fin3Measure a) (fin3Measure b) ≠ ∞ := by
  rw [chiSqDiv_of_ac (fin3Measure_ac_of_pos a b hb)]
  have hcongr :
      (fun i ↦ ENNReal.ofReal ((((fin3Measure a).rnDeriv (fin3Measure b) i).toReal - 1) ^ 2))
      =ᵐ[fin3Measure b]
      fun i ↦ ENNReal.ofReal ((((a i : ℝ≥0∞) / (b i : ℝ≥0∞)).toReal - 1) ^ 2) := by
    filter_upwards [fin3Measure_rnDeriv a b] with i hi
    rw [hi]
  rw [lintegral_congr_ae hcongr, fin3Measure,
    lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete Measurable.of_discrete,
    lintegral_count, tsum_fintype]
  exact (ENNReal.sum_lt_top.mpr fun i _ ↦
    ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top).ne

private lemma fin3Measure_klDiv_eq (a b : Fin 3 → ℝ≥0)
    (ha : ∑ i : Fin 3, a i = 1) (hb : ∑ i : Fin 3, b i = 1) (hb_pos : ∀ i, 0 < b i) :
    klDiv (fin3Measure a) (fin3Measure b) =
      ENNReal.ofReal (∑ i : Fin 3, (a i : ℝ) * Real.log ((a i : ℝ) / (b i : ℝ))) := by
  have : IsProbabilityMeasure (fin3Measure a) := fin3Measure_isProb a ha
  have : IsProbabilityMeasure (fin3Measure b) := fin3Measure_isProb b hb
  rw [klDiv_eq_lintegral_klFun_of_ac (fin3Measure_ac_of_pos a b hb_pos)]
  have hcongr :
      (fun i ↦ ENNReal.ofReal (klFun (((fin3Measure a).rnDeriv (fin3Measure b) i).toReal)))
      =ᵐ[fin3Measure b]
      fun i ↦ ENNReal.ofReal (klFun ((a i : ℝ) / (b i : ℝ))) := by
    filter_upwards [fin3Measure_rnDeriv a b] with i hi
    rw [hi, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal]
  rw [lintegral_congr_ae hcongr, fin3Measure,
    lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete Measurable.of_discrete,
    lintegral_count, tsum_fintype]
  have hterm : ∀ i : Fin 3, (b i : ℝ≥0∞) * ENNReal.ofReal (klFun ((a i : ℝ) / (b i : ℝ))) =
      ENNReal.ofReal ((b i : ℝ) * klFun ((a i : ℝ) / (b i : ℝ))) := fun i ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul (b i).coe_nonneg]
  simp only [Pi.mul_apply, hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (b i).coe_nonneg (klFun_nonneg (div_nonneg (a i).coe_nonneg (b i).coe_nonneg))]
  congr 1
  have hsum_a : ∑ i : Fin 3, (a i : ℝ) = 1 := by simpa using congrArg NNReal.toReal ha
  have hsum_b : ∑ i : Fin 3, (b i : ℝ) = 1 := by simpa using congrArg NNReal.toReal hb
  have hkl : ∀ i : Fin 3, (b i : ℝ) * klFun ((a i : ℝ) / (b i : ℝ)) =
      (a i : ℝ) * Real.log ((a i : ℝ) / (b i : ℝ)) + ((b i : ℝ) - (a i : ℝ)) := fun i ↦ by
    have hbi : (b i : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hb_pos i)).ne'
    rw [klFun]
    field_simp [hbi]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hkl i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hsum_a, hsum_b, sub_self, add_zero]

/-- On a `Fin 3` channel `q` satisfying both finite active-arm `χ²`-divergence (`hχ`) and the
standing no-null-mixture hypothesis (`hno`, `main.tex:288, 353, 364`), replacing one active
component in a balanced mixture by the null distribution `q 0` strictly increases `klDiv (· ‖ q 0)`,
refuting the monotonicity step used at `main.tex:863, 1371`. -/
theorem erratum_klDiv_null_substitution_false :
    ∃ q : Fin 3 → Measure (Fin 3),
      (∀ x, IsProbabilityMeasure (q x)) ∧
      (∀ x, x ≠ 0 → chiSqDiv (q x) (q 0) ≠ ∞) ∧
      (¬ ∃ w : Fin 3 → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0) ∧
      klDiv ((1 / 2 : ℝ≥0) • q 1 + (1 / 2 : ℝ≥0) • q 2) (q 0) <
        klDiv ((1 / 2 : ℝ≥0) • q 1 + (1 / 2 : ℝ≥0) • q 0) (q 0) := by
  let p0 : Fin 3 → ℝ≥0 := ![3 / 8, 3 / 8, 1 / 4]
  let p1 : Fin 3 → ℝ≥0 := ![3 / 4, 1 / 16, 3 / 16]
  let p2 : Fin 3 → ℝ≥0 := ![1 / 16, 3 / 4, 3 / 16]
  let q : Fin 3 → Measure (Fin 3) := ![fin3Measure p0, fin3Measure p1, fin3Measure p2]
  have hp0_sum : ∑ i : Fin 3, p0 i = 1 := by
    apply NNReal.coe_injective; simp [Fin.sum_univ_three, p0]; norm_num
  have hp1_sum : ∑ i : Fin 3, p1 i = 1 := by
    apply NNReal.coe_injective; simp [Fin.sum_univ_three, p1]; norm_num
  have hp2_sum : ∑ i : Fin 3, p2 i = 1 := by
    apply NNReal.coe_injective; simp [Fin.sum_univ_three, p2]; norm_num
  have hp0_pos : ∀ i : Fin 3, 0 < p0 i := fun i ↦ by
    fin_cases i <;> simp [p0]
  have hprob : ∀ x : Fin 3, IsProbabilityMeasure (q x) := fun x ↦ by
    fin_cases x
    · exact fin3Measure_isProb p0 hp0_sum
    · exact fin3Measure_isProb p1 hp1_sum
    · exact fin3Measure_isProb p2 hp2_sum
  have hχ : ∀ x : Fin 3, x ≠ 0 → chiSqDiv (q x) (q 0) ≠ ∞ := fun x hx ↦ by
    fin_cases x
    · exact absurd rfl hx
    · exact fin3Measure_chiSqDiv_ne_top p1 p0 hp0_pos
    · exact fin3Measure_chiSqDiv_ne_top p2 p0 hp0_pos
  have hno : ¬ ∃ w : Fin 3 → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0 := by
    rintro ⟨w, hw, heq⟩
    have h2 := congrArg (fun μ : Measure (Fin 3) ↦ μ {2}) heq
    rw [nonNullMix_def, FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_three, hw.1, zero_smul,
      FunLike.coe_zero, Pi.zero_apply, zero_add] at h2
    simp only [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul, q, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      fin3Measure_apply_singleton, p0, p1, p2] at h2
    have hsum12 : w 1 + w 2 = 1 := by
      have hs := hw.2
      rw [Fin.sum_univ_three, hw.1, zero_add] at hs
      exact hs
    rw [← add_mul, ← ENNReal.coe_add, hsum12, ENNReal.coe_one, one_mul] at h2
    have hreal := congrArg ENNReal.toReal h2
    norm_num at hreal
  refine ⟨q, hprob, hχ, hno, ?_⟩
  let m12 : Fin 3 → ℝ≥0 := fun i ↦ (1 / 2 : ℝ≥0) * p1 i + (1 / 2 : ℝ≥0) * p2 i
  let m10 : Fin 3 → ℝ≥0 := fun i ↦ (1 / 2 : ℝ≥0) * p1 i + (1 / 2 : ℝ≥0) * p0 i
  have hm12_sum : ∑ i : Fin 3, m12 i = 1 := by
    apply NNReal.coe_injective; simp [Fin.sum_univ_three, m12, p1, p2]; norm_num
  have hm10_sum : ∑ i : Fin 3, m10 i = 1 := by
    apply NNReal.coe_injective; simp [Fin.sum_univ_three, m10, p1, p0]; norm_num
  have hq0 : q 0 = fin3Measure p0 := rfl
  have hq1 : q 1 = fin3Measure p1 := rfl
  have hq2 : q 2 = fin3Measure p2 := rfl
  rw [hq0, hq1, hq2, fin3Measure_half_mix, fin3Measure_half_mix,
    fin3Measure_klDiv_eq m12 p0 hm12_sum hp0_sum hp0_pos,
    fin3Measure_klDiv_eq m10 p0 hm10_sum hp0_sum hp0_pos]
  have hval12 : (32 : ℝ) * ∑ i : Fin 3, (m12 i : ℝ) * Real.log ((m12 i : ℝ) / (p0 i : ℝ)) =
      Real.log ((13 / 12 : ℝ) ^ 26 * (3 / 4 : ℝ) ^ 6) := by
    rw [Fin.sum_univ_three, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
    simp only [m12, p0, p1, p2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    push_cast; norm_num only; ring
  have hval10 : (32 : ℝ) * ∑ i : Fin 3, (m10 i : ℝ) * Real.log ((m10 i : ℝ) / (p0 i : ℝ)) =
      Real.log ((3 / 2 : ℝ) ^ 18 * (7 / 12 : ℝ) ^ 7 * (7 / 8 : ℝ) ^ 7) := by
    rw [Fin.sum_univ_three, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    simp only [m10, p0, p1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    push_cast; norm_num only; ring
  have hrat : (13 / 12 : ℝ) ^ 26 * (3 / 4 : ℝ) ^ 6 <
      (3 / 2 : ℝ) ^ 18 * (7 / 12 : ℝ) ^ 7 * (7 / 8 : ℝ) ^ 7 := by norm_num
  have hlog_lt := Real.log_lt_log (by positivity) hrat
  rw [← hval12, ← hval10] at hlog_lt
  have hlt : ∑ i : Fin 3, (m12 i : ℝ) * Real.log ((m12 i : ℝ) / (p0 i : ℝ)) <
      ∑ i : Fin 3, (m10 i : ℝ) * Real.log ((m10 i : ℝ) / (p0 i : ℝ)) := by linarith
  have hpos10 : 0 < ∑ i : Fin 3, (m10 i : ℝ) * Real.log ((m10 i : ℝ) / (p0 i : ℝ)) := by
    have hgt1 : (1 : ℝ) < (3 / 2 : ℝ) ^ 18 * (7 / 12 : ℝ) ^ 7 * (7 / 8 : ℝ) ^ 7 := by norm_num
    have hlog_pos : 0 < Real.log ((3 / 2 : ℝ) ^ 18 * (7 / 12 : ℝ) ^ 7 * (7 / 8 : ℝ) ^ 7) :=
      Real.log_pos hgt1
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff hpos10).mpr hlt

end NullSubstitutionErratum

section RawAlphaAndThresholdErrata

/-- Each active arm of `gaussianTable3` has finite Pearson `χ²`-divergence to arm `0`. -/
lemma gaussianTable3_chiSqDiv_ne_top :
    ∀ x : Fin 3, x ≠ 0 →
      chiSqDiv (gaussianTable3.armLaw x) (gaussianTable3.armLaw 0) ≠ ∞ := by
  intro x _
  rw [GaussianBandit.armLaw_def, GaussianBandit.armLaw_def, gaussianTable3.mean_zero]
  exact chiSqDiv_gaussianReal_one_ne_top (gaussianTable3.mean x)

/-- No active-arm mixture on `gaussianTable3` equals the null arm distribution `𝒩(0, 1)`. -/
lemma gaussianTable3_no_nonNullMix :
    ¬ ∃ w : Fin 3 → ℝ≥0,
      IsNonNullWeights w ∧ nonNullMix w gaussianTable3.armLaw = gaussianTable3.armLaw 0 := by
  rintro ⟨w, hw, heq⟩
  refine gaussianTable3_no_mixture_eq ⟨fun i ↦ w i.succ, ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    have hs := hw.2
    rw [Fin.sum_univ_three, hw.1, zero_add] at hs
    exact hs
  · rw [nonNullMix_def, Fin.sum_univ_three, hw.1, zero_smul, zero_add] at heq
    exact heq

/-- For every `η > 0`, `δ ∈ (0, 1)`, and `ζ ∈ (0, 1 / 4]`, there exists a unit-variance Gaussian
bandit `V` with unique best arm `1` on which both the literal unregularized formula at
`main.tex:969` (for every `IsZetaWeights ζ w`) and the regularized `rawAlpha` exceed `1`. -/
theorem erratum_rawAlpha_gt_one {η δ ζ : ℝ} (hη : 0 < η) (hδ : δ ∈ Set.Ioo 0 1)
    (hζ : ζ ∈ Set.Ioc 0 (1 / 4)) :
    ∃ V : GaussianBandit 2,
      UniqueBestArm V 1 ∧
      (∀ w : Fin 3 → ℝ≥0, IsZetaWeights ζ w →
        1 < (2 * η / (chiSqDiv (nonNullMix w gaussianTable3.armLaw)
            (gaussianTable3.armLaw 0)).toReal) *
          (gaussianAltValue V w / |Real.log δ|)) ∧
      1 < rawAlpha gaussianTable3.armLaw ζ (by decide) hζ.1 (by norm_num; linarith [hζ.2])
        gaussianTable3_chiSqDiv_ne_top gaussianTable3_no_nonNullMix η δ V := by
  have hlog_pos : 0 < |Real.log δ| := abs_pos.mpr (Real.log_neg hδ.1 hδ.2).ne
  have hζ0 : 0 < ζ := hζ.1
  have hζK : (2 : ℝ) * ζ ≤ 1 / 2 := by linarith [hζ.2]
  let R : ℝ := Real.sqrt (16 * Real.exp 1 * |Real.log δ| / (2 * η * ζ) + 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : 16 * Real.exp 1 * |Real.log δ| / (2 * η * ζ) < R ^ 2 := by
    have hnn : 0 ≤ 16 * Real.exp 1 * |Real.log δ| / (2 * η * ζ) + 1 := by positivity
    rw [Real.sq_sqrt hnn]; linarith
  let V : GaussianBandit 2 := ⟨![0, R, R / 2], rfl⟩
  have hbest : UniqueBestArm V 1 := by
    intro x hx; fin_cases x
    · simp [V, hR_pos]
    · exact absurd rfl hx
    · simp [V]; linarith
  have hV_nn : ∀ x : Fin 3, 0 ≤ V.mean x := fun x ↦ by
    fin_cases x
    · simp [V]
    · exact hR_pos.le
    · simp [V]; linarith
  have h1_lt : 1 < (2 * η / Real.exp 1) * (ζ * R ^ 2 / 16 / |Real.log δ|) := by
    have hden_pos : 0 < 2 * η * ζ := by positivity
    have hmul : 16 * Real.exp 1 * |Real.log δ| < 2 * η * ζ * R ^ 2 := by
      exact (div_lt_iff₀ hden_pos).mp hR_sq |>.trans_eq (by ring)
    have hden2_pos : 0 < Real.exp 1 * 16 * |Real.log δ| := by positivity
    rw [show (2 * η / Real.exp 1) * (ζ * R ^ 2 / 16 / |Real.log δ|) =
        (2 * η * ζ * R ^ 2) / (Real.exp 1 * 16 * |Real.log δ|) by ring,
      one_lt_div hden2_pos]
    linarith
  have hchi_bounds : ∀ w : Fin 3 → ℝ≥0, IsNonNullWeights w →
      0 < (chiSqDiv (nonNullMix w gaussianTable3.armLaw) (gaussianTable3.armLaw 0)).toReal ∧
      (chiSqDiv (nonNullMix w gaussianTable3.armLaw) (gaussianTable3.armLaw 0)).toReal ≤
        Real.exp 1 := fun w hw_nn ↦ by
    refine ⟨?_, ?_⟩
    · obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture (by decide : 1 ≤ 2)
        gaussianTable3_chiSqDiv_ne_top gaussianTable3_no_nonNullMix
      exact lt_of_lt_of_le hc₀_pos (hc₀_le w hw_nn)
    · have hq_eq : gaussianTable3.armLaw = fun x ↦ gaussianReal (gaussianTable3.mean x) 1 :=
        funext fun x ↦ GaussianBandit.armLaw_def _ x
      have h0_eq : (fun x ↦ gaussianReal (gaussianTable3.mean x) 1) 0 = gaussianReal 0 1 := by
        dsimp only; rw [gaussianTable3.mean_zero]
      rw [hq_eq, h0_eq, toReal_chiSqDiv_gaussianReal_mix_eq gaussianTable3.mean hw_nn.2]
      have hm0 : gaussianTable3.mean 0 = 0 := gaussianTable3.mean_zero
      have hm1 : gaussianTable3.mean 1 = 1 := by rfl
      have hm2 : gaussianTable3.mean 2 = 1 / 2 := by rfl
      have hexp_le : ∀ x y : Fin 3,
          Real.exp (gaussianTable3.mean x * gaussianTable3.mean y) ≤ Real.exp 1 := fun x y ↦ by
        refine Real.exp_le_exp.mpr ?_
        fin_cases x <;> fin_cases y <;> simp only [Fin.reduceFinMk, hm0, hm1, hm2] <;> norm_num
      have hsum_le : (∑ x : Fin 3, ∑ y : Fin 3, (w x : ℝ) * (w y : ℝ) *
          Real.exp (gaussianTable3.mean x * gaussianTable3.mean y)) ≤ Real.exp 1 := by
        calc ∑ x : Fin 3, ∑ y : Fin 3, (w x : ℝ) * (w y : ℝ) *
              Real.exp (gaussianTable3.mean x * gaussianTable3.mean y)
            ≤ ∑ x : Fin 3, ∑ y : Fin 3, (w x : ℝ) * (w y : ℝ) * Real.exp 1 :=
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
                mul_le_mul_of_nonneg_left (hexp_le x y)
                  (mul_nonneg (w x).coe_nonneg (w y).coe_nonneg)
          _ = (∑ x : Fin 3, (w x : ℝ)) * ((∑ y : Fin 3, (w y : ℝ)) * Real.exp 1) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
          _ = Real.exp 1 := by
              have h1 : ∑ x : Fin 3, (w x : ℝ) = 1 := by simpa using congrArg NNReal.toReal hw_nn.2
              rw [h1, one_mul, one_mul]
      linarith
  have halt_ge_all : ∀ w : Fin 3 → ℝ≥0, IsZetaWeights ζ w →
      ζ * R ^ 2 / 16 ≤ gaussianAltValue V w := fun w hw_zeta ↦ by
    rw [IsZetaWeights_def] at hw_zeta
    have hw_nn := hw_zeta.1
    have hw_sum1 : (w 1 : ℝ) + (w 2 : ℝ) = 1 := by
      have h1 : ∑ x : Fin 3, (w x : ℝ) = 1 := by simpa using congrArg NNReal.toReal hw_nn.2
      have hw0 : w 0 = 0 := hw_nn.1
      rw [Fin.sum_univ_three, hw0, NNReal.coe_zero, zero_add] at h1
      exact h1
    have hharm_ge : ζ / 2 ≤ (w 1 : ℝ) * (w 2 : ℝ) / ((w 1 : ℝ) + (w 2 : ℝ)) := by
      rw [hw_sum1, div_one]
      have hw1_ge : ζ ≤ (w 1 : ℝ) := hw_zeta.2 1 (by decide)
      have hw2_ge : ζ ≤ (w 2 : ℝ) := hw_zeta.2 2 (by decide)
      rcases le_total (1 / 2 : ℝ) (w 1 : ℝ) with h1 | h1
      · calc ζ / 2 = (1 / 2) * ζ := by ring
          _ ≤ (w 1 : ℝ) * (w 2 : ℝ) := mul_le_mul h1 hw2_ge hζ.1.le (by linarith)
      · have h2 : 1 / 2 ≤ (w 2 : ℝ) := by linarith
        calc ζ / 2 = ζ * (1 / 2) := by ring
          _ ≤ (w 1 : ℝ) * (w 2 : ℝ) := mul_le_mul hw1_ge h2 (by positivity) (w 1).coe_nonneg
    have hgauss : gaussianAltValue V w =
        ((w 1 : ℝ) * (w 2 : ℝ) / ((w 1 : ℝ) + (w 2 : ℝ))) * (R - R / 2) ^ 2 / 2 := by
      rw [gaussianAltValue_eq_inf'_of_nonneg (by decide : 2 ≤ 2) hbest (by decide : (1 : Fin 3) ≠ 0)
        hV_nn w]
      have hset : ((Finset.univ.erase (0 : Fin 3)).erase 1) = {2} := by decide
      rw [Finset.inf'_congr _ hset (fun _ _ ↦ rfl), Finset.inf'_singleton]
      simp [V]
    rw [hgauss, show (R - R / 2) ^ 2 = R ^ 2 / 4 by ring]
    calc ζ * R ^ 2 / 16 = (ζ / 2) * (R ^ 2 / 4) / 2 := by ring
      _ ≤ ((w 1 : ℝ) * (w 2 : ℝ) / ((w 1 : ℝ) + (w 2 : ℝ))) * (R ^ 2 / 4) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hharm_ge (by positivity))
          (by norm_num)
  have hunreg : ∀ w : Fin 3 → ℝ≥0, IsZetaWeights ζ w →
      1 < (2 * η / (chiSqDiv (nonNullMix w gaussianTable3.armLaw)
          (gaussianTable3.armLaw 0)).toReal) *
        (gaussianAltValue V w / |Real.log δ|) := fun w hw_zeta ↦ by
    have ⟨hchi_pos, hchi_le⟩ := hchi_bounds w ((IsZetaWeights_def _ _).mp hw_zeta).1
    have hge : (2 * η / Real.exp 1) * (ζ * R ^ 2 / 16 / |Real.log δ|) ≤
        (2 * η / (chiSqDiv (nonNullMix w gaussianTable3.armLaw)
            (gaussianTable3.armLaw 0)).toReal) *
          (gaussianAltValue V w / |Real.log δ|) :=
      mul_le_mul
        (div_le_div_of_nonneg_left (by positivity) hchi_pos hchi_le)
        (div_le_div_of_nonneg_right (halt_ge_all w hw_zeta) hlog_pos.le)
        (by positivity) (by positivity)
    exact h1_lt.trans_le hge
  refine ⟨V, hbest, hunreg, ?_⟩
  let w := cTrackWeights gaussianTable3.armLaw ζ (by decide) hζ0 hζK
    gaussianTable3_chiSqDiv_ne_top gaussianTable3_no_nonNullMix V
  have hw_zeta := cTrackWeights_isZetaWeights gaussianTable3.armLaw ζ (by decide) hζ0 hζK
    gaussianTable3_chiSqDiv_ne_top gaussianTable3_no_nonNullMix V
  have ⟨hchi_pos, _⟩ := hchi_bounds w ((IsZetaWeights_def _ _).mp hw_zeta).1
  have hreg_ge : gaussianAltValue V w ≤ regAltNum ζ V w := by
    rw [regAltNum_def, regAltNumReal_def, ← contAltValue_def,
      contAltValue_eq_gaussianAltValue_of_uniqueBestArm hbest w]
    exact le_add_of_nonneg_right (mul_nonneg hζ.1.le
      (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
  refine (hunreg w hw_zeta).trans_le ?_
  rw [rawAlpha_def]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hreg_ge hlog_pos.le)
    (div_nonneg (by positivity) hchi_pos.le)

/-- For every `K ≥ 1` and `δ ∈ (0, 1)`, `bandThresholdFun K` attains `δ` at two distinct points
`a₁ ∈ (0, K)` and `a₂ ∈ (K, ∞)`, demonstrating why `bandThresholdInv` must restrict to `[K, ∞)`. -/
theorem erratum_bandThresholdFun_non_injective {K : ℕ} (hK : 1 ≤ K) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < (K : ℝ) ∧ (K : ℝ) < a₂ ∧
      bandThresholdFun K a₁ = δ ∧ bandThresholdFun K a₂ = δ := by
  have hK0 : K ≠ 0 := by omega
  have hf0 : bandThresholdFun K 0 = 0 := by
    rw [bandThresholdFun_def, zero_div, zero_pow hK0, mul_zero]
  have hfK : bandThresholdFun K (K : ℝ) = 1 := bandThresholdFun_self hK
  have hδ_mem : δ ∈ Set.Ioo (bandThresholdFun K 0) (bandThresholdFun K (K : ℝ)) := by
    rw [hf0, hfK]; exact ⟨hδ0, hδ1⟩
  obtain ⟨a₁, ha₁_mem, ha₁_eq⟩ := intermediate_value_Ioo (Nat.cast_nonneg K)
    (bandThresholdFun_continuous K).continuousOn hδ_mem
  let a₂ : ℝ := bandThresholdInv K δ
  have ha₂_ge : (K : ℝ) ≤ a₂ := le_bandThresholdInv K hδ0
  have ha₂_eq : bandThresholdFun K a₂ = δ := bandThresholdFun_bandThresholdInv hK hδ0 hδ1.le
  have ha₂_ne : a₂ ≠ (K : ℝ) := fun heq ↦ by
    have h1 : bandThresholdFun K a₂ = 1 := by rw [heq, hfK]
    linarith
  exact ⟨a₁, a₂, ha₁_mem.1, ha₁_mem.2, lt_of_le_of_ne ha₂_ge ha₂_ne.symm, ha₁_eq, ha₂_eq⟩

end RawAlphaAndThresholdErrata

section ConverseRegularityErrata

/-- Uniform probability measure on `Fin (K + 1)`, assigning mass `1 / (K + 1)` to each arm. -/
noncomputable def uniformFinMeasure (K : ℕ) : Measure (Fin (K + 1)) :=
  ∑ x : Fin (K + 1), (((K : ℝ≥0) + 1)⁻¹) • Measure.dirac x

lemma uniformFinMeasure_def (K : ℕ) :
    uniformFinMeasure K = ∑ x : Fin (K + 1), (((K : ℝ≥0) + 1)⁻¹) • Measure.dirac x := by rfl

instance instIsProbabilityMeasureUniformFinMeasure (K : ℕ) :
    IsProbabilityMeasure (uniformFinMeasure K) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul, measure_univ, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_cast
  rw [Nat.cast_add, Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

lemma uniformFinMeasure_real_singleton (K : ℕ) (x : Fin (K + 1)) :
    (uniformFinMeasure K).real {x} = 1 / ((K : ℝ) + 1) := by
  rw [Measure.real_def, uniformFinMeasure, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single x]
  · rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one, ENNReal.coe_toReal,
      NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, one_div]
  · intro y _ hy
    rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy), mul_zero]
  · intro hm; exact absurd (Finset.mem_univ x) hm

private lemma tendsto_abs_log_nhdsGT_zero :
    Tendsto (fun δ : ℝ ↦ |Real.log δ|) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun δ : ℝ ↦ -Real.log δ) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  exact (abs_of_neg (Real.log_neg hδ.1 hδ.2)).symm

/-- Constant-uniform action distributions satisfy the ratio-regularity bounds with `D = 1` (and
continuous dependence on `V'`), yet violate the asymptotic decay `|log δ|^α * P(x) → 0` for
every `α > 0`. -/
theorem erratum_assumption4_not_implies_assumption5 {K : ℕ} (hK : 1 ≤ K) :
    let P_const : ℝ → GaussianBandit K → Measure (Fin (K + 1)) :=
      fun _ _ ↦ uniformFinMeasure K
    (∀ δ V', IsProbabilityMeasure (P_const δ V')) ∧
    (∀ δ x, Continuous fun V' : GaussianBandit K ↦ (P_const δ V').real {x}) ∧
    (∀ δ V' V'' x x', x ≠ 0 → x' ≠ 0 →
      |(P_const δ V').real {x} / (P_const δ V'').real {x} - 1| ≤ 1 * V'.infDist V'' ∧
      |(P_const δ V').real {x} / (P_const δ V').real {x'} - 1| ≤ 1) ∧
    (∀ V' (α : ℝ), 0 < α →
      ¬ Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ α * (P_const δ V').real {⟨1, by omega⟩})
        (𝓝[>] 0) (𝓝 0)) := by
  dsimp only
  refine ⟨fun _ _ ↦ inferInstance, fun _ _ ↦ continuous_const, ?_, ?_⟩
  · intro δ V' V'' x x' _ _
    have hx_ne : (uniformFinMeasure K).real {x} ≠ 0 := by
      rw [uniformFinMeasure_real_singleton]; positivity
    have hx'_ne : (uniformFinMeasure K).real {x'} ≠ 0 := by
      rw [uniformFinMeasure_real_singleton]; positivity
    have hx_eq : (uniformFinMeasure K).real {x'} = (uniformFinMeasure K).real {x} := by
      rw [uniformFinMeasure_real_singleton, uniformFinMeasure_real_singleton]
    have hdist_nn : 0 ≤ V'.infDist V'' :=
      (abs_nonneg _).trans (GaussianBandit.abs_sub_le_infDist V' V'' 0)
    refine ⟨?_, ?_⟩
    · simp only [div_self hx_ne, sub_self, abs_zero, one_mul]; exact hdist_nn
    · simp only [hx_eq, div_self hx_ne, sub_self, abs_zero]; norm_num
  · intro V' α hα h_tend
    have hdiv_tend : Tendsto
        (fun δ : ℝ ↦ |Real.log δ| ^ α * (uniformFinMeasure K).real {⟨1, by omega⟩})
        (𝓝[>] 0) atTop := by
      have hc : 0 < (1 / ((K : ℝ) + 1)) := by positivity
      have hpow : Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ α) (𝓝[>] 0) atTop :=
        (tendsto_rpow_atTop hα).comp tendsto_abs_log_nhdsGT_zero
      simpa [uniformFinMeasure_real_singleton] using hpow.atTop_mul_const hc
    exact not_tendsto_nhds_of_tendsto_atTop hdiv_tend 0 h_tend

/-- Quadratically decaying covert active-arm law `(1 - 1 / max 2 |log δ|²) • δ₀ + ...`, showing
that even with vanishing active probabilities (`P(x) → 0`), ratio regularity fails to imply
`0 < α < 1`. -/
noncomputable def quadDecayArmDist (K : ℕ) (δ : ℝ) : Measure (Fin (K + 1)) :=
  (1 - Real.toNNReal (max 2 (|Real.log δ| ^ 2))⁻¹) • Measure.dirac 0 +
    ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      Real.toNNReal ((max 2 (|Real.log δ| ^ 2))⁻¹ / (K : ℝ)) • Measure.dirac x

lemma quadDecayArmDist_def (K : ℕ) (δ : ℝ) :
    quadDecayArmDist K δ =
      (1 - Real.toNNReal (max 2 (|Real.log δ| ^ 2))⁻¹) • Measure.dirac 0 +
        ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
          Real.toNNReal ((max 2 (|Real.log δ| ^ 2))⁻¹ / (K : ℝ)) • Measure.dirac x := by rfl

lemma isProbabilityMeasure_quadDecayArmDist {K : ℕ} (hK : 1 ≤ K) (δ : ℝ) :
    IsProbabilityMeasure (quadDecayArmDist K δ) := by
  refine ⟨?_⟩
  have hβ1 : (max 2 (|Real.log δ| ^ 2))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
  have hβnn : Real.toNNReal (max 2 (|Real.log δ| ^ 2))⁻¹ ≤ 1 :=
    Real.toNNReal_le_iff_le_coe.mpr hβ1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [quadDecayArmDist, add_apply, ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, nsmul_eq_mul]
  norm_cast
  apply NNReal.coe_injective
  push_cast [NNReal.coe_sub hβnn]
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  field_simp [hKpos.ne']
  ring

lemma quadDecayArmDist_real_singleton {K : ℕ} (δ : ℝ) {x : Fin (K + 1)} (hx : x ≠ 0) :
    (quadDecayArmDist K δ).real {x} = (max 2 (|Real.log δ| ^ 2))⁻¹ / (K : ℝ) := by
  have hx_mem : x ∈ Finset.univ.erase (0 : Fin (K + 1)) :=
    Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
  rw [Measure.real_def, quadDecayArmDist, add_apply, ← Measure.coe_nnreal_smul, smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx.symm),
    mul_zero, zero_add, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single x]
  · rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one, ENNReal.coe_toReal,
      Real.coe_toNNReal _ (by positivity)]
  · intro y _ hy
    rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy), mul_zero]
  · intro hm; exact absurd hx_mem hm

/-- Even when active probabilities vanish as `δ → 0+`, ratio regularity fails to imply an
exponent `0 < α < 1`: `quadDecayArmDist` satisfies the ratio-regularity bounds with `D = 1` and
decays as `|log δ|⁻²`, so `|log δ|^α * P(x) → 0` for every `α < 2`. -/
theorem erratum_assumption4_not_implies_alpha_lt_one {K : ℕ} (hK : 1 ≤ K) :
    let P_quad : ℝ → GaussianBandit K → Measure (Fin (K + 1)) :=
      fun δ _ ↦ quadDecayArmDist K δ
    (∀ δ V', IsProbabilityMeasure (P_quad δ V')) ∧
    (∀ δ V' V'' x x', x ≠ 0 → x' ≠ 0 →
      |(P_quad δ V').real {x} / (P_quad δ V'').real {x} - 1| ≤ 1 * V'.infDist V'' ∧
      |(P_quad δ V').real {x} / (P_quad δ V').real {x'} - 1| ≤ 1) ∧
    (∀ V' x, x ≠ 0 → Tendsto (fun δ : ℝ ↦ (P_quad δ V').real {x}) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ V' (α : ℝ), α < 2 →
      Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ α * (P_quad δ V').real {⟨1, by omega⟩})
        (𝓝[>] 0) (𝓝 0)) := by
  dsimp only
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨fun _ _ ↦ isProbabilityMeasure_quadDecayArmDist hK _, ?_, ?_, ?_⟩
  · intro δ V' V'' x x' hx hx'
    have hx_ne : (quadDecayArmDist K δ).real {x} ≠ 0 := by
      rw [quadDecayArmDist_real_singleton δ hx]; positivity
    have hx_eq : (quadDecayArmDist K δ).real {x'} = (quadDecayArmDist K δ).real {x} := by
      rw [quadDecayArmDist_real_singleton δ hx, quadDecayArmDist_real_singleton δ hx']
    have hdist_nn : 0 ≤ V'.infDist V'' :=
      (abs_nonneg _).trans (GaussianBandit.abs_sub_le_infDist V' V'' 0)
    refine ⟨?_, ?_⟩
    · simp only [div_self hx_ne, sub_self, abs_zero, one_mul]; exact hdist_nn
    · simp only [hx_eq, div_self hx_ne, sub_self, abs_zero]; norm_num
  · intro V' x hx
    simp_rw [fun δ ↦ quadDecayArmDist_real_singleton δ hx]
    have ht : Tendsto (fun δ : ℝ ↦ (|Real.log δ| ^ 2)⁻¹ / (K : ℝ)) (𝓝[>] 0) (𝓝 (0 / (K : ℝ))) :=
      (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_abs_log_nhdsGT_zero).inv_tendsto_atTop
        ).div_const (K : ℝ)
    rw [zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [(tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_abs_log_nhdsGT_zero
      |>.eventually (eventually_ge_atTop (2 : ℝ))] with δ hδ
    change 2 ≤ |Real.log δ| ^ 2 at hδ
    rw [max_eq_right hδ]
  · intro V' α hα
    have hpow : Tendsto (fun δ : ℝ ↦ |Real.log δ| ^ (-(2 - α)) / (K : ℝ))
        (𝓝[>] 0) (𝓝 (0 / (K : ℝ))) :=
      (((tendsto_rpow_neg_atTop (by linarith : 0 < 2 - α)).comp
        tendsto_abs_log_nhdsGT_zero)).div_const (K : ℝ)
    rw [zero_div] at hpow
    refine hpow.congr' ?_
    filter_upwards [tendsto_abs_log_nhdsGT_zero.eventually (eventually_ge_atTop (2 : ℝ))]
      with δ hδ
    have hlog_pos : 0 < |Real.log δ| := lt_of_lt_of_le (by norm_num) hδ
    have hsq2 : 2 ≤ |Real.log δ| ^ 2 := by nlinarith
    have h10 : (⟨1, by omega⟩ : Fin (K + 1)) ≠ 0 := by simp [Fin.ext_iff]
    rw [quadDecayArmDist_real_singleton δ h10, max_eq_right hsq2]
    rw [show |Real.log δ| ^ α * ((|Real.log δ| ^ 2)⁻¹ / (K : ℝ)) =
        (|Real.log δ| ^ α / |Real.log δ| ^ (2 : ℝ)) / (K : ℝ) by
      rw [Real.rpow_two]; ring]
    congr 1
    rw [← Real.rpow_sub hlog_pos]
    congr 1
    ring

end ConverseRegularityErrata

section FreedmanErratum

private lemma bernoulliHalf_real_singleton (b : Bool) :
    (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩).real {b} = 1 / 2 := by
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) rfl]
    norm_num
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by simp)]

/-- The literal Freedman display bound without the denominator factor of `2` fails on a single
fair `{-1, +1}` Rademacher martingale step at `δ = 1`, `C = 1`, `σ² = 1`: the true crossing
probability is `1 / 2`, whereas `exp (-1² / (1 + 1 · 1 / 3)) = exp (-3 / 4) < 1 / 2`. -/
theorem erratum_freedman_factor_two :
    Real.exp (- (1 : ℝ) ^ 2 / ((1 : ℝ) + 1 * 1 / 3)) < 1 / 2 ∧
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧
      Martingale M ℱ P ∧
      M 0 = 0 ∧
      M 1 true = 1 ∧
      M 1 false = -1 ∧
      (∀ k, M (k + 2) = M 1) ∧
      (∀ k ω, M (k + 1) ω - M k ω ≤ 1) ∧
      P.real {ω | ∃ k : ℕ, 1 ≤ M k ω ∧ predictableQuadVariation M ℱ P k ω ≤ 1} = 1 / 2 ∧
      Real.exp (- (1 : ℝ) ^ 2 / ((1 : ℝ) + 1 * 1 / 3)) <
        P.real {ω | ∃ k : ℕ, 1 ≤ M k ω ∧ predictableQuadVariation M ℱ P k ω ≤ 1} := by
  have hexp_lt : Real.exp (- (1 : ℝ) ^ 2 / ((1 : ℝ) + 1 * 1 / 3)) < 1 / 2 := by
    rw [show - (1 : ℝ) ^ 2 / ((1 : ℝ) + 1 * 1 / 3) = -(3 / 4 : ℝ) by norm_num, Real.exp_neg,
      inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    have h4 : (2 : ℝ) ^ 4 < (Real.exp (3 / 4 : ℝ)) ^ 4 := by
      have hexp3 : (Real.exp (3 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      rw [hexp3]
      have he1 := Real.exp_one_gt_d9
      have h27 : (16 : ℝ) < (2.7182818283 : ℝ) ^ 3 := by norm_num
      have hpow : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by decide)
      linarith
    have h2lt : (2 : ℝ) < Real.exp (3 / 4 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le h4
    linarith
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs with hi hj
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun _ _ _ ↦ trivial }
  let M : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then 0 else if b then 1 else -1
  have hℱ0 : ℱ 0 = ⊥ := rfl
  have hℱ_succ : ∀ n, ℱ (n + 1) = ⊤ := fun n ↦ by simp [ℱ]
  have hadp : StronglyAdapted ℱ M := fun n ↦ by
    cases n with
    | zero =>
      rw [hℱ0]
      exact stronglyMeasurable_const
    | succ n =>
      rw [hℱ_succ]
      let _ : MeasurableSpace Bool := ⊤
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hM : Martingale M ℱ P := by
    refine ⟨hadp, fun s t hst ↦ ?_⟩
    cases s with
    | zero =>
      rw [hℱ0, condExp_bot]
      have hint_t : ∫ b, M t b ∂P = 0 := by
        cases t with
        | zero => simp [M]
        | succ t =>
          rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
          dsimp only [P]
          simp only [M, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, smul_eq_mul,
            bernoulliHalf_real_singleton]
          norm_num
      exact Filter.EventuallyEq.of_eq (funext fun _ ↦ by simp [M, hint_t])
    | succ s =>
      cases t with
      | zero => omega
      | succ t =>
        have hMeq : M (t + 1) = M (s + 1) := rfl
        rw [hMeq, condExp_of_stronglyMeasurable (ℱ.le (s + 1)) (hadp (s + 1))
          Integrable.of_finite]
  have hV1 : predictableQuadVariation M ℱ P 1 true = 1 := by
    rw [predictableQuadVariation_succ, predictableQuadVariation_zero, zero_add]
    have hsq : (fun b : Bool ↦ ‖M 1 b - M 0 b‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext b; cases b <;> simp [M]
    rw [hsq, condExp_const (ℱ.le 0) (1 : ℝ)]
  have hset : {ω : Bool | ∃ k : ℕ, 1 ≤ M k ω ∧ predictableQuadVariation M ℱ P k ω ≤ 1} =
      {true} := by
    ext b; cases b with
    | false =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false,
        not_exists, not_and]
      intro k hk
      cases k <;> norm_num [M] at hk
    | true =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      exact ⟨1, by simp [M], hV1.le⟩
  have hprob :
      P.real {ω | ∃ k : ℕ, 1 ≤ M k ω ∧ predictableQuadVariation M ℱ P k ω ≤ 1} = 1 / 2 := by
    rw [hset, bernoulliHalf_real_singleton]
  refine ⟨hexp_lt, P, ℱ, M, inferInstance, hM, rfl, rfl, rfl, fun _ ↦ rfl, ?_, hprob, ?_⟩
  · intro k b
    cases k <;> cases b <;> norm_num [M]
  · rw [hprob]; exact hexp_lt

end FreedmanErratum

section LattimoreProp33_9Erratum

private noncomputable def bernoulliThird : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 3, by norm_num, by norm_num⟩

private lemma bernoulliThird_isProb : IsProbabilityMeasure bernoulliThird := by
  dsimp only [bernoulliThird]; infer_instance

private lemma bernoulliThird_singleton_true : bernoulliThird {true} = ENNReal.ofReal (1 / 3) := by
  rw [bernoulliThird, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl
    (by simp), ENNReal.ofReal]
  congr 1; apply Subtype.ext; norm_num

private lemma bernoulliThird_singleton_false : bernoulliThird {false} = ENNReal.ofReal (2 / 3) := by
  rw [bernoulliThird, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
    (by simp) rfl, ENNReal.ofReal]
  congr 1; apply Subtype.ext; norm_num

/-- Counterexample to the literal `a > 0` hypothesis of Lemma `\ref{lem:bandit_3}`
(`main.tex:1158–1170`, quoting Lattimore Proposition 33.9): for `K = 2`, `a = 1 / 2`
(`0 < a < K`), `g ≡ 0`, and two independent constant `Bernoulli(1 / 3)` processes, every
`δ ∈ (0, 1)` satisfies `P(∃ n, g n + (-log δ) ≤ S x n) ≤ δ`, yet the joint exceedance probability
is `5 / 9 > (1 / 4)^2 * exp(3 / 2) = (a / K)^K * exp(K - a)`. Thus `(K : ℝ) ≤ a` in
`sup_sum_process_tail_le` is necessary. -/
theorem erratum_lattimore_prop33_9_a_lt_K :
    ∃ (P : Measure (Fin 2 → Bool)) (g : ℕ → ℝ) (S : Fin 2 → ℕ → (Fin 2 → Bool) → ℝ) (a : ℝ),
      IsProbabilityMeasure P ∧
      Monotone g ∧
      iIndepFun (fun x ω n ↦ S x n ω) P ∧
      (∀ x n, Measurable (S x n)) ∧
      (∀ x (δ : ℝ), 0 < δ → δ < 1 →
        P.real {ω | ∃ n : ℕ, g n + (-Real.log δ) ≤ S x n ω} ≤ δ) ∧
      0 < a ∧ a < (2 : ℝ) ∧
      ((a / (2 : ℝ)) ^ 2 * Real.exp ((2 : ℝ) - a) <
        P.real {ω | ∃ t : Fin 2 → ℕ, (2 : ℝ) * g (∑ x, t x) + a ≤ ∑ x, S x (t x) ω}) := by
  have : IsProbabilityMeasure bernoulliThird := bernoulliThird_isProb
  let P : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ bernoulliThird)
  let g : ℕ → ℝ := fun _ ↦ 0
  let S : Fin 2 → ℕ → (Fin 2 → Bool) → ℝ := fun x _ ω ↦ if ω x then 1 else 0
  let a : ℝ := 1 / 2
  have hS_meas : ∀ x n, Measurable (S x n) := fun x _ ↦
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply x) measurable_const)
      measurable_const measurable_const
  have hS_indep : iIndepFun (fun x ω n ↦ S x n ω) P := by
    have hcoord : iIndepFun (fun x (ω : Fin 2 → Bool) ↦ ω x) P :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
    let φ : Bool → ℕ → ℝ := fun b _ ↦ if b then 1 else 0
    have hφ : ∀ _ : Fin 2, Measurable φ := fun _ ↦
      Measurable.of_eval fun _ ↦
        Measurable.ite (measurableSet_singleton true) measurable_const measurable_const
    exact hcoord.comp (fun _ ↦ φ) hφ
  have hsingle : ∀ x (δ : ℝ), 0 < δ → δ < 1 →
      P.real {ω | ∃ n : ℕ, g n + (-Real.log δ) ≤ S x n ω} ≤ δ := by
    intro x δ hδ0 hδ1
    have hlog_pos : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ0 hδ1)
    by_cases h1 : 1 < -Real.log δ
    · have hempty : {ω | ∃ n : ℕ, g n + (-Real.log δ) ≤ S x n ω} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          g, S, zero_add, not_le]
        intro _
        split_ifs <;> linarith
      rw [hempty, measureReal_empty]; exact hδ0.le
    · push Not at h1
      have hset : {ω | ∃ n : ℕ, g n + (-Real.log δ) ≤ S x n ω} = {ω | ω x = true} := by
        ext ω; simp only [Set.mem_ofPred_eq, g, S, zero_add]
        constructor
        · rintro ⟨_, hle⟩
          by_contra hne
          have hfalse : ω x = false := Bool.eq_false_iff.mpr hne
          rw [hfalse] at hle; simp at hle; linarith
        · intro htrue
          exact ⟨0, by rw [htrue]; simpa using h1⟩
      rw [hset]
      have hcyl : {ω : Fin 2 → Bool | ω x = true} =
          Set.univ.pi (fun y : Fin 2 ↦ if y = x then ({true} : Set Bool) else Set.univ) := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
        constructor
        · intro hx y; split_ifs with hy
          · subst hy; exact hx
          · trivial
        · intro h; simpa using h x
      have hprob : P.real {ω : Fin 2 → Bool | ω x = true} = 1 / 3 := by
        rw [hcyl, measureReal_def, Measure.pi_pi]
        have hprod : (∏ y : Fin 2, bernoulliThird (if y = x then {true} else Set.univ)) =
            bernoulliThird {true} := by
          rw [Fin.prod_univ_two]
          fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq,
            measure_univ, mul_one, one_mul]
        rw [hprod, bernoulliThird_singleton_true, ENNReal.toReal_ofReal (by norm_num)]
      rw [hprob]
      have hexp_le : Real.exp (-1) ≤ δ := by
        have hneg : -1 ≤ Real.log δ := by linarith
        calc Real.exp (-1) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hneg
          _ = δ := Real.exp_log hδ0
      have hthird : (1 / 3 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      linarith
  have hjoint_set :
      {ω : Fin 2 → Bool | ∃ t : Fin 2 → ℕ, (2 : ℝ) * g (∑ x, t x) + a ≤ ∑ x, S x (t x) ω} =
        ({fun _ ↦ false} : Set (Fin 2 → Bool))ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, g, S, a, mul_zero,
      zero_add, Fin.sum_univ_two]
    constructor
    · rintro ⟨_, hle⟩ hEq
      subst hEq; norm_num at hle
    · intro hne
      refine ⟨fun _ ↦ 0, ?_⟩
      by_cases h0 : ω 0 = true
      · by_cases h1 : ω 1 = true <;> simp [h0, h1] <;> norm_num
      · by_cases h1 : ω 1 = true
        · simp [h0, h1]; norm_num
        · exfalso; apply hne; ext x
          fin_cases x
          · exact Bool.eq_false_iff.mpr h0
          · exact Bool.eq_false_iff.mpr h1
  have hjoint_prob :
      P.real {ω | ∃ t : Fin 2 → ℕ, (2 : ℝ) * g (∑ x, t x) + a ≤ ∑ x, S x (t x) ω} = 5 / 9 := by
    rw [hjoint_set, probReal_compl_eq_one_sub (measurableSet_singleton _)]
    have hsing : ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool)) =
        Set.univ.pi (fun _ : Fin 2 ↦ ({false} : Set Bool)) := by
      ext ω; simp [funext_iff]
    rw [hsing, measureReal_def, Measure.pi_pi, Fin.prod_univ_two, bernoulliThird_singleton_false,
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hrhs_lt : (a / (2 : ℝ)) ^ 2 * Real.exp ((2 : ℝ) - a) < 5 / 9 := by
    dsimp only [a]
    have hexp_lt : Real.exp (3 / 2 : ℝ) < 5 := by
      have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 < (5 : ℝ) ^ 2 := by
        have h3 : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
        rw [h3]
        have he1 := Real.exp_one_lt_d9
        have hpow : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
        linarith [show (2.7182818286 : ℝ) ^ 3 < 25 by norm_num]
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have hsub : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
    rw [hsub]
    nlinarith
  refine ⟨P, g, S, a, inferInstance, monotone_const, hS_indep, hS_meas, hsingle,
    by norm_num [a], by norm_num [a], ?_⟩
  rw [hjoint_prob]; exact hrhs_lt

end LattimoreProp33_9Erratum

end Papers.arxiv_2311_12176
