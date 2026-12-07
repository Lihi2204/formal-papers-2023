module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin,
   "Possibility-theoretic statistical inference offers performance and probativeness
   assurances", arXiv:2304.05740, https://arxiv.org/abs/2304.05740, DOI:
   https://doi.org/10.1016/j.ijar.2023.109060. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05740.LikelihoodIM
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Binomial Proportion and $2 \times 2$ Contingency Table IMs (Sections 5.2 and 5.4)

Formalization of Sections 5.2 and 5.4 of Cella and Martin,
*Possibility-theoretic statistical inference offers performance and probativeness assurances*
(`arXiv:2304.05740`): binomial proportion IM (`binomLikelihood`, `binomMLE`, `binomModel`,
`binomContour`, `binomContour_strong_validity`, $n = 20, y = 8, \theta_0 = 1/5$ exact contour
`< 1/20`, null upper possibility `< 1/20`, and refutation of nonzero right-tail support for
$\theta \ge 2/5$) and fixed-row-total $2 \times 2$ contingency table IM (`contingencyLikelihood`,
`contingencyMLE`, `contingencyModel`, `contingencyContour`, `riskDiff`, guarded `relRisk` on
`Option ℝ`, Zadeh marginalization, `relRiskMarginalContour_gt_strong_calibration`, and Table 1
including the `(11/25, 11/25)` lower bound `> 1/20`).

## Main declarations

- Binomial: `binomLikelihood`, `binomMLE`, `binomRelLikelihood`, `binomModel`, `binomModel_ae_le`,
  `binomSampleLikelihood_ae_eq`, `binomContour`, `binomContour_strong_validity`,
  `binomContour_20_8_one_fifth_eq`, `binomContour_20_8_one_fifth_lt_005`,
  `imUpperPossibility_binomContour_20_8_Iic_one_fifth_lt_005`,
  `imLowerPossibility_binomContour_20_8_Ioi_eq_zero`.
- Contingency: `contingencyLikelihood`, `contingencyMLE`, `contingencyModel`,
  `contingencyModel_ae_le`, `contingencyContour`, `riskDiff`, `relRisk`,
  `relRiskMarginalContour_gt_strong_calibration`, `clinicalTableMLE_eq`,
  `clinicalTable_contour_eq_midpoint_gt_005`, `clinicalTable_riskDiff_null_gt_005`,
  `clinicalTable_relRisk_one_in_95CI`.

## Source correspondence

- `extended3.tex`: Section 5.2 (lines 718–736) and Section 5.4 (lines 762–842, Table 1).

## Formalization Notes

- Section 5.2 (`extended3.tex:723`, Fig. 3(b)): for $(n = 20, y = 8)$,
  $\hat{\theta}_y = 2/5$, forcing $\underline{\Pi}_{8}(\{\Theta > \theta\}) = 0$ for all
  $\theta \ge 2/5$ (`imLowerPossibility_binomContour_20_8_Ioi_eq_zero`).
- Section 5.4 (`extended3.tex:795–796`, Table 1 vs. Fig. 5): for Table 1 counts $(14, 8)$,
  $\pi_y(11/25, 11/25) > 0.05$, so $\overline{\Pi}_y^f((-\infty, 0]) > 0.05$ and
  $\phi = 1$ lies in the 95% marginal IM confidence interval.
-/

public section

namespace Papers.arxiv_2304_05740

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section BinomialProportionIllustration

/-- Binomial likelihood $L_y(\theta) = \theta^y (1 - \theta)^{n - y}$. -/
def binomLikelihood (n y : ℕ) (θ : ℝ) : ℝ := θ ^ y * (1 - θ) ^ (n - y)

lemma binomLikelihood_def (n y : ℕ) :
    binomLikelihood n y = fun θ ↦ θ ^ y * (1 - θ) ^ (n - y) := by rfl

@[simp] lemma binomLikelihood_apply (n y : ℕ) (θ : ℝ) :
    binomLikelihood n y θ = θ ^ y * (1 - θ) ^ (n - y) := by rfl

/-- Maximum likelihood estimator $\hat{\theta}_y = y / n$ for the binomial proportion. -/
noncomputable def binomMLE (n y : ℕ) : ℝ := (y : ℝ) / (n : ℝ)

lemma binomMLE_def (n y : ℕ) : binomMLE n y = (y : ℝ) / (n : ℝ) := by rfl

/-- Relative likelihood $R(y, \theta) = L_y(\theta) / L_y(\hat{\theta}_y)$. -/
noncomputable def binomRelLikelihood (n y : ℕ) (θ : ℝ) : ℝ :=
  binomLikelihood n y θ / binomLikelihood n y (binomMLE n y)

lemma binomRelLikelihood_def (n y : ℕ) (θ : ℝ) :
    binomRelLikelihood n y θ = binomLikelihood n y θ / binomLikelihood n y (binomMLE n y) := by
  rfl

/-- The binomial MLE $\hat{\theta}_y = y / n$ lies in $[0, 1]$ whenever $0 < n$ and $y \le n$. -/
theorem binomMLE_mem_Icc {n y : ℕ} (hn : 0 < n) (hy : y ≤ n) :
    binomMLE n y ∈ Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨div_nonneg (Nat.cast_nonneg y) hn_pos.le,
    (div_le_one hn_pos).mpr (Nat.cast_le.mpr hy)⟩

/-- Strict positivity $L_y(y / n) > 0$ at the binomial MLE for all $0 < n$ and $y \le n$. -/
theorem binomLikelihood_mle_pos {n y : ℕ} (hn : 0 < n) (hy : y ≤ n) :
    0 < binomLikelihood n y (binomMLE n y) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy_pos
  · simp [binomMLE_def]
  · rcases hy.lt_or_eq with hy_lt | hy_eq
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hp_pos : 0 < binomMLE n y := div_pos (Nat.cast_pos.mpr hy_pos) hn_pos
      have hp_lt : binomMLE n y < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hy_lt)
      rw [binomLikelihood_apply]
      exact mul_pos (pow_pos hp_pos y) (pow_pos (sub_pos.mpr hp_lt) (n - y))
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [hy_eq]; simp [binomMLE_def, div_self hn_ne]

/-- Global likelihood bound $0 \le L_y(\theta) \le L_y(y / n)$ for $\theta \in [0, 1]$, $0 < n$,
and $y \le n$. -/
theorem binomLikelihood_le_mle {n y : ℕ} (hn : 0 < n) (hy : y ≤ n) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    0 ≤ binomLikelihood n y θ ∧ binomLikelihood n y θ ≤ binomLikelihood n y (binomMLE n y) := by
  refine ⟨mul_nonneg (pow_nonneg hθ.1 y) (pow_nonneg (sub_nonneg.mpr hθ.2) (n - y)), ?_⟩
  rcases Nat.eq_zero_or_pos y with rfl | hy_pos
  · simp only [binomLikelihood_apply, binomMLE_def, Nat.cast_zero, zero_div, pow_zero, one_mul,
      Nat.sub_zero, sub_zero, one_pow]
    exact pow_le_one₀ (sub_nonneg.mpr hθ.2) (by linarith [hθ.1])
  · rcases hy.lt_or_eq with hy_lt | hy_eq
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rcases hθ.1.lt_or_eq with hθ0 | rfl
      · rcases hθ.2.lt_or_eq with hθ1 | rfl
        · set p : ℝ := binomMLE n y
          have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hy_pos) hn_pos
          have hp_lt : p < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hy_lt)
          have hlin : (y : ℝ) * (θ / p - 1) +
              ((n - y : ℕ) : ℝ) * ((1 - θ) / (1 - p) - 1) = 0 := by
            rw [Nat.cast_sub hy]; simp only [p, binomMLE_def]
            have hy_ne : (y : ℝ) ≠ 0 := (Nat.cast_pos.mpr hy_pos).ne'
            have hny_ne : (n : ℝ) - y ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hy_lt).ne'
            field_simp; ring
          have hsum : (y : ℝ) * Real.log (θ / p) +
              ((n - y : ℕ) : ℝ) * Real.log ((1 - θ) / (1 - p)) ≤ 0 := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos hθ0 hp_pos)
            have h2 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hθ1) (sub_pos.mpr hp_lt))
            have hyn : (0 : ℝ) ≤ y := Nat.cast_nonneg y
            have hnyn : (0 : ℝ) ≤ (n - y : ℕ) := Nat.cast_nonneg (n - y)
            nlinarith
          have hratio_pos : 0 < binomLikelihood n y θ / binomLikelihood n y p :=
            div_pos (mul_pos (pow_pos hθ0 y) (pow_pos (sub_pos.mpr hθ1) (n - y)))
              (binomLikelihood_mle_pos hn hy)
          have hdiv_eq : binomLikelihood n y θ / binomLikelihood n y p =
              (θ / p) ^ y * ((1 - θ) / (1 - p)) ^ (n - y) := by
            simp only [binomLikelihood_apply, div_pow]; field_simp
          have hlog_eq : Real.log (binomLikelihood n y θ / binomLikelihood n y p) =
              (y : ℝ) * Real.log (θ / p) +
                ((n - y : ℕ) : ℝ) * Real.log ((1 - θ) / (1 - p)) := by
            rw [hdiv_eq, Real.log_mul (pow_pos (div_pos hθ0 hp_pos) y).ne'
              (pow_pos (div_pos (sub_pos.mpr hθ1) (sub_pos.mpr hp_lt)) (n - y)).ne',
              Real.log_pow, Real.log_pow]
          rw [← hlog_eq] at hsum
          exact (div_le_one (binomLikelihood_mle_pos hn hy)).mp
            ((Real.log_le_log_iff hratio_pos zero_lt_one).mp (by simpa using hsum))
        · simp only [binomLikelihood_apply, sub_self, zero_pow (Nat.sub_ne_zero_of_lt hy_lt),
            mul_zero]; exact (binomLikelihood_mle_pos hn hy).le
      · simp only [binomLikelihood_apply, zero_pow hy_pos.ne', zero_mul]
        exact (binomLikelihood_mle_pos hn hy).le
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [hy_eq]; simp only [binomLikelihood_apply, binomMLE_def, div_self hn_ne, Nat.sub_self,
        pow_zero, mul_one, one_pow]
      exact pow_le_one₀ hθ.1 hθ.2

/-- Binomial sampling model $\mathrm{Binomial}(n, \theta)$ for $\theta \in [0, 1]$. -/
noncomputable def binomModel (n : ℕ) (θ : ↥(Icc (0 : ℝ) 1)) : Measure ℕ :=
  ProbabilityTheory.binomial n ⟨θ.1, θ.2⟩

lemma binomModel_def (n : ℕ) :
    binomModel n = fun θ ↦ ProbabilityTheory.binomial n ⟨θ.1, θ.2⟩ := by rfl

/-- `binomModel n θ` is a probability measure. -/
local instance instIsProbabilityMeasureBinomModel (n : ℕ) (θ : ↥(Icc (0 : ℝ) 1)) :
    IsProbabilityMeasure (binomModel n θ) := by rw [binomModel_def]; dsimp only; infer_instance

/-- Almost-sure support bound $Y \le n$ under `binomModel n θ`. -/
theorem binomModel_ae_le (n : ℕ) (θ : ↥(Icc (0 : ℝ) 1)) :
    ∀ᵐ y ∂(binomModel n θ), y ≤ n := by
  rw [binomModel_def]
  exact ProbabilityTheory.ae_le_of_hasLaw_binomial
    (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.binomial n ⟨θ.1, θ.2⟩))

/-- Sample-indexed binomial likelihood on $[0, 1]$, clamping $y$ at $n$ outside support. -/
def binomSampleLikelihood (n : ℕ) (y : ℕ) (θ : ↥(Icc (0 : ℝ) 1)) : ℝ :=
  binomLikelihood n (min y n) θ.1

lemma binomSampleLikelihood_def (n y : ℕ) :
    binomSampleLikelihood n y = fun θ ↦ binomLikelihood n (min y n) θ.1 := by rfl

/-- Almost surely under `binomModel n θ`, `binomSampleLikelihood n y` agrees with the unclamped
binomial likelihood `fun ϑ ↦ binomLikelihood n y ϑ.1`. -/
theorem binomSampleLikelihood_ae_eq (n : ℕ) (θ : ↥(Icc (0 : ℝ) 1)) :
    ∀ᵐ y ∂(binomModel n θ), binomSampleLikelihood n y = fun ϑ ↦ binomLikelihood n y ϑ.1 := by
  filter_upwards [binomModel_ae_le n θ] with y hy
  ext ϑ; rw [binomSampleLikelihood_def]; dsimp only; rw [Nat.min_eq_left hy]

/-- Sample-indexed binomial MLE $\hat{\theta}_y = \min(y, n) / n \in [0, 1]$ for $0 < n$. -/
noncomputable def binomSampleMLE (n : ℕ) (hn : 0 < n) (y : ℕ) : ↥(Icc (0 : ℝ) 1) :=
  ⟨binomMLE n (min y n), binomMLE_mem_Icc hn (Nat.min_le_right y n)⟩

@[simp] lemma binomSampleMLE_coe (n : ℕ) (hn : 0 < n) (y : ℕ) :
    (binomSampleMLE n hn y : ℝ) = binomMLE n (min y n) := by rfl

/-- Likelihood-driven IM possibility contour for the binomial proportion. -/
noncomputable def binomContour (n : ℕ) (hn : 0 < n) (y : ℕ) (θ : ↥(Icc (0 : ℝ) 1)) : ℝ :=
  likelihoodContour (binomModel n) (binomSampleLikelihood n) (binomSampleMLE n hn) y θ

lemma binomContour_def (n : ℕ) (hn : 0 < n) : binomContour n hn =
    likelihoodContour (binomModel n) (binomSampleLikelihood n) (binomSampleMLE n hn) := by rfl

/-- `binomSampleMLE n hn y` is an MLE on $[0, 1]$ for every outcome $y \in \mathbb{N}$. -/
theorem isMLE_binomSampleMLE (n : ℕ) (hn : 0 < n) (y : ℕ) :
    IsMLE (binomSampleLikelihood n) y (binomSampleMLE n hn y) :=
  isMLE_iff.mpr ⟨binomLikelihood_mle_pos hn (Nat.min_le_right y n),
    fun θ ↦ binomLikelihood_le_mle hn (Nat.min_le_right y n) θ.2⟩

/-- `binomContour n hn y` is a `ProbabilityTheory.IsPossibilityContour` for every sample $y$. -/
theorem isPossibilityContour_binomContour (n : ℕ) (hn : 0 < n) (y : ℕ) :
    IsPossibilityContour (binomContour n hn y) := by
  rw [binomContour_def]
  exact isPossibilityContour_likelihoodContour (binomModel n) (binomSampleLikelihood n)
    (binomSampleMLE n hn) (isMLE_binomSampleMLE n hn) y

/-- Strong calibration of the binomial likelihood-driven IM contour family. -/
theorem isStronglyCalibratedContour_binomContour (n : ℕ) (hn : 0 < n) :
    IsStronglyCalibratedContour (binomModel n) (binomContour n hn) := by
  rw [binomContour_def]
  exact isStronglyCalibratedContour_likelihoodContour (binomModel n) (binomSampleLikelihood n)
    (binomSampleMLE n hn) fun _ ↦ Measurable.of_discrete.aemeasurable

/-- Strong validity of the binomial proportion IM for all $\alpha \in [0, 1]$. -/
theorem binomContour_strong_validity (n : ℕ) (hn : 0 < n) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ θ : ↥(Icc (0 : ℝ) 1),
      (binomModel n θ).real {Y : ℕ | binomContour n hn Y θ ≤ α} ≤ α) ∧
    (⨆ θ : ↥(Icc (0 : ℝ) 1),
      (binomModel n θ).real {Y : ℕ | binomContour n hn Y θ ≤ α}) ≤ α := by
  rw [binomContour_def]
  exact im_strong_validity (binomModel n) (binomSampleLikelihood n) (binomSampleMLE n hn)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) hα

private lemma choose_eq_desc_div (n k : ℕ) :
    Nat.choose n k = n.descFactorial k / k.factorial :=
  Nat.choose_eq_descFactorial_div_factorial n k

private lemma binomModel_real_le_sum (n : ℕ) (θ : ↥(Icc (0 : ℝ) 1)) (S : Set ℕ)
    (F : Finset ℕ) (hF : ∀ k : ℕ, k ≤ n → k ∈ S → k ∈ F) :
    (binomModel n θ).real S ≤
      ∑ k ∈ F, (Nat.choose n k : ℝ) * θ.1 ^ k * (1 - θ.1) ^ (n - k) := by
  have hsub : S ∩ ↑(Finset.Iic n) ⊆ (F : Set ℕ) := fun k ⟨hkS, hkn⟩ ↦
    hF k (Finset.mem_Iic.mp hkn) hkS
  have hsplit : S ⊆ (S ∩ ↑(Finset.Iic n)) ∪ {y : ℕ | ¬ y ≤ n} := fun k hk ↦ by
    by_cases hkn : k ≤ n
    · exact Or.inl ⟨hk, Finset.mem_Iic.mpr hkn⟩
    · exact Or.inr hkn
  have hnull : (binomModel n θ).real {y : ℕ | ¬ y ≤ n} = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp (binomModel_ae_le n θ)
  have hle1 : (binomModel n θ).real S ≤ (binomModel n θ).real (F : Set ℕ) := by
    calc (binomModel n θ).real S
        ≤ (binomModel n θ).real ((S ∩ ↑(Finset.Iic n)) ∪ {y : ℕ | ¬ y ≤ n}) :=
          measureReal_mono hsplit
      _ ≤ (binomModel n θ).real (S ∩ ↑(Finset.Iic n)) +
            (binomModel n θ).real {y : ℕ | ¬ y ≤ n} := measureReal_union_le _ _
      _ = (binomModel n θ).real (S ∩ ↑(Finset.Iic n)) := by rw [hnull, add_zero]
      _ ≤ (binomModel n θ).real (F : Set ℕ) := measureReal_mono hsub
  refine hle1.trans_eq ?_
  have hbi : (F : Set ℕ) = ⋃ k ∈ F, ({k} : Set ℕ) := by ext k; simp
  rw [hbi, measureReal_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_singleton.mpr hne)
    (fun k _ ↦ measurableSet_singleton k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [binomModel_def]
  exact ProbabilityTheory.binomial_real_singleton n k ⟨θ.1, θ.2⟩

private lemma binomModel_real_eq_sum (n : ℕ) (θ : ↥(Icc (0 : ℝ) 1)) (S : Set ℕ)
    (F : Finset ℕ) (hiff : ∀ k : ℕ, k ≤ n → (k ∈ S ↔ k ∈ F))
    (hF_le : ∀ k ∈ F, k ≤ n) :
    (binomModel n θ).real S =
      ∑ k ∈ F, (Nat.choose n k : ℝ) * θ.1 ^ k * (1 - θ.1) ^ (n - k) := by
  refine le_antisymm (binomModel_real_le_sum n θ S F fun k hk ↦ (hiff k hk).mp) ?_
  have hsub : (F : Set ℕ) ⊆ S := fun k hk ↦ (hiff k (hF_le k hk)).mpr hk
  have hbi : (F : Set ℕ) = ⋃ k ∈ F, ({k} : Set ℕ) := by ext k; simp
  calc ∑ k ∈ F, (Nat.choose n k : ℝ) * θ.1 ^ k * (1 - θ.1) ^ (n - k)
      = (binomModel n θ).real (F : Set ℕ) := by
        rw [hbi, measureReal_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_singleton.mpr hne)
          (fun k _ ↦ measurableSet_singleton k)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [binomModel_def]; exact (ProbabilityTheory.binomial_real_singleton n k ⟨θ.1, θ.2⟩).symm
    _ ≤ (binomModel n θ).real S := measureReal_mono hsub

private lemma binomSampleRelLik_20_eq {k : ℕ} (hk : k ≤ 20) (θ : ↥(Icc (0 : ℝ) 1)) :
    relativeLikelihood (binomSampleLikelihood 20) (binomSampleMLE 20 (Nat.zero_lt_succ 19)) k θ =
      ((20 : ℝ) ^ 20 * θ.1 ^ k * (1 - θ.1) ^ (20 - k)) /
        ((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ) := by
  have hk_min : min k 20 = k := Nat.min_eq_left hk
  have hden_nat : 0 < k ^ k * (20 - k) ^ (20 - k) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · norm_num
    · rcases hk.lt_or_eq with hlt | rfl
      · exact mul_pos (pow_pos hk0 _) (pow_pos (Nat.sub_pos_of_lt hlt) _)
      · norm_num
  have hden_pos : (0 : ℝ) < ((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hden_nat
  have hnum : binomSampleLikelihood 20 k θ = θ.1 ^ k * (1 - θ.1) ^ (20 - k) := by
    rw [binomSampleLikelihood_def]; dsimp only; rw [hk_min, binomLikelihood_apply]
  have hden : binomSampleLikelihood 20 k (binomSampleMLE 20 (Nat.zero_lt_succ 19) k) =
      ((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ) / (20 : ℝ) ^ 20 := by
    rw [binomSampleLikelihood_def]; dsimp only
    rw [hk_min, binomLikelihood_apply, binomSampleMLE_coe, binomMLE_def, hk_min, div_pow]
    simp only [Nat.cast_ofNat]
    rw [show 1 - (k : ℝ) / (20 : ℝ) = ((20 - k : ℕ) : ℝ) / (20 : ℝ) by
        rw [Nat.cast_sub hk]; push_cast; ring,
      div_pow, div_mul_div_comm, ← pow_add, show k + (20 - k) = 20 by omega]
    push_cast; rfl
  rw [relativeLikelihood_def, hnum, hden, div_div_eq_mul_div]
  ring

private lemma binomSampleRelLik_20_one_fifth_iff {k : ℕ} (hk : k ≤ 20) :
    relativeLikelihood (binomSampleLikelihood 20) (binomSampleMLE 20 (Nat.zero_lt_succ 19))
        k ⟨(1 : ℝ) / 5, by norm_num⟩ ≤
      relativeLikelihood (binomSampleLikelihood 20) (binomSampleMLE 20 (Nat.zero_lt_succ 19))
        8 ⟨(1 : ℝ) / 5, by norm_num⟩ ↔
      k = 0 ∨ 8 ≤ k := by
  have h8 : relativeLikelihood (binomSampleLikelihood 20)
      (binomSampleMLE 20 (Nat.zero_lt_succ 19)) 8 ⟨(1 : ℝ) / 5, by norm_num⟩ = 65536 / 531441 := by
    rw [binomSampleRelLik_20_eq (by decide)]
    norm_num
  have hden_pos : (0 : ℝ) < ((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ) := by
    have hnat : 0 < k ^ k * (20 - k) ^ (20 - k) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · norm_num
      · rcases hk.lt_or_eq with hlt | rfl
        · exact mul_pos (pow_pos hkp _) (pow_pos (Nat.sub_pos_of_lt hlt) _)
        · norm_num
    exact Nat.cast_pos.mpr hnat
  have hk_eq : relativeLikelihood (binomSampleLikelihood 20)
      (binomSampleMLE 20 (Nat.zero_lt_succ 19)) k ⟨(1 : ℝ) / 5, by norm_num⟩ =
      (4 : ℝ) ^ (40 - k) / ((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ) := by
    rw [binomSampleRelLik_20_eq hk]
    have hpow : (20 : ℝ) ^ 20 * (1 / 5 : ℝ) ^ k * (1 - (1 / 5 : ℝ)) ^ (20 - k) =
        (4 : ℝ) ^ (40 - k) := by
      have h15 : (1 / 5 : ℝ) ^ k * (4 / 5 : ℝ) ^ (20 - k) = (4 : ℝ) ^ (20 - k) / (5 : ℝ) ^ 20 := by
        rw [div_pow, div_pow, one_pow, div_mul_div_comm, one_mul, ← pow_add,
          show k + (20 - k) = 20 by omega]
      rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, mul_assoc, h15,
        show (20 : ℝ) ^ 20 = (4 : ℝ) ^ 20 * (5 : ℝ) ^ 20 by norm_num]
      field_simp
      rw [← pow_add, show 20 + (20 - k) = 40 - k by omega]
    rw [hpow]
  rw [hk_eq, h8, div_le_div_iff₀ hden_pos (by norm_num)]
  have hnat_iff : 4 ^ (40 - k) * 531441 ≤ 65536 * (k ^ k * (20 - k) ^ (20 - k)) ↔
      k = 0 ∨ 8 ≤ k := by
    have hall : ∀ m ∈ Finset.Iic 20,
        (4 ^ (40 - m) * 531441 ≤ 65536 * (m ^ m * (20 - m) ^ (20 - m))) ↔
          (m = 0 ∨ 8 ≤ m) := by decide
    exact hall k (Finset.mem_Iic.mpr hk)
  rw [← hnat_iff]
  norm_cast

private lemma binomTerm_mono_on_Icc {k : ℕ} (hk1 : 8 ≤ k) (hk2 : k ≤ 20) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 5) :
    a ^ k * (1 - a) ^ (20 - k) ≤ b ^ k * (1 - b) ^ (20 - k) := by
  rcases ha0.lt_or_eq with ha_pos | rfl
  · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have ha1 : 0 < 1 - a := by linarith
    have hb1 : 0 < 1 - b := by linarith
    have hlog1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    have hlog2 : Real.log ((1 - a) / (1 - b)) ≤ (1 - a) / (1 - b) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ha1 hb1)
    have hlin : (k : ℝ) * (a / b - 1) + ((20 - k : ℕ) : ℝ) * ((1 - a) / (1 - b) - 1) ≤ 0 := by
      have hk_ge : (8 : ℝ) ≤ k := Nat.cast_le.mpr hk1
      rw [Nat.cast_sub hk2]
      push_cast
      have hid : (k : ℝ) * (a / b - 1) + ((20 : ℝ) - k) * ((1 - a) / (1 - b) - 1) =
          (a - b) * ((k : ℝ) - 20 * b) / (b * (1 - b)) := by field_simp; ring
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) (by linarith))
        (mul_pos hb_pos hb1).le
    have hsum : (k : ℝ) * Real.log (a / b) +
        ((20 - k : ℕ) : ℝ) * Real.log ((1 - a) / (1 - b)) ≤ 0 := by
      have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h20kn : (0 : ℝ) ≤ (20 - k : ℕ) := Nat.cast_nonneg (20 - k)
      nlinarith
    have hden_pos : 0 < b ^ k * (1 - b) ^ (20 - k) := mul_pos (pow_pos hb_pos k) (pow_pos hb1 _)
    have hnum_pos : 0 < a ^ k * (1 - a) ^ (20 - k) := mul_pos (pow_pos ha_pos k) (pow_pos ha1 _)
    have hdiv : a ^ k * (1 - a) ^ (20 - k) / (b ^ k * (1 - b) ^ (20 - k)) =
        (a / b) ^ k * ((1 - a) / (1 - b)) ^ (20 - k) := by simp only [div_pow]; field_simp
    have hlog_eq : Real.log (a ^ k * (1 - a) ^ (20 - k) / (b ^ k * (1 - b) ^ (20 - k))) =
        (k : ℝ) * Real.log (a / b) + ((20 - k : ℕ) : ℝ) * Real.log ((1 - a) / (1 - b)) := by
      rw [hdiv, Real.log_mul (pow_pos (div_pos ha_pos hb_pos) k).ne'
        (pow_pos (div_pos ha1 hb1) (20 - k)).ne', Real.log_pow, Real.log_pow]
    rw [← hlog_eq] at hsum
    exact (div_le_one hden_pos).mp
      ((Real.log_le_log_iff (div_pos hnum_pos hden_pos) zero_lt_one).mp (by simpa using hsum))
  · simp only [zero_pow (by omega : k ≠ 0), zero_mul]
    exact mul_nonneg (pow_nonneg (ha0.trans hab) k) (pow_nonneg (by linarith) _)

private lemma binom20_lt_of_Icc_1_7 {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    {θ : ↥(Icc (0 : ℝ) 1)} (hθ0 : 0 < θ.1) (hθ5 : θ.1 ≤ 1 / 5) :
    relativeLikelihood (binomSampleLikelihood 20) (binomSampleMLE 20 (Nat.zero_lt_succ 19)) 8 θ <
      relativeLikelihood (binomSampleLikelihood 20)
        (binomSampleMLE 20 (Nat.zero_lt_succ 19)) k θ := by
  have hθ1 : θ.1 < 1 := by linarith
  rw [binomSampleRelLik_20_eq (by decide), binomSampleRelLik_20_eq (by omega)]
  have hden8 : (0 : ℝ) < ((8 ^ 8 * (20 - 8) ^ (20 - 8) : ℕ) : ℝ) := by positivity
  have hdenk : (0 : ℝ) < ((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ) := by
    have hnat : 0 < k ^ k * (20 - k) ^ (20 - k) :=
      mul_pos (pow_pos hk1 _) (pow_pos (by omega) _)
    exact Nat.cast_pos.mpr hnat
  rw [div_lt_div_iff₀ hden8 hdenk]
  have hnat : k ^ k * (20 - k) ^ (20 - k) < 4 ^ (8 - k) * (8 ^ 8 * 12 ^ 12) :=
    (by decide : ∀ m ∈ Finset.Icc 1 7,
      m ^ m * (20 - m) ^ (20 - m) < 4 ^ (8 - m) * (8 ^ 8 * 12 ^ 12))
      k (Finset.mem_Icc.mpr ⟨hk1, hk7⟩)
  have hr : ((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ) * θ.1 ^ (8 - k) <
      ((8 ^ 8 * 12 ^ 12 : ℕ) : ℝ) * (1 - θ.1) ^ (8 - k) := by
    have h1 : ((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ) <
        (4 : ℝ) ^ (8 - k) * ((8 ^ 8 * 12 ^ 12 : ℕ) : ℝ) := by exact_mod_cast hnat
    have h4 : (4 * θ.1) ^ (8 - k) ≤ (1 - θ.1) ^ (8 - k) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc ((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ) * θ.1 ^ (8 - k)
        < ((4 : ℝ) ^ (8 - k) * ((8 ^ 8 * 12 ^ 12 : ℕ) : ℝ)) * θ.1 ^ (8 - k) :=
          mul_lt_mul_of_pos_right h1 (pow_pos hθ0 _)
      _ = ((8 ^ 8 * 12 ^ 12 : ℕ) : ℝ) * (4 * θ.1) ^ (8 - k) := by rw [mul_pow]; ring
      _ ≤ ((8 ^ 8 * 12 ^ 12 : ℕ) : ℝ) * (1 - θ.1) ^ (8 - k) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hpos_fac : 0 < (20 : ℝ) ^ 20 * θ.1 ^ k * (1 - θ.1) ^ 12 := by
    exact mul_pos (mul_pos (by norm_num) (pow_pos hθ0 _)) (pow_pos (sub_pos.mpr hθ1) _)
  have hlhs : (20 : ℝ) ^ 20 * θ.1 ^ 8 * (1 - θ.1) ^ (20 - 8) *
      ((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ) =
      ((20 : ℝ) ^ 20 * θ.1 ^ k * (1 - θ.1) ^ 12) *
        (((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ) * θ.1 ^ (8 - k)) := by
    have hpow : θ.1 ^ k * θ.1 ^ (8 - k) = θ.1 ^ 8 := by
      rw [← pow_add, show k + (8 - k) = 8 by omega]
    calc (20 : ℝ) ^ 20 * θ.1 ^ 8 * (1 - θ.1) ^ (20 - 8) *
          ((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ)
        = (20 : ℝ) ^ 20 * (θ.1 ^ k * θ.1 ^ (8 - k)) * (1 - θ.1) ^ 12 *
            ((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ) := by rw [hpow]
      _ = ((20 : ℝ) ^ 20 * θ.1 ^ k * (1 - θ.1) ^ 12) *
            (((k ^ k * (20 - k) ^ (20 - k) : ℕ) : ℝ) * θ.1 ^ (8 - k)) := by ring
  have hrhs : (20 : ℝ) ^ 20 * θ.1 ^ k * (1 - θ.1) ^ (20 - k) *
      ((8 ^ 8 * (20 - 8) ^ (20 - 8) : ℕ) : ℝ) =
      ((20 : ℝ) ^ 20 * θ.1 ^ k * (1 - θ.1) ^ 12) *
        (((8 ^ 8 * 12 ^ 12 : ℕ) : ℝ) * (1 - θ.1) ^ (8 - k)) := by
    have hpow : (1 - θ.1) ^ 12 * (1 - θ.1) ^ (8 - k) = (1 - θ.1) ^ (20 - k) := by
      rw [← pow_add, show 12 + (8 - k) = 20 - k by omega]
    calc (20 : ℝ) ^ 20 * θ.1 ^ k * (1 - θ.1) ^ (20 - k) *
          ((8 ^ 8 * (20 - 8) ^ (20 - 8) : ℕ) : ℝ)
        = (20 : ℝ) ^ 20 * θ.1 ^ k * ((1 - θ.1) ^ 12 * (1 - θ.1) ^ (8 - k)) *
            ((8 ^ 8 * 12 ^ 12 : ℕ) : ℝ) := by rw [hpow]
      _ = ((20 : ℝ) ^ 20 * θ.1 ^ k * (1 - θ.1) ^ 12) *
            (((8 ^ 8 * 12 ^ 12 : ℕ) : ℝ) * (1 - θ.1) ^ (8 - k)) := by ring
  rw [hlhs, hrhs]
  exact mul_lt_mul_of_pos_left hr hpos_fac

private lemma binom20_lt_zero_of_le {θ : ↥(Icc (0 : ℝ) 1)} (hθ0 : 0 < θ.1) (hθ32 : θ.1 ≤ 5 / 32) :
    relativeLikelihood (binomSampleLikelihood 20) (binomSampleMLE 20 (Nat.zero_lt_succ 19)) 8 θ <
      relativeLikelihood (binomSampleLikelihood 20)
        (binomSampleMLE 20 (Nat.zero_lt_succ 19)) 0 θ := by
  have hθ1 : θ.1 < 1 := by linarith
  rw [binomSampleRelLik_20_eq (by decide), binomSampleRelLik_20_eq (by decide)]
  have hden8 : ((8 ^ 8 * (20 - 8) ^ (20 - 8) : ℕ) : ℝ) = (8 : ℝ) ^ 8 * (12 : ℝ) ^ 12 := by
    norm_num
  have hden0 : ((0 ^ 0 * (20 - 0) ^ (20 - 0) : ℕ) : ℝ) = (20 : ℝ) ^ 20 := by
    norm_num
  rw [hden8, hden0, show 20 - 8 = 12 by rfl, show 20 - 0 = 20 by rfl, pow_zero, mul_one,
    mul_div_cancel_left₀ _ (by positivity : (20 : ℝ) ^ 20 ≠ 0)]
  have hnat : 20 ^ 20 * 5 ^ 8 < 8 ^ 8 * 12 ^ 12 * 27 ^ 8 := by norm_num
  have hpow : (20 : ℝ) ^ 20 * (5 * θ.1) ^ 8 <
      ((8 : ℝ) ^ 8 * (12 : ℝ) ^ 12) * (27 * θ.1) ^ 8 := by
    have hr : ((20 ^ 20 * 5 ^ 8 : ℕ) : ℝ) < ((8 ^ 8 * 12 ^ 12 * 27 ^ 8 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hmul := mul_lt_mul_of_pos_right hr (pow_pos hθ0 8)
    push_cast at hmul
    rw [mul_pow, mul_pow]
    linarith
  have h27 : (27 * θ.1) ^ 8 ≤ (5 * (1 - θ.1)) ^ 8 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 8
  have hmain : (20 : ℝ) ^ 20 * θ.1 ^ 8 < ((8 : ℝ) ^ 8 * (12 : ℝ) ^ 12) * (1 - θ.1) ^ 8 := by
    have hmul : (20 : ℝ) ^ 20 * (5 * θ.1) ^ 8 <
        ((8 : ℝ) ^ 8 * (12 : ℝ) ^ 12) * (5 * (1 - θ.1)) ^ 8 :=
      hpow.trans_le (mul_le_mul_of_nonneg_left h27 (by positivity))
    rw [mul_pow, mul_pow] at hmul
    nlinarith [show (0 : ℝ) < 5 ^ 8 by norm_num]
  have hfac : 0 < (1 - θ.1) ^ 12 := pow_pos (sub_pos.mpr hθ1) 12
  have hlhs : (20 : ℝ) ^ 20 * θ.1 ^ 8 * (1 - θ.1) ^ 12 / ((8 : ℝ) ^ 8 * (12 : ℝ) ^ 12) =
      ((20 : ℝ) ^ 20 * θ.1 ^ 8) * (1 - θ.1) ^ 12 / ((8 : ℝ) ^ 8 * (12 : ℝ) ^ 12) := by ring
  have hrhs : (1 - θ.1) ^ 20 =
      (((8 : ℝ) ^ 8 * (12 : ℝ) ^ 12) * (1 - θ.1) ^ 8) * (1 - θ.1) ^ 12 /
        ((8 : ℝ) ^ 8 * (12 : ℝ) ^ 12) := by
    rw [show 20 = 8 + 12 by rfl, pow_add]; field_simp
  rw [hlhs, hrhs]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hmain hfac) (by positivity)

private lemma choose_20_0 : Nat.choose 20 0 = 1 := by simp
private lemma choose_20_1 : Nat.choose 20 1 = 20 := by simp
private lemma choose_20_2 : Nat.choose 20 2 = 190 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_20_3 : Nat.choose 20 3 = 1140 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_20_4 : Nat.choose 20 4 = 4845 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_20_5 : Nat.choose 20 5 = 15504 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_20_6 : Nat.choose 20 6 = 38760 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_20_7 : Nat.choose 20 7 = 77520 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_20_8 : Nat.choose 20 8 = 125970 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_20_9 : Nat.choose 20 9 = 167960 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_20_10 : Nat.choose 20 10 = 184756 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_20_11 : Nat.choose 20 11 = 167960 := by
  rw [← Nat.choose_symm (by decide : 11 ≤ 20)]; exact choose_20_9
private lemma choose_20_12 : Nat.choose 20 12 = 125970 := by
  rw [← Nat.choose_symm (by decide : 12 ≤ 20)]; exact choose_20_8
private lemma choose_20_13 : Nat.choose 20 13 = 77520 := by
  rw [← Nat.choose_symm (by decide : 13 ≤ 20)]; exact choose_20_7
private lemma choose_20_14 : Nat.choose 20 14 = 38760 := by
  rw [← Nat.choose_symm (by decide : 14 ≤ 20)]; exact choose_20_6
private lemma choose_20_15 : Nat.choose 20 15 = 15504 := by
  rw [← Nat.choose_symm (by decide : 15 ≤ 20)]; exact choose_20_5
private lemma choose_20_16 : Nat.choose 20 16 = 4845 := by
  rw [← Nat.choose_symm (by decide : 16 ≤ 20)]; exact choose_20_4
private lemma choose_20_17 : Nat.choose 20 17 = 1140 := by
  rw [← Nat.choose_symm (by decide : 17 ≤ 20)]; exact choose_20_3
private lemma choose_20_18 : Nat.choose 20 18 = 190 := by
  rw [← Nat.choose_symm (by decide : 18 ≤ 20)]; exact choose_20_2
private lemma choose_20_19 : Nat.choose 20 19 = 20 := by
  rw [← Nat.choose_symm (by decide : 19 ≤ 20)]; exact choose_20_1
private lemma choose_20_20 : Nat.choose 20 20 = 1 := by simp

private lemma binom20_tail_sum_eq (q : ℝ) :
    (∑ k ∈ Finset.Icc 8 20, (Nat.choose 20 k : ℝ) * q ^ k * (1 - q) ^ (20 - k)) =
      ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20].map fun k ↦
        (Nat.choose 20 k : ℝ) * q ^ k * (1 - q) ^ (20 - k)).sum := by
  have hIcc : Finset.Icc 8 20 =
      ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List ℕ).toFinset := by decide
  rw [hIcc, List.sum_toFinset _ (by decide)]

private lemma binom20_tail_num {q : ℝ} (a c b : ℕ)
    (hq : q = (a : ℝ) / (b : ℝ)) (homq : 1 - q = (c : ℝ) / (b : ℝ)) :
    (∑ k ∈ Finset.Icc 8 20, (Nat.choose 20 k : ℝ) * q ^ k * (1 - q) ^ (20 - k)) =
      ((125970 * a ^ 8 * c ^ 12 + 167960 * a ^ 9 * c ^ 11 + 184756 * a ^ 10 * c ^ 10 +
          167960 * a ^ 11 * c ^ 9 + 125970 * a ^ 12 * c ^ 8 + 77520 * a ^ 13 * c ^ 7 +
          38760 * a ^ 14 * c ^ 6 + 15504 * a ^ 15 * c ^ 5 + 4845 * a ^ 16 * c ^ 4 +
          1140 * a ^ 17 * c ^ 3 + 190 * a ^ 18 * c ^ 2 + 20 * a ^ 19 * c + a ^ 20 : ℕ) : ℝ) /
        (b : ℝ) ^ 20 := by
  have hterm : ∀ k ≤ 20,
      ((a : ℝ) / b) ^ k * ((c : ℝ) / b) ^ (20 - k) =
        ((a : ℝ) ^ k * (c : ℝ) ^ (20 - k)) / (b : ℝ) ^ 20 := fun k hk ↦ by
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, show k + (20 - k) = 20 by omega]
  rw [binom20_tail_sum_eq, homq, hq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    choose_20_8, choose_20_9, choose_20_10, choose_20_11, choose_20_12, choose_20_13, choose_20_14,
    choose_20_15, choose_20_16, choose_20_17, choose_20_18, choose_20_19, choose_20_20]
  simp only [mul_assoc, hterm 8 (by decide), hterm 9 (by decide), hterm 10 (by decide),
    hterm 11 (by decide), hterm 12 (by decide), hterm 13 (by decide), hterm 14 (by decide),
    hterm 15 (by decide), hterm 16 (by decide), hterm 17 (by decide), hterm 18 (by decide),
    hterm 19 (by decide), hterm 20 (by decide)]
  push_cast
  ring

/-- Concrete MLE $\hat{\theta}_{8} = 2 / 5$ for $n = 20$ trials and $y = 8$ successes. -/
theorem binomMLE_20_8 : binomMLE 20 8 = 2 / 5 := by rw [binomMLE_def]; norm_num

/-- Concrete MLE witness $\hat{\theta}_{8} = 2 / 5 \in [0, 1]$ for $n = 20$ and $y = 8$. -/
theorem isMLE_binom_20_8 : IsMLE (binomSampleLikelihood 20) 8 ⟨(2 : ℝ) / 5, by norm_num⟩ := by
  have heq : binomSampleMLE 20 (Nat.zero_lt_succ 19) 8 = ⟨(2 : ℝ) / 5, by norm_num⟩ := by
    apply Subtype.ext; rw [binomSampleMLE_coe]; norm_num [binomMLE_def]
  simpa only [heq] using isMLE_binomSampleMLE 20 (Nat.zero_lt_succ 19) 8

/-- IM contour for $n = 20, y = 8$ is an `IsPossibilityContour`. -/
theorem isPossibilityContour_binomContour_20_8 :
    IsPossibilityContour (binomContour 20 (Nat.zero_lt_succ 19) 8) :=
  isPossibilityContour_binomContour 20 (Nat.zero_lt_succ 19) 8

/-- Relative likelihood at $\theta_0 = 1 / 5$ for $n = 20, y = 8$ equals $65536 / 531441$. -/
theorem binomRelLikelihood_20_8_one_fifth :
    binomRelLikelihood 20 8 (1 / 5) = 65536 / 531441 := by
  rw [binomRelLikelihood_def, binomMLE_20_8]; simp only [binomLikelihood_apply]; norm_num

/-- Exact IM contour value at $\theta_0 = 1 / 5$ for $n = 20, y = 8$:
$\pi_8(0.2) = 4164874851889 / 95367431640625 \approx 0.043672$. -/
theorem binomContour_20_8_one_fifth_eq :
    binomContour 20 (Nat.zero_lt_succ 19) 8 ⟨(1 : ℝ) / 5, by norm_num⟩ =
      4164874851889 / 95367431640625 := by
  rw [binomContour_def, likelihoodContour_def]
  have heq := binomModel_real_eq_sum 20 ⟨(1 : ℝ) / 5, by norm_num⟩
    {Y : ℕ | relativeLikelihood (binomSampleLikelihood 20)
      (binomSampleMLE 20 (Nat.zero_lt_succ 19)) Y ⟨(1 : ℝ) / 5, by norm_num⟩ ≤
      relativeLikelihood (binomSampleLikelihood 20)
        (binomSampleMLE 20 (Nat.zero_lt_succ 19)) 8 ⟨(1 : ℝ) / 5, by norm_num⟩}
    (insert 0 (Finset.Icc 8 20))
    (fun k hk ↦ by
      rw [mem_ofPred_eq, binomSampleRelLik_20_one_fifth_iff hk, Finset.mem_insert,
        Finset.mem_Icc]
      exact ⟨fun h ↦ h.imp id fun hk8 ↦ ⟨hk8, hk⟩, fun h ↦ h.imp id fun hk8 ↦ hk8.1⟩)
    (fun k hk ↦ by
      rw [Finset.mem_insert, Finset.mem_Icc] at hk
      rcases hk with rfl | hk <;> omega)
  rw [heq, Finset.sum_insert (by decide : 0 ∉ Finset.Icc 8 20)]
  have h0 : (Nat.choose 20 0 : ℝ) * (⟨(1 : ℝ) / 5, by norm_num⟩ : ↥(Icc (0 : ℝ) 1)).1 ^ 0 *
      (1 - (⟨(1 : ℝ) / 5, by norm_num⟩ : ↥(Icc (0 : ℝ) 1)).1) ^ (20 - 0) = (4 / 5 : ℝ) ^ 20 := by
    norm_num
  have htail := binom20_tail_num (q := (1 / 5 : ℝ)) 1 4 5 (by norm_num) (by norm_num)
  rw [h0, htail]
  norm_num

/-- For $n = 20, y = 8$, the likelihood IM contour at $\theta_0 = 0.2$ is strictly below $0.05$
(Section 5.2, line 723). -/
theorem binomContour_20_8_one_fifth_lt_005 :
    binomContour 20 (Nat.zero_lt_succ 19) 8 ⟨(1 : ℝ) / 5, by norm_num⟩ < 1 / 20 := by
  rw [binomContour_20_8_one_fifth_eq]; norm_num

/-- Uniform contour upper bound $\pi_8(\theta) \le 0.0499 < 0.05$ for all $\theta \in [0, 0.2]$.
-/
theorem binomContour_20_8_le_on_Iic_one_fifth {θ : ↥(Icc (0 : ℝ) 1)} (hθ : θ.1 ≤ 1 / 5) :
    binomContour 20 (Nat.zero_lt_succ 19) 8 θ ≤ 499 / 10000 := by
  rw [binomContour_def, likelihoodContour_def]
  rcases θ.2.1.eq_or_lt with h0 | hθ0
  · have hθ_eq : θ = ⟨0, by norm_num⟩ := Subtype.ext h0.symm
    subst hθ_eq
    have hle := binomModel_real_le_sum 20 ⟨0, by norm_num⟩
      {Y : ℕ | relativeLikelihood (binomSampleLikelihood 20)
        (binomSampleMLE 20 (Nat.zero_lt_succ 19)) Y ⟨0, by norm_num⟩ ≤
        relativeLikelihood (binomSampleLikelihood 20)
          (binomSampleMLE 20 (Nat.zero_lt_succ 19)) 8 ⟨0, by norm_num⟩}
      (Finset.Icc 1 20) (fun k hk hrel ↦ by
        rw [Finset.mem_Icc]
        refine ⟨Nat.pos_of_ne_zero fun hk0 ↦ ?_, hk⟩
        subst hk0
        rw [mem_ofPred_eq, relativeLikelihood_def, relativeLikelihood_def,
          binomSampleLikelihood_def, binomSampleLikelihood_def] at hrel
        dsimp only at hrel
        norm_num [binomLikelihood_apply, binomSampleMLE_coe, binomMLE_def] at hrel)
    have hsum0 : (∑ k ∈ Finset.Icc 1 20,
        (Nat.choose 20 k : ℝ) * (⟨0, by norm_num⟩ : ↥(Icc (0 : ℝ) 1)).1 ^ k *
          (1 - (⟨0, by norm_num⟩ : ↥(Icc (0 : ℝ) 1)).1) ^ (20 - k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
        dsimp only; rw [zero_pow hk1, mul_zero, zero_mul]
    rw [hsum0] at hle
    exact hle.trans (by norm_num)
  · have hsum_mono : ∀ {b : ℝ}, θ.1 ≤ b → b ≤ 1 / 5 →
        (∑ k ∈ Finset.Icc 8 20, (Nat.choose 20 k : ℝ) * θ.1 ^ k * (1 - θ.1) ^ (20 - k)) ≤
          ∑ k ∈ Finset.Icc 8 20, (Nat.choose 20 k : ℝ) * b ^ k * (1 - b) ^ (20 - k) := by
      intro b hθb hb
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (binomTerm_mono_on_Icc (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hθ0.le hθb hb)
        (Nat.cast_nonneg _)
    by_cases h32 : θ.1 ≤ 5 / 32
    · have hle := binomModel_real_le_sum 20 θ
        {Y : ℕ | relativeLikelihood (binomSampleLikelihood 20)
          (binomSampleMLE 20 (Nat.zero_lt_succ 19)) Y θ ≤
          relativeLikelihood (binomSampleLikelihood 20)
            (binomSampleMLE 20 (Nat.zero_lt_succ 19)) 8 θ}
        (Finset.Icc 8 20) (fun k hk hrel ↦ by
          rw [Finset.mem_Icc]
          refine ⟨?_, hk⟩
          by_contra! hk8
          rcases Nat.eq_zero_or_pos k with rfl | hk1
          · exact (binom20_lt_zero_of_le hθ0 h32).not_ge hrel
          · exact (binom20_lt_of_Icc_1_7 hk1 (by omega) hθ0 hθ).not_ge hrel)
      have hb : (∑ k ∈ Finset.Icc 8 20, (Nat.choose 20 k : ℝ) * (5 / 32 : ℝ) ^ k *
          (1 - (5 / 32 : ℝ)) ^ (20 - k)) ≤ 499 / 10000 := by
        rw [binom20_tail_num (q := (5 / 32 : ℝ)) 5 27 32 (by norm_num) (by norm_num)]; norm_num
      exact hle.trans ((hsum_mono h32 (by norm_num)).trans hb)
    · push Not at h32
      have hle_split : ∀ {a b : ℝ}, a ≤ θ.1 → θ.1 ≤ b → b ≤ 1 / 5 →
          (binomModel 20 θ).real {Y : ℕ | relativeLikelihood (binomSampleLikelihood 20)
            (binomSampleMLE 20 (Nat.zero_lt_succ 19)) Y θ ≤
            relativeLikelihood (binomSampleLikelihood 20)
              (binomSampleMLE 20 (Nat.zero_lt_succ 19)) 8 θ} ≤
          (1 - a) ^ 20 +
            ∑ k ∈ Finset.Icc 8 20, (Nat.choose 20 k : ℝ) * b ^ k * (1 - b) ^ (20 - k) := by
        intro a b ha hθb hb
        have hle := binomModel_real_le_sum 20 θ
          {Y : ℕ | relativeLikelihood (binomSampleLikelihood 20)
            (binomSampleMLE 20 (Nat.zero_lt_succ 19)) Y θ ≤
            relativeLikelihood (binomSampleLikelihood 20)
              (binomSampleMLE 20 (Nat.zero_lt_succ 19)) 8 θ}
          (insert 0 (Finset.Icc 8 20)) (fun k hk hrel ↦ by
            rw [Finset.mem_insert, Finset.mem_Icc]
            rcases Nat.eq_zero_or_pos k with rfl | hk1
            · exact Or.inl rfl
            · by_cases hk8 : 8 ≤ k
              · exact Or.inr ⟨hk8, hk⟩
              · exact absurd hrel (binom20_lt_of_Icc_1_7 hk1 (by omega) hθ0 hθ).not_ge)
        rw [Finset.sum_insert (by decide : 0 ∉ Finset.Icc 8 20)] at hle
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero] at hle
        have h0_le : (1 - θ.1) ^ 20 ≤ (1 - a) ^ 20 :=
          pow_le_pow_left₀ (by linarith [θ.2.2]) (by linarith) 20
        exact hle.trans (add_le_add h0_le (hsum_mono hθb hb))
      by_cases h40 : θ.1 ≤ 7 / 40
      · refine (hle_split h32.le h40 (by norm_num)).trans ?_
        rw [binom20_tail_num (q := (7 / 40 : ℝ)) 7 33 40 (by norm_num) (by norm_num)]; norm_num
      · push Not at h40
        by_cases h60 : θ.1 ≤ 11 / 60
        · refine (hle_split h40.le h60 (by norm_num)).trans ?_
          rw [binom20_tail_num (q := (11 / 60 : ℝ)) 11 49 60 (by norm_num) (by norm_num)]; norm_num
        · push Not at h60
          refine (hle_split h60.le hθ (by norm_num)).trans ?_
          rw [binom20_tail_num (q := (1 / 5 : ℝ)) 1 4 5 (by norm_num) (by norm_num)]; norm_num

/-- **Section 5.2 (`extended3.tex:723`)**: for $n = 20, y = 8$, the upper possibility of the
null hypothesis $H_0 = \{\Theta \le 0.2\}$ is strictly below $0.05$:
$\overline{\Pi}_8([0, 0.2]) < 0.05$. -/
theorem imUpperPossibility_binomContour_20_8_Iic_one_fifth_lt_005 :
    imUpperPossibility (binomContour 20 (Nat.zero_lt_succ 19) 8)
      {θ : ↥(Icc (0 : ℝ) 1) | θ.1 ≤ 1 / 5} < 1 / 20 := by
  have hbd : IsBoundedContour (binomContour 20 (Nat.zero_lt_succ 19) 8) :=
    isBoundedContour_of_isPossibilityContour isPossibilityContour_binomContour_20_8
  have hle : imUpperPossibility (binomContour 20 (Nat.zero_lt_succ 19) 8)
      {θ : ↥(Icc (0 : ℝ) 1) | θ.1 ≤ 1 / 5} ≤ 499 / 10000 := by
    rw [imUpperPossibility_apply]
    exact (hbd.possibilityMeasure_le_iff _ (by norm_num)).mpr fun θ hθ ↦
      binomContour_20_8_le_on_Iic_one_fifth hθ
  exact hle.trans_lt (by norm_num)

/-- Contour normalization $\pi_8(2 / 5) = 1$ at the MLE $\hat{\theta}_8 = 2 / 5$. -/
theorem binomContour_20_8_mle_eq_one :
    binomContour 20 (Nat.zero_lt_succ 19) 8 ⟨(2 : ℝ) / 5, by norm_num⟩ = 1 := by
  have heq : binomSampleMLE 20 (Nat.zero_lt_succ 19) 8 = ⟨(2 : ℝ) / 5, by norm_num⟩ := by
    apply Subtype.ext; rw [binomSampleMLE_coe]; norm_num [binomMLE_def]
  rw [binomContour_def, ← heq]
  exact likelihoodContour_mle_eq_one (binomModel 20) (binomSampleLikelihood 20)
    (binomSampleMLE 20 (Nat.zero_lt_succ 19)) (isMLE_binomSampleMLE 20 (Nat.zero_lt_succ 19)) 8

/-- **Section 5.2 / `Fig. 3(b)` Refutation (`extended3.tex:723`)**: for $(n = 20, y = 8)$, since
$\hat{\theta}_8 = 2 / 5$ has $\pi_8(2 / 5) = 1$, every right-tail hypothesis $\{\Theta > \theta\}$
with $\theta \ge 2 / 5$ has zero necessity $\underline{\Pi}_8(\{\Theta > \theta\}) = 0$,
refuting the prose claim that claims $\Theta > \theta$ near $0.4$ or $0.5$ are well supported for
$(n = 20, y = 8)$ (`Fig. 3(b)` plots a larger-$y$ dataset). -/
theorem imLowerPossibility_binomContour_20_8_Ioi_eq_zero (θ : ↥(Icc (0 : ℝ) 1))
    (hθ : (2 : ℝ) / 5 ≤ θ.1) :
    imLowerPossibility (binomContour 20 (Nat.zero_lt_succ 19) 8)
      {ϑ : ↥(Icc (0 : ℝ) 1) | θ.1 < ϑ.1} = 0 := by
  have hbd : IsBoundedContour (binomContour 20 (Nat.zero_lt_succ 19) 8) :=
    isBoundedContour_of_isPossibilityContour isPossibilityContour_binomContour_20_8
  have hmem : (⟨(2 : ℝ) / 5, by norm_num⟩ : ↥(Icc (0 : ℝ) 1)) ∈
      ({ϑ : ↥(Icc (0 : ℝ) 1) | θ.1 < ϑ.1} : Set ↥(Icc (0 : ℝ) 1))ᶜ := by
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt]; exact hθ
  have hup : imUpperPossibility (binomContour 20 (Nat.zero_lt_succ 19) 8)
      ({ϑ : ↥(Icc (0 : ℝ) 1) | θ.1 < ϑ.1} : Set ↥(Icc (0 : ℝ) 1))ᶜ = 1 := by
    rw [imUpperPossibility_apply]
    refine le_antisymm (possibilityMeasure_le_one hbd.le_one _) ?_
    calc (1 : ℝ) = binomContour 20 (Nat.zero_lt_succ 19) 8 ⟨(2 : ℝ) / 5, by norm_num⟩ :=
          binomContour_20_8_mle_eq_one.symm
      _ ≤ possibilityMeasure (binomContour 20 (Nat.zero_lt_succ 19) 8)
            ({ϑ : ↥(Icc (0 : ℝ) 1) | θ.1 < ϑ.1} : Set ↥(Icc (0 : ℝ) 1))ᶜ :=
          hbd.le_possibilityMeasure hmem
  rw [imLowerPossibility_eq_one_sub, hup, sub_self]

/-- Concrete refutation at $\theta = 0.4$: $\underline{\Pi}_8(\{\Theta > 0.4\}) = 0$. -/
theorem imLowerPossibility_binomContour_20_8_Ioi_two_fifths :
    imLowerPossibility (binomContour 20 (Nat.zero_lt_succ 19) 8)
      {ϑ : ↥(Icc (0 : ℝ) 1) | (2 : ℝ) / 5 < ϑ.1} = 0 :=
  imLowerPossibility_binomContour_20_8_Ioi_eq_zero ⟨(2 : ℝ) / 5, by norm_num⟩ le_rfl

/-- Concrete refutation at $\theta = 0.5$: $\underline{\Pi}_8(\{\Theta > 0.5\}) = 0$. -/
theorem imLowerPossibility_binomContour_20_8_Ioi_half :
    imLowerPossibility (binomContour 20 (Nat.zero_lt_succ 19) 8)
      {ϑ : ↥(Icc (0 : ℝ) 1) | (1 : ℝ) / 2 < ϑ.1} = 0 :=
  imLowerPossibility_binomContour_20_8_Ioi_eq_zero ⟨(1 : ℝ) / 2, by norm_num⟩ (by norm_num)

end BinomialProportionIllustration

section ContingencyTableIllustration

/-- Product-binomial row likelihood for a $2 \times 2$ contingency table with fixed row totals
$y_{0\cdot}, y_{1\cdot}$ and success counts $y_{01}, y_{11}$. -/
def contingencyLikelihood (y0_tot y01 y1_tot y11 : ℕ) (θ : ℝ × ℝ) : ℝ :=
  binomLikelihood y0_tot y01 θ.1 * binomLikelihood y1_tot y11 θ.2

lemma contingencyLikelihood_def (y0_tot y01 y1_tot y11 : ℕ) :
    contingencyLikelihood y0_tot y01 y1_tot y11 =
      fun θ ↦ binomLikelihood y0_tot y01 θ.1 * binomLikelihood y1_tot y11 θ.2 := by rfl

/-- Maximum likelihood estimator $(y_{01}/y_{0\cdot}, y_{11}/y_{1\cdot})$ for a $2 \times 2$
contingency table with fixed row totals. -/
noncomputable def contingencyMLE (y0_tot y01 y1_tot y11 : ℕ) : ℝ × ℝ :=
  (binomMLE y0_tot y01, binomMLE y1_tot y11)

lemma contingencyMLE_def (y0_tot y01 y1_tot y11 : ℕ) :
    contingencyMLE y0_tot y01 y1_tot y11 = (binomMLE y0_tot y01, binomMLE y1_tot y11) := by rfl

/-- Membership of `contingencyMLE` in $[0, 1]^2$ for positive row totals. -/
theorem contingencyMLE_mem_Icc_prod {y0_tot y01 y1_tot y11 : ℕ}
    (h0 : 0 < y0_tot) (hy0 : y01 ≤ y0_tot) (h1 : 0 < y1_tot) (hy1 : y11 ≤ y1_tot) :
    contingencyMLE y0_tot y01 y1_tot y11 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨binomMLE_mem_Icc h0 hy0, binomMLE_mem_Icc h1 hy1⟩

/-- Strict positivity of `contingencyLikelihood` at `contingencyMLE`. -/
theorem contingencyLikelihood_mle_pos {y0_tot y01 y1_tot y11 : ℕ}
    (h0 : 0 < y0_tot) (hy0 : y01 ≤ y0_tot) (h1 : 0 < y1_tot) (hy1 : y11 ≤ y1_tot) :
    0 < contingencyLikelihood y0_tot y01 y1_tot y11 (contingencyMLE y0_tot y01 y1_tot y11) := by
  rw [contingencyLikelihood_def, contingencyMLE_def]
  exact mul_pos (binomLikelihood_mle_pos h0 hy0) (binomLikelihood_mle_pos h1 hy1)

/-- Global likelihood bound $0 \le L_y(\theta) \le L_y(\hat{\theta}_y)$ on $[0, 1]^2$ for
`contingencyLikelihood`. -/
theorem contingencyLikelihood_le_mle {y0_tot y01 y1_tot y11 : ℕ}
    (h0 : 0 < y0_tot) (hy0 : y01 ≤ y0_tot) (h1 : 0 < y1_tot) (hy1 : y11 ≤ y1_tot)
    {θ : ℝ × ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    0 ≤ contingencyLikelihood y0_tot y01 y1_tot y11 θ ∧
      contingencyLikelihood y0_tot y01 y1_tot y11 θ ≤
        contingencyLikelihood y0_tot y01 y1_tot y11 (contingencyMLE y0_tot y01 y1_tot y11) := by
  have hb0 := binomLikelihood_le_mle h0 hy0 hθ.1
  have hb1 := binomLikelihood_le_mle h1 hy1 hθ.2
  rw [contingencyLikelihood_def, contingencyMLE_def]
  exact ⟨mul_nonneg hb0.1 hb1.1, mul_le_mul hb0.2 hb1.2 hb1.1 (binomLikelihood_mle_pos h0 hy0).le⟩

/-- Independent binomial row sampling model on $\mathbb{N} \times \mathbb{N}$. -/
noncomputable def contingencyModel (y0_tot y1_tot : ℕ)
    (θ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) : Measure (ℕ × ℕ) :=
  (ProbabilityTheory.binomial y0_tot ⟨θ.1.1, θ.2.1⟩).prod
    (ProbabilityTheory.binomial y1_tot ⟨θ.1.2, θ.2.2⟩)

lemma contingencyModel_def (y0_tot y1_tot : ℕ) :
    contingencyModel y0_tot y1_tot = fun θ ↦
      (ProbabilityTheory.binomial y0_tot ⟨θ.1.1, θ.2.1⟩).prod
        (ProbabilityTheory.binomial y1_tot ⟨θ.1.2, θ.2.2⟩) := by rfl

/-- `contingencyModel y0_tot y1_tot θ` is a probability measure. -/
local instance instIsProbabilityMeasureContingencyModel (y0_tot y1_tot : ℕ)
    (θ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    IsProbabilityMeasure (contingencyModel y0_tot y1_tot θ) := by
  rw [contingencyModel_def]; dsimp only; infer_instance

/-- Almost-sure support bound $Y_0 \le y_{0\cdot} \wedge Y_1 \le y_{1\cdot}$ under
`contingencyModel`. -/
theorem contingencyModel_ae_le (y0_tot y1_tot : ℕ)
    (θ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∀ᵐ y ∂(contingencyModel y0_tot y1_tot θ), y.1 ≤ y0_tot ∧ y.2 ≤ y1_tot := by
  rw [contingencyModel_def]; dsimp only; rw [Measure.ae_prod_iff_ae_ae .of_discrete]
  filter_upwards [ProbabilityTheory.ae_le_of_hasLaw_binomial
    (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.binomial y0_tot ⟨θ.1.1, θ.2.1⟩))] with
      y₀ hy₀
  filter_upwards [ProbabilityTheory.ae_le_of_hasLaw_binomial
    (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.binomial y1_tot ⟨θ.1.2, θ.2.2⟩))] with
      y₁ hy₁
  exact ⟨hy₀, hy₁⟩

/-- Sample-indexed $2 \times 2$ contingency table likelihood on $[0, 1]^2$, clamping counts at row
totals outside the support. -/
def contingencySampleLikelihood (y0_tot y1_tot : ℕ) (y : ℕ × ℕ)
    (θ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) : ℝ :=
  contingencyLikelihood y0_tot (min y.1 y0_tot) y1_tot (min y.2 y1_tot) θ.1

lemma contingencySampleLikelihood_def (y0_tot y1_tot : ℕ) (y : ℕ × ℕ) :
    contingencySampleLikelihood y0_tot y1_tot y = fun θ ↦
      contingencyLikelihood y0_tot (min y.1 y0_tot) y1_tot (min y.2 y1_tot) θ.1 := by rfl

/-- Almost surely under `contingencyModel`, `contingencySampleLikelihood` agrees with the unclamped
product-binomial likelihood. -/
theorem contingencySampleLikelihood_ae_eq (y0_tot y1_tot : ℕ)
    (θ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∀ᵐ y ∂(contingencyModel y0_tot y1_tot θ),
      contingencySampleLikelihood y0_tot y1_tot y =
        fun ϑ ↦ contingencyLikelihood y0_tot y.1 y1_tot y.2 ϑ.1 := by
  filter_upwards [contingencyModel_ae_le y0_tot y1_tot θ] with y hy
  ext ϑ; rw [contingencySampleLikelihood_def]; dsimp only
  rw [Nat.min_eq_left hy.1, Nat.min_eq_left hy.2]

/-- Sample-indexed $2 \times 2$ contingency table MLE on $[0, 1]^2$. -/
noncomputable def contingencySampleMLE (y0_tot y1_tot : ℕ) (h0 : 0 < y0_tot) (h1 : 0 < y1_tot)
    (y : ℕ × ℕ) : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  ⟨contingencyMLE y0_tot (min y.1 y0_tot) y1_tot (min y.2 y1_tot),
    contingencyMLE_mem_Icc_prod h0 (Nat.min_le_right y.1 y0_tot)
      h1 (Nat.min_le_right y.2 y1_tot)⟩

@[simp] lemma contingencySampleMLE_coe (y0_tot y1_tot : ℕ) (h0 : 0 < y0_tot) (h1 : 0 < y1_tot)
    (y : ℕ × ℕ) :
    (contingencySampleMLE y0_tot y1_tot h0 h1 y : ℝ × ℝ) =
      contingencyMLE y0_tot (min y.1 y0_tot) y1_tot (min y.2 y1_tot) := by rfl

/-- Joint likelihood-driven IM contour for the $2 \times 2$ contingency table. -/
noncomputable def contingencyContour (y0_tot y1_tot : ℕ) (h0 : 0 < y0_tot) (h1 : 0 < y1_tot)
    (y : ℕ × ℕ) (θ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) : ℝ :=
  likelihoodContour (contingencyModel y0_tot y1_tot) (contingencySampleLikelihood y0_tot y1_tot)
    (contingencySampleMLE y0_tot y1_tot h0 h1) y θ

lemma contingencyContour_def (y0_tot y1_tot : ℕ) (h0 : 0 < y0_tot) (h1 : 0 < y1_tot) :
    contingencyContour y0_tot y1_tot h0 h1 =
      likelihoodContour (contingencyModel y0_tot y1_tot) (contingencySampleLikelihood y0_tot y1_tot)
        (contingencySampleMLE y0_tot y1_tot h0 h1) := by rfl

/-- `contingencySampleMLE` is an MLE on $[0, 1]^2$ for every table outcome. -/
theorem isMLE_contingencySampleMLE (y0_tot y1_tot : ℕ) (h0 : 0 < y0_tot) (h1 : 0 < y1_tot)
    (y : ℕ × ℕ) :
    IsMLE (contingencySampleLikelihood y0_tot y1_tot) y
      (contingencySampleMLE y0_tot y1_tot h0 h1 y) :=
  isMLE_iff.mpr ⟨contingencyLikelihood_mle_pos h0 (Nat.min_le_right y.1 y0_tot)
      h1 (Nat.min_le_right y.2 y1_tot),
    fun θ ↦ contingencyLikelihood_le_mle h0 (Nat.min_le_right y.1 y0_tot)
      h1 (Nat.min_le_right y.2 y1_tot) θ.2⟩

/-- The joint $2 \times 2$ contingency table IM contour is an `IsPossibilityContour`. -/
theorem isPossibilityContour_contingencyContour (y0_tot y1_tot : ℕ) (h0 : 0 < y0_tot)
    (h1 : 0 < y1_tot) (y : ℕ × ℕ) :
    IsPossibilityContour (contingencyContour y0_tot y1_tot h0 h1 y) := by
  rw [contingencyContour_def]
  exact isPossibilityContour_likelihoodContour (contingencyModel y0_tot y1_tot)
    (contingencySampleLikelihood y0_tot y1_tot) (contingencySampleMLE y0_tot y1_tot h0 h1)
    (isMLE_contingencySampleMLE y0_tot y1_tot h0 h1) y

/-- Strong calibration of the joint $2 \times 2$ contingency table IM contour family. -/
theorem isStronglyCalibratedContour_contingencyContour (y0_tot y1_tot : ℕ)
    (h0 : 0 < y0_tot) (h1 : 0 < y1_tot) :
    IsStronglyCalibratedContour (contingencyModel y0_tot y1_tot)
      (contingencyContour y0_tot y1_tot h0 h1) := by
  rw [contingencyContour_def]
  exact isStronglyCalibratedContour_likelihoodContour (contingencyModel y0_tot y1_tot)
    (contingencySampleLikelihood y0_tot y1_tot) (contingencySampleMLE y0_tot y1_tot h0 h1)
    fun _ ↦ Measurable.of_discrete.aemeasurable

/-- Risk difference feature $f(\theta_0, \theta_1) = \theta_0 - \theta_1$. -/
def riskDiff (θ : ℝ × ℝ) : ℝ := θ.1 - θ.2

lemma riskDiff_def : riskDiff = fun θ : ℝ × ℝ ↦ θ.1 - θ.2 := by rfl

@[simp] lemma riskDiff_apply (θ : ℝ × ℝ) : riskDiff θ = θ.1 - θ.2 := by rfl

/-- Totalization-guarded relative risk $g(\theta_0, \theta_1) = \theta_0 / \theta_1$, returning
`none` when $\theta_1 = 0$ and `some (θ.1 / θ.2)` when $\theta_1 \ne 0$. -/
noncomputable def relRisk (θ : ℝ × ℝ) : Option ℝ :=
  if θ.2 = 0 then none else some (θ.1 / θ.2)

lemma relRisk_def (θ : ℝ × ℝ) :
    relRisk θ = if θ.2 = 0 then none else some (θ.1 / θ.2) := by rfl

@[simp] lemma relRisk_zero_snd (θ₀ : ℝ) : relRisk (θ₀, 0) = none := by rw [relRisk_def]; simp

lemma relRisk_eq_some_of_snd_ne_zero {θ : ℝ × ℝ} (h : θ.2 ≠ 0) :
    relRisk θ = some (θ.1 / θ.2) := by
  rw [relRisk_def]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h

lemma relRisk_eq_some_iff {θ : ℝ × ℝ} {r : ℝ} :
    relRisk θ = some r ↔ θ.2 ≠ 0 ∧ θ.1 / θ.2 = r := by
  rw [relRisk_def]; split_ifs with h <;> simp [h]

/-- Totalization-guard property: `(θ₀, 0)` evaluates to `none` and never contaminates `some 0`. -/
theorem relRisk_not_contaminate_zero (θ₀ : ℝ) :
    relRisk (θ₀, 0) = none ∧ relRisk (θ₀, 0) ≠ some 0 := by simp

/-- The Zadeh-marginalized IM contour for risk difference is an `IsPossibilityContour`. -/
theorem isPossibilityContour_riskDiffMarginalContour (y0_tot y1_tot : ℕ) (h0 : 0 < y0_tot)
    (h1 : 0 < y1_tot) (y : ℕ × ℕ) :
    IsPossibilityContour (marginalLikelihoodContour (contingencyContour y0_tot y1_tot h0 h1 y)
      (fun θ ↦ riskDiff θ.1)) :=
  isPossibilityContour_marginalLikelihoodContour
    (isPossibilityContour_contingencyContour y0_tot y1_tot h0 h1 y) _

/-- The Zadeh-marginalized IM contour for guarded relative risk is an `IsPossibilityContour`. -/
theorem isPossibilityContour_relRiskMarginalContour (y0_tot y1_tot : ℕ) (h0 : 0 < y0_tot)
    (h1 : 0 < y1_tot) (y : ℕ × ℕ) :
    IsPossibilityContour (marginalLikelihoodContour (contingencyContour y0_tot y1_tot h0 h1 y)
      (fun θ ↦ relRisk θ.1)) :=
  isPossibilityContour_marginalLikelihoodContour
    (isPossibilityContour_contingencyContour y0_tot y1_tot h0 h1 y) _

/-- Inherited strong calibration of the marginalized IM contour for risk difference. -/
theorem riskDiffMarginalContour_strong_calibration (y0_tot y1_tot : ℕ) (h0 : 0 < y0_tot)
    (h1 : 0 < y1_tot) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (θ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    (contingencyModel y0_tot y1_tot θ).real
      {Y : ℕ × ℕ |
        marginalLikelihoodContour (contingencyContour y0_tot y1_tot h0 h1 Y)
          (fun ϑ ↦ riskDiff ϑ.1) (riskDiff θ.1) ≤ α} ≤ α :=
  (isStronglyCalibratedContour_contingencyContour
    y0_tot y1_tot h0 h1).measureReal_marginalContour_le (fun ϑ ↦ riskDiff ϑ.1) hα θ

/-- Inherited strong calibration of the marginalized IM contour for guarded relative risk. -/
theorem relRiskMarginalContour_strong_calibration (y0_tot y1_tot : ℕ) (h0 : 0 < y0_tot)
    (h1 : 0 < y1_tot) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (θ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    (contingencyModel y0_tot y1_tot θ).real
      {Y : ℕ × ℕ |
        marginalLikelihoodContour (contingencyContour y0_tot y1_tot h0 h1 Y)
          (fun ϑ ↦ relRisk ϑ.1) (relRisk θ.1) ≤ α} ≤ α :=
  (isStronglyCalibratedContour_contingencyContour
    y0_tot y1_tot h0 h1).measureReal_marginalContour_le (fun ϑ ↦ relRisk ϑ.1) hα θ

/-- Preimage upper-possibility and dual necessity calibration for any feature hypothesis `K` under
the contingency table IM. -/
theorem contingencyMarginal_preimage_calibration {Feat : Type*} (y0_tot y1_tot : ℕ)
    (h0 : 0 < y0_tot) (h1 : 0 < y1_tot)
    (f : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) → Feat) (K : Set Feat)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ θ, f θ ∈ K → (contingencyModel y0_tot y1_tot θ).real
      {Y : ℕ × ℕ | marginalUpperPossibility
        (contingencyContour y0_tot y1_tot h0 h1 Y) f K ≤ α} ≤ α) ∧
    (∀ θ, f θ ∉ K → (contingencyModel y0_tot y1_tot θ).real
      {Y : ℕ × ℕ | 1 - α ≤ marginalLowerPossibility
        (contingencyContour y0_tot y1_tot h0 h1 Y) f K} ≤ α) := by
  have hcal := isStronglyCalibratedContour_contingencyContour y0_tot y1_tot h0 h1
  refine ⟨fun θ hθ ↦ (measureReal_mono fun Y hY ↦ ?_).trans (hcal.measureReal_le hα θ),
    fun θ hθ ↦ (measureReal_mono fun Y hY ↦ ?_).trans (hcal.measureReal_le hα θ)⟩
  · rw [mem_ofPred_eq, (marginalPossibility_eq_preimage (hcal.isBoundedContour Y) f K).1,
      imUpperPossibility_apply] at hY
    exact ((hcal.isBoundedContour Y).le_possibilityMeasure hθ).trans hY
  · rw [mem_ofPred_eq, (marginalPossibility_eq_preimage (hcal.isBoundedContour Y) f K).2,
      imLowerPossibility_eq_one_sub, imUpperPossibility_apply, sub_le_sub_iff_left] at hY
    exact ((hcal.isBoundedContour Y).le_possibilityMeasure hθ).trans hY

lemma mem_preimage_relRisk_gt_iff (φ : ℝ) (θ : ℝ × ℝ) :
    relRisk θ ∈ {x : Option ℝ | ∃ r : ℝ, x = some r ∧ φ < r} ↔ θ.2 ≠ 0 ∧ φ < θ.1 / θ.2 := by
  simp only [mem_ofPred_eq, relRisk_eq_some_iff]
  exact ⟨fun ⟨r, ⟨hne, hdiv⟩, hgt⟩ ↦ ⟨hne, hdiv ▸ hgt⟩,
    fun ⟨hne, hgt⟩ ↦ ⟨θ.1 / θ.2, ⟨hne, rfl⟩, hgt⟩⟩

/-- Strong calibration of marginalized relative-risk upper possibility and lower necessity on
$H_\phi = \{x : \mathrm{Option}\,\mathbb{R} \mid \exists r, x = \mathrm{some}\, r \wedge
\phi < r\}$; boundary points $\theta_1 = 0$ map to `none` and remain outside $H_\phi$. -/
theorem relRiskMarginalContour_gt_strong_calibration (y0_tot y1_tot : ℕ)
    (h0 : 0 < y0_tot) (h1 : 0 < y1_tot) (φ : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    let K : Set (Option ℝ) := {x : Option ℝ | ∃ r : ℝ, x = some r ∧ φ < r}
    (∀ θ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), θ.1.2 ≠ 0 → φ < θ.1.1 / θ.1.2 →
      (contingencyModel y0_tot y1_tot θ).real
        {Y : ℕ × ℕ | marginalUpperPossibility
          (contingencyContour y0_tot y1_tot h0 h1 Y) (fun ϑ ↦ relRisk ϑ.1) K ≤ α} ≤ α) ∧
    (∀ θ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), (θ.1.2 = 0 ∨ θ.1.1 / θ.1.2 ≤ φ) →
      (contingencyModel y0_tot y1_tot θ).real
        {Y : ℕ × ℕ | 1 - α ≤ marginalLowerPossibility
          (contingencyContour y0_tot y1_tot h0 h1 Y) (fun ϑ ↦ relRisk ϑ.1) K} ≤ α) := by
  intro K
  have hcal := contingencyMarginal_preimage_calibration y0_tot y1_tot h0 h1
    (fun ϑ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ relRisk ϑ.1) K hα
  refine ⟨fun θ hne hgt ↦ hcal.1 θ ((mem_preimage_relRisk_gt_iff φ θ.1).mpr ⟨hne, hgt⟩),
    fun θ hnot ↦ hcal.2 θ (by
      rw [mem_preimage_relRisk_gt_iff]
      rcases hnot with h0' | hle
      · exact fun ⟨hne, _⟩ ↦ hne h0'
      · exact fun ⟨_, hgt⟩ ↦ hle.not_gt hgt)⟩

/-- Placebo row total $y_{0\cdot} = 25$ in the clinical trial example. -/
def clinicalTableY0Tot : ℕ := 25

lemma clinicalTableY0Tot_def : clinicalTableY0Tot = 25 := by rfl

lemma clinicalTableY0Tot_pos : 0 < clinicalTableY0Tot := by
  rw [clinicalTableY0Tot_def]; norm_num

/-- Drug row total $y_{1\cdot} = 25$ in the clinical trial example. -/
def clinicalTableY1Tot : ℕ := 25

lemma clinicalTableY1Tot_def : clinicalTableY1Tot = 25 := by rfl

lemma clinicalTableY1Tot_pos : 0 < clinicalTableY1Tot := by
  rw [clinicalTableY1Tot_def]; norm_num

/-- Observed diseased counts $(y_{01}, y_{11}) = (14, 8)$ in the clinical trial example. -/
def clinicalTableData : ℕ × ℕ := (14, 8)

lemma clinicalTableData_def : clinicalTableData = (14, 8) := by rfl

/-- Concrete MLE $\hat{\theta}_y = (14 / 25, 8 / 25)$ for the clinical trial table. -/
theorem clinicalTableMLE_eq : contingencyMLE 25 14 25 8 = (14 / 25, 8 / 25) := by
  rw [contingencyMLE_def, binomMLE_def, binomMLE_def]; norm_num

/-- Concrete risk difference $\hat{\theta}_0 - \hat{\theta}_1 = 6 / 25$ for the clinical trial. -/
theorem clinicalTable_riskDiff : riskDiff (contingencyMLE 25 14 25 8) = 6 / 25 := by
  rw [clinicalTableMLE_eq, riskDiff_apply]; norm_num

/-- Concrete relative risk $\hat{\theta}_0 / \hat{\theta}_1 = 7 / 4$ for the clinical trial. -/
theorem clinicalTable_relRisk : relRisk (contingencyMLE 25 14 25 8) = some (7 / 4) := by
  rw [clinicalTableMLE_eq, relRisk_eq_some_of_snd_ne_zero (by norm_num)]; norm_num

/-- At the clinical trial MLE, relative risk $7 / 4$ strictly exceeds $6 / 5$ (20% higher risk). -/
theorem clinicalTable_relRisk_gt :
    ∃ r : ℝ, relRisk (contingencyMLE 25 14 25 8) = some r ∧ (6 / 5 : ℝ) < r :=
  ⟨7 / 4, clinicalTable_relRisk, by norm_num⟩

/-- Joint IM contour for the clinical trial table is an `IsPossibilityContour`. -/
theorem isPossibilityContour_clinicalJoint :
    IsPossibilityContour (contingencyContour clinicalTableY0Tot clinicalTableY1Tot
      clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData) :=
  isPossibilityContour_contingencyContour clinicalTableY0Tot clinicalTableY1Tot
    clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData

/-- Marginal risk-difference contour for the clinical trial is an `IsPossibilityContour`. -/
theorem isPossibilityContour_clinicalRiskDiff :
    IsPossibilityContour (marginalLikelihoodContour (contingencyContour clinicalTableY0Tot
      clinicalTableY1Tot clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData)
      (fun θ ↦ riskDiff θ.1)) :=
  isPossibilityContour_riskDiffMarginalContour clinicalTableY0Tot clinicalTableY1Tot
    clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData

/-- Marginal relative-risk contour for the clinical trial is an `IsPossibilityContour`. -/
theorem isPossibilityContour_clinicalRelRisk :
    IsPossibilityContour (marginalLikelihoodContour (contingencyContour clinicalTableY0Tot
      clinicalTableY1Tot clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData)
      (fun θ ↦ relRisk θ.1)) :=
  isPossibilityContour_relRiskMarginalContour clinicalTableY0Tot clinicalTableY1Tot
    clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData

private lemma choose_25_7 : Nat.choose 25 7 = 480700 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_25_8 : Nat.choose 25 8 = 1081575 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_25_9 : Nat.choose 25 9 = 2042975 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_25_10 : Nat.choose 25 10 = 3268760 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_25_11 : Nat.choose 25 11 = 4457400 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_25_12 : Nat.choose 25 12 = 5200300 := by
  rw [choose_eq_desc_div]; norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
private lemma choose_25_13 : Nat.choose 25 13 = 5200300 := by
  rw [← Nat.choose_symm (by decide : 13 ≤ 25)]; exact choose_25_12
private lemma choose_25_14 : Nat.choose 25 14 = 4457400 := by
  rw [← Nat.choose_symm (by decide : 14 ≤ 25)]; exact choose_25_11
private lemma choose_25_15 : Nat.choose 25 15 = 3268760 := by
  rw [← Nat.choose_symm (by decide : 15 ≤ 25)]; exact choose_25_10

private def clinicalMidPairs : List (ℕ × ℕ) :=
  [(8, 8), (14, 8), (8, 14), (9, 7), (7, 9), (15, 9), (9, 15),
   (13, 7), (7, 13), (15, 13), (13, 15)]

private def clinicalMidRatioNat (y : ℕ) : ℕ × ℕ :=
  (11 ^ y * 14 ^ (25 - y), y ^ y * (25 - y) ^ (25 - y))

private lemma clinicalMidPair_term (a b : ℕ) (ha : a ≤ 25) (hb : b ≤ 25) :
    ((Nat.choose 25 a : ℝ) * (11 / 25 : ℝ) ^ a * (14 / 25 : ℝ) ^ (25 - a)) *
      ((Nat.choose 25 b : ℝ) * (11 / 25 : ℝ) ^ b * (14 / 25 : ℝ) ^ (25 - b)) =
    ((Nat.choose 25 a * Nat.choose 25 b * 11 ^ (a + b) * 14 ^ (50 - (a + b)) : ℕ) : ℝ) /
      (25 : ℝ) ^ 50 := by
  rw [div_pow, div_pow, div_pow, div_pow]
  have h25 : (25 : ℝ) ^ a * (25 : ℝ) ^ (25 - a) * ((25 : ℝ) ^ b * (25 : ℝ) ^ (25 - b)) =
      (25 : ℝ) ^ 50 := by
    rw [← pow_add, ← pow_add, show a + (25 - a) = 25 by omega,
      show b + (25 - b) = 25 by omega, ← pow_add]
  have h11 : (11 : ℝ) ^ a * (11 : ℝ) ^ b = (11 : ℝ) ^ (a + b) := by rw [← pow_add]
  have h14 : (14 : ℝ) ^ (25 - a) * (14 : ℝ) ^ (25 - b) = (14 : ℝ) ^ (50 - (a + b)) := by
    rw [← pow_add, show (25 - a) + (25 - b) = 50 - (a + b) by omega]
  push_cast
  calc ((Nat.choose 25 a : ℝ) * ((11 : ℝ) ^ a / (25 : ℝ) ^ a) *
          ((14 : ℝ) ^ (25 - a) / (25 : ℝ) ^ (25 - a))) *
        ((Nat.choose 25 b : ℝ) * ((11 : ℝ) ^ b / (25 : ℝ) ^ b) *
          ((14 : ℝ) ^ (25 - b) / (25 : ℝ) ^ (25 - b)))
      = (Nat.choose 25 a : ℝ) * (Nat.choose 25 b : ℝ) *
          ((11 : ℝ) ^ a * (11 : ℝ) ^ b) * ((14 : ℝ) ^ (25 - a) * (14 : ℝ) ^ (25 - b)) /
          ((25 : ℝ) ^ a * (25 : ℝ) ^ (25 - a) * ((25 : ℝ) ^ b * (25 : ℝ) ^ (25 - b))) := by ring
    _ = ((Nat.choose 25 a : ℝ) * (Nat.choose 25 b : ℝ) * (11 : ℝ) ^ (a + b) *
          (14 : ℝ) ^ (50 - (a + b))) / (25 : ℝ) ^ 50 := by rw [h11, h14, h25]

private lemma contingencySampleRelLik_25_mid_eq (h0 : 0 < 25) (h1 : 0 < 25)
    {y : ℕ × ℕ} (hy1 : y.1 ≤ 25) (hy2 : y.2 ≤ 25) :
    let θ_mid : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := ⟨(11 / 25, 11 / 25), by norm_num⟩
    relativeLikelihood (contingencySampleLikelihood 25 25)
        (contingencySampleMLE 25 25 h0 h1) y θ_mid =
      (((clinicalMidRatioNat y.1).1 * (clinicalMidRatioNat y.2).1 : ℕ) : ℝ) /
        (((clinicalMidRatioNat y.1).2 * (clinicalMidRatioNat y.2).2 : ℕ) : ℝ) := by
  intro θ_mid
  have hmin1 : min y.1 25 = y.1 := Nat.min_eq_left hy1
  have hmin2 : min y.2 25 = y.2 := Nat.min_eq_left hy2
  have hnum : contingencySampleLikelihood 25 25 y θ_mid =
      ((11 ^ y.1 * 14 ^ (25 - y.1) : ℕ) : ℝ) * ((11 ^ y.2 * 14 ^ (25 - y.2) : ℕ) : ℝ) /
        (25 : ℝ) ^ 50 := by
    rw [contingencySampleLikelihood_def]; dsimp only
    rw [hmin1, hmin2, contingencyLikelihood_def]; dsimp only
    simp only [binomLikelihood_apply, θ_mid]
    rw [show (1 : ℝ) - 11 / 25 = 14 / 25 by norm_num, div_pow, div_pow, div_pow, div_pow]
    have h25 : (25 : ℝ) ^ y.1 * (25 : ℝ) ^ (25 - y.1) *
        ((25 : ℝ) ^ y.2 * (25 : ℝ) ^ (25 - y.2)) = (25 : ℝ) ^ 50 := by
      rw [← pow_add, ← pow_add, show y.1 + (25 - y.1) = 25 by omega,
        show y.2 + (25 - y.2) = 25 by omega, ← pow_add]
    push_cast; rw [← h25]; ring
  have hden : contingencySampleLikelihood 25 25 y (contingencySampleMLE 25 25 h0 h1 y) =
      (((clinicalMidRatioNat y.1).2 * (clinicalMidRatioNat y.2).2 : ℕ) : ℝ) / (25 : ℝ) ^ 50 := by
    rw [contingencySampleLikelihood_def]; dsimp only
    rw [hmin1, hmin2, contingencyLikelihood_def]; dsimp only
    rw [contingencySampleMLE_coe, contingencyMLE_def, binomMLE_def, binomMLE_def, hmin1, hmin2]
    dsimp only
    rw [binomLikelihood_apply, binomLikelihood_apply]
    simp only [Nat.cast_ofNat]
    rw [show 1 - (y.1 : ℝ) / 25 = ((25 - y.1 : ℕ) : ℝ) / 25 by
        rw [Nat.cast_sub hy1]; push_cast; ring,
      show 1 - (y.2 : ℝ) / 25 = ((25 - y.2 : ℕ) : ℝ) / 25 by
        rw [Nat.cast_sub hy2]; push_cast; ring,
      div_pow, div_pow, div_pow, div_pow]
    have h25 : (25 : ℝ) ^ y.1 * (25 : ℝ) ^ (25 - y.1) *
        ((25 : ℝ) ^ y.2 * (25 : ℝ) ^ (25 - y.2)) = (25 : ℝ) ^ 50 := by
      rw [← pow_add, ← pow_add, show y.1 + (25 - y.1) = 25 by omega,
        show y.2 + (25 - y.2) = 25 by omega, ← pow_add]
    simp only [clinicalMidRatioNat]
    push_cast; rw [← h25]; ring
  rw [relativeLikelihood_def, hnum, hden]
  have hnz : (25 : ℝ) ^ 50 ≠ 0 := by norm_num
  simp only [clinicalMidRatioNat]
  push_cast
  rw [div_div_div_cancel_right₀ hnz]

/-- **Section 5.4 / `Table 1` vs `Fig. 5` (`extended3.tex:795–796`)**: for the printed Table 1
counts `(14, 8)`, evaluating the joint contour at `(11/25, 11/25)` already gives strictly more
than `0.05` (exact value `≈ 0.2269`), whereas `Fig. 5` plots counts `(15, 6)`. -/
theorem clinicalTable_contour_eq_midpoint_gt_005 :
    1 / 20 < contingencyContour clinicalTableY0Tot clinicalTableY1Tot
      clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData
      ⟨(11 / 25, 11 / 25), by norm_num⟩ := by
  let θ_mid : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := ⟨(11 / 25, 11 / 25), by norm_num⟩
  have hcontour_eq :
      contingencyContour clinicalTableY0Tot clinicalTableY1Tot
        clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData θ_mid =
      contingencyContour 25 25 (by decide) (by decide) (14, 8) θ_mid := rfl
  rw [hcontour_eq]
  have hdec : ∀ p ∈ clinicalMidPairs,
      p.1 ≤ 25 ∧ p.2 ≤ 25 ∧
      (clinicalMidRatioNat p.1).1 * (clinicalMidRatioNat p.2).1 *
        ((clinicalMidRatioNat 14).2 * (clinicalMidRatioNat 8).2) ≤
      (clinicalMidRatioNat 14).1 * (clinicalMidRatioNat 8).1 *
        ((clinicalMidRatioNat p.1).2 * (clinicalMidRatioNat p.2).2) := by
    decide
  have hsub : (clinicalMidPairs.toFinset : Set (ℕ × ℕ)) ⊆
      {Y : ℕ × ℕ | relativeLikelihood (contingencySampleLikelihood 25 25)
        (contingencySampleMLE 25 25 (by decide) (by decide)) Y θ_mid ≤
        relativeLikelihood (contingencySampleLikelihood 25 25)
          (contingencySampleMLE 25 25 (by decide) (by decide))
          (14, 8) θ_mid} := by
    intro p hp
    have hpL : p ∈ clinicalMidPairs := List.mem_toFinset.mp hp
    obtain ⟨hp1, hp2, hnat⟩ := hdec p hpL
    rw [mem_ofPred_eq, contingencySampleRelLik_25_mid_eq (by decide) (by decide) hp1 hp2,
      contingencySampleRelLik_25_mid_eq (by decide) (by decide) (by decide) (by decide)]
    have hpos_of : ∀ k ≤ 25, 0 < (clinicalMidRatioNat k).2 := by
      intro k hk; simp only [clinicalMidRatioNat]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · norm_num
      · rcases hk.lt_or_eq with hlt | rfl
        · exact mul_pos (pow_pos hk0 _) (pow_pos (Nat.sub_pos_of_lt hlt) _)
        · norm_num
    have hd1 : (0 : ℝ) < (((clinicalMidRatioNat p.1).2 * (clinicalMidRatioNat p.2).2 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (mul_pos (hpos_of p.1 hp1) (hpos_of p.2 hp2))
    have hd2 : (0 : ℝ) < (((clinicalMidRatioNat 14).2 * (clinicalMidRatioNat 8).2 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (mul_pos (hpos_of 14 (by decide)) (hpos_of 8 (by decide)))
    dsimp only at hd1 hd2 ⊢
    rw [div_le_div_iff₀ hd1 hd2]
    exact_mod_cast hnat
  have hmono : (contingencyModel 25 25 θ_mid).real (clinicalMidPairs.toFinset : Set (ℕ × ℕ)) ≤
      contingencyContour 25 25 (by decide) (by decide) (14, 8) θ_mid := by
    rw [contingencyContour_def, likelihoodContour_def]
    exact measureReal_mono hsub
  have hbi : (clinicalMidPairs.toFinset : Set (ℕ × ℕ)) =
      ⋃ p ∈ clinicalMidPairs.toFinset, ({p} : Set (ℕ × ℕ)) := by ext p; simp
  have hsum_eq : (contingencyModel 25 25 θ_mid).real (clinicalMidPairs.toFinset : Set (ℕ × ℕ)) =
      ∑ p ∈ clinicalMidPairs.toFinset,
        ((Nat.choose 25 p.1 : ℝ) * (11 / 25) ^ p.1 * (14 / 25) ^ (25 - p.1)) *
          ((Nat.choose 25 p.2 : ℝ) * (11 / 25) ^ p.2 * (14 / 25) ^ (25 - p.2)) := by
    rw [hbi, measureReal_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_singleton.mpr hne)
      (fun p _ ↦ measurableSet_singleton p)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsing : ({p} : Set (ℕ × ℕ)) = ({p.1} : Set ℕ) ×ˢ ({p.2} : Set ℕ) := by
      ext q; simp [Prod.ext_iff]
    rw [measureReal_def, hsing, contingencyModel_def]; dsimp only
    rw [Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      ProbabilityTheory.binomial_real_singleton, ProbabilityTheory.binomial_real_singleton]
    norm_num [θ_mid]
  have hgt : (1 / 20 : ℝ) <
      ∑ p ∈ clinicalMidPairs.toFinset,
        ((Nat.choose 25 p.1 : ℝ) * (11 / 25) ^ p.1 * (14 / 25) ^ (25 - p.1)) *
          ((Nat.choose 25 p.2 : ℝ) * (11 / 25) ^ p.2 * (14 / 25) ^ (25 - p.2)) := by
    rw [List.sum_toFinset _ (by decide : clinicalMidPairs.Nodup)]
    simp only [clinicalMidPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    rw [clinicalMidPair_term 8 8 (by decide) (by decide),
      clinicalMidPair_term 14 8 (by decide) (by decide),
      clinicalMidPair_term 8 14 (by decide) (by decide),
      clinicalMidPair_term 9 7 (by decide) (by decide),
      clinicalMidPair_term 7 9 (by decide) (by decide),
      clinicalMidPair_term 15 9 (by decide) (by decide),
      clinicalMidPair_term 9 15 (by decide) (by decide),
      clinicalMidPair_term 13 7 (by decide) (by decide),
      clinicalMidPair_term 7 13 (by decide) (by decide),
      clinicalMidPair_term 15 13 (by decide) (by decide),
      clinicalMidPair_term 13 15 (by decide) (by decide),
      choose_25_7, choose_25_8, choose_25_9, choose_25_13, choose_25_14, choose_25_15]
    norm_num
  exact hgt.trans_le (hsum_eq ▸ hmono)

/-- For printed Table 1 `(14, 8)`, the marginal upper possibility of `Φ = Θ₀ - Θ₁ ≤ 0` exceeds
`0.05` (contrasting the `Fig. 5` `(15, 6)` plot discussion in `extended3.tex:795`). -/
theorem clinicalTable_riskDiff_null_gt_005 :
    1 / 20 < marginalUpperPossibility (contingencyContour clinicalTableY0Tot clinicalTableY1Tot
      clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData)
      (fun θ ↦ riskDiff θ.1) {φ : ℝ | φ ≤ 0} := by
  have hbd := isBoundedContour_of_isPossibilityContour isPossibilityContour_clinicalRiskDiff
  have hzero : (0 : ℝ) ∈ {φ : ℝ | φ ≤ 0} := by simp
  have hmem : (⟨(11 / 25, 11 / 25), by norm_num⟩ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∈
      (fun θ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ riskDiff θ.1) ⁻¹' {0} := by
    simp [riskDiff_apply]
  have hbd_joint := isBoundedContour_of_isPossibilityContour isPossibilityContour_clinicalJoint
  have hle1 : contingencyContour clinicalTableY0Tot clinicalTableY1Tot
      clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData
      ⟨(11 / 25, 11 / 25), by norm_num⟩ ≤
      marginalLikelihoodContour (contingencyContour clinicalTableY0Tot clinicalTableY1Tot
        clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData)
        (fun θ ↦ riskDiff θ.1) 0 := by
    rw [marginalLikelihoodContour_apply, marginalContour_apply]
    exact hbd_joint.le_possibilityMeasure hmem
  have hle2 : marginalLikelihoodContour (contingencyContour clinicalTableY0Tot clinicalTableY1Tot
        clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData)
        (fun θ ↦ riskDiff θ.1) 0 ≤
      marginalUpperPossibility (contingencyContour clinicalTableY0Tot clinicalTableY1Tot
        clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData)
        (fun θ ↦ riskDiff θ.1) {φ : ℝ | φ ≤ 0} := by
    rw [marginalUpperPossibility_def]
    exact hbd.le_possibilityMeasure hzero
  exact clinicalTable_contour_eq_midpoint_gt_005.trans_le (hle1.trans hle2)

/-- For printed Table 1 `(14, 8)`, `some 1` lies inside the 95% marginal IM confidence interval
`{φ | 0.05 < π_y^g(φ)}` for relative risk (contrasting `extended3.tex:796` / `Fig. 5`). -/
theorem clinicalTable_relRisk_one_in_95CI :
    1 / 20 < marginalLikelihoodContour (contingencyContour clinicalTableY0Tot clinicalTableY1Tot
      clinicalTableY0Tot_pos clinicalTableY1Tot_pos clinicalTableData)
      (fun θ ↦ relRisk θ.1) (some 1) := by
  have hbd_joint := isBoundedContour_of_isPossibilityContour isPossibilityContour_clinicalJoint
  have hmem : (⟨(11 / 25, 11 / 25), by norm_num⟩ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∈
      (fun θ : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ relRisk θ.1) ⁻¹' {some 1} := by
    simp only [mem_preimage, mem_singleton_iff]
    rw [relRisk_eq_some_of_snd_ne_zero (by norm_num)]
    norm_num
  rw [marginalLikelihoodContour_apply, marginalContour_apply]
  exact clinicalTable_contour_eq_midpoint_gt_005.trans_le (hbd_joint.le_possibilityMeasure hmem)

end ContingencyTableIllustration

end Papers.arxiv_2304_05740
