module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital Saha and Suchandan Kayal,
"Copula-based extropy measures, properties and dependence in bivariate distributions",
arXiv:2311.08061 (v1), https://arxiv.org/abs/2311.08061.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2311.08061/README.md.
-/

public import Papers.arxiv_2311_08061.ExtropyDefs

/-!
# Empirical Copula Resubstitution Estimators and Bivariate Ejection-Fraction Dataset

This module formalizes Section 6 ("An application", lines 1178-1240) of Saha and Kayal
(`arXiv:2311.08061v1`), establishing monotonicity, `[0, 1 / 4]` bounds, and empirical positive
quadrant dependence (`PQD`) lower bounds for the resubstitution estimators `resubCumExtropy` and
`resubSurvExtropy`, together with exact rational evaluations on the 20-patient pre- and
post-operative ejection-fraction dataset of Kumar (2007).

## Main declarations

* `Papers.«arxiv-2311.08061».empiricalCopulaGrid_mono`,
  `Papers.«arxiv-2311.08061».empiricalSurvCopulaGrid_anti`: coordinate monotonicity of the
  empirical copula grid and antitonicity of the empirical survival copula grid.
* `Papers.«arxiv-2311.08061».resubCumExtropy_le_one_fourth`,
  `Papers.«arxiv-2311.08061».resubSurvExtropy_le_one_fourth`,
  `Papers.«arxiv-2311.08061».printedResubCumExtropy_le`,
  `Papers.«arxiv-2311.08061».printedResubSurvExtropy_le`: universal upper bounds for the canonical
  `1 / (4 n^2)` and printed `1 / (670 n^2)` resubstitution estimators.
* `Papers.«arxiv-2311.08061».resubCumExtropy_ge_of_pqd`: discrete `PQD` lower bound for
  `resubCumExtropy`.
* `Papers.«arxiv-2311.08061».kumar2007Sample`,
  `Papers.«arxiv-2311.08061».kumar2007Sample_pqd`,
  `Papers.«arxiv-2311.08061».resubCumExtropy_kumar2007Sample`,
  `Papers.«arxiv-2311.08061».resubSurvExtropy_kumar2007Sample`,
  `Papers.«arxiv-2311.08061».resubCumExtropy_kumar2007Sample_ge_prod`,
  `Papers.«arxiv-2311.08061».kumar2007Sample_max_of_perm`,
  `Papers.«arxiv-2311.08061».kumar2007Sample_prop5_bounds`,
  `Papers.«arxiv-2311.08061».printedResubCumExtropy_kumar2007Sample`,
  `Papers.«arxiv-2311.08061».printedResubSurvExtropy_kumar2007Sample`: exact rational evaluations,
  empirical `PQD` verification, permutation-maximality, and Proposition 5.1/5.7/5.8 consistency on
  the 20-observation bivariate ejection-fraction dataset.

## Source correspondence

* `\label{eq6.1}`, `\label{eq6.2}`, `\label{def6.1}`, and the Kumar (2007) application in
  Section 6 of `paper-ss-modified.tex`:
  `empiricalCopulaGrid_mono`, `empiricalSurvCopulaGrid_anti`, `resubCumExtropy_le_one_fourth`,
  `resubSurvExtropy_le_one_fourth`, `resubCumExtropy_ge_of_pqd`, `kumar2007Sample`,
  `kumar2007Sample_pqd`, `resubCumExtropy_kumar2007Sample`, `resubSurvExtropy_kumar2007Sample`,
  `kumar2007Sample_max_of_perm`, `kumar2007Sample_prop5_bounds`.

-/

public section

noncomputable section

namespace Papers.arxiv_2311_08061

open Finset

/-! ### 1. Monotonicity and Universal Bounds for Resubstitution Estimators -/

/-- Coordinatewise monotonicity of `empiricalCopulaGrid sample`. -/
theorem empiricalCopulaGrid_mono {n : ℕ} (sample : Fin n → ℝ × ℝ) {i₁ i₂ j₁ j₂ : Fin n}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    empiricalCopulaGrid sample i₁ j₁ ≤ empiricalCopulaGrid sample i₂ j₂ := by
  rw [empiricalCopulaGrid_def, empiricalCopulaGrid_def]
  gcongr with r _
  · exact monotone_sampleOrderStatFst sample hi
  · exact monotone_sampleOrderStatSnd sample hj

/-- Coordinatewise antitonicity of `empiricalSurvCopulaGrid sample`. -/
theorem empiricalSurvCopulaGrid_anti {n : ℕ} (sample : Fin n → ℝ × ℝ) {i₁ i₂ j₁ j₂ : Fin n}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    empiricalSurvCopulaGrid sample i₂ j₂ ≤ empiricalSurvCopulaGrid sample i₁ j₁ := by
  rw [empiricalSurvCopulaGrid_def, empiricalSurvCopulaGrid_def]
  gcongr with r _
  · exact monotone_sampleOrderStatFst sample hi
  · exact monotone_sampleOrderStatSnd sample hj

/-- Universal upper bound `resubCumExtropy sample ≤ 1 / 4`. -/
theorem resubCumExtropy_le_one_fourth {n : ℕ} (sample : Fin n → ℝ × ℝ) :
    resubCumExtropy sample ≤ 1 / 4 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [resubCumExtropy_def]
  · have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [resubCumExtropy_def]
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n, (empiricalCopulaGrid sample i j) ^ 2) ≤ (n : ℝ) ^ 2 := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, (empiricalCopulaGrid sample i j) ^ 2)
            ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              nlinarith [empiricalCopulaGrid_nonneg sample i j,
                empiricalCopulaGrid_le_one sample i j]
        _ = (n : ℝ) ^ 2 := by simp [sq]
    calc
      (1 / (4 * (n : ℝ) ^ 2)) *
          ∑ i : Fin n, ∑ j : Fin n, (empiricalCopulaGrid sample i j) ^ 2
          ≤ (1 / (4 * (n : ℝ) ^ 2)) * (n : ℝ) ^ 2 := by gcongr
      _ = 1 / 4 := by field_simp

/-- Universal upper bound `resubSurvExtropy sample ≤ 1 / 4`. -/
theorem resubSurvExtropy_le_one_fourth {n : ℕ} (sample : Fin n → ℝ × ℝ) :
    resubSurvExtropy sample ≤ 1 / 4 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [resubSurvExtropy_def]
  · have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [resubSurvExtropy_def]
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n, (empiricalSurvCopulaGrid sample i j) ^ 2) ≤ (n : ℝ) ^ 2 := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, (empiricalSurvCopulaGrid sample i j) ^ 2)
            ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              nlinarith [empiricalSurvCopulaGrid_nonneg sample i j,
                empiricalSurvCopulaGrid_le_one sample i j]
        _ = (n : ℝ) ^ 2 := by simp [sq]
    calc
      (1 / (4 * (n : ℝ) ^ 2)) *
          ∑ i : Fin n, ∑ j : Fin n, (empiricalSurvCopulaGrid sample i j) ^ 2
          ≤ (1 / (4 * (n : ℝ) ^ 2)) * (n : ℝ) ^ 2 := by gcongr
      _ = 1 / 4 := by field_simp

/-- Universal upper bound `printedResubCumExtropy sample ≤ 1 / 670`. -/
theorem printedResubCumExtropy_le {n : ℕ} (sample : Fin n → ℝ × ℝ) :
    printedResubCumExtropy sample ≤ 1 / 670 := by
  rw [printedResubCumExtropy_eq_mul]
  linarith [resubCumExtropy_le_one_fourth sample]

/-- Universal upper bound `printedResubSurvExtropy sample ≤ 1 / 670`. -/
theorem printedResubSurvExtropy_le {n : ℕ} (sample : Fin n → ℝ × ℝ) :
    printedResubSurvExtropy sample ≤ 1 / 670 := by
  rw [printedResubSurvExtropy_eq_mul]
  linarith [resubSurvExtropy_le_one_fourth sample]

/-- **Empirical `PQD` lower bound**: if `empiricalCopulaGrid sample i j` dominates the product
grid `((i + 1) / n) * ((j + 1) / n)` at every grid node `(i, j)`, then `resubCumExtropy sample`
is bounded below by the Riemann-sum product-copula value. -/
theorem resubCumExtropy_ge_of_pqd {n : ℕ} (sample : Fin n → ℝ × ℝ)
    (hpqd : ∀ i j : Fin n,
      (((i : ℝ) + 1) / (n : ℝ)) * (((j : ℝ) + 1) / (n : ℝ)) ≤
        empiricalCopulaGrid sample i j) :
    (1 / (4 * (n : ℝ) ^ 2)) *
        (∑ i : Fin n, (((i : ℝ) + 1) / (n : ℝ)) ^ 2) ^ 2 ≤
      resubCumExtropy sample := by
  rw [resubCumExtropy_def]
  have hprod :
      (∑ i : Fin n, (((i : ℝ) + 1) / (n : ℝ)) ^ 2) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          ((((i : ℝ) + 1) / (n : ℝ)) * (((j : ℝ) + 1) / (n : ℝ))) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hprod]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    (by positivity)
  have hnn : 0 ≤ (((i : ℝ) + 1) / (n : ℝ)) * (((j : ℝ) + 1) / (n : ℝ)) := by positivity
  nlinarith [hpqd i j]

/-! ### 2. Bivariate Pre- and Post-Operative Ejection-Fraction Dataset (Kumar 2007) -/

/-- The 20-patient pre-operative (`X`) and post-operative (`Y`) ejection-fraction dataset from
Kumar (2007) analyzed in Section 6 of `arXiv:2311.08061v1`. -/
def kumar2007Sample : Fin 20 → ℝ × ℝ :=
  ![(29 / 100, 17 / 100), (36 / 100, 24 / 100), (39 / 100, 26 / 100), (41 / 100, 26 / 100),
    (50 / 100, 27 / 100), (53 / 100, 29 / 100), (54 / 100, 30 / 100), (55 / 100, 32 / 100),
    (56 / 100, 33 / 100), (56 / 100, 33 / 100), (56 / 100, 34 / 100), (58 / 100, 38 / 100),
    (60 / 100, 47 / 100), (60 / 100, 47 / 100), (62 / 100, 50 / 100), (64 / 100, 56 / 100),
    (64 / 100, 58 / 100), (67 / 100, 59 / 100), (80 / 100, 62 / 100), (87 / 100, 63 / 100)]

private lemma monotone_tuple_eq_self {n : ℕ} {f : Fin n → ℝ} (hf : Monotone f) (i : Fin n) :
    f (Tuple.sort f i) = f i := by
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hf, Equiv.refl_apply]

private lemma monotone_kumar2007_fst : Monotone (fun r : Fin 20 ↦ (kumar2007Sample r).1) := by
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  fin_cases i <;> simp [kumar2007Sample] <;> norm_num

private lemma monotone_kumar2007_snd : Monotone (fun r : Fin 20 ↦ (kumar2007Sample r).2) := by
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  fin_cases i <;> simp [kumar2007Sample] <;> norm_num

private lemma sampleOrderStatFst_kumar2007 (i : Fin 20) :
    sampleOrderStatFst kumar2007Sample i = (kumar2007Sample i).1 := by
  rw [sampleOrderStatFst_def]
  exact monotone_tuple_eq_self monotone_kumar2007_fst i

private lemma sampleOrderStatSnd_kumar2007 (j : Fin 20) :
    sampleOrderStatSnd kumar2007Sample j = (kumar2007Sample j).2 := by
  rw [sampleOrderStatSnd_def]
  exact monotone_tuple_eq_self monotone_kumar2007_snd j

private def kumarFstQ : Fin 20 → ℚ :=
  ![29 / 100, 36 / 100, 39 / 100, 41 / 100, 50 / 100, 53 / 100, 54 / 100, 55 / 100, 56 / 100,
    56 / 100, 56 / 100, 58 / 100, 60 / 100, 60 / 100, 62 / 100, 64 / 100, 64 / 100, 67 / 100,
    80 / 100, 87 / 100]

private def kumarSndQ : Fin 20 → ℚ :=
  ![17 / 100, 24 / 100, 26 / 100, 26 / 100, 27 / 100, 29 / 100, 30 / 100, 32 / 100, 33 / 100,
    33 / 100, 34 / 100, 38 / 100, 47 / 100, 47 / 100, 50 / 100, 56 / 100, 58 / 100, 59 / 100,
    62 / 100, 63 / 100]

private lemma kumar2007Sample_fst_eq (r : Fin 20) :
    (kumar2007Sample r).1 = (kumarFstQ r : ℝ) := by
  fin_cases r <;> simp [kumar2007Sample, kumarFstQ]

private lemma kumar2007Sample_snd_eq (r : Fin 20) :
    (kumar2007Sample r).2 = (kumarSndQ r : ℝ) := by
  fin_cases r <;> simp [kumar2007Sample, kumarSndQ]

private lemma filter_congr_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    @Finset.filter α p d₁ s = @Finset.filter α p d₂ s := by
  rw [Subsingleton.elim d₁ d₂]

private lemma empiricalCopulaGrid_kumar2007_eq (i j : Fin 20) :
    empiricalCopulaGrid kumar2007Sample i j =
      ((((Finset.univ.filter fun r : Fin 20 ↦
          kumarFstQ r ≤ kumarFstQ i ∧ kumarSndQ r ≤ kumarSndQ j).card : ℚ) / 20 : ℚ) : ℝ) := by
  rw [empiricalCopulaGrid_def, sampleOrderStatFst_kumar2007, sampleOrderStatSnd_kumar2007]
  simp only [kumar2007Sample_fst_eq, kumar2007Sample_snd_eq, Rat.cast_le, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat]
  rw [filter_congr_dec Finset.univ
    (fun r : Fin 20 ↦ kumarFstQ r ≤ kumarFstQ i ∧ kumarSndQ r ≤ kumarSndQ j) _ inferInstance]
  norm_num

private lemma empiricalSurvCopulaGrid_kumar2007_eq (i j : Fin 20) :
    empiricalSurvCopulaGrid kumar2007Sample i j =
      ((((Finset.univ.filter fun r : Fin 20 ↦
          kumarFstQ i < kumarFstQ r ∧ kumarSndQ j < kumarSndQ r).card : ℚ) / 20 : ℚ) : ℝ) := by
  rw [empiricalSurvCopulaGrid_def, sampleOrderStatFst_kumar2007, sampleOrderStatSnd_kumar2007]
  simp only [kumar2007Sample_fst_eq, kumar2007Sample_snd_eq, Rat.cast_lt, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat]
  rw [filter_congr_dec Finset.univ
    (fun r : Fin 20 ↦ kumarFstQ i < kumarFstQ r ∧ kumarSndQ j < kumarSndQ r) _ inferInstance]
  norm_num

private def kumarFstN : List ℕ :=
  [29, 36, 39, 41, 50, 53, 54, 55, 56, 56, 56, 58, 60, 60, 62, 64, 64, 67, 80, 87]

private def kumarSndN : List ℕ :=
  [17, 24, 26, 26, 27, 29, 30, 32, 33, 33, 34, 38, 47, 47, 50, 56, 58, 59, 62, 63]

private lemma kumarFstQ_eq_nat_div (r : Fin 20) :
    kumarFstQ r = ((kumarFstN.getD r.1 0 : ℚ) / 100) := by
  fin_cases r <;> norm_num [kumarFstQ, kumarFstN]

private lemma kumarSndQ_eq_nat_div (r : Fin 20) :
    kumarSndQ r = ((kumarSndN.getD r.1 0 : ℚ) / 100) := by
  fin_cases r <;> norm_num [kumarSndQ, kumarSndN]

private lemma kumarFstQ_le_iff (r i : Fin 20) :
    kumarFstQ r ≤ kumarFstQ i ↔ kumarFstN.getD r.1 0 ≤ kumarFstN.getD i.1 0 := by
  rw [kumarFstQ_eq_nat_div, kumarFstQ_eq_nat_div, div_le_div_iff_of_pos_right (by norm_num)]
  exact Nat.cast_le

private lemma kumarSndQ_le_iff (r j : Fin 20) :
    kumarSndQ r ≤ kumarSndQ j ↔ kumarSndN.getD r.1 0 ≤ kumarSndN.getD j.1 0 := by
  rw [kumarSndQ_eq_nat_div, kumarSndQ_eq_nat_div, div_le_div_iff_of_pos_right (by norm_num)]
  exact Nat.cast_le

private lemma kumarFstQ_lt_iff (i r : Fin 20) :
    kumarFstQ i < kumarFstQ r ↔ kumarFstN.getD i.1 0 < kumarFstN.getD r.1 0 := by
  rw [kumarFstQ_eq_nat_div, kumarFstQ_eq_nat_div, div_lt_div_iff_of_pos_right (by norm_num)]
  exact Nat.cast_lt

private lemma kumarSndQ_lt_iff (j r : Fin 20) :
    kumarSndQ j < kumarSndQ r ↔ kumarSndN.getD j.1 0 < kumarSndN.getD r.1 0 := by
  rw [kumarSndQ_eq_nat_div, kumarSndQ_eq_nat_div, div_lt_div_iff_of_pos_right (by norm_num)]
  exact Nat.cast_lt

private lemma fin20_card_filter_eq (p : Fin 20 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ((List.finRange 20).filter fun r ↦ decide (p r)).length := by
  rw [Finset.card_filter, Fin.sum_univ_def, List.sum_map_ite]
  simp

private lemma fin20_double_sum_card_sq (p : Fin 20 → Fin 20 → Fin 20 → Prop)
    [∀ i j, DecidablePred (p i j)] :
    (∑ i : Fin 20, ∑ j : Fin 20, (Finset.univ.filter (p i j)).card ^ 2) =
      ((List.finRange 20).map fun i ↦
        ((List.finRange 20).map fun j ↦
          ((List.finRange 20).filter fun r ↦ decide (p i j r)).length ^ 2).sum).sum := by
  simp_rw [fin20_card_filter_eq, Fin.sum_univ_def]

/-- Exact evaluation of `resubCumExtropy kumar2007Sample` (`= 30983 / 640000 ≈ 0.0484109375`). -/
theorem resubCumExtropy_kumar2007Sample :
    resubCumExtropy kumar2007Sample = 30983 / 640000 := by
  rw [resubCumExtropy_def]
  simp_rw [empiricalCopulaGrid_kumar2007_eq]
  push_cast
  simp_rw [div_pow, ← Finset.sum_div]
  have hnat :
      (∑ i : Fin 20, ∑ j : Fin 20,
        (Finset.univ.filter fun r : Fin 20 ↦
          kumarFstQ r ≤ kumarFstQ i ∧ kumarSndQ r ≤ kumarSndQ j).card ^ 2) = 30983 := by
    simp_rw [kumarFstQ_le_iff, kumarSndQ_le_iff]
    rw [fin20_double_sum_card_sq]
    decide
  have hreal :
      (∑ i : Fin 20, ∑ j : Fin 20,
        ((Finset.univ.filter fun r : Fin 20 ↦
          kumarFstQ r ≤ kumarFstQ i ∧ kumarSndQ r ≤ kumarSndQ j).card : ℝ) ^ 2) = 30983 := by
    exact_mod_cast hnat
  rw [hreal]
  norm_num

/-- Exact evaluation of `resubSurvExtropy kumar2007Sample` (`= 22857 / 640000 ≈ 0.0357140625`). -/
theorem resubSurvExtropy_kumar2007Sample :
    resubSurvExtropy kumar2007Sample = 22857 / 640000 := by
  rw [resubSurvExtropy_def]
  simp_rw [empiricalSurvCopulaGrid_kumar2007_eq]
  push_cast
  simp_rw [div_pow, ← Finset.sum_div]
  have hnat :
      (∑ i : Fin 20, ∑ j : Fin 20,
        (Finset.univ.filter fun r : Fin 20 ↦
          kumarFstQ i < kumarFstQ r ∧ kumarSndQ j < kumarSndQ r).card ^ 2) = 22857 := by
    simp_rw [kumarFstQ_lt_iff, kumarSndQ_lt_iff]
    rw [fin20_double_sum_card_sq]
    decide
  have hreal :
      (∑ i : Fin 20, ∑ j : Fin 20,
        ((Finset.univ.filter fun r : Fin 20 ↦
          kumarFstQ i < kumarFstQ r ∧ kumarSndQ j < kumarSndQ r).card : ℝ) ^ 2) = 22857 := by
    exact_mod_cast hnat
  rw [hreal]
  norm_num

/-- Exact evaluation of `printedResubCumExtropy kumar2007Sample` (`= 30983 / 107200000`). -/
theorem printedResubCumExtropy_kumar2007Sample :
    printedResubCumExtropy kumar2007Sample = 30983 / 107200000 := by
  rw [printedResubCumExtropy_eq_mul, resubCumExtropy_kumar2007Sample]; norm_num

/-- Exact evaluation of `printedResubSurvExtropy kumar2007Sample` (`= 22857 / 107200000`). -/
theorem printedResubSurvExtropy_kumar2007Sample :
    printedResubSurvExtropy kumar2007Sample = 22857 / 107200000 := by
  rw [printedResubSurvExtropy_eq_mul, resubSurvExtropy_kumar2007Sample]; norm_num

private lemma monotone_sort_eq_of_perm {n : ℕ} {f g : Fin n → ℝ} (hf : Monotone f)
    (hg : Monotone g) (σ : Equiv.Perm (Fin n)) (hfg : f = g ∘ σ) (j : Fin n) : f j = g j := by
  have hσ_eq : ∀ i, f i = g (σ i) := fun i ↦ congrFun hfg i
  by_contra hne
  rcases ne_iff_lt_or_gt.mp hne with hlt | hgt
  · have hdisj : Disjoint (Finset.image σ (Finset.Iic j)) (Finset.Ici j) := by
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rcases Finset.mem_image.mp hx₁ with ⟨k, hk, rfl⟩
      rw [Finset.mem_Iic] at hk
      rw [Finset.mem_Ici] at hx₂
      have h1 : f k ≤ f j := hf hk
      have h2 : g j ≤ g (σ k) := hg hx₂
      rw [hσ_eq k] at h1
      linarith
    have hunion := Finset.card_le_univ (Finset.image σ (Finset.Iic j) ∪ Finset.Ici j)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ σ.injective, Fintype.card_fin] at hunion
    have hcover : Finset.Iic j ∪ Finset.Ici j = Finset.univ := by
      ext r; simp [le_total r j]
    have hinter : Finset.Iic j ∩ Finset.Ici j = {j} := by
      ext r; simp [le_antisymm_iff]
    have hsum := Finset.card_union_add_card_inter (Finset.Iic j) (Finset.Ici j)
    rw [hcover, hinter, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  · have hdisj : Disjoint (Finset.image σ (Finset.Ici j)) (Finset.Iic j) := by
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rcases Finset.mem_image.mp hx₁ with ⟨k, hk, rfl⟩
      rw [Finset.mem_Ici] at hk
      rw [Finset.mem_Iic] at hx₂
      have h1 : f j ≤ f k := hf hk
      have h2 : g (σ k) ≤ g j := hg hx₂
      rw [hσ_eq k] at h1
      linarith
    have hunion := Finset.card_le_univ (Finset.image σ (Finset.Ici j) ∪ Finset.Iic j)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ σ.injective, Fintype.card_fin] at hunion
    have hcover : Finset.Iic j ∪ Finset.Ici j = Finset.univ := by
      ext r; simp [le_total r j]
    have hinter : Finset.Iic j ∩ Finset.Ici j = {j} := by
      ext r; simp [le_antisymm_iff]
    have hsum := Finset.card_union_add_card_inter (Finset.Iic j) (Finset.Ici j)
    rw [hcover, hinter, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hsum
    omega

private lemma card_inter_eq_min_of_downward {n : ℕ} (A B : Finset (Fin n))
    (hA : ∀ ⦃x y : Fin n⦄, x ≤ y → y ∈ A → x ∈ A)
    (hB : ∀ ⦃x y : Fin n⦄, x ≤ y → y ∈ B → x ∈ B) :
    (A ∩ B).card = min A.card B.card := by
  by_cases hAB : A ⊆ B
  · rw [Finset.inter_eq_left.mpr hAB, min_eq_left (Finset.card_le_card hAB)]
  · obtain ⟨r, hrA, hrnB⟩ := Finset.not_subset.mp hAB
    have hBA : B ⊆ A := fun s hsB ↦ by
      rcases le_or_gt r s with hrs | hsr
      · exact False.elim (hrnB (hB hrs hsB))
      · exact hA hsr.le hrA
    rw [Finset.inter_eq_right.mpr hBA, min_eq_right (Finset.card_le_card hBA)]

private lemma card_inter_eq_min_of_upward {n : ℕ} (A B : Finset (Fin n))
    (hA : ∀ ⦃x y : Fin n⦄, x ≤ y → x ∈ A → y ∈ A)
    (hB : ∀ ⦃x y : Fin n⦄, x ≤ y → x ∈ B → y ∈ B) :
    (A ∩ B).card = min A.card B.card := by
  by_cases hAB : A ⊆ B
  · rw [Finset.inter_eq_left.mpr hAB, min_eq_left (Finset.card_le_card hAB)]
  · obtain ⟨r, hrA, hrnB⟩ := Finset.not_subset.mp hAB
    have hBA : B ⊆ A := fun s hsB ↦ by
      rcases le_or_gt s r with hsr | hrs
      · exact False.elim (hrnB (hB hsr hsB))
      · exact hA hrs.le hrA
    rw [Finset.inter_eq_right.mpr hBA, min_eq_right (Finset.card_le_card hBA)]

/-- **Empirical `PQD` verification on `kumar2007Sample`** (Section 6): at every grid node `(i, j)`,
`((i + 1) / 20) * ((j + 1) / 20) ≤ empiricalCopulaGrid kumar2007Sample i j`. -/
theorem kumar2007Sample_pqd (i j : Fin 20) :
    (((i : ℝ) + 1) / 20) * (((j : ℝ) + 1) / 20) ≤ empiricalCopulaGrid kumar2007Sample i j := by
  rw [empiricalCopulaGrid_def, sampleOrderStatFst_kumar2007, sampleOrderStatSnd_kumar2007]
  have hsub : Finset.Iic (min i j) ⊆ Finset.univ.filter fun r : Fin 20 ↦
      (kumar2007Sample r).1 ≤ (kumar2007Sample i).1 ∧
        (kumar2007Sample r).2 ≤ (kumar2007Sample j).2 := fun r hr ↦ by
    rw [Finset.mem_Iic] at hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r,
      monotone_kumar2007_fst (hr.trans (min_le_left i j)),
      monotone_kumar2007_snd (hr.trans (min_le_right i j))⟩
  have hcard : min (i.1 + 1) (j.1 + 1) ≤
      (Finset.univ.filter fun r : Fin 20 ↦
        (kumar2007Sample r).1 ≤ (kumar2007Sample i).1 ∧
          (kumar2007Sample r).2 ≤ (kumar2007Sample j).2).card := by
    have h1 := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h1
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij] at h1; exact (min_le_left (i.1 + 1) (j.1 + 1)).trans h1
    · rw [min_eq_right hji] at h1; exact (min_le_right (i.1 + 1) (j.1 + 1)).trans h1
  have hnat_r : ((min (i.1 + 1) (j.1 + 1) : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun r : Fin 20 ↦
        (kumar2007Sample r).1 ≤ (kumar2007Sample i).1 ∧
          (kumar2007Sample r).2 ≤ (kumar2007Sample j).2).card : ℝ) := by
    exact_mod_cast hcard
  have hmin_r : min (((i : ℝ) + 1) / 20) (((j : ℝ) + 1) / 20) ≤
      ((min (i.1 + 1) (j.1 + 1) : ℕ) : ℝ) / 20 := by
    rcases le_total i.1 j.1 with hij | hji
    · rw [min_eq_left (Nat.add_le_add_right hij 1)]; push_cast; exact min_le_left _ _
    · rw [min_eq_right (Nat.add_le_add_right hji 1)]; push_cast; exact min_le_right _ _
  have hreal : min (((i : ℝ) + 1) / 20) (((j : ℝ) + 1) / 20) ≤
      ((Finset.univ.filter fun r : Fin 20 ↦
        (kumar2007Sample r).1 ≤ (kumar2007Sample i).1 ∧
          (kumar2007Sample r).2 ≤ (kumar2007Sample j).2).card : ℝ) / ((20 : ℕ) : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hnat_r (by norm_num : (0 : ℝ) ≤ 20)
    have h20 : ((20 : ℕ) : ℝ) = 20 := by norm_num
    rw [h20]
    exact hmin_r.trans hdiv
  have hu0 : (0 : ℝ) ≤ ((i : ℝ) + 1) / 20 := by positivity
  have hu1 : ((i : ℝ) + 1) / 20 ≤ 1 := by
    have : (i.1 : ℝ) + 1 ≤ 20 := by exact_mod_cast Nat.succ_le_of_lt i.2
    linarith
  have hv0 : (0 : ℝ) ≤ ((j : ℝ) + 1) / 20 := by positivity
  have hv1 : ((j : ℝ) + 1) / 20 ≤ 1 := by
    have : (j.1 : ℝ) + 1 ≤ 20 := by exact_mod_cast Nat.succ_le_of_lt j.2
    linarith
  have hprod_le_min :
      (((i : ℝ) + 1) / 20) * (((j : ℝ) + 1) / 20) ≤
        min (((i : ℝ) + 1) / 20) (((j : ℝ) + 1) / 20) :=
    le_min (mul_le_of_le_one_right hu0 hv1) (mul_le_of_le_one_left hv0 hu1)
  exact hprod_le_min.trans hreal

/-- Application of the discrete `PQD` lower bound `resubCumExtropy_ge_of_pqd` to
`kumar2007Sample` (and comparison with `1 / 36`). -/
theorem resubCumExtropy_kumar2007Sample_ge_prod :
    (1 / (4 * (20 : ℝ) ^ 2)) * (∑ i : Fin 20, (((i : ℝ) + 1) / 20) ^ 2) ^ 2 ≤
      resubCumExtropy kumar2007Sample ∧
      (1 / 36 : ℝ) ≤ resubCumExtropy kumar2007Sample := by
  have h1 := resubCumExtropy_ge_of_pqd kumar2007Sample kumar2007Sample_pqd
  have h2 : (1 / 36 : ℝ) ≤ resubCumExtropy kumar2007Sample := by
    rw [resubCumExtropy_kumar2007Sample]; norm_num
  exact ⟨by simpa using h1, h2⟩

/-- **Comonotone maximality across all `20!` marginal pairings**: for every permutation
`σ : Equiv.Perm (Fin 20)` pairing the sorted `X` and `Y` rows of Section 6,
`resubCumExtropy` is bounded above by `30983 / 640000` and `resubSurvExtropy` by
`22857 / 640000`. -/
theorem kumar2007Sample_max_of_perm (σ : Equiv.Perm (Fin 20)) :
    let sample' : Fin 20 → ℝ × ℝ := fun r ↦ ((kumar2007Sample r).1, (kumar2007Sample (σ r)).2)
    resubCumExtropy sample' ≤ 30983 / 640000 ∧
      resubSurvExtropy sample' ≤ 22857 / 640000 := by
  dsimp only
  let sample' : Fin 20 → ℝ × ℝ := fun r ↦ ((kumar2007Sample r).1, (kumar2007Sample (σ r)).2)
  have hfst : ∀ i : Fin 20, sampleOrderStatFst sample' i = (kumar2007Sample i).1 := fun i ↦ by
    rw [sampleOrderStatFst_def]
    exact monotone_tuple_eq_self monotone_kumar2007_fst i
  have hsnd : ∀ j : Fin 20, sampleOrderStatSnd sample' j = (kumar2007Sample j).2 := fun j ↦ by
    rw [sampleOrderStatSnd_def]
    let g : Fin 20 → ℝ := fun r ↦ (kumar2007Sample r).2
    let τ : Equiv.Perm (Fin 20) := σ * Tuple.sort (fun r ↦ (sample' r).2)
    have hfg : (fun r ↦ g (τ r)) = g ∘ τ := rfl
    have hmono_gt : Monotone (fun r ↦ g (τ r)) :=
      Tuple.monotone_sort (fun r ↦ (sample' r).2)
    exact monotone_sort_eq_of_perm hmono_gt monotone_kumar2007_snd τ hfg j
  have hcum_grid : ∀ i j : Fin 20,
      empiricalCopulaGrid sample' i j ≤ empiricalCopulaGrid kumar2007Sample i j := by
    intro i j
    rw [empiricalCopulaGrid_def, empiricalCopulaGrid_def, hfst i, hsnd j,
      sampleOrderStatFst_kumar2007 i, sampleOrderStatSnd_kumar2007 j]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    let A : Finset (Fin 20) := Finset.univ.filter fun r ↦
      (kumar2007Sample r).1 ≤ (kumar2007Sample i).1
    let B : Finset (Fin 20) := Finset.univ.filter fun r ↦
      (kumar2007Sample r).2 ≤ (kumar2007Sample j).2
    let B' : Finset (Fin 20) := Finset.univ.filter fun r ↦
      (kumar2007Sample (σ r)).2 ≤ (kumar2007Sample j).2
    have hB'_eq : B' = B.map σ⁻¹.toEmbedding := by
      ext r
      simp only [B', B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · intro hr; exact ⟨σ r, hr, by simp⟩
      · rintro ⟨s, hs, rfl⟩; simp [hs]
    have hB'_card : B'.card = B.card := by
      rw [hB'_eq, Finset.card_map]
    have hlhs_eq : (Finset.univ.filter fun r ↦
        (sample' r).1 ≤ (kumar2007Sample i).1 ∧ (sample' r).2 ≤ (kumar2007Sample j).2) =
        A ∩ B' := by
      ext r; simp [sample', A, B']
    have hrhs_eq : (Finset.univ.filter fun r ↦
        (kumar2007Sample r).1 ≤ (kumar2007Sample i).1 ∧
          (kumar2007Sample r).2 ≤ (kumar2007Sample j).2) = A ∩ B := by
      ext r; simp [A, B]
    rw [hlhs_eq, hrhs_eq, card_inter_eq_min_of_downward A B
      (fun x y hxy hy ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact (monotone_kumar2007_fst hxy).trans hy)
      (fun x y hxy hy ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact (monotone_kumar2007_snd hxy).trans hy)]
    refine le_min (Finset.card_le_card Finset.inter_subset_left) ?_
    rw [← hB'_card]
    exact Finset.card_le_card Finset.inter_subset_right
  have hsurv_grid : ∀ i j : Fin 20,
      empiricalSurvCopulaGrid sample' i j ≤ empiricalSurvCopulaGrid kumar2007Sample i j := by
    intro i j
    rw [empiricalSurvCopulaGrid_def, empiricalSurvCopulaGrid_def, hfst i, hsnd j,
      sampleOrderStatFst_kumar2007 i, sampleOrderStatSnd_kumar2007 j]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    let A : Finset (Fin 20) := Finset.univ.filter fun r ↦
      (kumar2007Sample i).1 < (kumar2007Sample r).1
    let B : Finset (Fin 20) := Finset.univ.filter fun r ↦
      (kumar2007Sample j).2 < (kumar2007Sample r).2
    let B' : Finset (Fin 20) := Finset.univ.filter fun r ↦
      (kumar2007Sample j).2 < (kumar2007Sample (σ r)).2
    have hB'_eq : B' = B.map σ⁻¹.toEmbedding := by
      ext r
      simp only [B', B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · intro hr; exact ⟨σ r, hr, by simp⟩
      · rintro ⟨s, hs, rfl⟩; simp [hs]
    have hB'_card : B'.card = B.card := by
      rw [hB'_eq, Finset.card_map]
    have hlhs_eq : (Finset.univ.filter fun r ↦
        (kumar2007Sample i).1 < (sample' r).1 ∧ (kumar2007Sample j).2 < (sample' r).2) =
        A ∩ B' := by
      ext r; simp [sample', A, B']
    have hrhs_eq : (Finset.univ.filter fun r ↦
        (kumar2007Sample i).1 < (kumar2007Sample r).1 ∧
          (kumar2007Sample j).2 < (kumar2007Sample r).2) = A ∩ B := by
      ext r; simp [A, B]
    rw [hlhs_eq, hrhs_eq, card_inter_eq_min_of_upward A B
      (fun x y hxy hx ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.trans_le (monotone_kumar2007_fst hxy))
      (fun x y hxy hx ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.trans_le (monotone_kumar2007_snd hxy))]
    refine le_min (Finset.card_le_card Finset.inter_subset_left) ?_
    rw [← hB'_card]
    exact Finset.card_le_card Finset.inter_subset_right
  constructor
  · rw [← resubCumExtropy_kumar2007Sample, resubCumExtropy_def, resubCumExtropy_def]
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    exact pow_le_pow_left₀ (empiricalCopulaGrid_nonneg sample' i j) (hcum_grid i j) 2
  · rw [← resubSurvExtropy_kumar2007Sample, resubSurvExtropy_def, resubSurvExtropy_def]
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    exact pow_le_pow_left₀ (empiricalSurvCopulaGrid_nonneg sample' i j) (hsurv_grid i j) 2

/-- Consistency check of Section 6 estimates against Propositions 5.1, 5.7, and 5.8 (using
Kumar 2007's reported `τ = 0.5050` and `ρ = 0.6970`), together with refutation of the Section 6
printed values `0.07683` and `0.05691` and of the `1 / (670 n²)` formula relative to `1 / 36`. -/
theorem kumar2007Sample_prop5_bounds :
    (1 / 36 : ℝ) ≤ resubCumExtropy kumar2007Sample ∧
      (1 / 36 : ℝ) ≤ resubSurvExtropy kumar2007Sample ∧
      resubCumExtropy kumar2007Sample ≤ (1 / 48 : ℝ) * (697 / 1000 + 3) ∧
      resubSurvExtropy kumar2007Sample ≤ (1 / 48 : ℝ) * (697 / 1000 + 3) ∧
      resubCumExtropy kumar2007Sample ≤
        min ((1 / 96 : ℝ) * (3 * (505 / 1000) + 7))
          ((1 / 96 : ℝ) * (8 - (1 - (505 / 1000 : ℝ)) ^ 2)) ∧
      resubSurvExtropy kumar2007Sample ≤
        min ((1 / 96 : ℝ) * (3 * (505 / 1000) + 7))
          ((1 / 96 : ℝ) * (8 - (1 - (505 / 1000 : ℝ)) ^ 2)) ∧
      printedResubCumExtropy kumar2007Sample < 1 / 36 ∧
      printedResubSurvExtropy kumar2007Sample < 1 / 36 ∧
      resubCumExtropy kumar2007Sample ≠ 7683 / 100000 ∧
      resubSurvExtropy kumar2007Sample ≠ 5691 / 100000 := by
  rw [resubCumExtropy_kumar2007Sample, resubSurvExtropy_kumar2007Sample,
    printedResubCumExtropy_kumar2007Sample, printedResubSurvExtropy_kumar2007Sample]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_min (by norm_num) (by norm_num),
    le_min (by norm_num) (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2311_08061

end

end
