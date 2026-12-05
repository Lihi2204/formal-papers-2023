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
public import Papers.arxiv_2305_02372.SecondDistributionEval

/-!
# Optimal `n`-Means Classification for the Second Distribution (`arXiv:2305.02372`)

Determines the unique optimal sets of `n`-means and exact `n`-th quantization errors for
`n = 2, 3, 4, 5` and classifies all optimal sets of `n`-means for all `n ≥ 6` for the second
dyadic prefix-permutation distribution `distTwoPMF` (`(p 1, p 2, p 3) = (1 / 8, 1 / 4, 1 / 2)`).

## Main declarations

- `Papers.arxiv_2305_02372.prop_distTwo_two_means`: Unique optimal set of `2`-means
  `{17 / 7, 5}` with quantization error `5 / 7` (`\label{prop243}`).
- `Papers.arxiv_2305_02372.prop_distTwo_three_means`: Unique optimal set of `3`-means
  `{5 / 3, 28 / 9, 6}` with quantization error `19 / 72` (`\label{prop244}`).
- `Papers.arxiv_2305_02372.prop_distTwo_four_means`: Unique optimal set of `4`-means
  `{5 / 3, 3, 13 / 3, 7}` with quantization error `1 / 6` (`\label{prop245}`).
- `Papers.arxiv_2305_02372.prop_distTwo_five_means`: Unique optimal set of `5`-means
  `{1, 2, 3, 13 / 3, 7}` with quantization error `1 / 12` (`\label{prop246}`).
- `Papers.arxiv_2305_02372.prop_distTwo_all_n_ge_six`: Complete classification of optimal sets of
  `n`-means and exact quantization error `(4 / 3) * 2⁻¹ ^ (n - 1)` for all `n ≥ 6`.

## Source correspondence

- `main.tex`, Subsection 4.2 (`\label{prop243}`, `\label{prop244}`,
  `\label{prop245}`, `\label{prop246}`, lines 572–672).
-/

public section

namespace Papers.arxiv_2305_02372

open MeasureTheory ProbabilityTheory Filter Topology

private lemma unique_optimal_of_cutpoint_characterization {n : ℕ} (hn : 2 ≤ n)
    (cStar : Fin n → ℕ) (hcStar0 : cStar ⟨0, by omega⟩ = 1) (hcStar_mono : StrictMono cStar)
    (hsep : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      ((cStar ⟨i.1 + 1, hi⟩ - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans distTwoPMF n cStar i +
          natCutpointMeans distTwoPMF n cStar ⟨i.1 + 1, hi⟩) / 2 ∧
      (natCutpointMeans distTwoPMF n cStar i +
          natCutpointMeans distTwoPMF n cStar ⟨i.1 + 1, hi⟩) / 2 ≤
        (cStar ⟨i.1 + 1, hi⟩ : ℝ))
    {qStar : ℝ} (herr : natCutpointError distTwoPMF n cStar = qStar)
    (hunique : ∀ c : Fin n → ℕ, c ⟨0, by omega⟩ = 1 → StrictMono c →
      natCutpointError distTwoPMF n c ≤ qStar → c = cStar)
    {αStar : Finset ℝ}
    (hαStar : Finset.univ.image (natCutpointMeans distTwoPMF n cStar) = αStar) :
    quantizationError n (natPosMeasure distTwoPMF) = qStar ∧
      IsOptimalNMeans n (natPosMeasure distTwoPMF) αStar ∧
      ∀ α : Finset ℝ, IsOptimalNMeans n (natPosMeasure distTwoPMF) α → α = αStar := by
  have hp := isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF
  have hsq := isDyadicPrefixPermPMF_distTwoPMF.summable_mul_sq
  have := isProbabilityMeasure_natPosMeasure hp
  have hub : quantizationError n (natPosMeasure distTwoPMF) ≤ qStar :=
    (quantizationError_le_natCutpointError hp hsq (by omega) hcStar0 hcStar_mono).trans_eq herr
  have hchar : ∀ α : Finset ℝ, IsOptimalNMeans n (natPosMeasure distTwoPMF) α →
      quantizationError n (natPosMeasure distTwoPMF) = qStar ∧ α = αStar := by
    intro α hopt
    obtain ⟨a, ha, hα⟩ := exists_strictMono_enum_of_isOptimalNMeans hp hsq hopt
    obtain ⟨c, ⟨hc0, hc_mono, _, _, hmeans_block, hmeans_tail, _, hq_eq, _⟩, _⟩ :=
      exists_cutpoints_of_isOptimalNMeans_natPosMeasure hp hsq (by omega : 1 ≤ n) hopt ha hα
    have hc_eq : c = cStar := hunique c hc0 hc_mono (hq_eq ▸ hub)
    have hq_val : quantizationError n (natPosMeasure distTwoPMF) = qStar := by
      rw [hq_eq, hc_eq, herr]
    have ha_eq : a = natCutpointMeans distTwoPMF n cStar := by
      ext i
      by_cases hi : i.1 + 1 < n
      · rw [(hmeans_block i hi).1, natCutpointMeans_of_lt _ hi, hc_eq]
      · have hi_last : i = ⟨n - 1, Nat.sub_lt (by omega : 1 ≤ n) zero_lt_one⟩ :=
          Fin.ext (by simp; omega)
        rw [hi_last, hmeans_tail, natCutpointMeans_last (by omega : 1 ≤ n), hc_eq]
    refine ⟨hq_val, ?_⟩
    rw [← hα, ha_eq, hαStar]
  obtain ⟨α₀, hopt₀⟩ :=
    exists_isOptimalNMeans ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq) (by omega : 1 ≤ n)
  have hq_val : quantizationError n (natPosMeasure distTwoPMF) = qStar := (hchar α₀ hopt₀).1
  have hopt_star : IsOptimalNMeans n (natPosMeasure distTwoPMF) αStar := by
    rw [← hαStar]
    exact isOptimalNMeans_natCutpointMeans hp hsq (by omega) hcStar0 hcStar_mono hsep
      (hq_val.trans herr.symm)
  exact ⟨hq_val, hopt_star, fun α hopt ↦ (hchar α hopt).2⟩

/-- **Proposition 4.2.1** (`\label{prop243}`): for `natPosMeasure distTwoPMF`, the quantization
error
for `2`-means is `5 / 7` and the unique optimal set of `2`-means is `{17 / 7, 5}`. -/
theorem prop_distTwo_two_means :
    quantizationError 2 (natPosMeasure distTwoPMF) = 5 / 7 ∧
      IsOptimalNMeans 2 (natPosMeasure distTwoPMF) ({17 / 7, 5} : Finset ℝ) ∧
      ∀ α : Finset ℝ, IsOptimalNMeans 2 (natPosMeasure distTwoPMF) α →
        α = ({17 / 7, 5} : Finset ℝ) := by
  let cStar : Fin 2 → ℕ := ![1, 4]
  have hcStar0 : cStar ⟨0, by omega⟩ = 1 := rfl
  have hcStar_mono : StrictMono cStar := Fin.strictMono_iff_lt_succ.2 fun i ↦ by
    fin_cases i; norm_num [cStar]
  have hm0 : natCutpointMeans distTwoPMF 2 cStar 0 = 17 / 7 := by
    rw [natCutpointMeans_of_lt cStar (by simp)]
    exact distTwo_av_1_3
  have hm1 : natCutpointMeans distTwoPMF 2 cStar 1 = 5 := by
    rw [show (1 : Fin 2) = ⟨2 - 1, by omega⟩ from rfl, natCutpointMeans_last (by omega)]
    change natTailAv distTwoPMF 4 = 5
    rw [distTwo_tail_av_ge_four_val le_rfl]; norm_num
  have hsep : ∀ (i : Fin 2) (hi : i.1 + 1 < 2),
      ((cStar ⟨i.1 + 1, hi⟩ - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans distTwoPMF 2 cStar i +
          natCutpointMeans distTwoPMF 2 cStar ⟨i.1 + 1, hi⟩) / 2 ∧
      (natCutpointMeans distTwoPMF 2 cStar i +
          natCutpointMeans distTwoPMF 2 cStar ⟨i.1 + 1, hi⟩) / 2 ≤
        (cStar ⟨i.1 + 1, hi⟩ : ℝ) := by
    intro i hi
    fin_cases i
    · dsimp [cStar]; rw [hm0, hm1]; norm_num
    · simp at hi
  have herr : natCutpointError distTwoPMF 2 cStar = 5 / 7 := by
    rw [natCutpointError_eq (by omega : 1 ≤ 2), Fin.sum_univ_one]
    change natIntervalEr distTwoPMF 1 3 + natTailEr distTwoPMF 4 = 5 / 7
    rw [distTwo_er_1_3_val, distTwo_tail_er_ge_four_val le_rfl]; norm_num
  have hαStar : Finset.univ.image (natCutpointMeans distTwoPMF 2 cStar) =
      ({17 / 7, 5} : Finset ℝ) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
      Finset.mem_insert, Finset.mem_singleton, hm0, hm1]
    tauto
  refine unique_optimal_of_cutpoint_characterization (by omega) cStar hcStar0 hcStar_mono
    hsep herr (fun c hc0 hc_mono hle ↦ ?_) hαStar
  rw [natCutpointError_eq (by omega : 1 ≤ 2), Fin.sum_univ_one] at hle
  change natIntervalEr distTwoPMF (c 0) (c 1 - 1) + natTailEr distTwoPMF (c 1) ≤ 5 / 7 at hle
  have hc0' : c 0 = 1 := hc0
  have hc1_gt : 1 < c 1 := by
    have hlt := hc_mono (show (0 : Fin 2) < 1 from Fin.lt_def.2 (by simp))
    rwa [hc0'] at hlt
  rw [hc0'] at hle
  rcases (show c 1 = 2 ∨ c 1 = 3 ∨ c 1 = 4 ∨ c 1 = 5 ∨ 6 ≤ c 1 by omega) with
    hc1 | hc1 | hc1 | hc1 | hc1
  · exfalso
    rw [hc1, show (2 : ℕ) - 1 = 1 by rfl, natIntervalEr_self, distTwo_tail_two_val.2] at hle
    norm_num at hle
  · exfalso
    rw [hc1, show (3 : ℕ) - 1 = 2 by rfl, distTwo_er_1_2_val, distTwo_tail_three_val.2.2] at hle
    norm_num at hle
  · ext i; fin_cases i <;> simp [cStar, hc0', hc1]
  · exfalso
    rw [hc1, show (5 : ℕ) - 1 = 4 by rfl, distTwo_er_1_4_val,
      distTwo_tail_er_ge_four_val (by omega)] at hle
    norm_num at hle
  · exfalso
    have hmono := natIntervalEr_mono isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF le_rfl le_rfl
      (by omega : 1 ≤ 5) (by omega : 5 ≤ c 1 - 1)
    rw [distTwo_er_1_5_val] at hmono
    have htail_nn := natTailEr_nonneg isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF (c 1)
    linarith

/-- **Proposition 4.2.2** (`\label{prop244}`): for `natPosMeasure distTwoPMF`, the quantization
error
for `3`-means is `19 / 72` and the unique optimal set of `3`-means is `{5 / 3, 28 / 9, 6}`. -/
theorem prop_distTwo_three_means :
    quantizationError 3 (natPosMeasure distTwoPMF) = 19 / 72 ∧
      IsOptimalNMeans 3 (natPosMeasure distTwoPMF) ({5 / 3, 28 / 9, 6} : Finset ℝ) ∧
      ∀ α : Finset ℝ, IsOptimalNMeans 3 (natPosMeasure distTwoPMF) α →
        α = ({5 / 3, 28 / 9, 6} : Finset ℝ) := by
  let cStar : Fin 3 → ℕ := ![1, 3, 5]
  have hcStar0 : cStar ⟨0, by omega⟩ = 1 := rfl
  have hcStar_mono : StrictMono cStar := Fin.strictMono_iff_lt_succ.2 fun i ↦ by
    fin_cases i <;> norm_num [cStar]
  have hm0 : natCutpointMeans distTwoPMF 3 cStar 0 = 5 / 3 := by
    rw [natCutpointMeans_of_lt cStar (by simp)]; exact distTwo_av_1_2
  have hm1 : natCutpointMeans distTwoPMF 3 cStar 1 = 28 / 9 := by
    rw [natCutpointMeans_of_lt cStar (by simp)]; exact distTwo_av_3_4
  have hm2 : natCutpointMeans distTwoPMF 3 cStar 2 = 6 := by
    rw [show (2 : Fin 3) = ⟨3 - 1, by omega⟩ from rfl, natCutpointMeans_last (by omega)]
    change natTailAv distTwoPMF 5 = 6
    rw [distTwo_tail_av_ge_four_val (by omega)]; norm_num
  have hsep : ∀ (i : Fin 3) (hi : i.1 + 1 < 3),
      ((cStar ⟨i.1 + 1, hi⟩ - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans distTwoPMF 3 cStar i +
          natCutpointMeans distTwoPMF 3 cStar ⟨i.1 + 1, hi⟩) / 2 ∧
      (natCutpointMeans distTwoPMF 3 cStar i +
          natCutpointMeans distTwoPMF 3 cStar ⟨i.1 + 1, hi⟩) / 2 ≤
        (cStar ⟨i.1 + 1, hi⟩ : ℝ) := by
    intro i hi
    fin_cases i
    · dsimp [cStar]; rw [hm0, hm1]; norm_num
    · dsimp [cStar]; rw [hm1, hm2]; norm_num
    · simp at hi
  have herr : natCutpointError distTwoPMF 3 cStar = 19 / 72 := by
    rw [natCutpointError_eq (by omega : 1 ≤ 3), Fin.sum_univ_two]
    change natIntervalEr distTwoPMF 1 2 + natIntervalEr distTwoPMF 3 4 +
      natTailEr distTwoPMF 5 = 19 / 72
    rw [distTwo_er_1_2_val, distTwo_er_3_4_val, distTwo_tail_er_ge_four_val (by omega)]; norm_num
  have hαStar : Finset.univ.image (natCutpointMeans distTwoPMF 3 cStar) =
      ({5 / 3, 28 / 9, 6} : Finset ℝ) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [hm0, hm1, hm2]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, hm0⟩
      · exact ⟨1, hm1⟩
      · exact ⟨2, hm2⟩
  refine unique_optimal_of_cutpoint_characterization (by omega) cStar hcStar0 hcStar_mono
    hsep herr (fun c hc0 hc_mono hle ↦ ?_) hαStar
  rw [natCutpointError_eq (by omega : 1 ≤ 3), Fin.sum_univ_two] at hle
  change natIntervalEr distTwoPMF (c 0) (c 1 - 1) +
    natIntervalEr distTwoPMF (c 1) (c 2 - 1) + natTailEr distTwoPMF (c 2) ≤ 19 / 72 at hle
  have hc0' : c 0 = 1 := hc0
  have hc1_gt : 1 < c 1 := by
    have hlt := hc_mono (show (0 : Fin 3) < 1 from Fin.lt_def.2 (by simp)); rwa [hc0'] at hlt
  have hc2_gt : c 1 < c 2 := hc_mono (show (1 : Fin 3) < 2 from Fin.lt_def.2 (by simp))
  rw [hc0'] at hle
  have hp := isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF
  have hnn1 := natIntervalEr_nonneg hp 1 (c 1 - 1)
  have hnn2 := natIntervalEr_nonneg hp (c 1) (c 2 - 1)
  have hnn3 := natTailEr_nonneg hp (c 2)
  rcases (show c 1 = 2 ∨ c 1 = 3 ∨ 4 ≤ c 1 by omega) with hc1 | hc1 | hc1
  · exfalso
    rw [hc1, show (2 : ℕ) - 1 = 1 by rfl, natIntervalEr_self] at hle
    rcases (show c 2 = 3 ∨ c 2 = 4 ∨ 5 ≤ c 2 by omega) with hc2 | hc2 | hc2
    · rw [hc2, show (3 : ℕ) - 1 = 2 by rfl, natIntervalEr_self, distTwo_tail_three_val.2.2] at hle
      norm_num at hle
    · rw [hc2, show (4 : ℕ) - 1 = 3 by rfl, distTwo_er_2_3_val,
        distTwo_tail_er_ge_four_val le_rfl] at hle
      norm_num at hle
    · have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 2) le_rfl
        (by omega : 2 ≤ 4) (by omega : 4 ≤ c 2 - 1)
      rw [distTwo_er_2_4_val] at hmono
      linarith
  · rw [hc1, show (3 : ℕ) - 1 = 2 by rfl, distTwo_er_1_2_val] at hle
    rcases (show c 2 = 4 ∨ c 2 = 5 ∨ c 2 = 6 ∨ 7 ≤ c 2 by omega) with hc2 | hc2 | hc2 | hc2
    · exfalso
      rw [hc2, show (4 : ℕ) - 1 = 3 by rfl, natIntervalEr_self,
        distTwo_tail_er_ge_four_val le_rfl] at hle
      norm_num at hle
    · ext i; fin_cases i <;> simp [cStar, hc0', hc1, hc2]
    · exfalso
      rw [hc2, show (6 : ℕ) - 1 = 5 by rfl, distTwo_er_3_5_val,
        distTwo_tail_er_ge_four_val (by omega)] at hle
      norm_num at hle
    · exfalso
      have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 3) le_rfl
        (by omega : 3 ≤ 6) (by omega : 6 ≤ c 2 - 1)
      rw [distTwo_er_3_6_val] at hmono
      linarith
  · exfalso
    have hmono := natIntervalEr_mono hp le_rfl le_rfl (by omega : 1 ≤ 3) (by omega : 3 ≤ c 1 - 1)
    rw [distTwo_er_1_3_val] at hmono
    linarith

/-- **Proposition 4.2.3** (`\label{prop245}`): for `natPosMeasure distTwoPMF`, the quantization
error
for `4`-means is `1 / 6` and the unique optimal set of `4`-means is `{5 / 3, 3, 13 / 3, 7}`. -/
theorem prop_distTwo_four_means :
    quantizationError 4 (natPosMeasure distTwoPMF) = 1 / 6 ∧
      IsOptimalNMeans 4 (natPosMeasure distTwoPMF) ({5 / 3, 3, 13 / 3, 7} : Finset ℝ) ∧
      ∀ α : Finset ℝ, IsOptimalNMeans 4 (natPosMeasure distTwoPMF) α →
        α = ({5 / 3, 3, 13 / 3, 7} : Finset ℝ) := by
  let cStar : Fin 4 → ℕ := ![1, 3, 4, 6]
  have hcStar0 : cStar ⟨0, by omega⟩ = 1 := rfl
  have hcStar_mono : StrictMono cStar := Fin.strictMono_iff_lt_succ.2 fun i ↦ by
    fin_cases i <;> norm_num [cStar]
  have hm0 : natCutpointMeans distTwoPMF 4 cStar 0 = 5 / 3 := by
    rw [natCutpointMeans_of_lt cStar (by simp)]; exact distTwo_av_1_2
  have hm1 : natCutpointMeans distTwoPMF 4 cStar 1 = 3 := by
    rw [natCutpointMeans_of_lt cStar (by simp)]
    change natIntervalAv distTwoPMF 3 3 = 3
    rw [natIntervalAv_self isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF (by omega)]; norm_num
  have hm2 : natCutpointMeans distTwoPMF 4 cStar 2 = 13 / 3 := by
    rw [natCutpointMeans_of_lt cStar (by simp)]; exact distTwo_av_4_5
  have hm3 : natCutpointMeans distTwoPMF 4 cStar 3 = 7 := by
    rw [show (3 : Fin 4) = ⟨4 - 1, by omega⟩ from rfl, natCutpointMeans_last (by omega)]
    change natTailAv distTwoPMF 6 = 7
    rw [distTwo_tail_av_ge_four_val (by omega)]; norm_num
  have hsep : ∀ (i : Fin 4) (hi : i.1 + 1 < 4),
      ((cStar ⟨i.1 + 1, hi⟩ - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans distTwoPMF 4 cStar i +
          natCutpointMeans distTwoPMF 4 cStar ⟨i.1 + 1, hi⟩) / 2 ∧
      (natCutpointMeans distTwoPMF 4 cStar i +
          natCutpointMeans distTwoPMF 4 cStar ⟨i.1 + 1, hi⟩) / 2 ≤
        (cStar ⟨i.1 + 1, hi⟩ : ℝ) := by
    intro i hi
    fin_cases i
    · dsimp [cStar]; rw [hm0, hm1]; norm_num
    · dsimp [cStar]; rw [hm1, hm2]; norm_num
    · dsimp [cStar]; rw [hm2, hm3]; norm_num
    · simp at hi
  have herr : natCutpointError distTwoPMF 4 cStar = 1 / 6 := by
    rw [natCutpointError_eq (by omega : 1 ≤ 4), Fin.sum_univ_three]
    change natIntervalEr distTwoPMF 1 2 + natIntervalEr distTwoPMF 3 3 +
      natIntervalEr distTwoPMF 4 5 + natTailEr distTwoPMF 6 = 1 / 6
    rw [distTwo_er_1_2_val, natIntervalEr_self, distTwo_er_4_5_val,
      distTwo_tail_er_ge_four_val (by omega)]
    norm_num
  have hαStar : Finset.univ.image (natCutpointMeans distTwoPMF 4 cStar) =
      ({5 / 3, 3, 13 / 3, 7} : Finset ℝ) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [hm0, hm1, hm2, hm3]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, hm0⟩
      · exact ⟨1, hm1⟩
      · exact ⟨2, hm2⟩
      · exact ⟨3, hm3⟩
  refine unique_optimal_of_cutpoint_characterization (by omega) cStar hcStar0 hcStar_mono
    hsep herr (fun c hc0 hc_mono hle ↦ ?_) hαStar
  rw [natCutpointError_eq (by omega : 1 ≤ 4), Fin.sum_univ_three] at hle
  change natIntervalEr distTwoPMF (c 0) (c 1 - 1) +
    natIntervalEr distTwoPMF (c 1) (c 2 - 1) +
    natIntervalEr distTwoPMF (c 2) (c 3 - 1) + natTailEr distTwoPMF (c 3) ≤ 1 / 6 at hle
  have hc0' : c 0 = 1 := hc0
  have hc1_gt : 1 < c 1 := by
    have hlt := hc_mono (show (0 : Fin 4) < 1 from Fin.lt_def.2 (by simp)); rwa [hc0'] at hlt
  have hc2_gt : c 1 < c 2 := hc_mono (show (1 : Fin 4) < 2 from Fin.lt_def.2 (by simp))
  have hc3_gt : c 2 < c 3 := hc_mono (show (2 : Fin 4) < 3 from Fin.lt_def.2 (by simp))
  rw [hc0'] at hle
  have hp := isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF
  have hsq := isDyadicPrefixPermPMF_distTwoPMF.summable_mul_sq
  have hnn1 := natIntervalEr_nonneg hp 1 (c 1 - 1)
  have hnn2 := natIntervalEr_nonneg hp (c 1) (c 2 - 1)
  have hnn3 := natIntervalEr_nonneg hp (c 2) (c 3 - 1)
  have hnn4 := natTailEr_nonneg hp (c 3)
  rcases (show c 1 = 2 ∨ c 1 = 3 ∨ 4 ≤ c 1 by omega) with hc1 | hc1 | hc1
  · exfalso
    rw [hc1, show (2 : ℕ) - 1 = 1 by rfl, natIntervalEr_self] at hle
    rcases (show c 2 = 3 ∨ c 2 = 4 ∨ 5 ≤ c 2 by omega) with hc2 | hc2 | hc2
    · rw [hc2, show (3 : ℕ) - 1 = 2 by rfl, natIntervalEr_self] at hle
      rcases (show c 3 = 4 ∨ c 3 = 5 ∨ c 3 = 6 ∨ 7 ≤ c 3 by omega) with hc3 | hc3 | hc3 | hc3
      · rw [hc3, show (4 : ℕ) - 1 = 3 by rfl, natIntervalEr_self,
          distTwo_tail_er_ge_four_val le_rfl] at hle
        norm_num at hle
      · rw [hc3, show (5 : ℕ) - 1 = 4 by rfl, distTwo_er_3_4_val,
          distTwo_tail_er_ge_four_val (by omega)] at hle
        norm_num at hle
      · rw [hc3, show (6 : ℕ) - 1 = 5 by rfl, distTwo_er_3_5_val,
          distTwo_tail_er_ge_four_val (by omega)] at hle
        norm_num at hle
      · have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 3) le_rfl
          (by omega : 3 ≤ 6) (by omega : 6 ≤ c 3 - 1)
        rw [distTwo_er_3_6_val] at hmono
        linarith
    · rw [hc2, show (4 : ℕ) - 1 = 3 by rfl, distTwo_er_2_3_val] at hle
      rw [hc2] at hnn3
      have htail_pos : 0 < natTailEr distTwoPMF (c 3) := natTailEr_pos hp hsq (by omega)
      linarith
    · have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 2) le_rfl
        (by omega : 2 ≤ 4) (by omega : 4 ≤ c 2 - 1)
      rw [distTwo_er_2_4_val] at hmono
      linarith
  · rw [hc1, show (3 : ℕ) - 1 = 2 by rfl, distTwo_er_1_2_val] at hle
    rcases (show c 2 = 4 ∨ c 2 = 5 ∨ 6 ≤ c 2 by omega) with hc2 | hc2 | hc2
    · rw [hc2, show (4 : ℕ) - 1 = 3 by rfl, natIntervalEr_self] at hle
      rcases (show c 3 = 5 ∨ c 3 = 6 ∨ c 3 = 7 ∨ 8 ≤ c 3 by omega) with hc3 | hc3 | hc3 | hc3
      · exfalso
        rw [hc3, show (5 : ℕ) - 1 = 4 by rfl, natIntervalEr_self,
          distTwo_tail_er_ge_four_val (by omega)] at hle
        norm_num at hle
      · ext i; fin_cases i <;> simp [cStar, hc0', hc1, hc2, hc3]
      · exfalso
        rw [hc3, show (7 : ℕ) - 1 = 6 by rfl, distTwo_er_4_6_val,
          distTwo_tail_er_ge_four_val (by omega)] at hle
        norm_num at hle
      · exfalso
        have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 4) le_rfl
          (by omega : 4 ≤ 7) (by omega : 7 ≤ c 3 - 1)
        rw [distTwo_er_4_7_val] at hmono
        linarith
    · exfalso
      rw [hc2, show (5 : ℕ) - 1 = 4 by rfl, distTwo_er_3_4_val] at hle
      rcases (show c 3 = 6 ∨ c 3 = 7 ∨ 8 ≤ c 3 by omega) with hc3 | hc3 | hc3
      · rw [hc3, show (6 : ℕ) - 1 = 5 by rfl, natIntervalEr_self,
          distTwo_tail_er_ge_four_val (by omega)] at hle
        norm_num at hle
      · rw [hc3, show (7 : ℕ) - 1 = 6 by rfl, distTwo_er_5_6_val,
          distTwo_tail_er_ge_four_val (by omega)] at hle
        norm_num at hle
      · have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 5) le_rfl
          (by omega : 5 ≤ 7) (by omega : 7 ≤ c 3 - 1)
        rw [distTwo_er_5_7_val] at hmono
        linarith
    · exfalso
      have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 3) le_rfl
        (by omega : 3 ≤ 5) (by omega : 5 ≤ c 2 - 1)
      rw [distTwo_er_3_5_val] at hmono
      linarith
  · exfalso
    have hmono := natIntervalEr_mono hp le_rfl le_rfl (by omega : 1 ≤ 3) (by omega : 3 ≤ c 1 - 1)
    rw [distTwo_er_1_3_val] at hmono
    linarith

/-- **Proposition 4.2.4** (`\label{prop246}`): for `natPosMeasure distTwoPMF`, the quantization
error
for `5`-means is `1 / 12` and the unique optimal set of `5`-means is `{1, 2, 3, 13 / 3, 7}`. -/
theorem prop_distTwo_five_means :
    quantizationError 5 (natPosMeasure distTwoPMF) = 1 / 12 ∧
      IsOptimalNMeans 5 (natPosMeasure distTwoPMF) ({1, 2, 3, 13 / 3, 7} : Finset ℝ) ∧
      ∀ α : Finset ℝ, IsOptimalNMeans 5 (natPosMeasure distTwoPMF) α →
        α = ({1, 2, 3, 13 / 3, 7} : Finset ℝ) := by
  let cStar : Fin 5 → ℕ := ![1, 2, 3, 4, 6]
  have hcStar0 : cStar ⟨0, by omega⟩ = 1 := rfl
  have hcStar_mono : StrictMono cStar := Fin.strictMono_iff_lt_succ.2 fun i ↦ by
    fin_cases i <;> norm_num [cStar]
  have hm0 : natCutpointMeans distTwoPMF 5 cStar 0 = 1 := by
    rw [natCutpointMeans_of_lt cStar (by simp)]
    change natIntervalAv distTwoPMF 1 1 = 1
    rw [natIntervalAv_self isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF le_rfl]; norm_num
  have hm1 : natCutpointMeans distTwoPMF 5 cStar 1 = 2 := by
    rw [natCutpointMeans_of_lt cStar (by simp)]
    change natIntervalAv distTwoPMF 2 2 = 2
    rw [natIntervalAv_self isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF (by omega)]; norm_num
  have hm2 : natCutpointMeans distTwoPMF 5 cStar 2 = 3 := by
    rw [natCutpointMeans_of_lt cStar (by simp)]
    change natIntervalAv distTwoPMF 3 3 = 3
    rw [natIntervalAv_self isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF (by omega)]; norm_num
  have hm3 : natCutpointMeans distTwoPMF 5 cStar 3 = 13 / 3 := by
    rw [natCutpointMeans_of_lt cStar (by simp)]; exact distTwo_av_4_5
  have hm4 : natCutpointMeans distTwoPMF 5 cStar 4 = 7 := by
    rw [show (4 : Fin 5) = ⟨5 - 1, by omega⟩ from rfl, natCutpointMeans_last (by omega)]
    change natTailAv distTwoPMF 6 = 7
    rw [distTwo_tail_av_ge_four_val (by omega)]; norm_num
  have hsep : ∀ (i : Fin 5) (hi : i.1 + 1 < 5),
      ((cStar ⟨i.1 + 1, hi⟩ - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans distTwoPMF 5 cStar i +
          natCutpointMeans distTwoPMF 5 cStar ⟨i.1 + 1, hi⟩) / 2 ∧
      (natCutpointMeans distTwoPMF 5 cStar i +
          natCutpointMeans distTwoPMF 5 cStar ⟨i.1 + 1, hi⟩) / 2 ≤
        (cStar ⟨i.1 + 1, hi⟩ : ℝ) := by
    intro i hi
    fin_cases i
    · dsimp [cStar]; rw [hm0, hm1]; norm_num
    · dsimp [cStar]; rw [hm1, hm2]; norm_num
    · dsimp [cStar]; rw [hm2, hm3]; norm_num
    · dsimp [cStar]; rw [hm3, hm4]; norm_num
    · simp at hi
  have herr : natCutpointError distTwoPMF 5 cStar = 1 / 12 := by
    rw [natCutpointError_eq (by omega : 1 ≤ 5), Fin.sum_univ_four]
    change natIntervalEr distTwoPMF 1 1 + natIntervalEr distTwoPMF 2 2 +
      natIntervalEr distTwoPMF 3 3 + natIntervalEr distTwoPMF 4 5 +
      natTailEr distTwoPMF 6 = 1 / 12
    rw [natIntervalEr_self, natIntervalEr_self, natIntervalEr_self, distTwo_er_4_5_val,
      distTwo_tail_er_ge_four_val (by omega)]
    norm_num
  have hαStar : Finset.univ.image (natCutpointMeans distTwoPMF 5 cStar) =
      ({1, 2, 3, 13 / 3, 7} : Finset ℝ) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [hm0, hm1, hm2, hm3, hm4]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, hm0⟩
      · exact ⟨1, hm1⟩
      · exact ⟨2, hm2⟩
      · exact ⟨3, hm3⟩
      · exact ⟨4, hm4⟩
  refine unique_optimal_of_cutpoint_characterization (by omega) cStar hcStar0 hcStar_mono
    hsep herr (fun c hc0 hc_mono hle ↦ ?_) hαStar
  rw [natCutpointError_eq (by omega : 1 ≤ 5), Fin.sum_univ_four] at hle
  change natIntervalEr distTwoPMF (c 0) (c 1 - 1) +
    natIntervalEr distTwoPMF (c 1) (c 2 - 1) +
    natIntervalEr distTwoPMF (c 2) (c 3 - 1) +
    natIntervalEr distTwoPMF (c 3) (c 4 - 1) + natTailEr distTwoPMF (c 4) ≤ 1 / 12 at hle
  have hc0' : c 0 = 1 := hc0
  have hc1_gt : 1 < c 1 := by
    have hlt := hc_mono (show (0 : Fin 5) < 1 from Fin.lt_def.2 (by simp)); rwa [hc0'] at hlt
  have hc2_gt : c 1 < c 2 := hc_mono (show (1 : Fin 5) < 2 from Fin.lt_def.2 (by simp))
  have hc3_gt : c 2 < c 3 := hc_mono (show (2 : Fin 5) < 3 from Fin.lt_def.2 (by simp))
  have hc4_gt : c 3 < c 4 := hc_mono (show (3 : Fin 5) < 4 from Fin.lt_def.2 (by simp))
  rw [hc0'] at hle
  have hp := isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF
  have hsq := isDyadicPrefixPermPMF_distTwoPMF.summable_mul_sq
  have hnn1 := natIntervalEr_nonneg hp 1 (c 1 - 1)
  have hnn2 := natIntervalEr_nonneg hp (c 1) (c 2 - 1)
  have hnn3 := natIntervalEr_nonneg hp (c 2) (c 3 - 1)
  have hnn4 := natIntervalEr_nonneg hp (c 3) (c 4 - 1)
  have hnn5 := natTailEr_nonneg hp (c 4)
  rcases (show c 1 = 2 ∨ c 1 = 3 ∨ 4 ≤ c 1 by omega) with hc1 | hc1 | hc1
  · rw [hc1, show (2 : ℕ) - 1 = 1 by rfl, natIntervalEr_self] at hle
    rcases (show c 2 = 3 ∨ 4 ≤ c 2 by omega) with hc2 | hc2
    · rw [hc2, show (3 : ℕ) - 1 = 2 by rfl, natIntervalEr_self] at hle
      rcases (show c 3 = 4 ∨ c 3 = 5 ∨ 6 ≤ c 3 by omega) with hc3 | hc3 | hc3
      · rw [hc3, show (4 : ℕ) - 1 = 3 by rfl, natIntervalEr_self] at hle
        rcases (show c 4 = 5 ∨ c 4 = 6 ∨ c 4 = 7 ∨ 8 ≤ c 4 by omega) with
          hc4 | hc4 | hc4 | hc4
        · exfalso
          rw [hc4, show (5 : ℕ) - 1 = 4 by rfl, natIntervalEr_self,
            distTwo_tail_er_ge_four_val (by omega)] at hle
          norm_num at hle
        · ext i; fin_cases i <;> simp [cStar, hc0', hc1, hc2, hc3, hc4]
        · exfalso
          rw [hc4, show (7 : ℕ) - 1 = 6 by rfl, distTwo_er_4_6_val,
            distTwo_tail_er_ge_four_val (by omega)] at hle
          norm_num at hle
        · exfalso
          have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 4) le_rfl
            (by omega : 4 ≤ 7) (by omega : 7 ≤ c 4 - 1)
          rw [distTwo_er_4_7_val] at hmono
          linarith
      · exfalso
        rw [hc3, show (5 : ℕ) - 1 = 4 by rfl, distTwo_er_3_4_val] at hle
        rcases (show c 4 = 6 ∨ c 4 = 7 ∨ 8 ≤ c 4 by omega) with hc4 | hc4 | hc4
        · rw [hc4, show (6 : ℕ) - 1 = 5 by rfl, natIntervalEr_self,
            distTwo_tail_er_ge_four_val (by omega)] at hle
          norm_num at hle
        · rw [hc4, show (7 : ℕ) - 1 = 6 by rfl, distTwo_er_5_6_val,
            distTwo_tail_er_ge_four_val (by omega)] at hle
          norm_num at hle
        · have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 5) le_rfl
            (by omega : 5 ≤ 7) (by omega : 7 ≤ c 4 - 1)
          rw [distTwo_er_5_7_val] at hmono
          linarith
      · exfalso
        have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 3) le_rfl
          (by omega : 3 ≤ 5) (by omega : 5 ≤ c 3 - 1)
        rw [distTwo_er_3_5_val] at hmono
        linarith
    · exfalso
      have hmono := natIntervalEr_mono hp (by omega : 1 ≤ 2) le_rfl
        (by omega : 2 ≤ 3) (by omega : 3 ≤ c 2 - 1)
      rw [distTwo_er_2_3_val] at hmono
      linarith
  · exfalso
    rw [hc1, show (3 : ℕ) - 1 = 2 by rfl, distTwo_er_1_2_val] at hle
    rw [hc1] at hnn2
    have htail_pos : 0 < natTailEr distTwoPMF (c 4) := natTailEr_pos hp hsq (by omega)
    linarith
  · exfalso
    have hmono := natIntervalEr_mono hp le_rfl le_rfl (by omega : 1 ≤ 3) (by omega : 3 ≤ c 1 - 1)
    rw [distTwo_er_1_3_val] at hmono
    linarith

/-- **Proposition 4.2.5**: for every `n ≥ 6` and `natPosMeasure distTwoPMF`, the `n`th quantization
error equals `(4 / 3) * 2⁻¹ ^ (n - 1)`, both candidate sets generated by `dyadicTailCutpointsA n`
and `dyadicTailCutpointsB n` are optimal sets of `n`-means, and every optimal set of `n`-means has
strictly increasing enumeration `a` equal to one of those two families. -/
theorem prop_distTwo_all_n_ge_six {n : ℕ} (hn : 6 ≤ n) :
    quantizationError n (natPosMeasure distTwoPMF) = (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) ∧
      IsOptimalNMeans n (natPosMeasure distTwoPMF)
        (Finset.univ.image (natCutpointMeans distTwoPMF n (dyadicTailCutpointsA n))) ∧
      IsOptimalNMeans n (natPosMeasure distTwoPMF)
        (Finset.univ.image (natCutpointMeans distTwoPMF n (dyadicTailCutpointsB n))) ∧
      ∀ {α : Finset ℝ} {a : Fin n → ℝ},
        IsOptimalNMeans n (natPosMeasure distTwoPMF) α →
        StrictMono a →
        Finset.univ.image a = α →
        (∀ i : Fin n, i.1 < n - 3 → a i = (i.1 + 1 : ℝ)) ∧
          ((a ⟨n - 3, by omega⟩ = (n - 2 : ℝ) ∧
              a ⟨n - 2, by omega⟩ = natIntervalAv distTwoPMF (n - 1) n ∧
              a ⟨n - 1, by omega⟩ = natTailAv distTwoPMF (n + 1)) ∨
            (a ⟨n - 3, by omega⟩ = natIntervalAv distTwoPMF (n - 2) (n - 1) ∧
              a ⟨n - 2, by omega⟩ = natIntervalAv distTwoPMF n (n + 1) ∧
              a ⟨n - 1, by omega⟩ = natTailAv distTwoPMF (n + 2))) ∧
          (α = Finset.univ.image (natCutpointMeans distTwoPMF n (dyadicTailCutpointsA n)) ∨
            α = Finset.univ.image (natCutpointMeans distTwoPMF n (dyadicTailCutpointsB n))) := by
  have hp := isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF
  have hsq := isDyadicPrefixPermPMF_distTwoPMF.summable_mul_sq
  have := isProbabilityMeasure_natPosMeasure hp
  have hdy : ∀ j : ℕ, 4 ≤ j → distTwoPMF j = (2 : ℝ)⁻¹ ^ j := fun _ hj ↦ distTwoPMF_ge_four hj
  obtain ⟨α₀, hopt₀⟩ :=
    exists_isOptimalNMeans ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq) (by omega : 1 ≤ n)
  obtain ⟨a₀, ha₀, hα₀⟩ := exists_strictMono_enum_of_isOptimalNMeans hp hsq hopt₀
  have hq_val : quantizationError n (natPosMeasure distTwoPMF) =
      (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) :=
    ((tail_dyadic_optimal_classification hp (k := 4) (by norm_num) hdy
      (by omega : 4 + 2 ≤ n)).2 hopt₀ ha₀ hα₀
      (prop_distTwo_prefix_fixed hn hopt₀ ha₀ hα₀)).1
  obtain ⟨hoptA, hoptB⟩ := isOptimalNMeans_dyadicTailCandidates hp (k := 4) (by norm_num) hdy
    (by omega : 4 + 2 ≤ n) hq_val
  refine ⟨hq_val, hoptA, hoptB, fun {α a} hopt ha hα ↦ ?_⟩
  have hpref := prop_distTwo_prefix_fixed hn hopt ha hα
  obtain ⟨_, hcases, hsets⟩ := (tail_dyadic_optimal_classification hp (k := 4) (by norm_num) hdy
    (by omega : 4 + 2 ≤ n)).2 hopt ha hα hpref
  exact ⟨hpref, hcases, hsets⟩

end Papers.arxiv_2305_02372
