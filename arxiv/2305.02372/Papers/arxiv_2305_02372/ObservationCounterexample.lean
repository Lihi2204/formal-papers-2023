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

/-!
# Section 5 Counterexample: Non-Permutation Prefix Distribution (`arXiv:2305.02372`)

Formalizes Section 5 of `arXiv:2305.02372` (`\label{prop51}` and Remark), showing that when
`(p₁, p₂) = (149 / 200, 1 / 200)` (not a permutation of `{1 / 2, 1 / 4}`) with dyadic tail
`p_j = 2⁻¹ ^ j` for `j ≥ 3`, the optimal sets of `5`-means have `a 1 = Av[2, 3] = 77 / 26 ≠ 2`,
demonstrating that the prefix-permutation hypothesis in Conjecture 1.5 (`\label{conj1}`) is
essential.

## Main declarations

- `Papers.arxiv_2305_02372.observationPMF`: Non-permutation discrete probability mass function
  `(149 / 200) δ₁ + (1 / 200) δ₂ + ∑_{j ≥ 3} 2⁻¹ ^ j δ_j`.
- `Papers.arxiv_2305_02372.isPosNatPMF_observationPMF`: Verification that `observationPMF` is
  a positive natural-number PMF.
- `Papers.arxiv_2305_02372.summable_mul_sq_observationPMF`: Finite second moment of
  `observationPMF`.
- `Papers.arxiv_2305_02372.not_isDyadicPrefixPermPMF_observationPMF`: Proof that
  `observationPMF` is not in the dyadic prefix-permutation family for any `k`.
- `Papers.arxiv_2305_02372.prop_observation_five_means`: Proposition 5.1 (`\label{prop51}`)
  classifying all optimal sets of `5`-means and `V₅ = 29 / 624`.
- `Papers.arxiv_2305_02372.remark_prop51_counterexample_nonperm`: Remark (`main.tex`
  lines 702–704) showing Conjecture 1.5 fails for `observationPMF`.

## Source correspondence

- `main.tex`, Section 5: Proposition 5.1 (`\label{prop51}`,
  lines 677–699) and Remark (lines 702–704).
-/

public section

namespace Papers.arxiv_2305_02372

open MeasureTheory ProbabilityTheory Filter Topology

/-- Non-permutation discrete probability mass function from Section 5 (`\label{prop51}`):
`p 1 = 149 / 200`, `p 2 = 1 / 200`, and `p j = 2⁻¹ ^ j` for `j ≥ 3`. -/
@[expose] noncomputable def observationPMF (j : ℕ) : ℝ :=
  if j = 0 then 0
  else if j = 1 then 149 / 200
  else if j = 2 then 1 / 200
  else (2 : ℝ)⁻¹ ^ j

/-- Definitional unfolding of `observationPMF`. -/
theorem observationPMF_def (j : ℕ) :
    observationPMF j =
      if j = 0 then 0
      else if j = 1 then 149 / 200
      else if j = 2 then 1 / 200
      else (2 : ℝ)⁻¹ ^ j := rfl

@[simp]
theorem observationPMF_zero : observationPMF 0 = 0 := by simp [observationPMF_def]

@[simp]
theorem observationPMF_one : observationPMF 1 = 149 / 200 := by simp [observationPMF_def]

@[simp]
theorem observationPMF_two : observationPMF 2 = 1 / 200 := by simp [observationPMF_def]

/-- On `{3, 4, ...}`, `observationPMF j = 2⁻¹ ^ j`. -/
theorem observationPMF_ge_three {j : ℕ} (hj : 3 ≤ j) :
    observationPMF j = (2 : ℝ)⁻¹ ^ j := by
  simp [observationPMF_def, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]

/-- `observationPMF` is a strictly positive probability mass function on `{1, 2, ...}`. -/
theorem isPosNatPMF_observationPMF : IsPosNatPMF observationPMF := by
  refine ⟨observationPMF_zero, fun j hj ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hj with rfl | hj2
    · norm_num
    · rcases eq_or_lt_of_le (show 2 ≤ j by omega) with rfl | hj3
      · norm_num
      · rw [observationPMF_ge_three hj3]; positivity
  · have htail : HasSum (fun m : ℕ ↦ observationPMF (m + 3)) (1 / 4 : ℝ) := by
      have hgeom := (hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
        (by norm_num)).mul_left ((2 : ℝ)⁻¹ ^ 3)
      rw [show (2 : ℝ)⁻¹ ^ 3 * (1 - (2 : ℝ)⁻¹)⁻¹ = (1 / 4 : ℝ) by norm_num] at hgeom
      refine hgeom.congr_fun fun m ↦ ?_
      rw [observationPMF_ge_three (by omega), add_comm, pow_add]
    have hpref : ∑ j ∈ Finset.range 3, observationPMF j = 3 / 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [show (1 : ℝ) = (1 / 4 : ℝ) + ∑ j ∈ Finset.range 3, observationPMF j by linarith,
      ← hasSum_nat_add_iff 3]
    exact htail

/-- `observationPMF` has finite second moment. -/
theorem summable_mul_sq_observationPMF :
    Summable fun j : ℕ ↦ observationPMF j * (j : ℝ) ^ 2 :=
  summable_mul_sq_of_eventually_dyadic fun _ hj ↦ observationPMF_ge_three hj

/-- `observationPMF` does not belong to the dyadic prefix-permutation family for any `k`. -/
theorem not_isDyadicPrefixPermPMF_observationPMF :
    ∀ k : ℕ, ¬ IsDyadicPrefixPermPMF k observationPMF := by
  rintro k ⟨hk, _, ⟨σ, hσ⟩, _⟩
  let idx0 : Fin (k - 1) := ⟨0, by omega⟩
  have h1 := hσ idx0
  rw [show idx0.1 + 1 = 1 by rfl, observationPMF_one] at h1
  have hle : (2 : ℝ)⁻¹ ^ ((σ idx0).1 + 1) ≤ 1 / 2 := by
    rw [pow_succ]
    have hp1 : (2 : ℝ)⁻¹ ^ (σ idx0).1 ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  norm_num at h1 hle
  linarith

private lemma obs_er_one_two : natIntervalEr observationPMF 1 2 = 149 / 30000 := by
  rw [natIntervalEr_pair isPosNatPMF_observationPMF (by omega),
    observationPMF_one, observationPMF_two]
  norm_num

private lemma obs_av_one_three : natIntervalAv observationPMF 1 3 = 226 / 175 := by
  rw [natIntervalAv_def,
    show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    observationPMF_ge_three le_rfl]
  norm_num

private lemma obs_er_one_three : natIntervalEr observationPMF 1 3 = 7537 / 17500 := by
  rw [natIntervalEr_def, obs_av_one_three,
    show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    observationPMF_ge_three le_rfl]
  norm_num

private lemma obs_av_two_three : natIntervalAv observationPMF 2 3 = 77 / 26 := by
  rw [natIntervalAv_pair isPosNatPMF_observationPMF (by omega),
    observationPMF_two, observationPMF_ge_three le_rfl]
  norm_num

private lemma obs_er_two_three : natIntervalEr observationPMF 2 3 = 1 / 208 := by
  rw [natIntervalEr_pair isPosNatPMF_observationPMF (by omega),
    observationPMF_two, observationPMF_ge_three le_rfl]
  norm_num

private lemma obs_sum_Icc_two_four (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 2 4, f j = f 2 + f 3 + f 4 := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.Icc_self, Finset.sum_singleton]

private lemma obs_av_two_four : natIntervalAv observationPMF 2 4 = 254 / 77 := by
  rw [natIntervalAv_def, obs_sum_Icc_two_four, obs_sum_Icc_two_four,
    observationPMF_ge_three (by omega : 3 ≤ 3), observationPMF_ge_three (by omega : 3 ≤ 4)]
  norm_num

private lemma obs_er_two_four : natIntervalEr observationPMF 2 4 = 31 / 616 := by
  rw [natIntervalEr_def, obs_av_two_four, obs_sum_Icc_two_four,
    observationPMF_ge_three (by omega : 3 ≤ 3), observationPMF_ge_three (by omega : 3 ≤ 4)]
  norm_num

private noncomputable def obsCutpointsA : Fin 5 → ℕ := ![1, 2, 4, 5, 7]

private noncomputable def obsCutpointsB : Fin 5 → ℕ := ![1, 2, 4, 6, 8]

private lemma obsCutpointsA_strictMono : StrictMono obsCutpointsA :=
  Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i <;> decide

private lemma obsCutpointsB_strictMono : StrictMono obsCutpointsB :=
  Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i <;> decide

private lemma obsCutpointsA_error : natCutpointError observationPMF 5 obsCutpointsA = 29 / 624 := by
  have hdy : ∀ j : ℕ, 3 ≤ j → observationPMF j = (2 : ℝ)⁻¹ ^ j :=
    fun _ hj ↦ observationPMF_ge_three hj
  rw [natCutpointError_eq (by omega : 1 ≤ 5), Fin.sum_univ_four]
  change natIntervalEr observationPMF (obsCutpointsA 0) (obsCutpointsA 1 - 1) +
    natIntervalEr observationPMF (obsCutpointsA 1) (obsCutpointsA 2 - 1) +
    natIntervalEr observationPMF (obsCutpointsA 2) (obsCutpointsA 3 - 1) +
    natIntervalEr observationPMF (obsCutpointsA 3) (obsCutpointsA 4 - 1) +
    natTailEr observationPMF (obsCutpointsA 4) = 29 / 624
  rw [show obsCutpointsA 0 = 1 from rfl, show obsCutpointsA 1 = 2 from rfl,
    show obsCutpointsA 2 = 4 from rfl, show obsCutpointsA 3 = 5 from rfl,
    show obsCutpointsA 4 = 7 from rfl, show (2 : ℕ) - 1 = 1 by rfl,
    show (4 : ℕ) - 1 = 3 by rfl, show (5 : ℕ) - 1 = 4 by rfl, show (7 : ℕ) - 1 = 5 + 1 by rfl,
    natIntervalEr_self, obs_er_two_three, natIntervalEr_self,
    natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 5), natTailEr_dyadic hdy (by omega : 3 ≤ 7)]
  norm_num

private lemma obsCutpointsB_error : natCutpointError observationPMF 5 obsCutpointsB = 29 / 624 := by
  have hdy : ∀ j : ℕ, 3 ≤ j → observationPMF j = (2 : ℝ)⁻¹ ^ j :=
    fun _ hj ↦ observationPMF_ge_three hj
  rw [natCutpointError_eq (by omega : 1 ≤ 5), Fin.sum_univ_four]
  change natIntervalEr observationPMF (obsCutpointsB 0) (obsCutpointsB 1 - 1) +
    natIntervalEr observationPMF (obsCutpointsB 1) (obsCutpointsB 2 - 1) +
    natIntervalEr observationPMF (obsCutpointsB 2) (obsCutpointsB 3 - 1) +
    natIntervalEr observationPMF (obsCutpointsB 3) (obsCutpointsB 4 - 1) +
    natTailEr observationPMF (obsCutpointsB 4) = 29 / 624
  rw [show obsCutpointsB 0 = 1 from rfl, show obsCutpointsB 1 = 2 from rfl,
    show obsCutpointsB 2 = 4 from rfl, show obsCutpointsB 3 = 6 from rfl,
    show obsCutpointsB 4 = 8 from rfl, show (2 : ℕ) - 1 = 1 by rfl,
    show (4 : ℕ) - 1 = 3 by rfl, show (6 : ℕ) - 1 = 4 + 1 by rfl,
    show (8 : ℕ) - 1 = 6 + 1 by rfl,
    natIntervalEr_self, obs_er_two_three,
    natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 4),
    natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 6), natTailEr_dyadic hdy (by omega : 3 ≤ 8)]
  norm_num

private lemma obsCutpointsA_means_val :
    natCutpointMeans observationPMF 5 obsCutpointsA 0 = 1 ∧
      natCutpointMeans observationPMF 5 obsCutpointsA 1 = natIntervalAv observationPMF 2 3 ∧
      natCutpointMeans observationPMF 5 obsCutpointsA 2 = 4 ∧
      natCutpointMeans observationPMF 5 obsCutpointsA 3 = natIntervalAv observationPMF 5 6 ∧
      natCutpointMeans observationPMF 5 obsCutpointsA 4 = natTailAv observationPMF 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [natCutpointMeans_of_lt _ (by simp)]
    change natIntervalAv observationPMF 1 1 = 1
    rw [natIntervalAv_self isPosNatPMF_observationPMF le_rfl]; norm_num
  · rw [natCutpointMeans_of_lt _ (by simp)]; rfl
  · rw [natCutpointMeans_of_lt _ (by simp)]
    change natIntervalAv observationPMF 4 4 = 4
    rw [natIntervalAv_self isPosNatPMF_observationPMF (by omega : 1 ≤ 4)]; norm_num
  · rw [natCutpointMeans_of_lt _ (by simp)]; rfl
  · rw [show (4 : Fin 5) = ⟨5 - 1, by omega⟩ from rfl, natCutpointMeans_last (by omega)]; rfl

private lemma obsCutpointsB_means_val :
    natCutpointMeans observationPMF 5 obsCutpointsB 0 = 1 ∧
      natCutpointMeans observationPMF 5 obsCutpointsB 1 = natIntervalAv observationPMF 2 3 ∧
      natCutpointMeans observationPMF 5 obsCutpointsB 2 = natIntervalAv observationPMF 4 5 ∧
      natCutpointMeans observationPMF 5 obsCutpointsB 3 = natIntervalAv observationPMF 6 7 ∧
      natCutpointMeans observationPMF 5 obsCutpointsB 4 = natTailAv observationPMF 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [natCutpointMeans_of_lt _ (by simp)]
    change natIntervalAv observationPMF 1 1 = 1
    rw [natIntervalAv_self isPosNatPMF_observationPMF le_rfl]; norm_num
  · rw [natCutpointMeans_of_lt _ (by simp)]; rfl
  · rw [natCutpointMeans_of_lt _ (by simp)]; rfl
  · rw [natCutpointMeans_of_lt _ (by simp)]; rfl
  · rw [show (4 : Fin 5) = ⟨5 - 1, by omega⟩ from rfl, natCutpointMeans_last (by omega)]; rfl

private lemma obsCutpointsA_means_image :
    Finset.univ.image (natCutpointMeans observationPMF 5 obsCutpointsA) =
      ({1, natIntervalAv observationPMF 2 3, 4,
        natIntervalAv observationPMF 5 6, natTailAv observationPMF 7} : Finset ℝ) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := obsCutpointsA_means_val
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [h0, h1, h2, h3, h4]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩

private lemma obsCutpointsB_means_image :
    Finset.univ.image (natCutpointMeans observationPMF 5 obsCutpointsB) =
      ({1, natIntervalAv observationPMF 2 3, natIntervalAv observationPMF 4 5,
        natIntervalAv observationPMF 6 7, natTailAv observationPMF 8} : Finset ℝ) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := obsCutpointsB_means_val
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [h0, h1, h2, h3, h4]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩

private lemma obsCutpointsA_sep :
    ∀ (i : Fin 5) (hi : i.1 + 1 < 5),
      ((obsCutpointsA ⟨i.1 + 1, hi⟩ - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans observationPMF 5 obsCutpointsA i +
          natCutpointMeans observationPMF 5 obsCutpointsA ⟨i.1 + 1, hi⟩) / 2 ∧
      (natCutpointMeans observationPMF 5 obsCutpointsA i +
          natCutpointMeans observationPMF 5 obsCutpointsA ⟨i.1 + 1, hi⟩) / 2 ≤
        (obsCutpointsA ⟨i.1 + 1, hi⟩ : ℝ) := by
  have hdy : ∀ j : ℕ, 3 ≤ j → observationPMF j = (2 : ℝ)⁻¹ ^ j :=
    fun _ hj ↦ observationPMF_ge_three hj
  obtain ⟨h0, h1, h2, h3, h4⟩ := obsCutpointsA_means_val
  intro i hi
  fin_cases i
  · change ((2 - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans observationPMF 5 obsCutpointsA 0 +
          natCutpointMeans observationPMF 5 obsCutpointsA 1) / 2 ∧
      (natCutpointMeans observationPMF 5 obsCutpointsA 0 +
          natCutpointMeans observationPMF 5 obsCutpointsA 1) / 2 ≤ (2 : ℕ)
    rw [h0, h1, obs_av_two_three]; norm_num
  · change ((4 - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans observationPMF 5 obsCutpointsA 1 +
          natCutpointMeans observationPMF 5 obsCutpointsA 2) / 2 ∧
      (natCutpointMeans observationPMF 5 obsCutpointsA 1 +
          natCutpointMeans observationPMF 5 obsCutpointsA 2) / 2 ≤ (4 : ℕ)
    rw [h1, h2, obs_av_two_three]; norm_num
  · change ((5 - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans observationPMF 5 obsCutpointsA 2 +
          natCutpointMeans observationPMF 5 obsCutpointsA 3) / 2 ∧
      (natCutpointMeans observationPMF 5 obsCutpointsA 2 +
          natCutpointMeans observationPMF 5 obsCutpointsA 3) / 2 ≤ (5 : ℕ)
    rw [h2, h3, show (6 : ℕ) = 5 + 1 by rfl, natIntervalAv_pair_dyadic hdy (by omega : 3 ≤ 5)]
    norm_num
  · change ((7 - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans observationPMF 5 obsCutpointsA 3 +
          natCutpointMeans observationPMF 5 obsCutpointsA 4) / 2 ∧
      (natCutpointMeans observationPMF 5 obsCutpointsA 3 +
          natCutpointMeans observationPMF 5 obsCutpointsA 4) / 2 ≤ (7 : ℕ)
    rw [h3, h4, show (6 : ℕ) = 5 + 1 by rfl, natIntervalAv_pair_dyadic hdy (by omega : 3 ≤ 5),
      natTailAv_dyadic hdy (by omega : 3 ≤ 7)]
    norm_num
  · simp at hi

private lemma obsCutpointsB_sep :
    ∀ (i : Fin 5) (hi : i.1 + 1 < 5),
      ((obsCutpointsB ⟨i.1 + 1, hi⟩ - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans observationPMF 5 obsCutpointsB i +
          natCutpointMeans observationPMF 5 obsCutpointsB ⟨i.1 + 1, hi⟩) / 2 ∧
      (natCutpointMeans observationPMF 5 obsCutpointsB i +
          natCutpointMeans observationPMF 5 obsCutpointsB ⟨i.1 + 1, hi⟩) / 2 ≤
        (obsCutpointsB ⟨i.1 + 1, hi⟩ : ℝ) := by
  have hdy : ∀ j : ℕ, 3 ≤ j → observationPMF j = (2 : ℝ)⁻¹ ^ j :=
    fun _ hj ↦ observationPMF_ge_three hj
  obtain ⟨h0, h1, h2, h3, h4⟩ := obsCutpointsB_means_val
  intro i hi
  fin_cases i
  · change ((2 - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans observationPMF 5 obsCutpointsB 0 +
          natCutpointMeans observationPMF 5 obsCutpointsB 1) / 2 ∧
      (natCutpointMeans observationPMF 5 obsCutpointsB 0 +
          natCutpointMeans observationPMF 5 obsCutpointsB 1) / 2 ≤ (2 : ℕ)
    rw [h0, h1, obs_av_two_three]; norm_num
  · change ((4 - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans observationPMF 5 obsCutpointsB 1 +
          natCutpointMeans observationPMF 5 obsCutpointsB 2) / 2 ∧
      (natCutpointMeans observationPMF 5 obsCutpointsB 1 +
          natCutpointMeans observationPMF 5 obsCutpointsB 2) / 2 ≤ (4 : ℕ)
    have h2' : natCutpointMeans observationPMF 5 obsCutpointsB 2 =
        natIntervalAv observationPMF 4 (4 + 1) := h2
    rw [h1, h2', obs_av_two_three, natIntervalAv_pair_dyadic hdy (by omega : 3 ≤ 4)]
    norm_num
  · change ((6 - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans observationPMF 5 obsCutpointsB 2 +
          natCutpointMeans observationPMF 5 obsCutpointsB 3) / 2 ∧
      (natCutpointMeans observationPMF 5 obsCutpointsB 2 +
          natCutpointMeans observationPMF 5 obsCutpointsB 3) / 2 ≤ (6 : ℕ)
    have h2' : natCutpointMeans observationPMF 5 obsCutpointsB 2 =
        natIntervalAv observationPMF 4 (4 + 1) := h2
    have h3' : natCutpointMeans observationPMF 5 obsCutpointsB 3 =
        natIntervalAv observationPMF 6 (6 + 1) := h3
    rw [h2', h3', natIntervalAv_pair_dyadic hdy (by omega : 3 ≤ 4),
      natIntervalAv_pair_dyadic hdy (by omega : 3 ≤ 6)]
    norm_num
  · change ((8 - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans observationPMF 5 obsCutpointsB 3 +
          natCutpointMeans observationPMF 5 obsCutpointsB 4) / 2 ∧
      (natCutpointMeans observationPMF 5 obsCutpointsB 3 +
          natCutpointMeans observationPMF 5 obsCutpointsB 4) / 2 ≤ (8 : ℕ)
    have h3' : natCutpointMeans observationPMF 5 obsCutpointsB 3 =
        natIntervalAv observationPMF 6 (6 + 1) := h3
    rw [h3', h4, natIntervalAv_pair_dyadic hdy (by omega : 3 ≤ 6),
      natTailAv_dyadic hdy (by omega : 3 ≤ 8)]
    norm_num
  · simp at hi

private lemma obs_three_block_four_bound {u v : ℕ} (hu : 5 ≤ u) (huv : u < v) :
    (1 / 24 : ℝ) ≤
      natIntervalEr observationPMF 4 (u - 1) +
        natIntervalEr observationPMF u (v - 1) +
        natTailEr observationPMF v ∧
    (natIntervalEr observationPMF 4 (u - 1) +
        natIntervalEr observationPMF u (v - 1) +
        natTailEr observationPMF v ≤ 1 / 24 →
      (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 8)) := by
  have hp := isPosNatPMF_observationPMF
  have hdy : ∀ j : ℕ, 3 ≤ j → observationPMF j = (2 : ℝ)⁻¹ ^ j :=
    fun _ hj ↦ observationPMF_ge_three hj
  have h1 : 0 ≤ natIntervalEr observationPMF 4 (u - 1) := natIntervalEr_nonneg hp _ _
  have h2 : 0 ≤ natIntervalEr observationPMF u (v - 1) := natIntervalEr_nonneg hp _ _
  have h3 : 0 ≤ natTailEr observationPMF v := natTailEr_nonneg hp _
  rcases eq_or_lt_of_le hu with rfl | hu6
  · rcases eq_or_lt_of_le (show 6 ≤ v by omega) with rfl | hv7
    · rw [show 5 - 1 = 4 by omega, show 6 - 1 = 5 by omega,
        natIntervalEr_self, natIntervalEr_self, natTailEr_dyadic hdy (by omega : 3 ≤ 6)]
      norm_num
    · rcases eq_or_lt_of_le (show 7 ≤ v by omega) with rfl | hv8
      · rw [show 5 - 1 = 4 by omega, show 7 - 1 = 6 by omega,
          natIntervalEr_self, natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 5),
          natTailEr_dyadic hdy (by omega : 3 ≤ 7)]
        norm_num
      · rcases eq_or_lt_of_le (show 8 ≤ v by omega) with rfl | hv9
        · rw [show 5 - 1 = 4 by omega, show 8 - 1 = 7 by omega,
            natIntervalEr_self, natIntervalEr_triple_dyadic hdy (by omega : 3 ≤ 5),
            natTailEr_dyadic hdy (by omega : 3 ≤ 8)]
          norm_num
        · have hm := natIntervalEr_mono hp (by omega : 1 ≤ 5) le_rfl
            (by omega : 5 ≤ 8) (by omega : 8 ≤ v - 1)
          rw [natIntervalEr_quad_dyadic hdy (by omega : 3 ≤ 5)] at hm
          norm_num at hm
          exact ⟨by linarith, fun hle ↦ by linarith⟩
  · rcases eq_or_lt_of_le (show 6 ≤ u by omega) with rfl | hu7
    · rcases eq_or_lt_of_le (show 7 ≤ v by omega) with rfl | hv8
      · rw [show 6 - 1 = 5 by omega, show 7 - 1 = 6 by omega,
          natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 4),
          natIntervalEr_self, natTailEr_dyadic hdy (by omega : 3 ≤ 7)]
        norm_num
      · rcases eq_or_lt_of_le (show 8 ≤ v by omega) with rfl | hv9
        · rw [show 6 - 1 = 5 by omega, show 8 - 1 = 7 by omega,
            natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 4),
            natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 6),
            natTailEr_dyadic hdy (by omega : 3 ≤ 8)]
          norm_num
        · rcases eq_or_lt_of_le (show 9 ≤ v by omega) with rfl | hv10
          · rw [show 6 - 1 = 5 by omega, show 9 - 1 = 8 by omega,
              natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 4),
              natIntervalEr_triple_dyadic hdy (by omega : 3 ≤ 6),
              natTailEr_dyadic hdy (by omega : 3 ≤ 9)]
            norm_num
          · have hm1 := natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 4)
            have hm2 := natIntervalEr_mono hp (by omega : 1 ≤ 6) le_rfl
              (by omega : 6 ≤ 9) (by omega : 9 ≤ v - 1)
            rw [natIntervalEr_quad_dyadic hdy (by omega : 3 ≤ 6)] at hm2
            rw [show 6 - 1 = 5 by omega, hm1]
            norm_num at hm2 ⊢
            exact ⟨by linarith, fun hle ↦ by linarith⟩
    · have hm := natIntervalEr_mono hp (by omega : 1 ≤ 4) le_rfl
        (by omega : 4 ≤ 6) (by omega : 6 ≤ u - 1)
      rw [natIntervalEr_triple_dyadic hdy (by omega : 3 ≤ 4)] at hm
      norm_num at hm
      exact ⟨by linarith, fun hle ↦ by linarith⟩

private lemma obs_three_block_three_ge {u v : ℕ} (hu : 4 ≤ u) (huv : u < v) :
    (1 / 12 : ℝ) ≤
      natIntervalEr observationPMF 3 (u - 1) +
        natIntervalEr observationPMF u (v - 1) +
        natTailEr observationPMF v := by
  have hp := isPosNatPMF_observationPMF
  have hdy : ∀ j : ℕ, 3 ≤ j → observationPMF j = (2 : ℝ)⁻¹ ^ j :=
    fun _ hj ↦ observationPMF_ge_three hj
  have h1 : 0 ≤ natIntervalEr observationPMF 3 (u - 1) := natIntervalEr_nonneg hp _ _
  have h2 : 0 ≤ natIntervalEr observationPMF u (v - 1) := natIntervalEr_nonneg hp _ _
  have h3 : 0 ≤ natTailEr observationPMF v := natTailEr_nonneg hp _
  rcases eq_or_lt_of_le hu with rfl | hu5
  · rcases eq_or_lt_of_le (show 5 ≤ v by omega) with rfl | hv6
    · rw [show 4 - 1 = 3 by omega, show 5 - 1 = 4 by omega,
        natIntervalEr_self, natIntervalEr_self, natTailEr_dyadic hdy (by omega : 3 ≤ 5)]
      norm_num
    · rcases eq_or_lt_of_le (show 6 ≤ v by omega) with rfl | hv7
      · rw [show 4 - 1 = 3 by omega, show 6 - 1 = 5 by omega,
          natIntervalEr_self, natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 4),
          natTailEr_dyadic hdy (by omega : 3 ≤ 6)]
        norm_num
      · rcases eq_or_lt_of_le (show 7 ≤ v by omega) with rfl | hv8
        · rw [show 4 - 1 = 3 by omega, show 7 - 1 = 6 by omega,
            natIntervalEr_self, natIntervalEr_triple_dyadic hdy (by omega : 3 ≤ 4),
            natTailEr_dyadic hdy (by omega : 3 ≤ 7)]
          norm_num
        · have hm := natIntervalEr_mono hp (by omega : 1 ≤ 4) le_rfl
            (by omega : 4 ≤ 7) (by omega : 7 ≤ v - 1)
          rw [natIntervalEr_quad_dyadic hdy (by omega : 3 ≤ 4)] at hm
          norm_num at hm
          linarith
  · rcases eq_or_lt_of_le (show 5 ≤ u by omega) with rfl | hu6
    · rcases eq_or_lt_of_le (show 6 ≤ v by omega) with rfl | hv7
      · rw [show 5 - 1 = 4 by omega, show 6 - 1 = 5 by omega,
          natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 3),
          natIntervalEr_self, natTailEr_dyadic hdy (by omega : 3 ≤ 6)]
        norm_num
      · rcases eq_or_lt_of_le (show 7 ≤ v by omega) with rfl | hv8
        · rw [show 5 - 1 = 4 by omega, show 7 - 1 = 6 by omega,
            natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 3),
            natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 5),
            natTailEr_dyadic hdy (by omega : 3 ≤ 7)]
          norm_num
        · rcases eq_or_lt_of_le (show 8 ≤ v by omega) with rfl | hv9
          · rw [show 5 - 1 = 4 by omega, show 8 - 1 = 7 by omega,
              natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 3),
              natIntervalEr_triple_dyadic hdy (by omega : 3 ≤ 5),
              natTailEr_dyadic hdy (by omega : 3 ≤ 8)]
            norm_num
          · have hm1 := natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ 3)
            have hm2 := natIntervalEr_mono hp (by omega : 1 ≤ 5) le_rfl
              (by omega : 5 ≤ 8) (by omega : 8 ≤ v - 1)
            rw [natIntervalEr_quad_dyadic hdy (by omega : 3 ≤ 5)] at hm2
            rw [show 5 - 1 = 4 by omega, hm1]
            norm_num at hm2 ⊢
            linarith
    · have hm := natIntervalEr_mono hp (by omega : 1 ≤ 3) le_rfl
        (by omega : 3 ≤ 5) (by omega : 5 ≤ u - 1)
      rw [natIntervalEr_triple_dyadic hdy (by omega : 3 ≤ 3)] at hm
      norm_num at hm
      linarith

/-- **Proposition 5.1 (`\label{prop51}`)**: for `P := natPosMeasure observationPMF`, the `5`-th
quantization error is `quantizationError 5 P = 29 / 624`, the two sets
`{1, Av[2, 3], 4, Av[5, 6], Av[7, ∞)}` (`= {1, 77/26, 4, 16/3, 8}`) and
`{1, Av[2, 3], Av[4, 5], Av[6, 7], Av[8, ∞)}` (`= {1, 77/26, 13/3, 19/3, 9}`) are both optimal
sets of `5`-means, and every optimal set of `5`-means is one of these two sets. -/
theorem prop_observation_five_means :
    let P := natPosMeasure observationPMF
    let αA : Finset ℝ :=
      {1, natIntervalAv observationPMF 2 3, 4,
        natIntervalAv observationPMF 5 6, natTailAv observationPMF 7}
    let αB : Finset ℝ :=
      {1, natIntervalAv observationPMF 2 3, natIntervalAv observationPMF 4 5,
        natIntervalAv observationPMF 6 7, natTailAv observationPMF 8}
    quantizationError 5 P = 29 / 624 ∧
      IsOptimalNMeans 5 P αA ∧
      IsOptimalNMeans 5 P αB ∧
      (∀ {α : Finset ℝ} {a : Fin 5 → ℝ},
        IsOptimalNMeans 5 P α →
        StrictMono a →
        Finset.univ.image a = α →
        a 0 = 1 ∧
          a 1 = natIntervalAv observationPMF 2 3 ∧
          ((a 2 = 4 ∧
              a 3 = natIntervalAv observationPMF 5 6 ∧
              a 4 = natTailAv observationPMF 7) ∨
            (a 2 = natIntervalAv observationPMF 4 5 ∧
              a 3 = natIntervalAv observationPMF 6 7 ∧
              a 4 = natTailAv observationPMF 8)) ∧
          (α = αA ∨ α = αB)) := by
  intro P αA αB
  have hp := isPosNatPMF_observationPMF
  have hsq := summable_mul_sq_observationPMF
  have := isProbabilityMeasure_natPosMeasure hp
  have hint := (integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq
  have hub : quantizationError 5 (natPosMeasure observationPMF) ≤ 29 / 624 := by
    rw [← obsCutpointsA_error]
    exact quantizationError_le_natCutpointError hp hsq (by omega) rfl obsCutpointsA_strictMono
  have hclass : ∀ {α : Finset ℝ} {a : Fin 5 → ℝ},
      IsOptimalNMeans 5 P α → StrictMono a → Finset.univ.image a = α →
      quantizationError 5 P = 29 / 624 ∧
        a 0 = 1 ∧ a 1 = natIntervalAv observationPMF 2 3 ∧
        ((a 2 = 4 ∧ a 3 = natIntervalAv observationPMF 5 6 ∧ a 4 = natTailAv observationPMF 7) ∨
          (a 2 = natIntervalAv observationPMF 4 5 ∧ a 3 = natIntervalAv observationPMF 6 7 ∧
            a 4 = natTailAv observationPMF 8)) ∧
        (α = αA ∨ α = αB) := by
    intro α a hopt ha hα
    obtain ⟨c, ⟨hc0, hc_strict, _, _, hmeans_block, hmeans_tail, _, hq_eq, _⟩, _⟩ :=
      exists_cutpoints_of_isOptimalNMeans_natPosMeasure hp hsq (by omega : 1 ≤ 5) hopt ha hα
    have hc_expand : natCutpointError observationPMF 5 c =
        natIntervalEr observationPMF 1 (c 1 - 1) +
          natIntervalEr observationPMF (c 1) (c 2 - 1) +
          natIntervalEr observationPMF (c 2) (c 3 - 1) +
          natIntervalEr observationPMF (c 3) (c 4 - 1) +
          natTailEr observationPMF (c 4) := by
      rw [natCutpointError_eq (by omega : 1 ≤ 5), Fin.sum_univ_four]
      change natIntervalEr observationPMF (c 0) (c 1 - 1) +
        natIntervalEr observationPMF (c 1) (c 2 - 1) +
        natIntervalEr observationPMF (c 2) (c 3 - 1) +
        natIntervalEr observationPMF (c 3) (c 4 - 1) +
        natTailEr observationPMF (c 4) = _
      rw [show (c 0 : ℕ) = 1 from hc0]
    have hc1_gt : 1 < c 1 := hc0 ▸ hc_strict (show (0 : Fin 5) < 1 from Fin.lt_def.2 (by simp))
    have hc12 : c 1 < c 2 := hc_strict (show (1 : Fin 5) < 2 from Fin.lt_def.2 (by simp))
    have hc23 : c 2 < c 3 := hc_strict (show (2 : Fin 5) < 3 from Fin.lt_def.2 (by simp))
    have hc34 : c 3 < c 4 := hc_strict (show (3 : Fin 5) < 4 from Fin.lt_def.2 (by simp))
    have hnn1 : 0 ≤ natIntervalEr observationPMF 1 (c 1 - 1) := natIntervalEr_nonneg hp _ _
    have hnn2 : 0 ≤ natIntervalEr observationPMF (c 1) (c 2 - 1) := natIntervalEr_nonneg hp _ _
    have hnn3 : 0 ≤ natIntervalEr observationPMF (c 2) (c 3 - 1) := natIntervalEr_nonneg hp _ _
    have hnn4 : 0 ≤ natIntervalEr observationPMF (c 3) (c 4 - 1) := natIntervalEr_nonneg hp _ _
    have hnn5 : 0 ≤ natTailEr observationPMF (c 4) := natTailEr_nonneg hp _
    have hc1_lt4 : c 1 < 4 := by
      by_contra hge
      have hm := natIntervalEr_mono hp le_rfl le_rfl (by omega : 1 ≤ 3) (by omega : 3 ≤ c 1 - 1)
      rw [obs_er_one_three] at hm
      linarith
    have hc1_ne3 : c 1 ≠ 3 := by
      intro hc1_eq
      rw [hc1_eq] at hc_expand hc12
      by_cases hc2_ge5 : 5 ≤ c 2
      · have hm := natIntervalEr_mono hp (by omega : 1 ≤ 3) le_rfl
          (by omega : 3 ≤ 4) (by omega : 4 ≤ c 2 - 1)
        rw [natIntervalEr_pair_dyadic (fun _ hj ↦ observationPMF_ge_three hj)
          (by omega : 3 ≤ 3)] at hm
        rw [show 3 - 1 = 2 by omega, obs_er_one_two] at hc_expand
        norm_num at hm
        have h3 := natIntervalEr_nonneg hp (c 2) (c 3 - 1)
        linarith
      · have hc2_eq : c 2 = 4 := by omega
        rw [hc2_eq] at hc_expand hc23
        rw [show 3 - 1 = 2 by omega, obs_er_one_two, show 4 - 1 = 3 by omega,
          natIntervalEr_self] at hc_expand
        have hb := (obs_three_block_four_bound (by omega : 5 ≤ c 3) hc34).1
        linarith
    have hc1_eq2 : c 1 = 2 := by omega
    rw [hc1_eq2] at hc_expand hc12
    rw [natIntervalEr_self, zero_add] at hc_expand
    have hc2_lt5 : c 2 < 5 := by
      by_contra hge
      have hm := natIntervalEr_mono hp (by omega : 1 ≤ 2) le_rfl
        (by omega : 2 ≤ 4) (by omega : 4 ≤ c 2 - 1)
      rw [obs_er_two_four] at hm
      linarith
    have hc2_ne3 : c 2 ≠ 3 := by
      intro hc2_eq
      rw [hc2_eq] at hc_expand hc23
      rw [natIntervalEr_self, zero_add] at hc_expand
      have hb := obs_three_block_three_ge (by omega : 4 ≤ c 3) hc34
      linarith
    have hc2_eq4 : c 2 = 4 := by omega
    rw [hc2_eq4] at hc_expand hc23
    rw [obs_er_two_three] at hc_expand
    have hcases : (c 3 = 5 ∧ c 4 = 7) ∨ (c 3 = 6 ∧ c 4 = 8) :=
      (obs_three_block_four_bound (by omega : 5 ≤ c 3) hc34).2 (by linarith)
    have hc0_val : c 0 = 1 := hc0
    have ha0 : a 0 = 1 := by
      have hm := (hmeans_block 0 (by simp)).1
      rw [hc0_val, show (⟨(0 : Fin 5).1 + 1, by simp⟩ : Fin 5) = 1 from Fin.ext rfl,
        hc1_eq2, show 2 - 1 = 1 by omega, natIntervalAv_self hp le_rfl] at hm
      norm_num at hm
      exact hm
    have ha1 : a 1 = natIntervalAv observationPMF 2 3 := by
      have hm := (hmeans_block 1 (by simp)).1
      rw [hc1_eq2, show (⟨(1 : Fin 5).1 + 1, by simp⟩ : Fin 5) = 2 from Fin.ext rfl,
        hc2_eq4, show 4 - 1 = 3 by omega] at hm
      exact hm
    rcases hcases with ⟨hc3_eq, hc4_eq⟩ | ⟨hc3_eq, hc4_eq⟩
    · have hc_eq : c = obsCutpointsA := by
        ext i; fin_cases i <;> simp [obsCutpointsA, hc0_val, hc1_eq2, hc2_eq4, hc3_eq, hc4_eq]
      have ha2 : a 2 = 4 := by
        have hm := (hmeans_block 2 (by simp)).1
        rw [hc2_eq4, show (⟨(2 : Fin 5).1 + 1, by simp⟩ : Fin 5) = 3 from Fin.ext rfl,
          hc3_eq, show 5 - 1 = 4 by omega, natIntervalAv_self hp (by omega)] at hm
        norm_num at hm
        exact hm
      have ha3 : a 3 = natIntervalAv observationPMF 5 6 := by
        have hm := (hmeans_block 3 (by simp)).1
        rw [hc3_eq, show (⟨(3 : Fin 5).1 + 1, by simp⟩ : Fin 5) = 4 from Fin.ext rfl,
          hc4_eq, show 7 - 1 = 6 by omega] at hm
        exact hm
      have ha4 : a 4 = natTailAv observationPMF 7 := by
        have hm := hmeans_tail
        rw [show (⟨5 - 1, Nat.sub_lt (by omega : 1 ≤ 5) zero_lt_one⟩ : Fin 5) = 4 from rfl,
          hc4_eq] at hm
        exact hm
      have hα_eq : α = αA := by
        rw [← hα]
        dsimp only [αA]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [ha0, ha1, ha2, ha3, ha4]
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨0, ha0⟩
          · exact ⟨1, ha1⟩
          · exact ⟨2, ha2⟩
          · exact ⟨3, ha3⟩
          · exact ⟨4, ha4⟩
      exact ⟨hq_eq.trans (hc_eq ▸ obsCutpointsA_error), ha0, ha1,
        Or.inl ⟨ha2, ha3, ha4⟩, Or.inl hα_eq⟩
    · have hc_eq : c = obsCutpointsB := by
        ext i; fin_cases i <;> simp [obsCutpointsB, hc0_val, hc1_eq2, hc2_eq4, hc3_eq, hc4_eq]
      have ha2 : a 2 = natIntervalAv observationPMF 4 5 := by
        have hm := (hmeans_block 2 (by simp)).1
        rw [hc2_eq4, show (⟨(2 : Fin 5).1 + 1, by simp⟩ : Fin 5) = 3 from Fin.ext rfl,
          hc3_eq, show 6 - 1 = 5 by omega] at hm
        exact hm
      have ha3 : a 3 = natIntervalAv observationPMF 6 7 := by
        have hm := (hmeans_block 3 (by simp)).1
        rw [hc3_eq, show (⟨(3 : Fin 5).1 + 1, by simp⟩ : Fin 5) = 4 from Fin.ext rfl,
          hc4_eq, show 8 - 1 = 7 by omega] at hm
        exact hm
      have ha4 : a 4 = natTailAv observationPMF 8 := by
        have hm := hmeans_tail
        rw [show (⟨5 - 1, Nat.sub_lt (by omega : 1 ≤ 5) zero_lt_one⟩ : Fin 5) = 4 from rfl,
          hc4_eq] at hm
        exact hm
      have hα_eq : α = αB := by
        rw [← hα]
        dsimp only [αB]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [ha0, ha1, ha2, ha3, ha4]
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨0, ha0⟩
          · exact ⟨1, ha1⟩
          · exact ⟨2, ha2⟩
          · exact ⟨3, ha3⟩
          · exact ⟨4, ha4⟩
      exact ⟨hq_eq.trans (hc_eq ▸ obsCutpointsB_error), ha0, ha1,
        Or.inr ⟨ha2, ha3, ha4⟩, Or.inr hα_eq⟩
  obtain ⟨α₀, hopt₀⟩ := exists_isOptimalNMeans hint (by omega : 1 ≤ 5)
  obtain ⟨a₀, ha₀, hα₀⟩ := exists_strictMono_enum_of_isOptimalNMeans hp hsq hopt₀
  have hq_val : quantizationError 5 P = 29 / 624 := (hclass hopt₀ ha₀ hα₀).1
  have hoptA : IsOptimalNMeans 5 P αA := by
    dsimp only [αA]
    rw [← obsCutpointsA_means_image]
    exact isOptimalNMeans_natCutpointMeans hp hsq (by omega) rfl obsCutpointsA_strictMono
      obsCutpointsA_sep (hq_val.trans obsCutpointsA_error.symm)
  have hoptB : IsOptimalNMeans 5 P αB := by
    dsimp only [αB]
    rw [← obsCutpointsB_means_image]
    exact isOptimalNMeans_natCutpointMeans hp hsq (by omega) rfl obsCutpointsB_strictMono
      obsCutpointsB_sep (hq_val.trans obsCutpointsB_error.symm)
  exact ⟨hq_val, hoptA, hoptB, fun hopt ha hα ↦ (hclass hopt ha hα).2⟩

/-- **Remark (`main.tex` lines 702–704)**: although `observationPMF j = 2⁻¹ ^ j` for all `j ≥ 3`
and `n = 5 ≥ 3 + 2`, there exists an optimal set of `5`-means of `natPosMeasure observationPMF`
whose strictly increasing enumeration `a : Fin 5 → ℝ` has `a 1 = 77 / 26 ≠ 2`, showing that
Conjecture 1.5 (`DyadicPrefixPermConjecture`) fails when the initial weights are not a
permutation of `{2⁻¹, ..., 2⁻¹ ^ (k - 1)}`. -/
theorem remark_prop51_counterexample_nonperm :
    (∀ j : ℕ, 3 ≤ j → observationPMF j = (2 : ℝ)⁻¹ ^ j) ∧
      3 + 2 ≤ 5 ∧
      ∃ (α : Finset ℝ) (a : Fin 5 → ℝ),
        IsOptimalNMeans 5 (natPosMeasure observationPMF) α ∧
          StrictMono a ∧
          Finset.univ.image a = α ∧
          a 1 = 77 / 26 ∧
          a 1 ≠ (1 + 1 : ℝ) := by
  refine ⟨fun _ hj ↦ observationPMF_ge_three hj, by omega, ?_⟩
  obtain ⟨_, hoptA, _, hclass⟩ := prop_observation_five_means
  obtain ⟨a, ha, hα⟩ := exists_strictMono_enum_of_isOptimalNMeans
    isPosNatPMF_observationPMF summable_mul_sq_observationPMF hoptA
  have ha1 : a 1 = 77 / 26 := (hclass hoptA ha hα).2.1.trans obs_av_two_three
  exact ⟨_, a, hoptA, ha, hα, ha1, by rw [ha1]; norm_num⟩

end Papers.arxiv_2305_02372
