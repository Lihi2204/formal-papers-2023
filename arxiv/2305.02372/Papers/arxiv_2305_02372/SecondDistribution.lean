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
# Verification of Conjecture 1.5 for the Second Distribution (`arXiv:2305.02372`)

Formalizes Subsection 3.3 of `arXiv:2305.02372` (`\label{subsection112}`, `\label{prop2.2}`,
`\label{rem2}`) for the order-`4` dyadic prefix-permutation distribution with
`(p₁, p₂, p₃) = (1/2³, 1/2², 1/2)` and `p_j = 2⁻¹ ^ j` for `j ≥ 4`.

## Main declarations

- `Papers.arxiv_2305_02372.distTwoPMF`: Probability mass function of the second distribution.
- `Papers.arxiv_2305_02372.isDyadicPrefixPermPMF_distTwoPMF`: Verification that `distTwoPMF` is an
  order-`4` dyadic prefix-permutation probability mass function.
- `Papers.arxiv_2305_02372.prop_distTwo_prefix_fixed`: Every optimal set of `n`-means (`n ≥ 6`)
  has ordered prefix `a i = i + 1` for `i < n - 3` (`\label{prop2.2}`).
- `Papers.arxiv_2305_02372.prop_distTwo_prefix_subset`: Set-membership form of Proposition 3.3.1
  (`\label{prop2.2}`).
- `Papers.arxiv_2305_02372.remark_distTwo_verifies_conjecture`: Unconditional verification of
  Conjecture 1.5 for `k = 4` and `p = distTwoPMF` (`\label{rem2}`).

## Source correspondence

- `main.tex`, Subsection 3.3 (`\label{subsection112}`,
  `\label{prop2.2}`, `\label{rem2}`, lines 412–445).
-/

public section

namespace Papers.arxiv_2305_02372

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### 1. Definition and PMF verification (`\label{subsection112}`) -/

/-- Probability mass function of the second dyadic prefix-permutation distribution (`k = 4`),
assigning weights `(1/8, 1/4, 1/2)` to `(1, 2, 3)` and `2⁻¹ ^ j` to `j ≥ 4`. -/
@[expose] noncomputable def distTwoPMF (j : ℕ) : ℝ :=
  if j = 0 then 0
  else if j = 1 then 1 / 8
  else if j = 2 then 1 / 4
  else if j = 3 then 1 / 2
  else (2 : ℝ)⁻¹ ^ j

/-- Definitional unfolding of `distTwoPMF`. -/
theorem distTwoPMF_def (j : ℕ) :
    distTwoPMF j =
      if j = 0 then 0
      else if j = 1 then 1 / 8
      else if j = 2 then 1 / 4
      else if j = 3 then 1 / 2
      else (2 : ℝ)⁻¹ ^ j := rfl

/-- `distTwoPMF` vanishes at `0`. -/
@[simp]
theorem distTwoPMF_zero : distTwoPMF 0 = 0 := by
  simp [distTwoPMF_def]

/-- `distTwoPMF` evaluates to `1 / 8` at `1`. -/
@[simp]
theorem distTwoPMF_one : distTwoPMF 1 = 1 / 8 := by
  simp [distTwoPMF_def]

/-- `distTwoPMF` evaluates to `1 / 4` at `2`. -/
@[simp]
theorem distTwoPMF_two : distTwoPMF 2 = 1 / 4 := by
  simp [distTwoPMF_def]

/-- `distTwoPMF` evaluates to `1 / 2` at `3`. -/
@[simp]
theorem distTwoPMF_three : distTwoPMF 3 = 1 / 2 := by
  simp [distTwoPMF_def]

/-- `distTwoPMF` agrees with `2⁻¹ ^ j` for all `j ≥ 4`. -/
theorem distTwoPMF_ge_four {j : ℕ} (hj : 4 ≤ j) : distTwoPMF j = (2 : ℝ)⁻¹ ^ j := by
  rw [distTwoPMF_def, ite_eq_right_iff.2 (by omega), ite_eq_right_iff.2 (by omega),
    ite_eq_right_iff.2 (by omega), ite_eq_right_iff.2 (by omega)]

/-- `distTwoPMF` is an order-`4` dyadic prefix-permutation probability mass function via the
transposition swapping `0` and `2` in `Fin 3`. -/
theorem isDyadicPrefixPermPMF_distTwoPMF : IsDyadicPrefixPermPMF 4 distTwoPMF := by
  refine ⟨by norm_num, distTwoPMF_zero, ⟨Equiv.swap (0 : Fin 3) (2 : Fin 3), fun i ↦ ?_⟩,
    fun j hj ↦ distTwoPMF_ge_four hj⟩
  fin_cases i <;>
    simp [Equiv.swap_apply_def, distTwoPMF_one, distTwoPMF_two, distTwoPMF_three] <;>
    norm_num

private lemma distTwoPMF_isPosNatPMF : IsPosNatPMF distTwoPMF :=
  isDyadicPrefixPermPMF_distTwoPMF.isPosNatPMF

private lemma distTwoPMF_summable_sq : Summable fun j : ℕ ↦ distTwoPMF j * (j : ℝ) ^ 2 :=
  isDyadicPrefixPermPMF_distTwoPMF.summable_mul_sq

private lemma distTwoPMF_four : distTwoPMF 4 = 1 / 16 := by
  rw [distTwoPMF_ge_four le_rfl]; norm_num

private lemma distTwo_sum_Icc_two (f : ℕ → ℝ) (a : ℕ) :
    ∑ j ∈ Finset.Icc a (a + 1), f j = f a + f (a + 1) := by
  rw [Finset.sum_Icc_succ_top (Nat.le_succ a), Finset.Icc_self, Finset.sum_singleton]

private lemma distTwo_er_1_2 : natIntervalEr distTwoPMF 1 2 = 1 / 12 := by
  have hav : natIntervalAv distTwoPMF 1 2 = 5 / 3 := by
    rw [natIntervalAv_def, distTwo_sum_Icc_two, distTwo_sum_Icc_two]
    norm_num [distTwoPMF_one, distTwoPMF_two]
  rw [natIntervalEr_def, distTwo_sum_Icc_two, hav]
  norm_num [distTwoPMF_one, distTwoPMF_two]

private lemma distTwo_er_2_3 : natIntervalEr distTwoPMF 2 3 = 1 / 6 := by
  have hav : natIntervalAv distTwoPMF 2 3 = 8 / 3 := by
    rw [natIntervalAv_def, distTwo_sum_Icc_two, distTwo_sum_Icc_two]
    norm_num [distTwoPMF_two, distTwoPMF_three]
  rw [natIntervalEr_def, distTwo_sum_Icc_two, hav]
  norm_num [distTwoPMF_two, distTwoPMF_three]

private lemma distTwo_er_3_4 : natIntervalEr distTwoPMF 3 4 = 1 / 18 := by
  have hav : natIntervalAv distTwoPMF 3 4 = 28 / 9 := by
    rw [natIntervalAv_def, distTwo_sum_Icc_two, distTwo_sum_Icc_two]
    norm_num [distTwoPMF_three, distTwoPMF_four]
  rw [natIntervalEr_def, distTwo_sum_Icc_two, hav]
  norm_num [distTwoPMF_three, distTwoPMF_four]

/-! ### 2. Verification of Conjecture 1.5 (`\label{prop2.2}` and `\label{rem2}`) -/

/-- **Proposition 3.3.1** (`\label{prop2.2}`): for every `n ≥ 6`, every optimal set of `n`-means `α`
of `natPosMeasure distTwoPMF`, and every strictly increasing enumeration `a : Fin n → ℝ` of `α`,
the first `n - 3` optimal quantizers satisfy `a i = i + 1`. -/
theorem prop_distTwo_prefix_fixed {n : ℕ} (hn : 6 ≤ n) {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (natPosMeasure distTwoPMF) α) {a : Fin n → ℝ}
    (ha : StrictMono a) (hα : Finset.univ.image a = α) :
    ∀ i : Fin n, i.1 < n - 3 → a i = (i.1 + 1 : ℝ) := by
  have hp := distTwoPMF_isPosNatPMF
  have hsq := distTwoPMF_summable_sq
  have hdy : ∀ j : ℕ, 4 ≤ j → distTwoPMF j = (2 : ℝ)⁻¹ ^ j := fun _ hj ↦ distTwoPMF_ge_four hj
  have hub : quantizationError n (natPosMeasure distTwoPMF) ≤
      (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) :=
    (tail_dyadic_optimal_classification hp (k := 4) (by norm_num) hdy (by omega)).1
  obtain ⟨c, ⟨hc0, hc_strict, _, _, hmeans, _, _, hq_eq, _⟩, _⟩ :=
    exists_cutpoints_of_isOptimalNMeans_natPosMeasure hp hsq (by omega : 1 ≤ n) hopt ha hα
  have hterm_lt : ∀ r : ℕ, ∀ hr : r + 1 < n,
      natIntervalEr distTwoPMF (c ⟨r, by omega⟩) (c ⟨r + 1, hr⟩ - 1) <
        natCutpointError distTwoPMF n c := by
    intro r hr
    rw [natCutpointError_eq (by omega : 1 ≤ n)]
    have hle_sum : natIntervalEr distTwoPMF (c ⟨r, by omega⟩) (c ⟨r + 1, hr⟩ - 1) ≤
        ∑ i : Fin (n - 1),
          natIntervalEr distTwoPMF (c ⟨i.1, by omega⟩) (c ⟨i.1 + 1, by omega⟩ - 1) :=
      Finset.single_le_sum
        (fun i _ ↦ natIntervalEr_nonneg hp (c ⟨i.1, by omega⟩) (c ⟨i.1 + 1, by omega⟩ - 1))
        (Finset.mem_univ (⟨r, by omega⟩ : Fin (n - 1)))
    have hc_last : 1 ≤ c ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
      have h := hc_strict.monotone (show (⟨0, by omega⟩ : Fin n) ≤
        ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ from Fin.le_def.2 (Nat.zero_le _))
      rw [hc0] at h
      exact h
    have htail_pos : 0 < natTailEr distTwoPMF (c ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩) :=
      natTailEr_pos hp hsq hc_last
    linarith
  have hc_pref : ∀ r : ℕ, ∀ hr : r ≤ n - 3, c ⟨r, by omega⟩ = r + 1 := by
    intro r
    induction r with
    | zero =>
        intro _
        rw [show (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ from rfl, hc0]
    | succ r ih =>
        intro hr
        have hcr : c ⟨r, by omega⟩ = r + 1 := ih (by omega)
        have hstrict : c ⟨r, by omega⟩ < c ⟨r + 1, by omega⟩ :=
          hc_strict (Fin.lt_def.2 (by simp))
        by_contra hne
        have hge3 : r + 3 ≤ c ⟨r + 1, by omega⟩ := by omega
        have hmono := natIntervalEr_mono hp (by omega : 1 ≤ r + 1) le_rfl
          (by omega : r + 1 ≤ r + 2) (by omega : r + 2 ≤ c ⟨r + 1, by omega⟩ - 1)
        have hlt_err := hterm_lt r (by omega)
        rw [hcr, ← hq_eq] at hlt_err
        have hbound_pair : (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) ≤
            natIntervalEr distTwoPMF (r + 1) (r + 2) := by
          rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r by omega) with rfl | rfl | rfl | hr3
          · rw [distTwo_er_1_2]
            have hp5 : (2 : ℝ)⁻¹ ^ (n - 1) ≤ (2 : ℝ)⁻¹ ^ 5 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            nlinarith [show ((2 : ℝ)⁻¹ ^ 5) = 1 / 32 by norm_num]
          · rw [distTwo_er_2_3]
            have hp5 : (2 : ℝ)⁻¹ ^ (n - 1) ≤ (2 : ℝ)⁻¹ ^ 5 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            nlinarith [show ((2 : ℝ)⁻¹ ^ 5) = 1 / 32 by norm_num]
          · rw [distTwo_er_3_4]
            have hp5 : (2 : ℝ)⁻¹ ^ (n - 1) ≤ (2 : ℝ)⁻¹ ^ 5 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            nlinarith [show ((2 : ℝ)⁻¹ ^ 5) = 1 / 32 by norm_num]
          · rw [show r + 2 = (r + 1) + 1 by omega,
              natIntervalEr_pair_dyadic hdy (by omega : 4 ≤ r + 1)]
            have hp_le : (2 : ℝ)⁻¹ ^ (n - 1) ≤ (2 : ℝ)⁻¹ ^ ((r + 1) + 2) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            rw [pow_add] at hp_le
            nlinarith [show ((2 : ℝ)⁻¹ ^ 2) = 1 / 4 by norm_num]
        linarith
  intro i hi
  have hi_lt : i.1 + 1 < n := by omega
  have hm := (hmeans i hi_lt).1
  have hci : c i = i.1 + 1 := hc_pref i.1 (by omega)
  rw [hci, hc_pref (i.1 + 1) (by omega), show i.1 + 1 + 1 - 1 = i.1 + 1 by omega,
    natIntervalAv_self hp (by omega)] at hm
  rw [hm]
  push_cast
  ring

/-- Set-membership form of Proposition 3.3.1 (`\label{prop2.2}`): every optimal set of `n`-means
(`n ≥ 6`) for `natPosMeasure distTwoPMF` contains `{1, ..., n - 3}`. -/
theorem prop_distTwo_prefix_subset {n : ℕ} (hn : 6 ≤ n) {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (natPosMeasure distTwoPMF) α) :
    ∀ j : ℕ, 1 ≤ j → j ≤ n - 3 → (j : ℝ) ∈ α := by
  obtain ⟨a, ha, hα⟩ := exists_strictMono_enum_of_isOptimalNMeans distTwoPMF_isPosNatPMF
    distTwoPMF_summable_sq hopt
  intro j hj1 hj2
  have hidx : j - 1 < n := by omega
  have heq := prop_distTwo_prefix_fixed hn hopt ha hα ⟨j - 1, hidx⟩ (by simp; omega)
  simp only at heq
  rw [show ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) by
    have : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
    exact_mod_cast this] at heq
  rw [← hα, ← heq]
  exact Finset.mem_image_of_mem a (Finset.mem_univ _)

/-- **Remark 3.3.2** (`\label{rem2}`): Conjecture 1.5 (`DyadicPrefixPermConjecture`) holds
unconditionally for `k = 4`, `p = distTwoPMF`, and every `n ≥ 4 + 2`. -/
theorem remark_distTwo_verifies_conjecture {n : ℕ} (hn : 4 + 2 ≤ n) {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (natPosMeasure distTwoPMF) α) {a : Fin n → ℝ}
    (ha : StrictMono a) (hα : Finset.univ.image a = α) :
    ∀ i : Fin n, i.1 < n - 3 → a i = (i.1 + 1 : ℝ) :=
  prop_distTwo_prefix_fixed (by omega) hopt ha hα

end Papers.arxiv_2305_02372
