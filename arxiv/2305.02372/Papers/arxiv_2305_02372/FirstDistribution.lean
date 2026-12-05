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
# Verification of Conjecture 1.5 for the First Distribution (`arXiv:2305.02372`)

Formalizes Section 3.2 of `arXiv:2305.02372` for the probability distribution on `{1, 2, ...}`
with `k = 3`, initial weights `(p 1, p 2) = (1 / 4, 1 / 2)`, and dyadic tail `p j = 2⁻¹ ^ j`
for `j ≥ 3`. Establishes that every optimal set of `n`-means (`n ≥ 5`) fixes `{1, ..., n - 3}`
(`prop_distOne_prefix_fixed`, `prop_distOne_prefix_subset`), verifying Conjecture 1.5 for this
distribution (`remark_distOne_verifies_conjecture`).

## Main declarations

- `Papers.arxiv_2305_02372.distOnePMF`: Probability mass function
  `(1 / 4) δ₁ + (1 / 2) δ₂ + ∑_{j ≥ 3} 2⁻¹ ^ j δ_j`.
- `Papers.arxiv_2305_02372.isDyadicPrefixPermPMF_distOnePMF`: Verification of
  `IsDyadicPrefixPermPMF 3 distOnePMF`.
- `Papers.arxiv_2305_02372.prop_distOne_prefix_fixed`: Proposition 3.2.1 (`\label{prop2.1}`)
  showing `{1, ..., n - 3}` are the first `n - 3` optimal quantizers for `n ≥ 5`.
- `Papers.arxiv_2305_02372.prop_distOne_prefix_subset`: Set-membership form of Proposition 3.2.1
  (`\label{prop2.1}`).
- `Papers.arxiv_2305_02372.remark_distOne_verifies_conjecture`: Remark 3.2.2 (`\label{rem1}`)
  verifying Conjecture 1.5 for `k = 3` and `distOnePMF`.

## Source correspondence

- `main.tex`, Section 3.2 (`\label{subsection111}`,
  `\label{prop2.1}`, `\label{rem1}`, lines 369–409).
-/

public section

namespace Papers.arxiv_2305_02372

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### 1. Definition and PMF verification (`\label{subsection111}`) -/

/-- Probability mass function on `ℕ` for the first distribution (`k = 3`,
`(p 1, p 2) = (1 / 4, 1 / 2)`, `p j = 2⁻¹ ^ j` for `j ≥ 3`). -/
@[expose] noncomputable def distOnePMF (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then 1 / 4 else if j = 2 then 1 / 2 else (2 : ℝ)⁻¹ ^ j

/-- Definitional unfolding of `distOnePMF`. -/
theorem distOnePMF_def (j : ℕ) :
    distOnePMF j =
      if j = 0 then 0 else if j = 1 then 1 / 4 else if j = 2 then 1 / 2 else (2 : ℝ)⁻¹ ^ j :=
  rfl

/-- Evaluation of `distOnePMF` at `0`. -/
@[simp, grind =]
theorem distOnePMF_zero : distOnePMF 0 = 0 := by
  simp [distOnePMF_def]

/-- Evaluation of `distOnePMF` at `1`. -/
@[simp, grind =]
theorem distOnePMF_one : distOnePMF 1 = 1 / 4 := by
  simp [distOnePMF_def]

/-- Evaluation of `distOnePMF` at `2`. -/
@[simp, grind =]
theorem distOnePMF_two : distOnePMF 2 = 1 / 2 := by
  simp [distOnePMF_def]

/-- Evaluation of `distOnePMF` on the dyadic tail `j ≥ 3`. -/
@[grind =]
theorem distOnePMF_ge_three {j : ℕ} (hj : 3 ≤ j) : distOnePMF j = (2 : ℝ)⁻¹ ^ j := by
  rw [distOnePMF_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega)]

/-- `distOnePMF` is a dyadic prefix-permutation PMF of order `k = 3` via the swap `(0 1)` on
`Fin 2`. -/
theorem isDyadicPrefixPermPMF_distOnePMF : IsDyadicPrefixPermPMF 3 distOnePMF := by
  refine ⟨by omega, distOnePMF_zero, ⟨Equiv.swap (0 : Fin 2) (1 : Fin 2), fun i ↦ ?_⟩,
    fun j hj ↦ distOnePMF_ge_three hj⟩
  fin_cases i
  · simp [distOnePMF_one]
    norm_num
  · simp [distOnePMF_two]

private lemma isPosNatPMF_distOnePMF : IsPosNatPMF distOnePMF :=
  isDyadicPrefixPermPMF_distOnePMF.isPosNatPMF

private lemma summable_mul_sq_distOnePMF :
    Summable fun j : ℕ ↦ distOnePMF j * (j : ℝ) ^ 2 :=
  isDyadicPrefixPermPMF_distOnePMF.summable_mul_sq

/-! ### 2. Prefix error bounds for `distOnePMF` -/

private lemma distOne_er_1_2 : natIntervalEr distOnePMF 1 2 = 1 / 6 := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hav : natIntervalAv distOnePMF 1 2 = 5 / 3 := by
    rw [natIntervalAv_def, hIcc]
    simp only [Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), distOnePMF_one, distOnePMF_two]
    norm_num
  rw [natIntervalEr_def, hav, hIcc]
  simp only [Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), distOnePMF_one, distOnePMF_two]
  norm_num

private lemma distOne_er_2_3 : natIntervalEr distOnePMF 2 3 = 1 / 10 := by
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

private lemma natIntervalEr_lt_natCutpointError {p : ℕ → ℝ} (hp : IsPosNatPMF p)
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

/-! ### 3. Verification of Conjecture 1.5 for `distOnePMF` (`\label{prop2.1}`, `\label{rem1}`) -/

/-- **Proposition 3.2.1 (`\label{prop2.1}`)**: for every `n ≥ 5`, every optimal set of `n`-means
`α` of `natPosMeasure distOnePMF`, and every strictly increasing enumeration `a : Fin n → ℝ` of
`α`, the initial `n - 3` optimal quantizers satisfy `a i = i + 1` (`1, 2, ..., n - 3`). -/
theorem prop_distOne_prefix_fixed {n : ℕ} (hn : 5 ≤ n) {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (natPosMeasure distOnePMF) α) {a : Fin n → ℝ}
    (ha : StrictMono a) (hα : Finset.univ.image a = α) :
    ∀ i : Fin n, i.1 < n - 3 → a i = (i.1 + 1 : ℝ) := by
  have hp := isPosNatPMF_distOnePMF
  have hsq := summable_mul_sq_distOnePMF
  have hdy : ∀ j : ℕ, 3 ≤ j → distOnePMF j = (2 : ℝ)⁻¹ ^ j := fun _ hj ↦ distOnePMF_ge_three hj
  have hq_ub : quantizationError n (natPosMeasure distOnePMF) ≤
      (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) :=
    (tail_dyadic_optimal_classification hp (by omega : 1 ≤ 3) hdy (by omega : 3 + 2 ≤ n)).1
  have hpow_le : (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) ≤ 1 / 12 := by
    have h1 : (2 : ℝ)⁻¹ ^ (n - 1) ≤ (2 : ℝ)⁻¹ ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith
  obtain ⟨c, ⟨hc0, hc_strict, _, _, hmeans_block, _, _, hq_eq, _⟩, _⟩ :=
    exists_cutpoints_of_isOptimalNMeans_natPosMeasure hp hsq (by omega : 1 ≤ n) hopt ha hα
  have : NeZero n := ⟨by omega⟩
  have hc1 : ∀ k : Fin n, 1 ≤ c k := fun k ↦ by
    have h := hc_strict.monotone (Fin.zero_le k)
    rwa [show (0 : Fin n) = ⟨0, by omega⟩ from rfl, hc0] at h
  have hc_pref : ∀ r : ℕ, ∀ hr : r ≤ n - 3, c ⟨r, by omega⟩ = r + 1 := by
    intro r
    induction r with
    | zero =>
        intro _
        exact hc0
    | succ r ih =>
        intro hr
        have hcr : c ⟨r, by omega⟩ = r + 1 := ih (by omega)
        have hlt : c ⟨r, by omega⟩ < c ⟨r + 1, by omega⟩ :=
          hc_strict (Fin.lt_def.2 (by simp))
        rw [hcr] at hlt
        by_contra hne
        have hge : r + 2 ≤ c ⟨r + 1, by omega⟩ - 1 := by omega
        have hstrict_err := natIntervalEr_lt_natCutpointError hp hsq (by omega : 1 ≤ n) c hc1
          ⟨r, by omega⟩
        simp only at hstrict_err
        rw [hcr, ← hq_eq] at hstrict_err
        have hmono := natIntervalEr_mono hp (by omega : 1 ≤ r + 1) le_rfl
          (by omega : r + 1 ≤ r + 2) hge
        rcases Nat.eq_zero_or_pos r with rfl | hr1
        · rw [distOne_er_1_2] at hmono
          linarith
        · rcases Nat.eq_or_lt_of_le hr1 with rfl | hr2
          · rw [distOne_er_2_3] at hmono
            linarith
          · rw [natIntervalEr_pair_dyadic hdy (by omega : 3 ≤ r + 1)] at hmono
            have hpow_r : (2 : ℝ)⁻¹ ^ (n - 3) ≤ (2 : ℝ)⁻¹ ^ (r + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hpow_rel : (2 : ℝ)⁻¹ ^ (n - 3) / 3 = (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) := by
              rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
              norm_num
              ring
            linarith
  intro i hi
  have hci : c i = i.1 + 1 := by
    have h := hc_pref i.1 (by omega)
    simpa using h
  have hci1 : c ⟨i.1 + 1, by omega⟩ = i.1 + 2 := hc_pref (i.1 + 1) (by omega)
  rw [(hmeans_block i (by omega)).1, hci, hci1, show i.1 + 2 - 1 = i.1 + 1 by omega,
    natIntervalAv_self hp (by omega)]
  push_cast
  ring

/-- Set-membership form of Proposition 3.2.1 (`\label{prop2.1}`): every optimal set of `n`-means
(`n ≥ 5`) for `natPosMeasure distOnePMF` contains `{1, ..., n - 3}`. -/
theorem prop_distOne_prefix_subset {n : ℕ} (hn : 5 ≤ n) {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (natPosMeasure distOnePMF) α) :
    ∀ j : ℕ, 1 ≤ j → j ≤ n - 3 → (j : ℝ) ∈ α := by
  obtain ⟨a, ha, hα⟩ := exists_strictMono_enum_of_isOptimalNMeans isPosNatPMF_distOnePMF
    summable_mul_sq_distOnePMF hopt
  intro j hj1 hj2
  have hidx : j - 1 < n := by omega
  have heq := prop_distOne_prefix_fixed hn hopt ha hα ⟨j - 1, hidx⟩ (by simp; omega)
  simp only at heq
  rw [show ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) by
    have : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
    exact_mod_cast this] at heq
  rw [← hα, ← heq]
  exact Finset.mem_image_of_mem a (Finset.mem_univ _)

/-- **Remark 3.2.2 (`\label{rem1}`)**: Conjecture 1.5 (`DyadicPrefixPermConjecture`) holds
unconditionally for `k = 3` and `p = distOnePMF`. -/
theorem remark_distOne_verifies_conjecture :
    ∀ (n : ℕ), 3 + 2 ≤ n →
      ∀ (α : Finset ℝ), IsOptimalNMeans n (natPosMeasure distOnePMF) α →
        ∀ (a : Fin n → ℝ), StrictMono a → Finset.univ.image a = α →
          ∀ i : Fin n, i.1 < n - 3 → a i = (i.1 + 1 : ℝ) :=
  fun _ hn _ hopt _ ha hα i hi ↦ prop_distOne_prefix_fixed (by omega) hopt ha hα i hi

end Papers.arxiv_2305_02372
