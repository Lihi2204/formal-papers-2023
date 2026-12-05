module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Ignaz Rutter, "Constrained
   Planarity in Practice -- Engineering the Synchronized Planarity Algorithm", arXiv:2310.20632,
   https://arxiv.org/abs/2310.20632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Statistical Significance: Binomial Sign Test with Advantages

Formalizes the statistical testing methodology in Section 6.2 (`main.tex:855-871`) of Fink and
Rutter, *"Constrained Planarity in Practice -- Engineering the Synchronized Planarity Algorithm"*
(`arXiv:2310.20632`), following Radermacher's binomial sign test with advantages (`[rad-ggd-20]`),
built directly on Mathlib's `ProbabilityTheory.binomial` measure.

## Main definitions

- `Papers.arxiv_2310_20632.binomialUpperTail`: upper-tail probability `P[X ≥ k]` under
  `ProbabilityTheory.binomial n p`.
- `Papers.arxiv_2310_20632.binomialLowerTail`: lower-tail probability `P[X ≤ k]` under
  `ProbabilityTheory.binomial n p` (matching the literal phrasing "at most `k` successes" in
  `main.tex:863`).
- `Papers.arxiv_2310_20632.advantageCount`: number of benchmark instances `G ∈ S` where
  algorithm `A` beats algorithm `B` by factor `Δ`, i.e., `fA G * Δ < fB G` (`main.tex:860`).
- `Papers.arxiv_2310_20632.discountedAdvantage`: sharp repaired advantage discount
  `max 1 (c * Δ')` for `main.tex:870` (versus literal `min 1 (c * Δ')`).

## Main results

- `Papers.arxiv_2310_20632.binomialUpperTail_mono_prob`: stochastic monotonicity of the binomial
  upper tail in the success probability `π ≤ p`.
- `Papers.arxiv_2310_20632.binomialSignTest_typeI_error_le`: exact Type-I error control `≤ α`
  uniformly over the composite null hypothesis `π ≤ p` (`main.tex:861-864`).
- `Papers.arxiv_2310_20632.discountedAdvantage_increases_power`: discounting `Δ'` via
  `max 1 (c * Δ')` preserves `1 ≤ Δ ≤ Δ'`, increases the success count, and reduces the upper-tail
  `p`-value (`main.tex:870`).
- `Papers.arxiv_2310_20632.literalLowerTail_counterexample_L863` and
  `Papers.arxiv_2310_20632.literalDiscount_counterexample_L870`: compiling witnesses for the two
  statement discrepancies in `main.tex:863` and `main.tex:870` documented in
  `Papers/arxiv_2310_20632/README.md`.
-/

public section

namespace Papers.arxiv_2310_20632

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Binomial Tail Probabilities and Exact Stochastic Monotonicity -/

section BinomialTails

/-- Real-valued binomial upper-tail sum `∑_{i ≥ k} C(n, i) p^i (1 - p)^(n - i)`. -/
def binomialUpperTailReal (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), if k ≤ i then (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) else 0

/-- The **binomial upper-tail probability** `P[X ≥ k]` for `X ~ ProbabilityTheory.binomial n p`
(`main.tex:862-864`). -/
noncomputable def binomialUpperTail (n k : ℕ) (p : unitInterval) : ℝ≥0∞ :=
  ProbabilityTheory.binomial n p (Set.Ici k)

/-- The **binomial lower-tail probability** `P[X ≤ k]` for `X ~ ProbabilityTheory.binomial n p`
(matching the literal phrasing "at most `k` successes" in `main.tex:863`). -/
noncomputable def binomialLowerTail (n k : ℕ) (p : unitInterval) : ℝ≥0∞ :=
  ProbabilityTheory.binomial n p (Set.Iic k)

private lemma binomialUpperTailReal_zero (n : ℕ) (p : ℝ) :
    binomialUpperTailReal n 0 p = 1 := by
  unfold binomialUpperTailReal
  simp only [Nat.zero_le, ↓reduceIte]
  have h : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) =
      (p + (1 - p)) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h]
  have hsum : p + (1 - p) = 1 := by ring
  rw [hsum, one_pow]

private lemma binomialUpperTailReal_eq_zero_of_lt {n k : ℕ} (hk : n < k) (p : ℝ) :
    binomialUpperTailReal n k p = 0 := by
  unfold binomialUpperTailReal
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hilt : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_of_lt hk)
  simp [not_le.mpr hilt]

private lemma binomialUpperTailReal_anti_k (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialUpperTailReal n k₂ p ≤ binomialUpperTailReal n k₁ p := by
  unfold binomialUpperTailReal
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h2 : k₂ ≤ i
  · simp [le_trans hk h2, h2]
  · by_cases h1 : k₁ ≤ i
    · simp only [h1, h2, ↓reduceIte]
      have hsub : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      positivity
    · simp only [h1, h2, ↓reduceIte, le_rfl]

private lemma binomialUpperTailReal_succ (n k : ℕ) (p : ℝ) :
    binomialUpperTailReal (n + 1) (k + 1) p =
      (1 - p) * binomialUpperTailReal n (k + 1) p + p * binomialUpperTailReal n k p := by
  unfold binomialUpperTailReal
  rw [Finset.sum_range_succ']
  have h0 : ¬ k + 1 ≤ 0 := by omega
  simp only [h0, ↓reduceIte, add_zero]
  have hsplit :
      ∑ i ∈ Finset.range (n + 1),
        (if k + 1 ≤ i + 1 then
          ((n + 1).choose (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (n + 1 - (i + 1))
        else 0) =
      ∑ i ∈ Finset.range (n + 1),
        ((if k + 1 ≤ i + 1 then
            (n.choose i : ℝ) * p ^ (i + 1) * (1 - p) ^ (n - i)
          else 0) +
         (if k + 1 ≤ i + 1 then
            (n.choose (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (n - i)
          else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
      ring
    · ring
  rw [hsplit, Finset.sum_add_distrib]
  have h1 :
      ∑ i ∈ Finset.range (n + 1),
        (if k + 1 ≤ i + 1 then (n.choose i : ℝ) * p ^ (i + 1) * (1 - p) ^ (n - i) else 0) =
      p * ∑ i ∈ Finset.range (n + 1),
        (if k ≤ i then (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Nat.add_le_add_iff_right]
    split_ifs
    · rw [pow_succ]; ring
    · ring
  have h2 :
      ∑ i ∈ Finset.range (n + 1),
        (if k + 1 ≤ i + 1 then
          (n.choose (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (n - i)
        else 0) =
      (1 - p) * ∑ j ∈ Finset.range (n + 1),
        (if k + 1 ≤ j then (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) else 0) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero]
    simp only [zero_mul, ite_self, add_zero]
    rw [Finset.sum_range_succ' (f := fun j ↦
      if k + 1 ≤ j then (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) else 0)]
    simp only [h0, ↓reduceIte, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i < n := Finset.mem_range.mp hi
    split_ifs
    · have hsub : n - i = (n - (i + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · ring
  rw [h1, h2]
  ring

/-- **Stochastic monotonicity of the real binomial upper tail**: for `0 ≤ π ≤ p ≤ 1`,
`P_{Bin(n, π)}[X ≥ k] ≤ P_{Bin(n, p)}[X ≥ k]`. -/
theorem binomialUpperTailReal_mono_prob (n k : ℕ) {π p : ℝ} (hπ0 : 0 ≤ π) (hπp : π ≤ p)
    (hp1 : p ≤ 1) :
    binomialUpperTailReal n k π ≤ binomialUpperTailReal n k p := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [binomialUpperTailReal_zero, binomialUpperTailReal_zero]
    | succ m =>
      rw [binomialUpperTailReal_eq_zero_of_lt (Nat.zero_lt_succ m),
        binomialUpperTailReal_eq_zero_of_lt (Nat.zero_lt_succ m)]
  | succ n ih =>
    cases k with
    | zero => rw [binomialUpperTailReal_zero, binomialUpperTailReal_zero]
    | succ k =>
      rw [binomialUpperTailReal_succ, binomialUpperTailReal_succ]
      have h1 : binomialUpperTailReal n (k + 1) π ≤ binomialUpperTailReal n (k + 1) p :=
        ih (k + 1)
      have h2 : binomialUpperTailReal n k π ≤ binomialUpperTailReal n k p := ih k
      have h3 : binomialUpperTailReal n (k + 1) p ≤ binomialUpperTailReal n k p :=
        binomialUpperTailReal_anti_k n (Nat.le_succ k) (le_trans hπ0 hπp) hp1
      have hπ1 : π ≤ 1 := le_trans hπp hp1
      nlinarith

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Exact bridge between `binomialUpperTail` (on `ProbabilityTheory.binomial`) and
`binomialUpperTailReal`. -/
theorem binomialUpperTail_eq_ofReal (n k : ℕ) (p : unitInterval) :
    binomialUpperTail n k p = ENNReal.ofReal (binomialUpperTailReal n k p) := by
  unfold binomialUpperTail binomialUpperTailReal
  rw [ProbabilityTheory.binomial_eq_sum_dirac, measure_finset_sum_apply,
    ENNReal.ofReal_sum_of_nonneg]
  · rw [Nat.range_succ_eq_Iic]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_apply, Set.mem_Ici, Pi.one_apply]
    split_ifs <;> simp
  · intro i _
    split_ifs
    · exact ProbabilityTheory.binomial_nonneg
    · exact le_rfl

/-- **Stochastic monotonicity of `ProbabilityTheory.binomial` upper tails**: increasing the success
probability from `π` to `p` (`π ≤ p`) weakly increases `P[X ≥ k]`. -/
theorem binomialUpperTail_mono_prob (n k : ℕ) {π p : unitInterval} (hπp : π ≤ p) :
    binomialUpperTail n k π ≤ binomialUpperTail n k p := by
  rw [binomialUpperTail_eq_ofReal, binomialUpperTail_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal
    (binomialUpperTailReal_mono_prob n k π.2.1 hπp p.2.2)

/-- Antitonicity of `binomialUpperTail` in the observed success count `k`. -/
theorem binomialUpperTail_anti_k (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (p : unitInterval) :
    binomialUpperTail n k₂ p ≤ binomialUpperTail n k₁ p :=
  measure_mono (Set.Ici_subset_Ici.mpr hk)

/-! ### 2. Type-I Error Control of the One-Sided Binomial Sign Test (`main.tex:860-865`) -/

/-- **Type-I error control of the one-sided binomial sign test**: rejecting the composite null
hypothesis `π ≤ p` whenever the upper-tail `p`-value `P_{Bin(n, p)}[X ≥ k]` is at most `α` has
false-positive probability at most `α` under every `π ≤ p`. -/
theorem binomialSignTest_typeI_error_le (n : ℕ) {π p : unitInterval} (hnull : π ≤ p)
    (α : ℝ≥0∞) :
    ProbabilityTheory.binomial n π {k : ℕ | binomialUpperTail n k p ≤ α} ≤ α := by
  set R : Set ℕ := {k : ℕ | binomialUpperTail n k p ≤ α}
  by_cases hR : R.Nonempty
  · classical
    let k₀ : ℕ := Nat.find hR
    have hk₀_mem : k₀ ∈ R := Nat.find_spec hR
    have hk₀_le : binomialUpperTail n k₀ p ≤ α := hk₀_mem
    have hR_eq : R = Set.Ici k₀ := by
      ext k
      simp only [R, Set.mem_ofPred_eq, Set.mem_Ici]
      constructor
      · intro hk
        exact Nat.find_min' hR hk
      · intro hk
        exact le_trans (binomialUpperTail_anti_k n hk p) hk₀_le
    rw [hR_eq]
    exact le_trans (binomialUpperTail_mono_prob n k₀ hnull) hk₀_le
  · rw [Set.not_nonempty_iff_eq_empty.mp hR, measure_empty]
    exact bot_le

/-! ### 3. Advantage Counting, Discounting, and Power Monotonicity (`main.tex:857-871`) -/

section Advantages

variable {ι : Type*}

/-- Number of benchmark graphs `G ∈ S` on which algorithm `A` is faster than `B` by more than a
factor `Δ`, i.e., `fA G * Δ < fB G` (`main.tex:860`, `main.tex:862`). -/
noncomputable def advantageCount (fA fB : ι → ℝ) (Δ : ℝ) (S : Finset ι) : ℕ :=
  (S.filter (fun G ↦ fA G * Δ < fB G)).card

/-- Increasing the required speedup factor `Δ` weakly decreases the number of instances where `A`
beats `B` by factor `Δ` (for positive runtimes `fA`). -/
theorem advantageCount_anti_delta {fA fB : ι → ℝ} {S : Finset ι}
    (hpos : ∀ G ∈ S, 0 < fA G) {Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) :
    advantageCount fA fB Δ₂ S ≤ advantageCount fA fB Δ₁ S := by
  unfold advantageCount
  refine Finset.card_le_card fun G hG ↦ ?_
  rw [Finset.mem_filter] at hG ⊢
  refine ⟨hG.1, lt_of_le_of_lt ?_ hG.2⟩
  exact mul_le_mul_of_nonneg_left hΔ (le_of_lt (hpos G hG.1))

/-- Sharp repaired advantage discount `Δ = max(1, c · Δ')` (`main.tex:870`), ensuring `1 ≤ Δ ≤ Δ'`
for `0 ≤ c ≤ 1` and `1 ≤ Δ'`. -/
def discountedAdvantage (c Δ' : ℝ) : ℝ :=
  max 1 (c * Δ')

/-- Literal formula `Δ = min(1, c · Δ')` written in `main.tex:870`. -/
def literalDiscountedAdvantage (c Δ' : ℝ) : ℝ :=
  min 1 (c * Δ')

/-- The repaired discounted advantage always satisfies the lower bound `Δ ≥ 1` (`main.tex:859`). -/
theorem one_le_discountedAdvantage (c Δ' : ℝ) : 1 ≤ discountedAdvantage c Δ' :=
  le_max_left 1 (c * Δ')

/-- For `c ≤ 1` and `1 ≤ Δ'`, the repaired discounted advantage satisfies `Δ ≤ Δ'`. -/
theorem discountedAdvantage_le_of_le_one {c Δ' : ℝ} (hc1 : c ≤ 1) (hΔ' : 1 ≤ Δ') :
    discountedAdvantage c Δ' ≤ Δ' := by
  unfold discountedAdvantage
  exact max_le hΔ' (by nlinarith)

/-- **Discounting increases rejection power (`main.tex:870`, repaired)**: replacing `Δ' ≥ 1` with
`Δ = max(1, c · Δ')` (`c ≤ 1`) weakly increases the verification success count and weakly decreases
the upper-tail `p`-value. -/
theorem discountedAdvantage_increases_power {fA fB : ι → ℝ} {S : Finset ι}
    (hpos : ∀ G ∈ S, 0 < fA G) {c Δ' : ℝ} (hc1 : c ≤ 1) (hΔ' : 1 ≤ Δ') (p : unitInterval) :
    binomialUpperTail S.card (advantageCount fA fB (discountedAdvantage c Δ') S) p ≤
      binomialUpperTail S.card (advantageCount fA fB Δ' S) p :=
  binomialUpperTail_anti_k S.card
    (advantageCount_anti_delta hpos (discountedAdvantage_le_of_le_one hc1 hΔ')) p

end Advantages

/-! ### 4. Compiling Counterexamples for Section 6.2 Statement Discrepancies -/

/-- **Counterexample to literal lower-tail wording (`main.tex:863`)**: for `n = 10`, `p = 1/2`,
and `α = 1/20`, the literal lower-tail probability `P[X ≤ k]` is `< 1/20` at `k = 0` (rejecting
`H₀ : π < 1/2` after zero successes) and equals `1 > 1/20` at `k = 10` (failing to reject after
10/10 successes), whereas the repaired upper tail `P[X ≥ k]` satisfies `P[X ≥ 10] < 1/20` and
`1/20 < P[X ≥ 0]`. -/
theorem literalLowerTail_counterexample_L863 :
    let p : unitInterval := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    binomialLowerTail 10 0 p < (1 : ℝ≥0∞) / 20 ∧
      (1 : ℝ≥0∞) / 20 < binomialLowerTail 10 10 p ∧
      binomialUpperTail 10 10 p < (1 : ℝ≥0∞) / 20 ∧
      (1 : ℝ≥0∞) / 20 < binomialUpperTail 10 0 p := by
  intro p
  have h1 : binomialLowerTail 10 0 p = ENNReal.ofReal ((1 / 2 : ℝ) ^ 10) := by
    unfold binomialLowerTail
    have hset : Set.Iic (0 : ℕ) = ({0} : Set ℕ) := by ext x; simp
    rw [hset, ProbabilityTheory.binomial_singleton]
    congr 1
    simp [p]
    norm_num
  have h2 : binomialLowerTail 10 10 p = 1 := by
    unfold binomialLowerTail
    rw [ProbabilityTheory.binomial_eq_sum_dirac, measure_finset_sum_apply]
    have hsum :
        ∑ x ∈ Finset.Iic 10,
          (ENNReal.ofReal (((10 : ℕ).choose x : ℝ) * (p : ℝ) ^ x * (1 - (p : ℝ)) ^ (10 - x)) •
            Measure.dirac x) (Set.Iic 10) =
        ENNReal.ofReal (binomialUpperTailReal 10 0 p) := by
      unfold binomialUpperTailReal
      rw [Nat.range_succ_eq_Iic, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hmem : i ∈ Set.Iic 10 := Finset.mem_Iic.mp hi
        simp [smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic, hmem]
      · intro i _
        simp only [Nat.zero_le, ↓reduceIte]
        exact ProbabilityTheory.binomial_nonneg
    rw [hsum, binomialUpperTailReal_zero]
    simp
  have h3 : binomialUpperTail 10 10 p = ENNReal.ofReal ((1 / 2 : ℝ) ^ 10) := by
    rw [binomialUpperTail_eq_ofReal]
    unfold binomialUpperTailReal
    rw [Finset.sum_eq_single 10]
    · simp [p]
    · intro i hi hne
      have hilt : i < 10 := by
        have := Finset.mem_range.mp hi
        omega
      simp [not_le.mpr hilt]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  have h4 : binomialUpperTail 10 0 p = 1 := by
    rw [binomialUpperTail_eq_ofReal, binomialUpperTailReal_zero]
    simp
  have h20 : (1 : ℝ≥0∞) / 20 = ENNReal.ofReal (1 / 20 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
    norm_num
  have hlt1 : ENNReal.ofReal ((1 / 2 : ℝ) ^ 10) < (1 : ℝ≥0∞) / 20 := by
    rw [h20]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hlt2 : (1 : ℝ≥0∞) / 20 < 1 := by
    rw [h20, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  rw [h1, h2, h3, h4]
  exact ⟨hlt1, hlt2, hlt1, hlt2⟩

/-- **Counterexample to literal discount formula (`main.tex:870`)**: with `c = 3/4`,
`min(1, c · Δ')` violates `Δ ≥ 1` at `Δ' = 1` (`3/4 < 1`) and collapses `Δ' = 4` to `1`, whereas
the repaired formula `max(1, c · Δ')` gives `1` at `Δ' = 1` and `3` at `Δ' = 4`. -/
theorem literalDiscount_counterexample_L870 :
    literalDiscountedAdvantage (3 / 4) 1 < 1 ∧
      literalDiscountedAdvantage (3 / 4) 4 = 1 ∧
      discountedAdvantage (3 / 4) 1 = 1 ∧
      discountedAdvantage (3 / 4) 4 = 3 := by
  unfold literalDiscountedAdvantage discountedAdvantage
  norm_num

end BinomialTails

end Papers.arxiv_2310_20632
