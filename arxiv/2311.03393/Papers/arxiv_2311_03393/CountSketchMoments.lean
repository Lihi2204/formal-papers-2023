module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin-Chia Michael Yeh, Yan Zheng, Menghai
   Pan, Huiyuan Chen, Zhongfang Zhuang, Junpeng Wang, Liang Wang, Wei Zhang, Jeff M. Phillips,
   Eamonn Keogh, "Sketching Multidimensional Time Series for Fast Discord Mining",
   arXiv:2311.03393, https://arxiv.org/abs/2311.03393. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2311_03393.Defs
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect.Chebyshev
import CslibFrontier.Probability.KWiseIndependent.CountSketch
import CslibFrontier.Probability.KWiseIndependent.TugOfWar
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Count-Sketch Moments and Adversarial Chebyshev Bounds

This module formalizes Lemma 1 (`lem:CS`, `main.tex:643-689`, summarized at `main.tex:415`) and the
adversarial Count-Sketch Chebyshev analysis (`main.tex:417-419, 692-734`) of Yeh et al.
(`arXiv:2311.03393`), directly reusing `Cslib.Probability.CountSketch`,
`Cslib.Probability.IsTwoUniversal`, `Cslib.Probability.IsPairwiseIndependentHash`, and
`Cslib.Probability.IsKWiseIndependentHash`.

## Main results

* `Papers.«arxiv-2311.03393».lemma_cs_expectation`: unbiasedness `𝔼[s(j) R^{(h(j))}_i] = T^{(j)}_i`
  (Lemma 1 part 1, `main.tex:645`).
* `Papers.«arxiv-2311.03393».lemma_cs_variance_le`,
  `Papers.«arxiv-2311.03393».lemma_cs_variance_eq`,
  `Papers.«arxiv-2311.03393».lemma_cs_variance_eq_of_pairwiseIndependentHash`:
  repaired variance `(1 / k) ∑_{j' ≠ j} (T^{(j')}_i)^2` derived in the proof of Lemma 1
  (`main.tex:687`), under Carter–Wegman 2-universality (`≤`) and exact collision probability `1/k`
  (`=`, `main.tex:636`).
* `Papers.«arxiv-2311.03393».lemma_cs_literal_variance_counterexample`: disproof of the literal
  unsquared statement `(1 / k) ∑_{j' ≠ j} T^{(j')}_i` printed at `main.tex:647`.
* `Papers.«arxiv-2311.03393».lemma_cs_avg_variance_zNormalized`: exact time-averaged variance
  `(d - 1) / k` for `z`-normalized time series (`main.tex:692-695`).
* `Papers.«arxiv-2311.03393».sketched_diff_sq_norm_expect_le`,
  `Papers.«arxiv-2311.03393».sketched_diff_chebyshev_bound`,
  `Papers.«arxiv-2311.03393».sketched_match_chebyshev_sqrt_d`,
  `Papers.«arxiv-2311.03393».sketched_discord_preserved_prob`: sound Count-Sketch subsequence
  variance and Chebyshev/Markov concentration bounds (`main.tex:700-734`).
* `Papers.«arxiv-2311.03393».adversarial_zNorm_literal_bound_counterexample`: counterexample
  showing global `z`-normalization alone (without a pointwise/window energy bound) does not imply
  the literal probability bound at `main.tex:731`.
-/

public section

namespace Papers.arxiv_2311_03393

open Finset Cslib.Probability
open scoped BigOperators

section Helper

/-- Squared estimation error equals the squared collision noise without the outer factor `s(j)`. -/
private theorem sketchEstimate_sub_sq_eq {ι κ Y : Type*} {d k n : ℕ}
    {h : ι → Fin d → Fin k} {g : κ → Fin d → Y} {ε : Y → ℝ}
    (hε : ∀ y, ε y ^ 2 = 1) (T : MultiTimeSeries d n) (j : Fin d) (i : Fin n) (p : ι × κ) :
    (sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) T j i - T j i) ^ 2 =
      (∑ j' ∈ univ.erase j, if h p.1 j' = h p.1 j then T j' i * ε (g p.2 j') else 0) ^ 2 := by
  rw [sketchEstimate_eq_add_noise (h p.1) (fun j' ↦ hε (g p.2 j')) T j i, add_sub_cancel_left]
  have hfactor :
      ∑ j' ∈ univ.erase j,
          (if h p.1 j' = h p.1 j then ε (g p.2 j) * ε (g p.2 j') * T j' i else 0) =
        ε (g p.2 j) *
          ∑ j' ∈ univ.erase j, if h p.1 j' = h p.1 j then T j' i * ε (g p.2 j') else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun j' _ ↦ ?_
    split_ifs <;> ring
  rw [hfactor, mul_pow, hε, one_mul]

/-- **Variance of a summed sketched subsequence** (repaired Cauchy–Schwarz bound for
`main.tex:714-718`): the variance of `∑_{t=0}^{m-1} s(j) R^{(h(j))}_{i+t}` is at most `m` times
the sum of per-coordinate variances, hence at most `m² V` under a uniform per-coordinate variance
bound `V`. -/
theorem sketched_subsequence_sum_variance_le {ι κ Y : Type*} [Fintype ι] [Fintype κ]
    {d k n m : ℕ} (hm : m ≤ n) {h : ι → Fin d → Fin k} {g : κ → Fin d → Y} {ε : Y → ℝ}
    (T : MultiTimeSeries d n) (j : Fin d) (i : Fin (n + 1 - m))
    {V : ℝ}
    (hV : ∀ t : Fin m,
      𝔼 p : ι × κ,
        (sketchSubsequenceEstimate hm (h p.1) (fun j' ↦ ε (g p.2 j')) T j i t -
          multiSubsequence hm T j i t) ^ 2 ≤ V) :
    𝔼 p : ι × κ,
        (∑ t : Fin m,
          (sketchSubsequenceEstimate hm (h p.1) (fun j' ↦ ε (g p.2 j')) T j i t -
            multiSubsequence hm T j i t)) ^ 2 ≤
      (m : ℝ) ^ 2 * V := by
  calc 𝔼 p : ι × κ,
        (∑ t : Fin m,
          (sketchSubsequenceEstimate hm (h p.1) (fun j' ↦ ε (g p.2 j')) T j i t -
            multiSubsequence hm T j i t)) ^ 2
      ≤ 𝔼 p : ι × κ,
          (m : ℝ) * ∑ t : Fin m,
            (sketchSubsequenceEstimate hm (h p.1) (fun j' ↦ ε (g p.2 j')) T j i t -
              multiSubsequence hm T j i t) ^ 2 := by
        refine expect_le_expect fun p _ ↦ ?_
        have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m)))
          (f := fun t ↦
            sketchSubsequenceEstimate hm (h p.1) (fun j' ↦ ε (g p.2 j')) T j i t -
              multiSubsequence hm T j i t)
        simpa only [card_univ, Fintype.card_fin] using hcs
    _ = (m : ℝ) * ∑ t : Fin m,
          𝔼 p : ι × κ,
            (sketchSubsequenceEstimate hm (h p.1) (fun j' ↦ ε (g p.2 j')) T j i t -
              multiSubsequence hm T j i t) ^ 2 := by
        rw [← mul_expect, expect_sum_comm]
    _ ≤ (m : ℝ) * ∑ _t : Fin m, V := by
        gcongr with t _
        exact hV t
    _ = (m : ℝ) ^ 2 * V := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Helper

section LemmaCS

variable {ι κ Y : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Fintype Y] [DecidableEq Y]
  {d k n : ℕ} {h : ι → Fin d → Fin k} {g : κ → Fin d → Y} {ε : Y → ℝ}

/-- A pairwise independent bucket hash family into `Fin k` has exact collision probability `1 / k`
for distinct dimensions, matching the paper's 2-universality convention (`main.tex:636`). -/
theorem expect_collision_eq_of_pairwiseIndependentHash (hh : IsPairwiseIndependentHash h)
    {j₁ j₂ : Fin d} (hj : j₁ ≠ j₂) :
    𝔼 θ : ι, (if h θ j₁ = h θ j₂ then (1 : ℝ) else 0) = (k : ℝ)⁻¹ := by
  classical
  have hpart : ({θ : ι | h θ j₁ = h θ j₂} : Finset ι) =
      univ.biUnion fun b : Fin k ↦ ({θ : ι | h θ j₁ = b ∧ h θ j₂ = b} : Finset ι) := by
    ext θ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun heq ↦ ⟨h θ j₁, rfl, heq.symm⟩, fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm⟩
  have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin k))
      (fun b : Fin k ↦ ({θ : ι | h θ j₁ = b ∧ h θ j₂ = b} : Finset ι)) := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro θ hθ₁ hθ₂
    simp only [mem_filter, mem_univ, true_and] at hθ₁ hθ₂
    exact hne (hθ₁.1.symm.trans hθ₂.1)
  have hk_pos : 0 < k := Fin.pos (h (Classical.arbitrary ι) j₁)
  have hdens : dens ({θ : ι | h θ j₁ = h θ j₂} : Finset ι) = (k : ℚ≥0)⁻¹ := by
    rw [hpart, dens_eq_card_div_card, card_biUnion hdisj, Nat.cast_sum, sum_div]
    have hterm : ∀ b : Fin k,
        (#({θ : ι | h θ j₁ = b ∧ h θ j₂ = b} : Finset ι) : ℚ≥0) / Fintype.card ι =
          ((k : ℚ≥0) ^ 2)⁻¹ := fun b ↦ by
      rw [← dens_eq_card_div_card, hh.dens_filter_apply_eq_and_apply_eq hj b b, Fintype.card_fin]
    rw [sum_congr rfl fun b _ ↦ hterm b, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk_ne : (k : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
  rw [Fintype.expect_boole, hdens, NNRat.cast_inv, NNRat.cast_natCast]

/-- **Lemma 1, part 1 (Unbiasedness)** (`lem:CS`, `main.tex:645, 415`): for any bucket hash `h` and
an independent pairwise independent sign hash `ε ∘ g` with `ε(y)² = 1` and `𝔼[ε] = 0`, the sketched
point estimate `s(j) R^{(h(j))}_i` is unbiased for `T^{(j)}_i`. Directly invokes
`Cslib.Probability.CountSketch.expect_sum_ite_mul_sign_mul_sign`. -/
theorem lemma_cs_expectation (hg : IsKWiseIndependentHash 2 g) (hε : ∀ y, ε y ^ 2 = 1)
    (hε₀ : 𝔼 y, ε y = 0) (T : MultiTimeSeries d n) (j : Fin d) (i : Fin n) :
    𝔼 p : ι × κ, sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) T j i = T j i := by
  have hrew : ∀ p : ι × κ,
      sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) T j i =
        (∑ j' : Fin d, if h p.1 j' = h p.1 j then T j' i * ε (g p.2 j') else 0) *
          ε (g p.2 j) := fun p ↦ by
    rw [sketchEstimate_eq_mul_sketchSeries, sketchSeries_eq_sum_ite, mul_comm]
  simp only [hrew]
  exact CountSketch.expect_sum_ite_mul_sign_mul_sign (κ := κ) hg hε hε₀ (mem_univ j)
    (fun j' ↦ T j' i)

/-- Subsequence unbiasedness (`main.tex:700-705`): coordinatewise expectation of
`s(j) R^{(h(j))}_{i, m}` equals `T^{(j)}_{i, m}`. -/
theorem lemma_cs_subsequence_expectation {m : ℕ} (hm : m ≤ n) (hg : IsKWiseIndependentHash 2 g)
    (hε : ∀ y, ε y ^ 2 = 1) (hε₀ : 𝔼 y, ε y = 0) (T : MultiTimeSeries d n) (j : Fin d)
    (i : Fin (n + 1 - m)) (t : Fin m) :
    𝔼 p : ι × κ, sketchSubsequenceEstimate hm (h p.1) (fun j' ↦ ε (g p.2 j')) T j i t =
      multiSubsequence hm T j i t := by
  simp only [sketchSubsequenceEstimate_apply, multiSubsequence_apply]
  exact lemma_cs_expectation hg hε hε₀ T j ⟨i.1 + t.1, by omega⟩

/-- Subsequence-difference unbiasedness (`main.tex:701-705`): for test subsequence `T^{(j)}_{i, m}`
and training subsequence `T^{(j)}_{i', m}` with difference `Δ`, the sketched difference is unbiased
for `Δ` in every coordinate. -/
theorem lemma_cs_diff_expectation {nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (hg : IsKWiseIndependentHash 2 g) (hε : ∀ y, ε y ^ 2 = 1) (hε₀ : 𝔼 y, ε y = 0)
    (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (j : Fin d) (i : Fin (nTest + 1 - m)) (i' : Fin (nTrain + 1 - m)) (t : Fin m) :
    𝔼 p : ι × κ,
        (sketchSubsequenceEstimate hmTest (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest j i t -
          sketchSubsequenceEstimate hmTrain (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain j i' t) =
      multiSubsequence hmTest Ttest j i t - multiSubsequence hmTrain Ttrain j i' t := by
  rw [expect_sub_distrib, lemma_cs_subsequence_expectation hmTest hg hε hε₀,
    lemma_cs_subsequence_expectation hmTrain hg hε hε₀]

/-- **Lemma 1, part 2 (Variance bound under Carter–Wegman 2-universality)**
(`lem:CS`, `main.tex:647, 687`): the variance of `s(j) R^{(h(j))}_i` is at most
`(1 / k) ∑_{j' ≠ j} (T^{(j')}_i)^2`. Directly invokes
`Cslib.Probability.CountSketch.expect_sq_sum_ite_mul_sign_le`. -/
theorem lemma_cs_variance_le (hh : IsTwoUniversal (PMF.uniformOfFintype ι) h)
    (hg : IsKWiseIndependentHash 2 g) (hε : ∀ y, ε y ^ 2 = 1) (hε₀ : 𝔼 y, ε y = 0)
    (T : MultiTimeSeries d n) (j : Fin d) (i : Fin n) :
    𝔼 p : ι × κ, (sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) T j i - T j i) ^ 2 ≤
      (∑ j' ∈ univ.erase j, T j' i ^ 2) / k := by
  simp only [sketchEstimate_sub_sq_eq hε]
  exact CountSketch.expect_sq_sum_ite_mul_sign_le (κ := κ) hh hg hε hε₀ (notMem_erase j univ)
    (fun j' ↦ T j' i)

omit [Nonempty ι] in
/-- **Lemma 1, part 2 (Exact variance formula)** (`lem:CS`, `main.tex:636, 687`): when distinct
dimensions collide with exact probability `1 / k` (`main.tex:636`), the variance of
`s(j) R^{(h(j))}_i` equals `(1 / k) ∑_{j' ≠ j} (T^{(j')}_i)^2`. -/
theorem lemma_cs_variance_eq
    (hh : ∀ j₁ j₂ : Fin d, j₁ ≠ j₂ →
      𝔼 θ : ι, (if h θ j₁ = h θ j₂ then (1 : ℝ) else 0) = (k : ℝ)⁻¹)
    (hg : IsKWiseIndependentHash 2 g) (hε : ∀ y, ε y ^ 2 = 1) (hε₀ : 𝔼 y, ε y = 0)
    (T : MultiTimeSeries d n) (j : Fin d) (i : Fin n) :
    𝔼 p : ι × κ, (sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) T j i - T j i) ^ 2 =
      (∑ j' ∈ univ.erase j, T j' i ^ 2) / k := by
  simp only [sketchEstimate_sub_sq_eq hε]
  rw [Fintype.expect_prod_type]
  have hrow (θ : ι) :
      𝔼 φ : κ,
          (∑ j' ∈ univ.erase j, if h θ j' = h θ j then T j' i * ε (g φ j') else 0) ^ 2 =
        ∑ j' ∈ univ.erase j, (if h θ j' = h θ j then T j' i else 0) ^ 2 := by
    have htw := hg.expect_sq_sum_mul_sign hε hε₀ (univ.erase j)
      (fun j' ↦ if h θ j' = h θ j then T j' i else 0)
    simpa only [ite_mul, zero_mul] using htw
  simp only [hrow]
  rw [expect_sum_comm, sum_div]
  refine sum_congr rfl fun j' hj' ↦ ?_
  have hcoll := hh j' j (ne_of_mem_erase hj')
  calc 𝔼 θ : ι, (if h θ j' = h θ j then T j' i else 0) ^ 2
      = T j' i ^ 2 * 𝔼 θ : ι, (if h θ j' = h θ j then (1 : ℝ) else 0) := by
        rw [mul_expect]
        refine expect_congr rfl fun θ _ ↦ ?_
        split_ifs <;> ring
    _ = T j' i ^ 2 * (k : ℝ)⁻¹ := by rw [hcoll]
    _ = T j' i ^ 2 / k := (div_eq_mul_inv _ _).symm

/-- **Lemma 1, part 2 (Exact variance for pairwise independent bucket hashes)**
(`lem:CS`, `main.tex:636, 687`): specialization of `lemma_cs_variance_eq` to
`Cslib.Probability.IsPairwiseIndependentHash`. -/
theorem lemma_cs_variance_eq_of_pairwiseIndependentHash (hh : IsPairwiseIndependentHash h)
    (hg : IsKWiseIndependentHash 2 g) (hε : ∀ y, ε y ^ 2 = 1) (hε₀ : 𝔼 y, ε y = 0)
    (T : MultiTimeSeries d n) (j : Fin d) (i : Fin n) :
    𝔼 p : ι × κ, (sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) T j i - T j i) ^ 2 =
      (∑ j' ∈ univ.erase j, T j' i ^ 2) / k :=
  lemma_cs_variance_eq
    (fun _ _ hne ↦ expect_collision_eq_of_pairwiseIndependentHash hh hne) hg hε hε₀ T j i

/-- **Counterexample to the unsquared literal statement of Lemma 1** (`main.tex:647`):
in `main.tex:647`, the variance is printed without squares as `(1 / k) ∑_{j' ≠ j} T^{(j')}_i`
(whereas the proof at `main.tex:687` derives `(1 / k) ∑_{j' ≠ j} (T^{(j')}_i)^2`).
For `d = 2`, `k = 2`, `T^{(1)}_0 = -1`, and uniformly random (hence pairwise independent) bucket
and sign hash families, the exact variance is `1 / 2` while the literal unsquared RHS is
`-1 / 2`. -/
theorem lemma_cs_literal_variance_counterexample :
    let h : (Fin 2 → Fin 2) → Fin 2 → Fin 2 := id
    let g : (Fin 2 → Bool) → Fin 2 → Bool := id
    let ε : Bool → ℝ := fun b ↦ if b then 1 else -1
    let T : MultiTimeSeries 2 1 := fun j _ ↦ if j = 0 then 0 else -1
    IsPairwiseIndependentHash h ∧
      IsKWiseIndependentHash 2 g ∧
      (∀ y, ε y ^ 2 = 1) ∧
      (𝔼 y, ε y = 0) ∧
      𝔼 p : (Fin 2 → Fin 2) × (Fin 2 → Bool),
        (sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) T 0 0 - T 0 0) ^ 2 ≠
        (∑ j' ∈ univ.erase (0 : Fin 2), T j' 0) / (2 : ℕ) := by
  dsimp only
  have hh : IsPairwiseIndependentHash (id : (Fin 2 → Fin 2) → Fin 2 → Fin 2) :=
    (isKWiseIndependentHash_id 2).isPairwiseIndependentHash le_rfl
  have hg : IsKWiseIndependentHash 2 (id : (Fin 2 → Bool) → Fin 2 → Bool) :=
    isKWiseIndependentHash_id 2
  have hε : ∀ y : Bool, (if y then (1 : ℝ) else -1) ^ 2 = 1 := by
    intro y; cases y <;> norm_num
  have hε₀ : 𝔼 y : Bool, (if y then (1 : ℝ) else -1) = 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  refine ⟨hh, hg, hε, hε₀, ?_⟩
  rw [lemma_cs_variance_eq_of_pairwiseIndependentHash hh hg hε hε₀]
  have hsum_sq :
      ∑ j' ∈ univ.erase (0 : Fin 2), (if j' = 0 then (0 : ℝ) else -1) ^ 2 = 1 := by
    have herase : (univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, sum_singleton]
    norm_num
  have hsum_lin :
      ∑ j' ∈ univ.erase (0 : Fin 2), (if j' = 0 then (0 : ℝ) else -1) = -1 := by
    have herase : (univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, sum_singleton]
    norm_num
  rw [hsum_sq, hsum_lin]
  norm_num

/-- **Time-averaged variance for `z`-normalized time series** (`main.tex:692-695`):
when every other dimension `j' ≠ j` is `z`-normalized (`seriesMean = 0`, `seriesVar = 1`), the
time-averaged variance over `i : Fin n` equals `(d - 1) / k`. -/
theorem lemma_cs_avg_variance_zNormalized (hn : 0 < n) (hh : IsPairwiseIndependentHash h)
    (hg : IsKWiseIndependentHash 2 g) (hε : ∀ y, ε y ^ 2 = 1) (hε₀ : 𝔼 y, ε y = 0)
    (T : MultiTimeSeries d n) (j : Fin d) (hz : ∀ j' : Fin d, j' ≠ j → IsZNormalized (T j')) :
    𝔼 i : Fin n,
        (𝔼 p : ι × κ, (sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) T j i - T j i) ^ 2) =
      ((d : ℝ) - 1) / k := by
  have hne_n : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd_pos : 1 ≤ d := Fin.pos j
  simp only [lemma_cs_variance_eq_of_pairwiseIndependentHash hh hg hε hε₀]
  rw [← expect_div, expect_sum_comm]
  have hterm : ∀ j' ∈ univ.erase j, 𝔼 i : Fin n, T j' i ^ 2 = 1 := fun j' hj' ↦ by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      isZNormalized_sum_sq hn (hz j' (ne_of_mem_erase hj')), div_self hne_n]
  rw [sum_congr rfl hterm, sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_sub hd_pos, Nat.cast_one]

/-- Pointwise unit-energy specialization of Lemma 1 (`main.tex:694`): at a time point `i` where
`(T^{(j')}_i)^2 = 1` for all `j' ≠ j`, the exact variance is `(d - 1) / k`. -/
theorem lemma_cs_pointwise_variance_unit_sq (hh : IsPairwiseIndependentHash h)
    (hg : IsKWiseIndependentHash 2 g) (hε : ∀ y, ε y ^ 2 = 1) (hε₀ : 𝔼 y, ε y = 0)
    (T : MultiTimeSeries d n) (j : Fin d) (i : Fin n)
    (hunit : ∀ j' : Fin d, j' ≠ j → T j' i ^ 2 = 1) :
    𝔼 p : ι × κ, (sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) T j i - T j i) ^ 2 =
      ((d : ℝ) - 1) / k := by
  have hd_pos : 1 ≤ d := Fin.pos j
  rw [lemma_cs_variance_eq_of_pairwiseIndependentHash hh hg hε hε₀]
  rw [sum_congr rfl fun j' hj' ↦ hunit j' (ne_of_mem_erase hj'), sum_const,
    card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_sub hd_pos, Nat.cast_one]

/-! ### Adversarial Subsequence Noise & Chebyshev Bounds (`main.tex:417-419, 712-734`) -/

/-- **Expected squared Euclidean error of a sketched subsequence difference**: for any test
subsequence `T^{(j)}_{i, m}` and training subsequence `T^{(j)}_{i', m}` with difference `Δ`, the
expected squared Euclidean distance between the sketched difference
`s(j) (R^{(h(j))}_{test, i, m} - R^{(h(j))}_{train, i', m})` and `Δ` is bounded by
`(1 / k) ∑_{j' ≠ j} ‖T^{(j')}_{test, i, m} - T^{(j')}_{train, i', m}‖₂²`. -/
theorem sketched_diff_sq_norm_expect_le {nTrain nTest m : ℕ}
    (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (hh : IsTwoUniversal (PMF.uniformOfFintype ι) h)
    (hg : IsKWiseIndependentHash 2 g) (hε : ∀ y, ε y ^ 2 = 1) (hε₀ : 𝔼 y, ε y = 0)
    (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (j : Fin d) (i : Fin (nTest + 1 - m)) (i' : Fin (nTrain + 1 - m)) :
    𝔼 p : ι × κ,
        euclideanDist
          (sketchSubsequenceEstimate hmTest (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest j i -
            sketchSubsequenceEstimate hmTrain (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain j i')
          (multiSubsequence hmTest Ttest j i - multiSubsequence hmTrain Ttrain j i') ^ 2 ≤
      (∑ j' ∈ univ.erase j,
        euclideanDist (multiSubsequence hmTest Ttest j' i)
          (multiSubsequence hmTrain Ttrain j' i') ^ 2) / k := by
  let D : MultiTimeSeries d m :=
    fun j' t ↦ multiSubsequence hmTest Ttest j' i t - multiSubsequence hmTrain Ttrain j' i' t
  have hrew : ∀ p : ι × κ,
      euclideanDist
        (sketchSubsequenceEstimate hmTest (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest j i -
          sketchSubsequenceEstimate hmTrain (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain j i')
        (multiSubsequence hmTest Ttest j i - multiSubsequence hmTrain Ttrain j i') ^ 2 =
      ∑ t : Fin m, (sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) D j t - D j t) ^ 2 := by
    intro p
    rw [euclideanDist_sq_eq_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    have hD := sketchEstimate_subsequence_diff hmTrain hmTest (h p.1)
      (fun j' ↦ ε (g p.2 j')) Ttrain Ttest j i i' t
    simp only [Pi.sub_apply, sketchSubsequenceEstimate_apply]
    rw [hD]
  simp only [hrew]
  rw [expect_sum_comm]
  calc ∑ t : Fin m,
        𝔼 p : ι × κ, (sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) D j t - D j t) ^ 2
      ≤ ∑ t : Fin m, (∑ j' ∈ univ.erase j, D j' t ^ 2) / k := by
        refine sum_le_sum fun t _ ↦ lemma_cs_variance_le hh hg hε hε₀ D j t
    _ = (∑ j' ∈ univ.erase j, ∑ t : Fin m, D j' t ^ 2) / k := by
        rw [← sum_div, sum_comm]
    _ = (∑ j' ∈ univ.erase j,
          euclideanDist (multiSubsequence hmTest Ttest j' i)
            (multiSubsequence hmTrain Ttrain j' i') ^ 2) / k := by
        congr 1
        refine sum_congr rfl fun j' _ ↦ ?_
        rw [euclideanDist_sq_eq_sum]

/-- **Chebyshev / second-moment tail bound for the sketched subsequence difference error**
(`main.tex:721-728`): for any threshold `α > 0`, the fraction of seeds where the sketched
subsequence difference deviates from `Δ` by at least `α` in Euclidean distance is at most
`(∑_{j' ≠ j} ‖T^{(j')}_{test, i, m} - T^{(j')}_{train, i', m}‖₂²) / (k α²)`. -/
theorem sketched_diff_chebyshev_bound {nTrain nTest m : ℕ}
    (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (hh : IsTwoUniversal (PMF.uniformOfFintype ι) h)
    (hg : IsKWiseIndependentHash 2 g) (hε : ∀ y, ε y ^ 2 = 1) (hε₀ : 𝔼 y, ε y = 0)
    (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (j : Fin d) (i : Fin (nTest + 1 - m)) (i' : Fin (nTrain + 1 - m))
    {α : ℝ} (hα : 0 < α) :
    (dens {p : ι × κ |
        α ≤ euclideanDist
          (sketchSubsequenceEstimate hmTest (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest j i -
            sketchSubsequenceEstimate hmTrain (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain j i')
          (multiSubsequence hmTest Ttest j i - multiSubsequence hmTrain Ttrain j i')} : ℝ) ≤
      (∑ j' ∈ univ.erase j,
        euclideanDist (multiSubsequence hmTest Ttest j' i)
          (multiSubsequence hmTrain Ttrain j' i') ^ 2) / (k * α ^ 2) := by
  classical
  let E : ι × κ → ℝ := fun p ↦
    euclideanDist
      (sketchSubsequenceEstimate hmTest (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest j i -
        sketchSubsequenceEstimate hmTrain (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain j i')
      (multiSubsequence hmTest Ttest j i - multiSubsequence hmTrain Ttrain j i')
  have hset : ({p : ι × κ | α ≤ E p} : Finset (ι × κ)) =
      ({p : ι × κ | α ≤ |E p|} : Finset (ι × κ)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, E, abs_of_nonneg (euclideanDist_nonneg _ _)]
  change (dens ({p : ι × κ | α ≤ E p} : Finset (ι × κ)) : ℝ) ≤ _
  rw [hset]
  calc (dens ({p : ι × κ | α ≤ |E p|} : Finset (ι × κ)) : ℝ)
      ≤ (𝔼 p : ι × κ, E p ^ 2) / α ^ 2 := Fintype.dens_le_abs_le_expect_sq_div_sq E hα
    _ ≤ ((∑ j' ∈ univ.erase j,
          euclideanDist (multiSubsequence hmTest Ttest j' i)
            (multiSubsequence hmTrain Ttrain j' i') ^ 2) / k) / α ^ 2 := by
        gcongr
        exact sketched_diff_sq_norm_expect_le hmTrain hmTest hh hg hε hε₀ Ttrain Ttest j i i'
    _ = (∑ j' ∈ univ.erase j,
          euclideanDist (multiSubsequence hmTest Ttest j' i)
            (multiSubsequence hmTrain Ttrain j' i') ^ 2) / (k * α ^ 2) := by
        rw [div_div]

/-- Algebraic core for the `k ≥ √d` and `α = (1 / √δ) m d^{1/4}` threshold (`main.tex:729-732`). -/
private theorem chebyshev_sqrt_d_algebra {d k m : ℕ} {δ : ℝ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hk : √(d : ℝ) ≤ k) (hδ : 0 < δ) :
    (m : ℝ) * ((d : ℝ) - 1) / ((k : ℝ) * ((1 / √δ) * (m : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ≤
      δ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_d_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le hsqrt_d_pos hk
  have hd4_sq : ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √(d : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
    norm_num
  have hsq :
      ((1 / √δ) * (m : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
        (m : ℝ) ^ 2 * √(d : ℝ) / δ := by
    rw [mul_pow, mul_pow, one_div, inv_pow, Real.sq_sqrt hδ.le, hd4_sq]
    ring
  rw [hsq]
  have hdenom_pos : 0 < (k : ℝ) * ((m : ℝ) ^ 2 * √(d : ℝ) / δ) := by positivity
  rw [div_le_iff₀ hdenom_pos]
  have hkd : (d : ℝ) ≤ (k : ℝ) * √(d : ℝ) := by
    calc (d : ℝ) = √(d : ℝ) * √(d : ℝ) := (Real.mul_self_sqrt hd_pos.le).symm
      _ ≤ (k : ℝ) * √(d : ℝ) := mul_le_mul_of_nonneg_right hk hsqrt_d_pos.le
  have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    nlinarith
  have hcancel : δ * ((k : ℝ) * ((m : ℝ) ^ 2 * √(d : ℝ) / δ)) =
      (m : ℝ) ^ 2 * ((k : ℝ) * √(d : ℝ)) := by
    field_simp
  rw [hcancel]
  have hd_sub : (d : ℝ) - 1 ≤ (d : ℝ) := by linarith
  have hstep1 : (m : ℝ) * ((d : ℝ) - 1) ≤ (m : ℝ) ^ 2 * (d : ℝ) := by
    have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
      linarith
    exact mul_le_mul hm_le hd_sub hd1_nn (sq_nonneg _)
  have hstep2 : (m : ℝ) ^ 2 * (d : ℝ) ≤ (m : ℝ) ^ 2 * ((k : ℝ) * √(d : ℝ)) :=
    mul_le_mul_of_nonneg_left hkd (sq_nonneg _)
  exact hstep1.trans hstep2

/-- **Repaired Chebyshev bound for a matching pair with `k ≥ √d`** (`main.tex:729-732`):
when `T^{(j)}_{test, i, m} = T^{(j)}_{train, i', m}` and the competing dimensions satisfy the
window energy bound `∑_{j' ≠ j} ‖T^{(j')}_{test, i, m} - T^{(j')}_{train, i', m}‖₂² ≤ m (d - 1)`,
setting `k ≥ √d` yields
`Pr[dist(R^{(h(j))}_{test, i, m}, R^{(h(j))}_{train, i', m}) ≥ (1 / √δ) m d^{1/4}] ≤ δ`. -/
theorem sketched_match_chebyshev_sqrt_d {nTrain nTest m : ℕ}
    (hm : 1 ≤ m) (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (hh : IsTwoUniversal (PMF.uniformOfFintype ι) h)
    (hg : IsKWiseIndependentHash 2 g) (hε : ∀ y, ε y ^ 2 = 1) (hε₀ : 𝔼 y, ε y = 0)
    (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (j : Fin d) (i : Fin (nTest + 1 - m)) (i' : Fin (nTrain + 1 - m))
    (hmatch : multiSubsequence hmTest Ttest j i = multiSubsequence hmTrain Ttrain j i')
    (henergy : ∑ j' ∈ univ.erase j,
      euclideanDist (multiSubsequence hmTest Ttest j' i)
        (multiSubsequence hmTrain Ttrain j' i') ^ 2 ≤ (m : ℝ) * ((d : ℝ) - 1))
    (hk : √(d : ℝ) ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (dens {p : ι × κ |
        (1 / √δ) * (m : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) ≤
          euclideanDist
            (multiSubsequence hmTest (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest)
              (h p.1 j) i)
            (multiSubsequence hmTrain (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain)
              (h p.1 j) i')} : ℝ) ≤ δ := by
  classical
  have hd : 1 ≤ d := Fin.pos j
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hα : 0 < (1 / √δ) * (m : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hdist_eq : ∀ p : ι × κ,
      euclideanDist
        (multiSubsequence hmTest (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest)
          (h p.1 j) i)
        (multiSubsequence hmTrain (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain)
          (h p.1 j) i') =
      euclideanDist
        (sketchSubsequenceEstimate hmTest (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest j i -
          sketchSubsequenceEstimate hmTrain (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain j i')
        (multiSubsequence hmTest Ttest j i - multiSubsequence hmTrain Ttrain j i') := by
    intro p
    rw [hmatch, sub_self, ← euclideanDist_smul_sign (hε (g p.2 j))]
    have h1 := sketchSubsequenceEstimate_eq_smul hmTest (h p.1)
      (fun j' ↦ ε (g p.2 j')) Ttest j i
    have h2 := sketchSubsequenceEstimate_eq_smul hmTrain (h p.1)
      (fun j' ↦ ε (g p.2 j')) Ttrain j i'
    rw [← h1, ← h2]
    simp only [euclideanDist_eq_sqrt_sum_sq, Pi.sub_apply, Pi.zero_apply, sub_zero]
  simp only [hdist_eq]
  refine (sketched_diff_chebyshev_bound hmTrain hmTest hh hg hε hε₀ Ttrain Ttest j i i' hα).trans ?_
  have hle :
      (∑ j' ∈ univ.erase j,
          euclideanDist (multiSubsequence hmTest Ttest j' i)
            (multiSubsequence hmTrain Ttrain j' i') ^ 2) /
        ((k : ℝ) * ((1 / √δ) * (m : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) ^ 2) ≤
      (m : ℝ) * ((d : ℝ) - 1) /
        ((k : ℝ) * ((1 / √δ) * (m : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) ^ 2) := by
    gcongr
  exact hle.trans (chebyshev_sqrt_d_algebra hd hm hk hδ)

/-- **Sketched discord distance preservation under `k ≥ √d`** (`main.tex:419, 729-733`):
for any test/train pair `(i, i')` with true Euclidean distance `‖Δ‖` and window energy bounded by
`m (d - 1)`, with probability at least `1 - δ` over the hash seeds the sketched distance is
strictly greater than `‖Δ‖ - (1 / √δ) m d^{1/4}`. -/
theorem sketched_discord_preserved_prob {nTrain nTest m : ℕ}
    (hm : 1 ≤ m) (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (hh : IsTwoUniversal (PMF.uniformOfFintype ι) h)
    (hg : IsKWiseIndependentHash 2 g) (hε : ∀ y, ε y ^ 2 = 1) (hε₀ : 𝔼 y, ε y = 0)
    (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (j : Fin d) (i : Fin (nTest + 1 - m)) (i' : Fin (nTrain + 1 - m))
    (henergy : ∑ j' ∈ univ.erase j,
      euclideanDist (multiSubsequence hmTest Ttest j' i)
        (multiSubsequence hmTrain Ttrain j' i') ^ 2 ≤ (m : ℝ) * ((d : ℝ) - 1))
    (hk : √(d : ℝ) ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤
      (dens {p : ι × κ |
        euclideanDist (multiSubsequence hmTest Ttest j i) (multiSubsequence hmTrain Ttrain j i') -
          (1 / √δ) * (m : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) <
          euclideanDist
            (multiSubsequence hmTest (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest)
              (h p.1 j) i)
            (multiSubsequence hmTrain (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain)
              (h p.1 j) i')} : ℝ) := by
  classical
  have hd : 1 ≤ d := Fin.pos j
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hκ := hg.nonempty
  set α : ℝ := (1 / √δ) * (m : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)
  have hα : 0 < α := by positivity
  let bad : Finset (ι × κ) :=
    {p : ι × κ |
      α ≤ euclideanDist
        (sketchSubsequenceEstimate hmTest (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest j i -
          sketchSubsequenceEstimate hmTrain (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain j i')
        (multiSubsequence hmTest Ttest j i - multiSubsequence hmTrain Ttrain j i')}
  let good : Finset (ι × κ) :=
    {p : ι × κ |
      euclideanDist (multiSubsequence hmTest Ttest j i) (multiSubsequence hmTrain Ttrain j i') - α <
        euclideanDist
          (multiSubsequence hmTest (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest)
            (h p.1 j) i)
          (multiSubsequence hmTrain (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain)
            (h p.1 j) i')}
  have hbad_le : (dens bad : ℝ) ≤ δ := by
    refine (sketched_diff_chebyshev_bound hmTrain hmTest hh hg hε hε₀ Ttrain Ttest j i i' hα).trans
      ?_
    have hle :
        (∑ j' ∈ univ.erase j,
            euclideanDist (multiSubsequence hmTest Ttest j' i)
              (multiSubsequence hmTrain Ttrain j' i') ^ 2) / ((k : ℝ) * α ^ 2) ≤
          (m : ℝ) * ((d : ℝ) - 1) / ((k : ℝ) * α ^ 2) := by
      gcongr
    exact hle.trans (chebyshev_sqrt_d_algebra hd hm hk hδ)
  have hsub : ({p : ι × κ | p ∉ bad} : Finset (ι × κ)) ⊆ good := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, bad, good, not_le] at hp ⊢
    set u := sketchSubsequenceEstimate hmTest (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest j i -
      sketchSubsequenceEstimate hmTrain (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain j i'
    set v := multiSubsequence hmTest Ttest j i - multiSubsequence hmTrain Ttrain j i'
    have hR : euclideanDist
        (multiSubsequence hmTest (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest)
          (h p.1 j) i)
        (multiSubsequence hmTrain (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain)
          (h p.1 j) i') = euclideanDist u 0 := by
      rw [← euclideanDist_smul_sign (hε (g p.2 j))]
      have h1 := sketchSubsequenceEstimate_eq_smul hmTest (h p.1)
        (fun j' ↦ ε (g p.2 j')) Ttest j i
      have h2 := sketchSubsequenceEstimate_eq_smul hmTrain (h p.1)
        (fun j' ↦ ε (g p.2 j')) Ttrain j i'
      rw [← h1, ← h2]
      simp only [euclideanDist_eq_sqrt_sum_sq, u, Pi.sub_apply, Pi.zero_apply, sub_zero]
    have hΔ : euclideanDist (multiSubsequence hmTest Ttest j i)
        (multiSubsequence hmTrain Ttrain j i') = euclideanDist v 0 := by
      simp only [euclideanDist_eq_sqrt_sum_sq, v, Pi.sub_apply, Pi.zero_apply, sub_zero]
    rw [hR, hΔ]
    have htri : euclideanDist v 0 ≤ euclideanDist v u + euclideanDist u 0 :=
      euclideanDist_triangle v u 0
    rw [euclideanDist_comm v u] at htri
    linarith
  have hcomp : (dens bad : ℝ) + (dens ({p : ι × κ | p ∉ bad} : Finset (ι × κ)) : ℝ) = 1 := by
    have hq := dens_filter_add_dens_filter_not_eq_dens (s := (univ : Finset (ι × κ))) (· ∈ bad)
    rw [dens_univ] at hq
    have hbad_eq : ({p : ι × κ | p ∈ bad} : Finset (ι × κ)) = bad := by
      ext p; simp
    rw [hbad_eq] at hq
    exact_mod_cast hq
  have hmono : (dens ({p : ι × κ | p ∉ bad} : Finset (ι × κ)) : ℝ) ≤ (dens good : ℝ) := by
    exact_mod_cast dens_le_dens hsub
  change 1 - δ ≤ (dens good : ℝ)
  linarith

/-- Spike time series of length `100` placing `√99` at index `idx` and `-1 / √99` elsewhere;
used to prove `IsZNormalized` in `adversarial_zNorm_literal_bound_counterexample`. -/
private noncomputable def spikeSeries (idx : Fin 100) : TimeSeries 100 :=
  fun t ↦ if t = idx then √99 else -(1 / √99)

private theorem isZNormalized_spikeSeries (idx : Fin 100) : IsZNormalized (spikeSeries idx) := by
  have hsq : (√99 : ℝ) ^ 2 = 99 := Real.sq_sqrt (by norm_num)
  have hne : (√99 : ℝ) ≠ 0 := by positivity
  have hcard_erase : #(univ.erase idx) = 99 := by
    rw [card_erase_of_mem (mem_univ idx), card_univ, Fintype.card_fin]
  have hsum : ∑ t : Fin 100, spikeSeries idx t = 0 := by
    rw [← add_sum_erase _ _ (mem_univ idx)]
    have hrest :
        ∑ t ∈ univ.erase idx, spikeSeries idx t = ∑ _t ∈ univ.erase idx, (-(1 / √99)) :=
      sum_congr rfl fun t ht ↦ by simp [spikeSeries, ne_of_mem_erase ht]
    rw [hrest, sum_const, hcard_erase, nsmul_eq_mul]
    simp only [spikeSeries, ↓reduceIte]
    field_simp [hne]
    push_cast
    nlinarith [hsq]
  have hmean : seriesMean (spikeSeries idx) = 0 := by
    rw [seriesMean_eq_sum_div, hsum, zero_div]
  rw [isZNormalized_iff]
  refine ⟨hmean, ?_⟩
  rw [seriesVar_eq_sum_div, hmean]
  simp only [sub_zero]
  rw [← add_sum_erase _ _ (mem_univ idx)]
  have hrest_sq :
      ∑ t ∈ univ.erase idx, spikeSeries idx t ^ 2 = ∑ _t ∈ univ.erase idx, (-(1 / √99)) ^ 2 :=
    sum_congr rfl fun t ht ↦ by simp [spikeSeries, ne_of_mem_erase ht]
  rw [hrest_sq, sum_const, hcard_erase, nsmul_eq_mul]
  simp only [spikeSeries, ↓reduceIte, hsq]
  field_simp [hne]
  push_cast
  nlinarith [hsq]

/-- **Counterexample to the literal global-`z`-normalization Chebyshev bound**
(`main.tex:692-695, 731`): for `d = 4`, `k = 2 = √d`, `m = 1`, `δ = 1 / 4`, and length `n = 100`,
every dimension of both `T_train` and `T_test` is strictly `z`-normalized (`IsZNormalized`),
dimension `0` has an exact match `T^{(0)}_{test, 0} = T^{(0)}_{train, 0}`, and yet a misaligned
spike in `T^{(1)}` collides with dimension `0` with probability `1 / 2 > 1 / 4 = δ`, violating
`Pr[dist(R^{(h(0))}_{test, 0, 1}, R^{(h(0))}_{train, 0, 1}) ≥ (1 / √δ) m d^{1/4}] ≤ δ`. -/
theorem adversarial_zNorm_literal_bound_counterexample :
    ∃ (Ttrain Ttest : MultiTimeSeries 4 100),
      (∀ j : Fin 4, IsZNormalized (Ttrain j)) ∧
      (∀ j : Fin 4, IsZNormalized (Ttest j)) ∧
      multiSubsequence (by omega : 1 ≤ 100) Ttest 0 0 =
        multiSubsequence (by omega : 1 ≤ 100) Ttrain 0 0 ∧
      let h : (Fin 4 → Fin 2) → Fin 4 → Fin 2 := id
      let g : (Fin 4 → Bool) → Fin 4 → Bool := id
      let ε : Bool → ℝ := fun b ↦ if b then 1 else -1
      IsPairwiseIndependentHash h ∧
        IsKWiseIndependentHash 2 g ∧
        (∀ y, ε y ^ 2 = 1) ∧
        (𝔼 y, ε y = 0) ∧
        (1 / 4 : ℝ) <
          (dens {p : (Fin 4 → Fin 2) × (Fin 4 → Bool) |
            (1 / √(1 / 4 : ℝ)) * (1 : ℕ) * (4 : ℝ) ^ (1 / 4 : ℝ) ≤
              euclideanDist
                (multiSubsequence (by omega : 1 ≤ 100)
                  (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) Ttest) (h p.1 0) 0)
                (multiSubsequence (by omega : 1 ≤ 100)
                  (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) Ttrain) (h p.1 0) 0)} : ℝ) := by
  classical
  let Ttrain : MultiTimeSeries 4 100 :=
    fun j ↦ if j = 1 then spikeSeries ⟨1, by omega⟩ else spikeSeries ⟨2, by omega⟩
  let Ttest : MultiTimeSeries 4 100 :=
    fun j ↦ if j = 1 then spikeSeries ⟨0, by omega⟩ else spikeSeries ⟨2, by omega⟩
  refine ⟨Ttrain, Ttest, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [Ttrain]
    split_ifs <;> exact isZNormalized_spikeSeries _
  · intro j
    dsimp only [Ttest]
    split_ifs <;> exact isZNormalized_spikeSeries _
  · ext t
    simp [multiSubsequence_apply, Ttrain, Ttest]
  dsimp only
  have hh : IsPairwiseIndependentHash (id : (Fin 4 → Fin 2) → Fin 4 → Fin 2) :=
    (isKWiseIndependentHash_id 2).isPairwiseIndependentHash le_rfl
  have hg : IsKWiseIndependentHash 2 (id : (Fin 4 → Bool) → Fin 4 → Bool) :=
    isKWiseIndependentHash_id 2
  have hε : ∀ y : Bool, (if y then (1 : ℝ) else -1) ^ 2 = 1 := by
    intro y; cases y <;> norm_num
  have hε₀ : 𝔼 y : Bool, (if y then (1 : ℝ) else -1) = 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  refine ⟨hh, hg, hε, hε₀, ?_⟩
  let coll : Finset ((Fin 4 → Fin 2) × (Fin 4 → Bool)) :=
    {p | p.1 1 = p.1 0}
  let target : Finset ((Fin 4 → Fin 2) × (Fin 4 → Bool)) :=
    {p |
      (1 / √(1 / 4 : ℝ)) * (1 : ℕ) * (4 : ℝ) ^ (1 / 4 : ℝ) ≤
        euclideanDist
          (multiSubsequence (by omega : 1 ≤ 100)
            (sketchSeries (id p.1) (fun j' ↦ if id p.2 j' then (1 : ℝ) else -1) Ttest)
            (id p.1 0) 0)
          (multiSubsequence (by omega : 1 ≤ 100)
            (sketchSeries (id p.1) (fun j' ↦ if id p.2 j' then (1 : ℝ) else -1) Ttrain)
            (id p.1 0) 0)}
  have hthresh : (1 / √(1 / 4 : ℝ)) * (1 : ℕ) * (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 := by
    have hsqrt4 : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4pow : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have hsq : ((4 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hnn : 0 ≤ (4 : ℝ) ^ (1 / 4 : ℝ) := by positivity
      nlinarith
    rw [hsqrt4]
    norm_num
    linarith
  have hsub : coll ⊆ target := by
    intro p hp
    simp only [coll, target, mem_filter, mem_univ, true_and, id_eq] at hp ⊢
    have hdiff :
        multiSubsequence (by omega : 1 ≤ 100)
          (sketchSeries p.1 (fun j' ↦ if p.2 j' then (1 : ℝ) else -1) Ttest) (p.1 0) 0 0 -
        multiSubsequence (by omega : 1 ≤ 100)
          (sketchSeries p.1 (fun j' ↦ if p.2 j' then (1 : ℝ) else -1) Ttrain) (p.1 0) 0 0 =
        (if p.2 1 then (1 : ℝ) else -1) * (√99 + 1 / √99) := by
      simp only [multiSubsequence_apply, sketchSeries_eq_sum_ite]
      rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ (1 : Fin 4))]
      have hrest :
          ∑ j' ∈ univ.erase (1 : Fin 4),
            ((if p.1 j' = p.1 0 then
                Ttest j' ⟨(0 : Fin 100).1 + (0 : Fin 1).1, by omega⟩ *
                  (if p.2 j' then (1 : ℝ) else -1)
              else 0) -
             (if p.1 j' = p.1 0 then
                Ttrain j' ⟨(0 : Fin 100).1 + (0 : Fin 1).1, by omega⟩ *
                  (if p.2 j' then (1 : ℝ) else -1)
              else 0)) = 0 := by
        refine sum_eq_zero fun j' hj' ↦ ?_
        have hne1 : j' ≠ 1 := ne_of_mem_erase hj'
        have heq : Ttest j' = Ttrain j' := by simp [Ttest, Ttrain, hne1]
        rw [heq, sub_self]
      rw [hrest, add_zero]
      have h1test : Ttest 1 ⟨(0 : Fin 100).1 + (0 : Fin 1).1, by omega⟩ = √99 := by
        simp [Ttest, spikeSeries]
      have h1train : Ttrain 1 ⟨(0 : Fin 100).1 + (0 : Fin 1).1, by omega⟩ = -(1 / √99) := by
        simp [Ttrain, spikeSeries]
      rw [h1test, h1train]
      simp only [hp, ↓reduceIte]
      ring
    have hpos : 0 ≤ √99 + 1 / √99 := by positivity
    have habs_val :
        |(if p.2 1 then (1 : ℝ) else -1) * (√99 + 1 / √99)| = √99 + 1 / √99 := by
      rw [abs_mul, abs_of_nonneg hpos]
      cases p.2 1 <;> norm_num
    have hdist_val :
        euclideanDist
          (multiSubsequence (by omega : 1 ≤ 100)
            (sketchSeries p.1 (fun j' ↦ if p.2 j' then (1 : ℝ) else -1) Ttest) (p.1 0) 0)
          (multiSubsequence (by omega : 1 ≤ 100)
            (sketchSeries p.1 (fun j' ↦ if p.2 j' then (1 : ℝ) else -1) Ttrain) (p.1 0) 0) =
        √99 + 1 / √99 := by
      rw [euclideanDist_eq_sqrt_sum_sq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, hdiff, habs_val]
    rw [hdist_val]
    have h9 : (9 : ℝ) ≤ √99 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hinv_nn : (0 : ℝ) ≤ 1 / √99 := by positivity
    linarith
  have hcoll_dens : (dens coll : ℝ) = 1 / 2 := by
    have h1 :
        (dens coll : ℝ) =
          𝔼 p : (Fin 4 → Fin 2) × (Fin 4 → Bool),
            (if p.1 1 = p.1 0 then (1 : ℝ) else 0) :=
      (Fintype.expect_boole _).symm
    rw [h1, Fintype.expect_prod_type]
    have hinner : ∀ θ : Fin 4 → Fin 2,
        (𝔼 _φ : Fin 4 → Bool, (if θ 1 = θ 0 then (1 : ℝ) else 0)) =
          if θ 1 = θ 0 then (1 : ℝ) else 0 := fun θ ↦ Fintype.expect_const _
    rw [expect_congr rfl fun θ _ ↦ hinner θ]
    have hcol := expect_collision_eq_of_pairwiseIndependentHash hh
      (show (1 : Fin 4) ≠ 0 by decide)
    simpa only [id_eq, Nat.cast_ofNat, one_div] using hcol
  have hmono : (dens coll : ℝ) ≤ (dens target : ℝ) := by
    exact_mod_cast dens_le_dens hsub
  change (1 / 4 : ℝ) < (dens target : ℝ)
  linarith

end LemmaCS

end Papers.arxiv_2311_03393
