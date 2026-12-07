module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2305_04378.Asymptotics
public import Papers.arxiv_2305_04378.CrossDynamics

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Contiguous $k$-Filled Interval Bounds

Shared definitions and probability bounds for contiguous occupied intervals (`k`-filled blocks)
along indexed segments and horizontal/vertical lines in $B_n$:

1. **Contiguous $k$-filled blocks (`HasContigIntervalIn`)**: monotonicity, measurability, range
   locality, and upper bound $\le n p^k$.
2. **Horizontal and vertical lattice segments**: `horizLineMap`, `vertLineMap`, injectivity, and
   `latticeBox2D` containment.
3. **Lower bounds and high-probability occurrence**: exponential lower bound
   $1 - e^{-\lfloor n / k \rfloor p^k}$, uniform lower bound $\min(n p^k, 1) / (4 k)$, and
   high-probability guarantees (`withHighProb_hasContigIntervalIn`,
   `withHighProb_hasContigIntervalIn_const`).

## Main declarations

- `Papers.arxiv_2305_04378.HasContigIntervalIn`,
  `Papers.arxiv_2305_04378.measurableSet_hasContigIntervalIn`,
  `Papers.arxiv_2305_04378.hasContigIntervalIn_prob_le`,
  `Papers.arxiv_2305_04378.hasContigIntervalIn_prob_ge_exp`,
  `Papers.arxiv_2305_04378.hasContigIntervalIn_prob_ge`,
  `Papers.arxiv_2305_04378.withHighProb_hasContigIntervalIn`,
  `Papers.arxiv_2305_04378.withHighProb_hasContigIntervalIn_const`.
- `Papers.arxiv_2305_04378.horizLineMap`, `Papers.arxiv_2305_04378.vertLineMap`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v2`):
- `\label{sec-bp-upper}` (lines 886–891): contiguous $k$-filled rows/columns in $B_n$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Finset unitInterval

/-! ### 1. Definitions, measurability, and upper bound -/

section ContigIntervals

/-- A set $S \subseteq \iota$ contains a contiguous $k$-filled block along the indexed segment
$g(0), \dots, g(n - 1)$ if $g(i), \dots, g(i + k - 1) \in S$ for some $i$ with $i + k \le n$. -/
def HasContigIntervalIn {ι : Type*} (g : ℕ → ι) (k n : ℕ) (S : Set ι) : Prop :=
  ∃ i : ℕ, i + k ≤ n ∧ ∀ j < k, g (i + j) ∈ S

theorem hasContigIntervalIn_def {ι : Type*} (g : ℕ → ι) (k n : ℕ) (S : Set ι) :
    HasContigIntervalIn g k n S ↔ ∃ i : ℕ, i + k ≤ n ∧ ∀ j < k, g (i + j) ∈ S := by
  exact Iff.rfl

theorem isUpperSet_hasContigIntervalIn {ι : Type*} (g : ℕ → ι) (k n : ℕ) :
    IsUpperSet {S : Set ι | HasContigIntervalIn g k n S} := by
  rintro S₁ S₂ hsub ⟨i, hi, hmem⟩
  exact ⟨i, hi, fun j hj ↦ hsub (hmem j hj)⟩

theorem hasContigIntervalIn_mono_set {ι : Type*} {g : ℕ → ι} {k n : ℕ} {S₁ S₂ : Set ι}
    (hsub : S₁ ⊆ S₂) (h : HasContigIntervalIn g k n S₁) : HasContigIntervalIn g k n S₂ :=
  isUpperSet_hasContigIntervalIn g k n hsub h

theorem hasContigIntervalIn_mono_len {ι : Type*} {g : ℕ → ι} {k n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    {S : Set ι} (h : HasContigIntervalIn g k n₁ S) : HasContigIntervalIn g k n₂ S := by
  obtain ⟨i, hi, hmem⟩ := h
  exact ⟨i, hi.trans hle, hmem⟩

private def contigFinset {ι : Type*} [DecidableEq ι] (g : ℕ → ι) (k i : ℕ) : Finset ι :=
  (Finset.range k).image fun j ↦ g (i + j)

private lemma mem_contigFinset_subset_iff {ι : Type*} [DecidableEq ι] {g : ℕ → ι}
    {k i : ℕ} {S : Set ι} :
    (contigFinset g k i : Set ι) ⊆ S ↔ ∀ j < k, g (i + j) ∈ S := by
  simp [contigFinset, Set.subset_def]

private lemma card_contigFinset_eq {ι : Type*} [DecidableEq ι] {g : ℕ → ι} {k n i : ℕ}
    (hg : Set.InjOn g (Finset.range n : Set ℕ)) (hi : i + k ≤ n) :
    #(contigFinset g k i) = k := by
  rw [contigFinset, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  have h1 : i + j₁ ∈ (Finset.range n : Set ℕ) := by
    rw [Finset.mem_coe, Finset.mem_range]; omega
  have h2 : i + j₂ ∈ (Finset.range n : Set ℕ) := by
    rw [Finset.mem_coe, Finset.mem_range]; omega
  exact Nat.add_left_cancel (hg h1 h2 heq)

theorem measurableSet_hasContigIntervalIn {ι : Type*} (g : ℕ → ι) (k n : ℕ) :
    MeasurableSet {S : Set ι | HasContigIntervalIn g k n S} := by
  classical
  have heq : {S : Set ι | HasContigIntervalIn g k n S} =
      ⋃ i ∈ (Finset.range (n + 1)).filter (fun i ↦ i + k ≤ n),
        {S : Set ι | (contigFinset g k i : Set ι) ⊆ S} := by
    ext S
    simp only [Set.mem_ofPred_eq, hasContigIntervalIn_def, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_range, mem_contigFinset_subset_iff, exists_prop]
    refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, ⟨by omega, hi⟩, h⟩, fun ⟨i, ⟨_, hi⟩, h⟩ ↦ ⟨i, hi, h⟩⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun i _ ↦ measurableSet_subset_finset (contigFinset g k i)

theorem hasContigIntervalIn_dependsOn_range {ι : Type*} (g : ℕ → ι) (k n : ℕ) (S : Set ι) :
    HasContigIntervalIn g k n S ↔
      HasContigIntervalIn g k n (S ∩ g '' (Finset.range n : Set ℕ)) := by
  refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ ⟨h j hj, ?_⟩⟩,
      fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ (h j hj).1⟩⟩
  exact ⟨i + j, by simp; omega, rfl⟩

/-- Upper bound for contiguous $k$-filled blocks: $\mathbb{P}(\text{$k$-filled}) \le n p^k$
whenever $k \ge 1$ and $g$ is injective on $\{0, \dots, n - 1\}$. -/
theorem hasContigIntervalIn_prob_le {ι : Type*} {g : ℕ → ι} {k n : ℕ} (_hk : 1 ≤ k)
    (hg : Set.InjOn g (Finset.range n : Set ℕ)) (u : Set ι) (p : unitInterval) :
    (setBer(u, p)).real {S : Set ι | HasContigIntervalIn g k n S} ≤ (n : ℝ) * (p : ℝ) ^ k := by
  classical
  by_cases hkn : n < k
  · have hemp : {S : Set ι | HasContigIntervalIn g k n S} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hasContigIntervalIn_def]
      intro ⟨i, hi, _⟩
      omega
    rw [hemp, measureReal_empty]
    exact mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (unitInterval.nonneg p) k)
  · have hkn' : k ≤ n := not_lt.mp hkn
    let idx : Finset ℕ := Finset.range (n - k + 1)
    have hsub : {S : Set ι | HasContigIntervalIn g k n S} ⊆
        ⋃ i ∈ idx, {S : Set ι | (contigFinset g k i : Set ι) ⊆ S} := by
      intro S ⟨i, hi, hmem⟩
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
      exact mem_contigFinset_subset_iff.mpr hmem
    have hm : (setBer(u, p)) (⋃ i ∈ idx, {S : Set ι | (contigFinset g k i : Set ι) ⊆ S}) ≤
        ∑ i ∈ idx, (setBer(u, p)) {S : Set ι | (contigFinset g k i : Set ι) ⊆ S} :=
      measure_biUnion_finset_le _ _
    have hfin :
        ∑ i ∈ idx, (setBer(u, p)) {S : Set ι | (contigFinset g k i : Set ι) ⊆ S} ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
    have hreal_le : (setBer(u, p)).real {S : Set ι | HasContigIntervalIn g k n S} ≤
        ∑ i ∈ idx, (setBer(u, p)).real {S : Set ι | (contigFinset g k i : Set ι) ⊆ S} := by
      calc
        (setBer(u, p)).real {S : Set ι | HasContigIntervalIn g k n S}
          ≤ (setBer(u, p)).real (⋃ i ∈ idx, {S : Set ι | (contigFinset g k i : Set ι) ⊆ S}) :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
        _ ≤ (∑ i ∈ idx, (setBer(u, p)) {S : Set ι | (contigFinset g k i : Set ι) ⊆ S}).toReal :=
            ENNReal.toReal_mono hfin hm
        _ = ∑ i ∈ idx, (setBer(u, p)).real {S : Set ι | (contigFinset g k i : Set ι) ⊆ S} :=
            ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    have hterm : ∀ i ∈ idx,
        (setBer(u, p)).real {S : Set ι | (contigFinset g k i : Set ι) ⊆ S} ≤ (p : ℝ) ^ k := by
      intro i hiI
      have hi_le : i + k ≤ n := by rw [Finset.mem_range] at hiI; omega
      by_cases hiu : ((contigFinset g k i : Set ι) ⊆ u)
      · rw [setBernoulli_real_subset_finset p hiu, card_contigFinset_eq hg hi_le]
      · rw [setBernoulli_real_subset_finset_of_not_subset p hiu]
        exact pow_nonneg (unitInterval.nonneg p) k
    have hI_le : (#idx : ℝ) ≤ (n : ℝ) := by
      have hcard : #idx = n - k + 1 := Finset.card_range _
      exact_mod_cast (show #idx ≤ n by omega)
    calc
      (setBer(u, p)).real {S : Set ι | HasContigIntervalIn g k n S}
        ≤ ∑ i ∈ idx, (setBer(u, p)).real {S : Set ι | (contigFinset g k i : Set ι) ⊆ S} :=
          hreal_le
      _ ≤ ∑ _i ∈ idx, (p : ℝ) ^ k := Finset.sum_le_sum hterm
      _ = (#idx : ℝ) * (p : ℝ) ^ k := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (p : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hI_le (pow_nonneg (unitInterval.nonneg p) k)

/-- Horizontal line segment $(x_0, y_0), (x_0 + 1, y_0), \dots$ in $\mathbb{Z}^2$. -/
def horizLineMap (x₀ y₀ : ℤ) (j : ℕ) : ℤ × ℤ := (x₀ + (j : ℤ), y₀)

theorem horizLineMap_def (x₀ y₀ : ℤ) (j : ℕ) :
    horizLineMap x₀ y₀ j = (x₀ + (j : ℤ), y₀) := by rfl

/-- Vertical line segment $(x_0, y_0), (x_0, y_0 + 1), \dots$ in $\mathbb{Z}^2$. -/
def vertLineMap (x₀ y₀ : ℤ) (j : ℕ) : ℤ × ℤ := (x₀, y₀ + (j : ℤ))

theorem vertLineMap_def (x₀ y₀ : ℤ) (j : ℕ) :
    vertLineMap x₀ y₀ j = (x₀, y₀ + (j : ℤ)) := by rfl

theorem horizLineMap_injective (x₀ y₀ : ℤ) : Function.Injective (horizLineMap x₀ y₀) := by
  intro i j hij; rw [horizLineMap_def, horizLineMap_def] at hij; injection hij with h1; omega

theorem vertLineMap_injective (x₀ y₀ : ℤ) : Function.Injective (vertLineMap x₀ y₀) := by
  intro i j hij; rw [vertLineMap_def, vertLineMap_def] at hij; injection hij with _ h2; omega

theorem horizLineMap_mem_latticeBox2D {n : ℕ} {x₀ y₀ : ℤ} {j : ℕ} (hx₀ : 0 ≤ x₀)
    (hjn : x₀ + (j : ℤ) < (n : ℤ)) (hy₀ : 0 ≤ y₀) (hyn : y₀ < (n : ℤ)) :
    horizLineMap x₀ y₀ j ∈ latticeBox2D n := by
  rw [horizLineMap_def, mem_latticeBox2D]; omega

theorem vertLineMap_mem_latticeBox2D {n : ℕ} {x₀ y₀ : ℤ} {j : ℕ} (hx₀ : 0 ≤ x₀)
    (hxn : x₀ < (n : ℤ)) (hy₀ : 0 ≤ y₀) (hjn : y₀ + (j : ℤ) < (n : ℤ)) :
    vertLineMap x₀ y₀ j ∈ latticeBox2D n := by
  rw [vertLineMap_def, mem_latticeBox2D]; omega

theorem hasContigIntervalIn_horizLineMap_dependsOn_box {boxN k n : ℕ} {x₀ y₀ : ℤ}
    (hx₀ : 0 ≤ x₀) (hxn : x₀ + (n : ℤ) ≤ (boxN : ℤ)) (hy₀ : 0 ≤ y₀) (hyn : y₀ < (boxN : ℤ))
    (S : Set (ℤ × ℤ)) :
    HasContigIntervalIn (horizLineMap x₀ y₀) k n S ↔
      HasContigIntervalIn (horizLineMap x₀ y₀) k n (S ∩ (latticeBox2D boxN : Set (ℤ × ℤ))) := by
  refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ ⟨h j hj, ?_⟩⟩,
      fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ (h j hj).1⟩⟩
  exact Finset.mem_coe.mpr (horizLineMap_mem_latticeBox2D hx₀ (by omega) hy₀ hyn)

theorem hasContigIntervalIn_vertLineMap_dependsOn_box {boxN k n : ℕ} {x₀ y₀ : ℤ}
    (hx₀ : 0 ≤ x₀) (hxn : x₀ < (boxN : ℤ)) (hy₀ : 0 ≤ y₀) (hyn : y₀ + (n : ℤ) ≤ (boxN : ℤ))
    (S : Set (ℤ × ℤ)) :
    HasContigIntervalIn (vertLineMap x₀ y₀) k n S ↔
      HasContigIntervalIn (vertLineMap x₀ y₀) k n (S ∩ (latticeBox2D boxN : Set (ℤ × ℤ))) := by
  refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ ⟨h j hj, ?_⟩⟩,
      fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ (h j hj).1⟩⟩
  exact Finset.mem_coe.mpr (vertLineMap_mem_latticeBox2D hx₀ hxn hy₀ (by omega))

end ContigIntervals

/-! ### 2. Lower bounds and high-probability occurrence -/

section ContigLowerBounds

private lemma one_sub_pow_le_quadratic' (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 - q) ^ n ≤ 1 - (n : ℝ) * q + ((n : ℝ) * q) ^ 2 / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hq1)
    have hdiff :
        (1 - ((n + 1 : ℕ) : ℝ) * q + (((n + 1 : ℕ) : ℝ) * q) ^ 2 / 2) -
          (1 - (n : ℝ) * q + ((n : ℝ) * q) ^ 2 / 2) * (1 - q) =
        q ^ 2 / 2 + (n : ℝ) ^ 2 * q ^ 3 / 2 := by push_cast; ring
    have hnn : 0 ≤ q ^ 2 / 2 + (n : ℝ) ^ 2 * q ^ 3 / 2 := by positivity
    rw [pow_succ]; linarith

private lemma one_sub_pow_ge_half_mul' {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hnq : (n : ℝ) * q ≤ 1) :
    (n : ℝ) * q / 2 ≤ 1 - (1 - q) ^ n := by
  have hquad := one_sub_pow_le_quadratic' n hq0 hq1
  have h0 : 0 ≤ (n : ℝ) * q := mul_nonneg (Nat.cast_nonneg n) hq0
  have hsq : ((n : ℝ) * q) ^ 2 ≤ (n : ℝ) * q := by nlinarith
  linarith

private lemma hasContigIntervalIn_prob_ge_block_pow {ι : Type*} {g : ℕ → ι} {k n : ℕ}
    (hg : Set.InjOn g (Finset.range n : Set ℕ)) (p : unitInterval) :
    1 - (1 - (p : ℝ) ^ k) ^ (n / k) ≤
      (setBer((Set.univ : Set ι), p)).real {S : Set ι | HasContigIntervalIn g k n S} := by
  classical
  let m : ℕ := n / k
  let block : ℕ → Finset ι := fun b ↦ contigFinset g k (b * k)
  let E : ℕ → Set (Set ι) := fun b ↦ {S : Set ι | (block b : Set ι) ⊆ S}
  let F : ℕ → Set (Set ι) := fun b ↦ (E b)ᶜ
  have hbk_le : ∀ b ∈ Finset.range m, b * k + k ≤ n := fun b hb ↦ by
    rw [Finset.mem_range] at hb
    calc
      b * k + k = (b + 1) * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right k hb
      _ ≤ n := Nat.div_mul_le_self n k
  have hsub : (⋃ b ∈ Finset.range m, E b) ⊆ {S : Set ι | HasContigIntervalIn g k n S} := by
    intro S hS
    rw [Set.mem_iUnion₂] at hS
    obtain ⟨b, hb, hEb⟩ := hS
    exact ⟨b * k, hbk_le b hb, mem_contigFinset_subset_iff.mp hEb⟩
  have hdisj : (Finset.range m : Set ℕ).PairwiseDisjoint (fun b ↦ (block b : Set ι)) := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    simp only [block, contigFinset, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hxa hxb
    obtain ⟨j₁, hj₁, rfl⟩ := hxa
    obtain ⟨j₂, hj₂, heq⟩ := hxb
    have ha_lt : a * k + j₁ < n := by nlinarith [hbk_le a (Finset.mem_range.mpr ha)]
    have hb_lt : b * k + j₂ < n := by nlinarith [hbk_le b (Finset.mem_range.mpr hb)]
    have h1 : a * k + j₁ ∈ (Finset.range n : Set ℕ) := by
      rw [Finset.mem_coe, Finset.mem_range]; exact ha_lt
    have h2 : b * k + j₂ ∈ (Finset.range n : Set ℕ) := by
      rw [Finset.mem_coe, Finset.mem_range]; exact hb_lt
    have hind := hg h1 h2 heq.symm
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a + 1) * k ≤ b * k := Nat.mul_le_mul_right k hlt
      nlinarith
    · have : (b + 1) * k ≤ a * k := Nat.mul_le_mul_right k hgt
      nlinarith
  have hmF : ∀ b ∈ Finset.range m, MeasurableSet (F b) := fun b _ ↦
    (measurableSet_subset_finset (block b)).compl
  have hFdep : ∀ b ∈ Finset.range m, ∀ S : Set ι,
      S ∈ F b ↔ S ∩ (block b : Set ι) ∈ F b := fun b _ S ↦ by
    simp only [F, E, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.subset_inter_iff,
      Set.Subset.rfl, and_true]
  have hprod_eq : (setBer((Set.univ : Set ι), p)).real (⋂ b ∈ Finset.range m, F b) =
      ∏ b ∈ Finset.range m, (setBer((Set.univ : Set ι), p)).real (F b) :=
    setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p (Finset.range m)
      hdisj hmF hFdep
  have hF_val : ∀ b ∈ Finset.range m,
      (setBer((Set.univ : Set ι), p)).real (F b) = 1 - (p : ℝ) ^ k := fun b hb ↦ by
    have hmE : MeasurableSet (E b) := measurableSet_subset_finset (block b)
    rw [show F b = (E b)ᶜ from rfl, probReal_compl_eq_one_sub hmE,
      setBernoulli_real_subset_finset p (Set.subset_univ _),
      card_contigFinset_eq hg (hbk_le b hb)]
  have hcompl_eq : (⋃ b ∈ Finset.range m, E b)ᶜ = ⋂ b ∈ Finset.range m, F b := by
    simp only [F, Set.compl_iUnion]
  have hmU : MeasurableSet (⋃ b ∈ Finset.range m, E b) :=
    Finset.measurableSet_biUnion _ fun b _ ↦ measurableSet_subset_finset (block b)
  have hU_eq : (setBer((Set.univ : Set ι), p)).real (⋃ b ∈ Finset.range m, E b) =
      1 - (1 - (p : ℝ) ^ k) ^ m := by
    have hc := probReal_compl_eq_one_sub (μ := setBer((Set.univ : Set ι), p)) hmU
    rw [hcompl_eq, hprod_eq, Finset.prod_congr rfl hF_val, Finset.prod_const,
      Finset.card_range] at hc
    linarith
  rw [← hU_eq]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

/-- Exponential lower bound for contiguous $k$-filled blocks:
$1 - e^{-\lfloor n / k \rfloor p^k} \le \mathbb{P}(\text{$k$-filled})$. -/
theorem hasContigIntervalIn_prob_ge_exp {ι : Type*} {g : ℕ → ι} {k n : ℕ}
    (hg : Set.InjOn g (Finset.range n : Set ℕ)) (p : unitInterval) :
    1 - Real.exp (-((n / k : ℕ) : ℝ) * (p : ℝ) ^ k) ≤
      (setBer((Set.univ : Set ι), p)).real {S : Set ι | HasContigIntervalIn g k n S} := by
  have h01 : 0 ≤ 1 - (p : ℝ) ^ k :=
    sub_nonneg.mpr (pow_le_one₀ (unitInterval.nonneg p) (unitInterval.le_one p))
  have hpow : (1 - (p : ℝ) ^ k) ^ (n / k) ≤ Real.exp (-((n / k : ℕ) : ℝ) * (p : ℝ) ^ k) := by
    calc
      (1 - (p : ℝ) ^ k) ^ (n / k)
        ≤ (Real.exp (-((p : ℝ) ^ k))) ^ (n / k) :=
          pow_le_pow_left₀ h01 (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (((n / k : ℕ) : ℝ) * (-((p : ℝ) ^ k))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((n / k : ℕ) : ℝ) * (p : ℝ) ^ k) := by ring_nf
  exact (sub_le_sub_left hpow 1).trans (hasContigIntervalIn_prob_ge_block_pow hg p)

/-- Uniform linear/capped lower bound for contiguous $k$-filled blocks: whenever $1 \le k \le n$
and $g$ is injective on $\{0, \dots, n - 1\}$,
$\min(n p^k, 1) / (4 k) \le \mathbb{P}(\text{$k$-filled})$. -/
theorem hasContigIntervalIn_prob_ge {ι : Type*} {g : ℕ → ι} {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hg : Set.InjOn g (Finset.range n : Set ℕ)) (p : unitInterval) :
    min ((n : ℝ) * (p : ℝ) ^ k) 1 / (4 * (k : ℝ)) ≤
      (setBer((Set.univ : Set ι), p)).real {S : Set ι | HasContigIntervalIn g k n S} := by
  let m : ℕ := n / k
  have hm1 : 1 ≤ m := Nat.div_pos hkn hk
  let q : ℝ := (p : ℝ) ^ k
  have hq0 : 0 ≤ q := pow_nonneg (unitInterval.nonneg p) k
  have hq1 : q ≤ 1 := pow_le_one₀ (unitInterval.nonneg p) (unitInterval.le_one p)
  have hdiv_ge : (n : ℝ) / (2 * (k : ℝ)) ≤ (m : ℝ) := by
    have hmod : k * (n / k) + n % k = n := Nat.div_add_mod n k
    have hmod_lt : n % k < k := Nat.mod_lt n hk
    have hk_le : k ≤ k * (n / k) := Nat.le_mul_of_pos_right k hm1
    have hnat : n ≤ m * (2 * k) := by dsimp only [m]; nlinarith
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    rw [div_le_iff₀ hk_pos]
    exact_mod_cast hnat
  have h1m : min ((n : ℝ) * q) 1 / (4 * (k : ℝ)) ≤ 1 - (1 - q) ^ m := by
    by_cases hmq : (m : ℝ) * q ≤ 1
    · have hhalf := one_sub_pow_ge_half_mul' hq0 hq1 hmq
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hle_nq : (n : ℝ) * q / (4 * (k : ℝ)) ≤ (m : ℝ) * q / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hdiv_ge hq0
        have heq : (n : ℝ) / (2 * (k : ℝ)) * q / 2 = (n : ℝ) * q / (4 * (k : ℝ)) := by ring
        linarith
      have hmin_le : min ((n : ℝ) * q) 1 / (4 * (k : ℝ)) ≤ (n : ℝ) * q / (4 * (k : ℝ)) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      exact hmin_le.trans (hle_nq.trans hhalf)
    · have hmq_gt : 1 < (m : ℝ) * q := lt_of_not_ge hmq
      have hquarter : 1 / 4 ≤ 1 - (1 - q) ^ m := by
        by_cases hq_half : 1 / 2 < q
        · have hpow_le : (1 - q) ^ m ≤ 1 - q := by
            simpa using pow_le_pow_of_le_one (sub_nonneg.mpr hq1) (by linarith) hm1
          linarith
        · have hq_le : q ≤ 1 / 2 := not_lt.mp hq_half
          have hq_pos : 0 < q := by
            by_contra hnot
            have hq_eq : q = 0 := le_antisymm (not_lt.mp hnot) hq0
            rw [hq_eq, mul_zero] at hmq_gt
            linarith
          let m₀ : ℕ := ⌊1 / q⌋₊
          have hm₀_ge : 2 ≤ m₀ := by
            refine Nat.le_floor ?_
            rw [Nat.cast_ofNat, le_div_iff₀ hq_pos]
            linarith
          have hm₀_lt : (m₀ : ℝ) < (m : ℝ) :=
            (Nat.floor_le (by positivity)).trans_lt ((div_lt_iff₀ hq_pos).mpr hmq_gt)
          have hm₀_le : m₀ ≤ m := Nat.le_of_lt (Nat.cast_lt.mp hm₀_lt)
          have hm₀q_le : (m₀ : ℝ) * q ≤ 1 :=
            (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hq_pos.le).trans_eq
              (one_div_mul_cancel hq_pos.ne')
          have hm₀q_ge : 1 / 2 ≤ (m₀ : ℝ) * q := by
            have hlt1 : 1 / q < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one (1 / q)
            have hmul := mul_lt_mul_of_pos_right hlt1 hq_pos
            rw [one_div_mul_cancel hq_pos.ne'] at hmul
            linarith
          have hpow_le : (1 - q) ^ m ≤ (1 - q) ^ m₀ :=
            pow_le_pow_of_le_one (sub_nonneg.mpr hq1) (by linarith) hm₀_le
          have hhalf := one_sub_pow_ge_half_mul' hq0 hq1 hm₀q_le
          linarith
      have hmin_le : min ((n : ℝ) * q) 1 / (4 * (k : ℝ)) ≤ 1 / 4 := by
        have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        calc
          min ((n : ℝ) * q) 1 / (4 * (k : ℝ)) ≤ 1 / (4 * (k : ℝ)) :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
          _ ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one zero_lt_four (by linarith)
      exact hmin_le.trans hquarter
  exact h1m.trans (hasContigIntervalIn_prob_ge_block_pow hg p)

/-- If $\lfloor n(p) / k(p) \rfloor p^{k(p)} \to \infty$, then a contiguous $k(p)$-filled block
occurs with high probability. -/
theorem withHighProb_hasContigIntervalIn {ι : Type*} (g : unitInterval → ℕ → ι)
    (k n : unitInterval → ℕ)
    (hg : ∀ᶠ p in smallProbFilter, Set.InjOn (g p) (Finset.range (n p) : Set ℕ))
    (htend : Tendsto (fun p : unitInterval ↦ ((n p / k p : ℕ) : ℝ) * (p : ℝ) ^ (k p))
      smallProbFilter atTop) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set ι), p))
      (fun p ↦ {S : Set ι | HasContigIntervalIn (g p) (k p) (n p) S}) := by
  have hm : ∀ᶠ p in smallProbFilter,
      MeasurableSet {S : Set ι | HasContigIntervalIn (g p) (k p) (n p) S} :=
    Eventually.of_forall fun p ↦ measurableSet_hasContigIntervalIn (g p) (k p) (n p)
  rw [withHighProb_iff_tendsto_compl_zero hm]
  have hexp : Tendsto (fun p : unitInterval ↦ Real.exp (-((n p / k p : ℕ) : ℝ) * (p : ℝ) ^ (k p)))
      smallProbFilter (nhds 0) := by
    have hneg : Tendsto (fun p : unitInterval ↦ -((n p / k p : ℕ) : ℝ) * (p : ℝ) ^ (k p))
        smallProbFilter atBot := by
      simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp htend
    exact Real.tendsto_exp_atBot.comp hneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hg] with p hpg
  rw [probReal_compl_eq_one_sub (measurableSet_hasContigIntervalIn (g p) (k p) (n p))]
  linarith [hasContigIntervalIn_prob_ge_exp (k := k p) hpg p]

/-- Constant-$k$ convenience version of `withHighProb_hasContigIntervalIn`: if $k \ge 1$ is fixed
and $n(p) p^k \to \infty$, then a contiguous $k$-filled block occurs with high probability. -/
theorem withHighProb_hasContigIntervalIn_const {ι : Type*} (g : unitInterval → ℕ → ι)
    {k : ℕ} (hk : 1 ≤ k) (n : unitInterval → ℕ)
    (hg : ∀ᶠ p in smallProbFilter, Set.InjOn (g p) (Finset.range (n p) : Set ℕ))
    (htend : Tendsto (fun p : unitInterval ↦ (n p : ℝ) * (p : ℝ) ^ k) smallProbFilter atTop) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set ι), p))
      (fun p ↦ {S : Set ι | HasContigIntervalIn (g p) k (n p) S}) := by
  refine withHighProb_hasContigIntervalIn g (fun _ ↦ k) n hg ?_
  rw [tendsto_atTop] at htend ⊢
  intro b
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  filter_upwards [htend (2 * (k : ℝ) * max b 1),
    htend (k : ℝ)] with p hpb hpk
  have hnp_ge : (k : ℝ) ≤ (n p : ℝ) * (p : ℝ) ^ k := hpk
  have hkn : k ≤ n p := by
    have hp_le1 : (p : ℝ) ^ k ≤ 1 := pow_le_one₀ (unitInterval.nonneg p) (unitInterval.le_one p)
    have hkn_real : (k : ℝ) ≤ (n p : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (n p), pow_nonneg (unitInterval.nonneg p) k]
    exact_mod_cast hkn_real
  have hdiv_ge : (n p : ℝ) / (2 * (k : ℝ)) ≤ ((n p / k : ℕ) : ℝ) := by
    have hmod : k * (n p / k) + n p % k = n p := Nat.div_add_mod (n p) k
    have hmod_lt : n p % k < k := Nat.mod_lt (n p) hk
    have hk_le : k ≤ k * (n p / k) := Nat.le_mul_of_pos_right k (Nat.div_pos hkn hk)
    have hnat : n p ≤ (n p / k) * (2 * k) := by nlinarith
    exact_mod_cast (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mpr
      (by exact_mod_cast hnat)
  have hmul := mul_le_mul_of_nonneg_right hdiv_ge (pow_nonneg (unitInterval.nonneg p) k)
  have hb_le : max b 1 ≤ (n p : ℝ) / (2 * (k : ℝ)) * (p : ℝ) ^ k := by
    calc
      max b 1 = (2 * (k : ℝ) * max b 1) / (2 * (k : ℝ)) := by field_simp
      _ ≤ ((n p : ℝ) * (p : ℝ) ^ k) / (2 * (k : ℝ)) :=
        div_le_div_of_nonneg_right hpb (by positivity)
      _ = (n p : ℝ) / (2 * (k : ℝ)) * (p : ℝ) ^ k := by ring
  exact (le_max_left b 1).trans (hb_le.trans hmul)

end ContigLowerBounds

end Papers.arxiv_2305_04378
