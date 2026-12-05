module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragesh Jaiswal, Amit Kumar, "Universal Weak
   Coreset", arXiv:2305.16890, https://arxiv.org/abs/2305.16890. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16890.WeightedPMF
import Mathlib.Basic.Real.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map

/-!
# $k$-Means++ Initialization and Arthur–Vassilvitskii Bound

This module implements $k$-means++ ($D^z$-sampling) and its $r$-trial boosted variant inside
`MetricProg` and proves the Arthur–Vassilvitskii (2007) $O(\log k)$-approximation bound for
both $z = 1$ ($k$-median) and $z = 2$ ($k$-means) in general metric spaces.

## Main definitions

* `Papers.arxiv_2305_16890.kmeansPPPMF`: $k$-means++ center-set distribution.
* `Papers.arxiv_2305_16890.kmeansPPFactor`: $2 \cdot 2^{2z} (1 + H_{k-1})$.
* `Papers.arxiv_2305_16890.kmeansPPProg`, `boostedKMeansPPProg`: $k$-means++ and boosted
  $k$-means++ programs in `MetricProg`, costing at most `2 * k * |X|` and `2 * (r + 1) * k * |X|`.

## Main results

* `Papers.arxiv_2305_16890.kmeansPPPMF_expect_le`: Arthur–Vassilvitskii expectation bound.
* `Papers.arxiv_2305_16890.boostedKMeansPPProg_prob_bad_le`: boosted failure probability
  at most `(1 / 2) ^ (r + 1)`.
-/

public section

namespace Papers.arxiv_2305_16890

open scoped BigOperators NNReal ENNReal

universe u

/-- Partition sum helper avoiding dependent-rewrite motive issues. -/
private theorem sum_partition_fin {𝒳 : Type*} {k : ℕ}
    {X : Finset 𝒳} {P : Fin k → Finset 𝒳}
    (hpart : ∀ x ∈ X, ∃! i : Fin k, x ∈ P i) (hPsub : ∀ i : Fin k, P i ⊆ X)
    (f : 𝒳 → ℝ) :
    ∑ x ∈ X, f x = ∑ i : Fin k, ∑ x ∈ P i, f x := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) P := by
    intro i _ j _ hij
    change Disjoint (P i) (P j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij ((hpart x (hPsub i hxi)).unique hxi hxj)
  have hunion : Finset.univ.biUnion P = X := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hxi⟩; exact hPsub i hxi
    · intro hx; obtain ⟨i, hxi, _⟩ := hpart x hx; exact ⟨i, hxi⟩
  rw [← hunion, Finset.sum_biUnion hdisj]

/-- **Arthur–Vassilvitskii Lemma 1** (first random center): sampling `x₀` proportionally to `w`
inside cluster `A` gives expected cost at most `2^z · φ(A)` relative to any center `c*`. -/
theorem expect_first_center_le {𝒳 : Type*} [MetricSpace 𝒳] {z : ℕ} (hz : z = 1 ∨ z = 2)
    (A : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ A, w x) (cstar : 𝒳) :
    ∑ x₀ ∈ A, ((weightedPMF A w hw) x₀).toReal * unconstrainedCostSet A w z {x₀} ≤
      (2 : ℝ) ^ z * ∑ x ∈ A, (w x : ℝ) * dist x cstar ^ z := by
  rw [weightedPMF_expect]
  have hWpos : (0 : ℝ) < ∑ y ∈ A, (w y : ℝ) := by
    rw [← NNReal.coe_sum]
    exact NNReal.coe_pos.mpr hw
  rw [div_le_iff₀ hWpos]
  have hpt : ∀ x₀ ∈ A, unconstrainedCostSet A w z {x₀} ≤
      (2 : ℝ) ^ (z - 1) * ((∑ x ∈ A, (w x : ℝ) * dist x cstar ^ z) +
        (∑ x ∈ A, (w x : ℝ)) * dist x₀ cstar ^ z) := by
    intro x₀ _
    rw [unconstrainedCostSet_eq_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hdp : pointDistPow z x {x₀} ≤ dist x x₀ ^ z :=
      pointDistPow_le z x (Finset.mem_singleton_self x₀)
    have htri : dist x x₀ ^ z ≤ (dist x cstar + dist x₀ cstar) ^ z := by
      have h1 : dist x x₀ ≤ dist x cstar + dist x₀ cstar := by
        simpa [dist_comm x₀ cstar] using dist_triangle x cstar x₀
      exact pow_le_pow_left₀ dist_nonneg h1 z
    have hpow := pow_add_le_two_pow hz (a := dist x cstar) (b := dist x₀ cstar)
    have hle : pointDistPow z x {x₀} ≤
        (2 : ℝ) ^ (z - 1) * (dist x cstar ^ z + dist x₀ cstar ^ z) :=
      hdp.trans (htri.trans hpow)
    have hmul := mul_le_mul_of_nonneg_left hle (NNReal.coe_nonneg (w x))
    linarith
  calc
    ∑ x₀ ∈ A, (w x₀ : ℝ) * unconstrainedCostSet A w z {x₀}
        ≤ ∑ x₀ ∈ A, (w x₀ : ℝ) *
            ((2 : ℝ) ^ (z - 1) * ((∑ x ∈ A, (w x : ℝ) * dist x cstar ^ z) +
              (∑ x ∈ A, (w x : ℝ)) * dist x₀ cstar ^ z)) :=
      Finset.sum_le_sum fun x₀ hx₀ ↦
        mul_le_mul_of_nonneg_left (hpt x₀ hx₀) (NNReal.coe_nonneg _)
    _ = (2 : ℝ) ^ (z - 1) * (2 * ((∑ x ∈ A, (w x : ℝ) * dist x cstar ^ z) *
          (∑ y ∈ A, (w y : ℝ)))) := by
      simp_rw [mul_left_comm (w _ : ℝ) ((2 : ℝ) ^ (z - 1))]
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hswap : ∑ x₀ ∈ A, (w x₀ : ℝ) * ((∑ x ∈ A, (w x : ℝ)) * dist x₀ cstar ^ z) =
          (∑ x ∈ A, (w x : ℝ)) * ∑ x₀ ∈ A, (w x₀ : ℝ) * dist x₀ cstar ^ z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₀ _ ↦ by ring
      rw [hswap]
      ring
    _ = (2 : ℝ) ^ z * (∑ x ∈ A, (w x : ℝ) * dist x cstar ^ z) * ∑ y ∈ A, (w y : ℝ) := by
      rcases hz with rfl | rfl <;> ring

/-- **Arthur–Vassilvitskii Lemma 2** (`D^z`-sampled cluster cover): sampling `x₀` from `A` with
weight `w(x₀) · pointDistPow z x₀ B` gives expected cost `Φ_z(A, B ∪ {x₀}) ≤ 2^(2z) · φ(A)`. -/
theorem expect_dz_covered_le {𝒳 : Type*} [MetricSpace 𝒳] [DecidableEq 𝒳] {z : ℕ}
    (hz : z = 1 ∨ z = 2) (A B : Finset 𝒳) (hB : B.Nonempty) (w : 𝒳 → ℝ≥0)
    (hcost : 0 < unconstrainedCostSet A w z B) (cstar : 𝒳) :
    (∑ x₀ ∈ A, (w x₀ : ℝ) * pointDistPow z x₀ B *
        unconstrainedCostSet A w z (insert x₀ B)) / unconstrainedCostSet A w z B ≤
      (2 : ℝ) ^ (2 * z) * ∑ x ∈ A, (w x : ℝ) * dist x cstar ^ z := by
  have hwA : 0 < ∑ x ∈ A, w x := by
    by_contra hle
    push Not at hle
    have h0 : ∑ x ∈ A, w x = 0 := le_antisymm hle bot_le
    have hall : ∀ x ∈ A, w x = 0 := Finset.sum_eq_zero_iff.mp h0
    have hc0 : unconstrainedCostSet A w z B = 0 := by
      rw [unconstrainedCostSet_eq_sum]
      exact Finset.sum_eq_zero fun x hx ↦ by simp [hall x hx]
    linarith
  have hWpos : (0 : ℝ) < ∑ x ∈ A, (w x : ℝ) := by
    rw [← NNReal.coe_sum]
    exact NNReal.coe_pos.mpr hwA
  have havg : ∀ x₀ ∈ A, pointDistPow z x₀ B ≤
      (2 : ℝ) ^ (z - 1) * (unconstrainedCostSet A w z B / (∑ x ∈ A, (w x : ℝ)) +
        unconstrainedCostSet A w z {x₀} / (∑ x ∈ A, (w x : ℝ))) := by
    intro x₀ _
    rw [← add_div, mul_div_assoc', le_div_iff₀ hWpos, Finset.mul_sum]
    rw [unconstrainedCostSet_eq_sum, unconstrainedCostSet_eq_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    obtain ⟨b, hb, hbeq⟩ := exists_mem_pointDistPow_eq z x hB
    have htri : dist x₀ b ≤ dist x b + dist x x₀ := by
      have h1 := dist_triangle x₀ x b
      rw [dist_comm x₀ x] at h1
      linarith
    have hpow : pointDistPow z x₀ B ≤ (2 : ℝ) ^ (z - 1) * (pointDistPow z x B +
        pointDistPow z x {x₀}) := by
      have h1 : pointDistPow z x₀ B ≤ dist x₀ b ^ z := pointDistPow_le z x₀ hb
      have h2 : dist x₀ b ^ z ≤ (dist x b + dist x x₀) ^ z :=
        pow_le_pow_left₀ dist_nonneg htri z
      have h3 := pow_add_le_two_pow hz (a := dist x b) (b := dist x x₀)
      have h4 : pointDistPow z x {x₀} = dist x x₀ ^ z := by
        obtain ⟨y, hy, hyq⟩ := exists_mem_pointDistPow_eq z x (Finset.singleton_nonempty x₀)
        rw [Finset.mem_singleton.mp hy] at hyq
        exact hyq.symm
      rw [← hbeq, h4]
      exact h1.trans (h2.trans h3)
    have hmul := mul_le_mul_of_nonneg_left hpow (NNReal.coe_nonneg (w x))
    linarith
  have hmono_ins : ∀ x₀ ∈ A,
      unconstrainedCostSet A w z (insert x₀ B) ≤ unconstrainedCostSet A w z B :=
    fun x₀ _ ↦ unconstrainedCostSet_mono_subset A w z hB (Finset.subset_insert x₀ B)
  have hmono_sing : ∀ x₀ ∈ A,
      unconstrainedCostSet A w z (insert x₀ B) ≤ unconstrainedCostSet A w z {x₀} :=
    fun x₀ _ ↦ unconstrainedCostSet_mono_subset A w z (Finset.singleton_nonempty x₀)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x₀ B))
  rw [div_le_iff₀ hcost]
  have hterm : ∀ x₀ ∈ A, (w x₀ : ℝ) * pointDistPow z x₀ B *
      unconstrainedCostSet A w z (insert x₀ B) ≤
      (2 : ℝ) ^ (z - 1) * (unconstrainedCostSet A w z B / (∑ x ∈ A, (w x : ℝ))) *
        (2 * ((w x₀ : ℝ) * unconstrainedCostSet A w z {x₀})) := by
    intro x₀ hx₀
    have hnn_ins : 0 ≤ unconstrainedCostSet A w z (insert x₀ B) := unconstrainedCostSet_nonneg ..
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (havg x₀ hx₀)
      (NNReal.coe_nonneg (w x₀))) hnn_ins
    have h2 : (w x₀ : ℝ) * ((2 : ℝ) ^ (z - 1) *
        (unconstrainedCostSet A w z B / (∑ x ∈ A, (w x : ℝ)))) *
        unconstrainedCostSet A w z (insert x₀ B) ≤
        (2 : ℝ) ^ (z - 1) * (unconstrainedCostSet A w z B / (∑ x ∈ A, (w x : ℝ))) *
        ((w x₀ : ℝ) * unconstrainedCostSet A w z {x₀}) := by
      have hfactor : 0 ≤ (w x₀ : ℝ) * ((2 : ℝ) ^ (z - 1) *
          (unconstrainedCostSet A w z B / (∑ x ∈ A, (w x : ℝ)))) := by positivity
      have hle := mul_le_mul_of_nonneg_left (hmono_sing x₀ hx₀) hfactor
      linarith
    have h3 : (w x₀ : ℝ) * ((2 : ℝ) ^ (z - 1) *
        (unconstrainedCostSet A w z {x₀} / (∑ x ∈ A, (w x : ℝ)))) *
        unconstrainedCostSet A w z (insert x₀ B) ≤
        (2 : ℝ) ^ (z - 1) * (unconstrainedCostSet A w z B / (∑ x ∈ A, (w x : ℝ))) *
        ((w x₀ : ℝ) * unconstrainedCostSet A w z {x₀}) := by
      have hfactor : 0 ≤ (w x₀ : ℝ) * ((2 : ℝ) ^ (z - 1) *
          (unconstrainedCostSet A w z {x₀} / (∑ x ∈ A, (w x : ℝ)))) := by
        have := unconstrainedCostSet_nonneg A w z {x₀}
        positivity
      have hle := mul_le_mul_of_nonneg_left (hmono_ins x₀ hx₀) hfactor
      have hring : (w x₀ : ℝ) * ((2 : ℝ) ^ (z - 1) *
          (unconstrainedCostSet A w z {x₀} / ∑ x ∈ A, (w x : ℝ))) *
          unconstrainedCostSet A w z B =
          (2 : ℝ) ^ (z - 1) * (unconstrainedCostSet A w z B / ∑ x ∈ A, (w x : ℝ)) *
          ((w x₀ : ℝ) * unconstrainedCostSet A w z {x₀}) := by ring
      linarith
    have hsplit : (w x₀ : ℝ) * ((2 : ℝ) ^ (z - 1) *
        (unconstrainedCostSet A w z B / ∑ x ∈ A, (w x : ℝ) +
          unconstrainedCostSet A w z {x₀} / ∑ x ∈ A, (w x : ℝ))) *
        unconstrainedCostSet A w z (insert x₀ B) =
        (w x₀ : ℝ) * ((2 : ℝ) ^ (z - 1) *
          (unconstrainedCostSet A w z B / ∑ x ∈ A, (w x : ℝ))) *
          unconstrainedCostSet A w z (insert x₀ B) +
        (w x₀ : ℝ) * ((2 : ℝ) ^ (z - 1) *
          (unconstrainedCostSet A w z {x₀} / ∑ x ∈ A, (w x : ℝ))) *
          unconstrainedCostSet A w z (insert x₀ B) := by ring
    linarith
  have hfirst := expect_first_center_le hz A w hwA cstar
  rw [weightedPMF_expect] at hfirst
  calc
    ∑ x₀ ∈ A, (w x₀ : ℝ) * pointDistPow z x₀ B * unconstrainedCostSet A w z (insert x₀ B)
        ≤ ∑ x₀ ∈ A, (2 : ℝ) ^ (z - 1) * (unconstrainedCostSet A w z B / (∑ x ∈ A, (w x : ℝ))) *
            (2 * ((w x₀ : ℝ) * unconstrainedCostSet A w z {x₀})) :=
      Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ z * unconstrainedCostSet A w z B *
          ((∑ x₀ ∈ A, (w x₀ : ℝ) * unconstrainedCostSet A w z {x₀}) / ∑ x ∈ A, (w x : ℝ)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      rcases hz with rfl | rfl <;> ring
    _ ≤ (2 : ℝ) ^ z * unconstrainedCostSet A w z B *
          ((2 : ℝ) ^ z * ∑ x ∈ A, (w x : ℝ) * dist x cstar ^ z) :=
      mul_le_mul_of_nonneg_left hfirst (by positivity)
    _ = (2 : ℝ) ^ (2 * z) * (∑ x ∈ A, (w x : ℝ) * dist x cstar ^ z) *
          unconstrainedCostSet A w z B := by
      rcases hz with rfl | rfl <;> ring

/-- Pure `PMF` of `t` additional `D^z`-sampling steps starting from a center set `B`. -/
noncomputable def kmeansPPChainPMF {𝒳 : Type*} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x) (z : ℕ) :
    ℕ → Finset 𝒳 → PMF (Finset 𝒳)
  | 0, B => PMF.pure B
  | t + 1, B => (dzSamplePMF X w hw z B).bind fun x ↦ kmeansPPChainPMF X w hw z t (insert x B)

theorem kmeansPPChainPMF_support {𝒳 : Type*} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x) (z : ℕ) :
    ∀ (t : ℕ) (B : Finset 𝒳), B ⊆ X → B.Nonempty →
      ∀ B' ∈ (kmeansPPChainPMF X w hw z t B).support,
        B' ⊆ X ∧ B'.Nonempty ∧ B'.card ≤ B.card + t ∧ B ⊆ B'
  | 0, B, hBX, hBne, B', hmem => by
    simp only [kmeansPPChainPMF, PMF.mem_support_pure_iff] at hmem
    subst hmem
    exact ⟨hBX, hBne, le_rfl, Finset.Subset.rfl⟩
  | t + 1, B, hBX, hBne, B', hmem => by
    simp only [kmeansPPChainPMF, PMF.mem_support_bind_iff] at hmem
    obtain ⟨x, hx, hB'⟩ := hmem
    have hxX : x ∈ X := mem_of_mem_support_dzSamplePMF hx
    have hinsX : insert x B ⊆ X := Finset.insert_subset_iff.mpr ⟨hxX, hBX⟩
    have hinsNe : (insert x B).Nonempty := ⟨x, Finset.mem_insert_self x B⟩
    have ih := kmeansPPChainPMF_support X w hw z t (insert x B) hinsX hinsNe B' hB'
    refine ⟨ih.1, ih.2.1, ?_, (Finset.subset_insert x B).trans ih.2.2.2⟩
    have hcard : (insert x B).card ≤ B.card + 1 := Finset.card_insert_le x B
    omega

/-- Uncovered-cluster Cauchy-Schwarz aggregation helper for the Arthur–Vassilvitskii induction. -/
private theorem uncov_cs_step {ι : Type*} (U : Finset ι) (a : ι → ℝ) {ΦX : ℝ} (hΦX : 0 < ΦX)
    {t : ℕ} (htU : t + 1 ≤ U.card) :
    (∑ i ∈ U, if U.card = 1 then 0 else
      (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((U.card : ℝ) - 1)) *
        ((a i / ΦX) * ((∑ j ∈ U, a j) - a i))) ≤
    ((∑ j ∈ U, a j) / ΦX) *
      ((((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / (U.card : ℝ)) * (∑ j ∈ U, a j)) := by
  set ΦU : ℝ := ∑ j ∈ U, a j
  have hUpos_nat : 0 < U.card := by omega
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUpos_nat
  by_cases hU1 : U.card = 1
  · simp only [hU1, ↓reduceIte, Finset.sum_const_zero]
    have ht0 : t = 0 := by omega
    simp [ht0]
  · simp only [hU1, ↓reduceIte]
    rw [← Finset.mul_sum]
    have hUgt1 : (1 : ℝ) < (U.card : ℝ) := by
      have : 1 < U.card := by omega
      exact_mod_cast this
    have hfrac_nn : 0 ≤ ((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((U.card : ℝ) - 1) := by
      apply div_nonneg
      · have : ((t + 1 : ℕ) : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr htU
        linarith
      · linarith
    have hcs := sq_sum_le_card_mul_sum_sq U a
    have hsum_sq : ΦU ^ 2 / (U.card : ℝ) ≤ ∑ i ∈ U, a i ^ 2 := by
      rw [div_le_iff₀ hUpos]
      dsimp only [ΦU]
      linarith
    have hrew : ∑ i ∈ U, (a i / ΦX) * (ΦU - a i) = (ΦU ^ 2 - ∑ i ∈ U, a i ^ 2) / ΦX := by
      rw [sub_div, Finset.sum_div]
      have hΦU2 : ΦU ^ 2 / ΦX = ∑ i ∈ U, (a i / ΦX) * ΦU := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
        ring
      rw [hΦU2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hinner : ∑ i ∈ U, (a i / ΦX) * (ΦU - a i) ≤
        (((U.card : ℝ) - 1) / (U.card : ℝ)) * (ΦU ^ 2 / ΦX) := by
      rw [hrew]
      have hcancel : (((U.card : ℝ) - 1) / (U.card : ℝ)) * ΦU ^ 2 =
          ΦU ^ 2 - ΦU ^ 2 / (U.card : ℝ) := by
        field_simp [hUpos.ne']
      have hnum : ΦU ^ 2 - ∑ i ∈ U, a i ^ 2 ≤ (((U.card : ℝ) - 1) / (U.card : ℝ)) * ΦU ^ 2 := by
        linarith
      calc
        (ΦU ^ 2 - ∑ i ∈ U, a i ^ 2) / ΦX
            ≤ ((((U.card : ℝ) - 1) / (U.card : ℝ)) * ΦU ^ 2) / ΦX :=
          div_le_div_of_nonneg_right hnum hΦX.le
        _ = (((U.card : ℝ) - 1) / (U.card : ℝ)) * (ΦU ^ 2 / ΦX) := by ring
    calc
      (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((U.card : ℝ) - 1)) *
          ∑ i ∈ U, (a i / ΦX) * (ΦU - a i)
          ≤ (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((U.card : ℝ) - 1)) *
              ((((U.card : ℝ) - 1) / (U.card : ℝ)) * (ΦU ^ 2 / ΦX)) :=
        mul_le_mul_of_nonneg_left hinner hfrac_nn
      _ = (ΦU / ΦX) * ((((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / (U.card : ℝ)) * ΦU) := by
        have hne : (U.card : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hne, hUpos.ne', hΦX.ne']

/-- Algebraic combination step of the Arthur–Vassilvitskii potential induction. -/
private theorem av_combine_step {ΦC ΦU optU : ℝ} {z t u : ℕ}
    (hΦC : 0 ≤ ΦC) (hoptU : 0 ≤ optU) (hΦX : 0 < ΦC + ΦU) (htu : t + 1 ≤ u) :
    (ΦC / (ΦC + ΦU)) * ((ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t) +
      (((u : ℝ) - (t : ℝ)) / (u : ℝ)) * ΦU) +
    (ΦU / (ΦC + ΦU)) * ((ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t) +
      (((u : ℝ) - ((t + 1 : ℕ) : ℝ)) / (u : ℝ)) * ΦU) ≤
    (ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal (t + 1)) +
      (((u : ℝ) - ((t + 1 : ℕ) : ℝ)) / (u : ℝ)) * ΦU := by
  have hupos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_prob : ΦC / (ΦC + ΦU) + ΦU / (ΦC + ΦU) = 1 := by
    rw [← add_div, div_self hΦX.ne']
  have hprod_le : (ΦC / (ΦC + ΦU)) * ΦU ≤ ΦC := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hΦX]
    nlinarith
  have h1u_le : (1 : ℝ) / (u : ℝ) ≤ 1 / ((t : ℝ) + 1) := by
    rw [one_div_le_one_div hupos (by positivity)]
    exact_mod_cast htu
  have hextra : (ΦC / (ΦC + ΦU)) * (1 / (u : ℝ)) * ΦU ≤
      (ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 / ((t : ℝ) + 1)) := by
    have h2opt : 0 ≤ (2 : ℝ) ^ (2 * z) * optU := by positivity
    calc
      (ΦC / (ΦC + ΦU)) * (1 / (u : ℝ)) * ΦU
          = ((ΦC / (ΦC + ΦU)) * ΦU) * (1 / (u : ℝ)) := by ring
      _ ≤ ΦC * (1 / (u : ℝ)) := mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ ≤ ΦC * (1 / ((t : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1u_le hΦC
      _ ≤ (ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 / ((t : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [harmonicReal_succ]
  have halg : (ΦC / (ΦC + ΦU)) * ((ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t) +
        (((u : ℝ) - (t : ℝ)) / (u : ℝ)) * ΦU) +
      (ΦU / (ΦC + ΦU)) * ((ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t) +
        (((u : ℝ) - ((t + 1 : ℕ) : ℝ)) / (u : ℝ)) * ΦU) =
      (ΦC / (ΦC + ΦU) + ΦU / (ΦC + ΦU)) *
        ((ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t)) +
      (ΦC / (ΦC + ΦU) + ΦU / (ΦC + ΦU)) * ((((u : ℝ) - ((t + 1 : ℕ) : ℝ)) / (u : ℝ)) * ΦU) +
      (ΦC / (ΦC + ΦU)) * (1 / (u : ℝ)) * ΦU := by
    rw [Nat.cast_succ]
    field_simp [hupos.ne', hΦX.ne']
    ring
  rw [hsum_prob, one_mul, one_mul] at halg
  linarith

/-- **Arthur–Vassilvitskii Inductive Potential Bound** (`t` additional `D^z`-sampling steps with
`u = U.card ≥ t` uncovered clusters out of a Voronoi partition `P : Fin k → Finset 𝒳`). -/
theorem kmeansPPChainPMF_expect_le {𝒳 : Type*} [MetricSpace 𝒳] [DecidableEq 𝒳] {z k : ℕ}
    (hz : z = 1 ∨ z = 2) (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x)
    (P : Fin k → Finset 𝒳) (C : Fin k → 𝒳)
    (hpart : ∀ x ∈ X, ∃! i : Fin k, x ∈ P i)
    (hPsub : ∀ i : Fin k, P i ⊆ X) :
    ∀ (t : ℕ) (U : Finset (Fin k)) (B : Finset 𝒳),
      B ⊆ X → B.Nonempty → t ≤ U.card →
      ∑ B' ∈ X.powerset, ((kmeansPPChainPMF X w hw z t B) B').toReal *
          unconstrainedCostSet X w z B' ≤
        ((∑ i ∈ Uᶜ, unconstrainedCostSet (P i) w z B) +
          (2 : ℝ) ^ (2 * z) * ∑ i ∈ U, ∑ x ∈ P i, (w x : ℝ) * dist x (C i) ^ z) *
            (1 + harmonicReal t) +
        (if U.card = 0 then 0 else
          (((U.card : ℝ) - (t : ℝ)) / (U.card : ℝ)) *
            ∑ i ∈ U, unconstrainedCostSet (P i) w z B) := by
  have hsplit_UC : ∀ (U : Finset (Fin k)) (B : Finset 𝒳),
      unconstrainedCostSet X w z B =
        (∑ i ∈ Uᶜ, unconstrainedCostSet (P i) w z B) +
          (∑ i ∈ U, unconstrainedCostSet (P i) w z B) := by
    intro U B
    rw [unconstrainedCostSet_eq_sum, sum_partition_fin hpart hPsub]
    simp_rw [← unconstrainedCostSet_eq_sum]
    rw [add_comm]
    exact (Finset.sum_add_sum_compl U _).symm
  intro t
  induction t with
  | zero =>
    intro U B hBX hBne _
    have hpure : ∑ B' ∈ X.powerset, ((kmeansPPChainPMF X w hw z 0 B) B').toReal *
        unconstrainedCostSet X w z B' = unconstrainedCostSet X w z B := by
      have hBmem : B ∈ X.powerset := Finset.mem_powerset.mpr hBX
      calc
        ∑ B' ∈ X.powerset, (PMF.pure B B').toReal * unconstrainedCostSet X w z B'
            = ∑ B' ∈ X.powerset, if B' = B then unconstrainedCostSet X w z B' else 0 := by
          refine Finset.sum_congr rfl fun B' _ ↦ ?_
          rw [PMF.pure_apply]
          split_ifs <;> simp
        _ = unconstrainedCostSet X w z B := by simp [hBmem]
    rw [hpure, harmonicReal_zero, add_zero, mul_one, hsplit_UC U B]
    have hopt_nn : 0 ≤ (2 : ℝ) ^ (2 * z) * ∑ i ∈ U, ∑ x ∈ P i, (w x : ℝ) * dist x (C i) ^ z :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        positivity)
    split_ifs with hU0
    · have hUempty : U = ∅ := Finset.card_eq_zero.mp hU0
      simp only [hUempty, Finset.sum_empty, add_zero]
      linarith
    · have hUpos : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU0
      rw [Nat.cast_zero, sub_zero, div_self hUpos, one_mul]
      linarith
  | succ t ih =>
    intro U B hBX hBne htU
    have hUpos_nat : 0 < U.card := by omega
    have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUpos_nat
    have hU_ne0 : U.card ≠ 0 := hUpos_nat.ne'
    let E : 𝒳 → ℝ := fun x ↦
      ∑ B' ∈ X.powerset, ((kmeansPPChainPMF X w hw z t (insert x B)) B').toReal *
        unconstrainedCostSet X w z B'
    have hunroll : ∑ B' ∈ X.powerset, ((kmeansPPChainPMF X w hw z (t + 1) B) B').toReal *
        unconstrainedCostSet X w z B' =
        ∑ x ∈ X, ((dzSamplePMF X w hw z B) x).toReal * E x := by
      change ∑ B' ∈ X.powerset,
          (((dzSamplePMF X w hw z B).bind fun x ↦
            kmeansPPChainPMF X w hw z t (insert x B)) B').toReal *
            unconstrainedCostSet X w z B' = _
      refine finset_expect_bind (s := X) (t := X.powerset) ?_ ?_ _
      · intro x hx; exact mem_of_mem_support_dzSamplePMF hx
      · intro x hx B' hB'
        exact Finset.mem_powerset.mpr
          (kmeansPPChainPMF_support X w hw z t (insert x B)
            (Finset.insert_subset_iff.mpr ⟨hx, hBX⟩) ⟨x, Finset.mem_insert_self x B⟩ B' hB').1
    rw [hunroll]
    -- Case 0: `Φ_z(X, w, B) = 0`
    by_cases hcost0 : unconstrainedCostSet X w z B = 0
    · have hzero : ∀ x ∈ X, E x = 0 := by
        intro x hx
        refine Finset.sum_eq_zero fun B' _ ↦ ?_
        by_cases hsupp : B' ∈ (kmeansPPChainPMF X w hw z t (insert x B)).support
        · have hsubB : B ⊆ B' := (Finset.subset_insert x B).trans
            (kmeansPPChainPMF_support X w hw z t (insert x B)
              (Finset.insert_subset_iff.mpr ⟨hx, hBX⟩)
              ⟨x, Finset.mem_insert_self x B⟩ B' hsupp).2.2.2
          have hB'0 : unconstrainedCostSet X w z B' = 0 :=
            le_antisymm ((unconstrainedCostSet_mono_subset X w z hBne hsubB).trans hcost0.le)
              (unconstrainedCostSet_nonneg ..)
          simp [hB'0]
        · rw [PMF.mem_support_iff, not_not] at hsupp
          simp [hsupp]
      have hlhs : ∑ x ∈ X, ((dzSamplePMF X w hw z B) x).toReal * E x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [hzero x hx, mul_zero]
      rw [hlhs]
      simp only [hU_ne0, ↓reduceIte]
      have h1 : 0 ≤ ∑ i ∈ Uᶜ, unconstrainedCostSet (P i) w z B :=
        Finset.sum_nonneg fun _ _ ↦ unconstrainedCostSet_nonneg ..
      have h2 : 0 ≤ (2 : ℝ) ^ (2 * z) * ∑ i ∈ U, ∑ x ∈ P i, (w x : ℝ) * dist x (C i) ^ z :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by positivity)
      have h3 : 0 ≤ 1 + harmonicReal (t + 1) := by linarith [harmonicReal_nonneg (t + 1)]
      have h4 : 0 ≤ ∑ i ∈ U, unconstrainedCostSet (P i) w z B :=
        Finset.sum_nonneg fun _ _ ↦ unconstrainedCostSet_nonneg ..
      have h5 : (0 : ℝ) ≤ ((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / (U.card : ℝ) :=
        div_nonneg (by have : ((t + 1 : ℕ) : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr htU; linarith)
          hUpos.le
      exact add_nonneg (mul_nonneg (add_nonneg h1 h2) h3) (mul_nonneg h5 h4)
    -- Case 1: `Φ_z(X, w, B) > 0`
    have hcost_pos : 0 < unconstrainedCostSet X w z B :=
      lt_of_le_of_ne (unconstrainedCostSet_nonneg ..) (Ne.symm hcost0)
    have hsum_split : ∑ x ∈ X, ((dzSamplePMF X w hw z B) x).toReal * E x =
        (∑ i ∈ Uᶜ, ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal * E x) +
        (∑ i ∈ U, ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal * E x) := by
      rw [sum_partition_fin hpart hPsub, add_comm, Finset.sum_add_sum_compl U]
    rw [hsum_split]
    set ΦC : ℝ := ∑ i ∈ Uᶜ, unconstrainedCostSet (P i) w z B
    set ΦU : ℝ := ∑ i ∈ U, unconstrainedCostSet (P i) w z B
    set optU : ℝ := ∑ i ∈ U, ∑ x ∈ P i, (w x : ℝ) * dist x (C i) ^ z
    set ΦX : ℝ := unconstrainedCostSet X w z B
    have hΦX_eq : ΦX = ΦC + ΦU := hsplit_UC U B
    have hΦC_nn : 0 ≤ ΦC := Finset.sum_nonneg fun _ _ ↦ unconstrainedCostSet_nonneg ..
    have hΦU_nn : 0 ≤ ΦU := Finset.sum_nonneg fun _ _ ↦ unconstrainedCostSet_nonneg ..
    have hoptU_nn : 0 ≤ optU :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    -- Part A: covered clusters `i ∈ Uᶜ`
    have hcov_bound : ∑ i ∈ Uᶜ, ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal * E x ≤
        (ΦC / ΦX) * ((ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t) +
          (((U.card : ℝ) - (t : ℝ)) / (U.card : ℝ)) * ΦU) := by
      have hEx : ∀ x ∈ X, E x ≤ (ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t) +
          (((U.card : ℝ) - (t : ℝ)) / (U.card : ℝ)) * ΦU := by
        intro x hx
        have hih := ih U (insert x B) (Finset.insert_subset_iff.mpr ⟨hx, hBX⟩)
          ⟨x, Finset.mem_insert_self x B⟩ (Nat.le_of_succ_le htU)
        simp only [hU_ne0, ↓reduceIte] at hih
        have hmC : ∑ i ∈ Uᶜ, unconstrainedCostSet (P i) w z (insert x B) ≤ ΦC :=
          Finset.sum_le_sum fun i _ ↦
            unconstrainedCostSet_mono_subset (P i) w z hBne (Finset.subset_insert x B)
        have hmU : ∑ i ∈ U, unconstrainedCostSet (P i) w z (insert x B) ≤ ΦU :=
          Finset.sum_le_sum fun i _ ↦
            unconstrainedCostSet_mono_subset (P i) w z hBne (Finset.subset_insert x B)
        have h1t : 0 ≤ 1 + harmonicReal t := by linarith [harmonicReal_nonneg t]
        have hfrac_nn : 0 ≤ ((U.card : ℝ) - (t : ℝ)) / (U.card : ℝ) :=
          div_nonneg (by have : (t : ℝ) ≤ (U.card : ℝ) :=
            Nat.cast_le.mpr (Nat.le_of_succ_le htU); linarith) hUpos.le
        have hterm1 : (∑ i ∈ Uᶜ, unconstrainedCostSet (P i) w z (insert x B) +
            (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t) ≤
            (ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t) :=
          mul_le_mul_of_nonneg_right (by linarith) h1t
        have hterm2 := mul_le_mul_of_nonneg_left hmU hfrac_nn
        linarith
      calc
        ∑ i ∈ Uᶜ, ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal * E x
            ≤ ∑ i ∈ Uᶜ, ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal *
                ((ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t) +
                  (((U.card : ℝ) - (t : ℝ)) / (U.card : ℝ)) * ΦU) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x hx ↦
            mul_le_mul_of_nonneg_left (hEx x (hPsub i hx)) ENNReal.toReal_nonneg
        _ = (∑ i ∈ Uᶜ, ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal) *
              ((ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t) +
                (((U.card : ℝ) - (t : ℝ)) / (U.card : ℝ)) * ΦU) := by
          simp_rw [← Finset.sum_mul]
        _ = (ΦC / ΦX) * ((ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t) +
              (((U.card : ℝ) - (t : ℝ)) / (U.card : ℝ)) * ΦU) := by
          congr 1
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [unconstrainedCostSet_eq_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun x hx ↦ dzSamplePMF_apply_toReal hcost_pos (hPsub i hx)
    -- Part B: uncovered clusters `i ∈ U`
    have hi_bound : ∀ i ∈ U, ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal * E x ≤
        (unconstrainedCostSet (P i) w z B / ΦX) *
          ((ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t)) +
        (if U.card = 1 then 0 else
          (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((U.card : ℝ) - 1)) *
            ((unconstrainedCostSet (P i) w z B / ΦX) *
              (ΦU - unconstrainedCostSet (P i) w z B))) := by
      intro i hiU
      by_cases hPi0 : unconstrainedCostSet (P i) w z B = 0
      · have hzero_i : ∀ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal = 0 := by
          intro x hx
          rw [dzSamplePMF_apply_toReal hcost_pos (hPsub i hx)]
          have hsum0 : ∑ y ∈ P i, (w y : ℝ) * pointDistPow z y B = 0 := by
            rw [← unconstrainedCostSet_eq_sum]; exact hPi0
          have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
            mul_nonneg (NNReal.coe_nonneg _) (pointDistPow_nonneg ..)).mp hsum0 x hx
          simp [hterm0]
        have hlhs0 : ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal * E x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by simp [hzero_i x hx]
        rw [hlhs0, hPi0]
        simp
      · have hPi_pos : 0 < unconstrainedCostSet (P i) w z B :=
          lt_of_le_of_ne (unconstrainedCostSet_nonneg ..) (Ne.symm hPi0)
        let U' : Finset (Fin k) := U.erase i
        have hU'_card : U'.card = U.card - 1 := Finset.card_erase_of_mem hiU
        have hUc' : U'ᶜ = insert i Uᶜ := by
          ext j
          simp only [U', Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
          by_cases hji : j = i
          · subst hji; simp [hiU]
          · simp [hji]
        have hEx_i : ∀ x ∈ P i, E x ≤
            (ΦC + unconstrainedCostSet (P i) w z (insert x B) +
              (2 : ℝ) ^ (2 * z) * (optU - ∑ y ∈ P i, (w y : ℝ) * dist y (C i) ^ z)) *
                (1 + harmonicReal t) +
            (if U.card = 1 then 0 else
              (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((U.card : ℝ) - 1)) *
                (ΦU - unconstrainedCostSet (P i) w z B)) := by
          intro x hx
          have hih := ih U' (insert x B) (Finset.insert_subset_iff.mpr ⟨hPsub i hx, hBX⟩)
            ⟨x, Finset.mem_insert_self x B⟩ (by omega)
          have hsum_Uc' : ∑ j ∈ U'ᶜ, unconstrainedCostSet (P j) w z (insert x B) ≤
              ΦC + unconstrainedCostSet (P i) w z (insert x B) := by
            rw [hUc', Finset.sum_insert (by simp [hiU])]
            have hle : ∑ j ∈ Uᶜ, unconstrainedCostSet (P j) w z (insert x B) ≤ ΦC :=
              Finset.sum_le_sum fun j _ ↦
                unconstrainedCostSet_mono_subset (P j) w z hBne (Finset.subset_insert x B)
            linarith
          have hoptU' : ∑ j ∈ U', ∑ y ∈ P j, (w y : ℝ) * dist y (C j) ^ z =
              optU - ∑ y ∈ P i, (w y : ℝ) * dist y (C i) ^ z := by
            dsimp only [U', optU]
            exact eq_sub_of_add_eq (Finset.sum_erase_add U
              (fun j ↦ ∑ y ∈ P j, (w y : ℝ) * dist y (C j) ^ z) hiU)
          have hsum_U' : ∑ j ∈ U', unconstrainedCostSet (P j) w z (insert x B) ≤
              ΦU - unconstrainedCostSet (P i) w z B := by
            have hmono : ∑ j ∈ U', unconstrainedCostSet (P j) w z (insert x B) ≤
                ∑ j ∈ U', unconstrainedCostSet (P j) w z B :=
              Finset.sum_le_sum fun j _ ↦
                unconstrainedCostSet_mono_subset (P j) w z hBne (Finset.subset_insert x B)
            have heq : ∑ j ∈ U', unconstrainedCostSet (P j) w z B =
                ΦU - unconstrainedCostSet (P i) w z B := by
              dsimp only [U', ΦU]
              exact eq_sub_of_add_eq (Finset.sum_erase_add U
                (fun j ↦ unconstrainedCostSet (P j) w z B) hiU)
            linarith
          have h1t : 0 ≤ 1 + harmonicReal t := by linarith [harmonicReal_nonneg t]
          rw [hoptU'] at hih
          have ht1 : (∑ j ∈ U'ᶜ, unconstrainedCostSet (P j) w z (insert x B) +
              (2 : ℝ) ^ (2 * z) * (optU - ∑ y ∈ P i, (w y : ℝ) * dist y (C i) ^ z)) *
                (1 + harmonicReal t) ≤
              (ΦC + unconstrainedCostSet (P i) w z (insert x B) +
                (2 : ℝ) ^ (2 * z) * (optU - ∑ y ∈ P i, (w y : ℝ) * dist y (C i) ^ z)) *
                  (1 + harmonicReal t) :=
            mul_le_mul_of_nonneg_right (by linarith) h1t
          have ht2 : (if U'.card = 0 then 0 else
              (((U'.card : ℝ) - (t : ℝ)) / (U'.card : ℝ)) *
                ∑ j ∈ U', unconstrainedCostSet (P j) w z (insert x B)) ≤
              (if U.card = 1 then 0 else
                (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((U.card : ℝ) - 1)) *
                  (ΦU - unconstrainedCostSet (P i) w z B)) := by
            by_cases hU1 : U.card = 1
            · have hU'0 : U'.card = 0 := by omega
              simp [hU1, hU'0]
            · have hU'ne0 : U'.card ≠ 0 := by omega
              simp only [hU1, hU'ne0, ↓reduceIte]
              have hcast1 : (U'.card : ℝ) = (U.card : ℝ) - 1 := by
                rw [hU'_card, Nat.cast_sub hUpos_nat, Nat.cast_one]
              have hcast2 : ((U'.card : ℝ) - (t : ℝ)) / (U'.card : ℝ) =
                  ((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((U.card : ℝ) - 1) := by
                rw [hcast1, Nat.cast_succ]; ring
              rw [hcast2]
              have hfrac_nn : 0 ≤ ((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((U.card : ℝ) - 1) :=
                div_nonneg
                  (by have : ((t + 1 : ℕ) : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr htU; linarith)
                  (by have : (1 : ℝ) < (U.card : ℝ) := by
                        have : 1 < U.card := by omega
                        exact_mod_cast this
                      linarith)
              exact mul_le_mul_of_nonneg_left hsum_U' hfrac_nn
          linarith
        have hcov_i := expect_dz_covered_le hz (P i) B hBne w hPi_pos (C i)
        have hsum_pi : ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal =
            unconstrainedCostSet (P i) w z B / ΦX := by
          rw [unconstrainedCostSet_eq_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun x hx ↦ dzSamplePMF_apply_toReal hcost_pos (hPsub i hx)
        have hsum_ins : ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal *
            unconstrainedCostSet (P i) w z (insert x B) ≤
            (unconstrainedCostSet (P i) w z B / ΦX) *
              ((2 : ℝ) ^ (2 * z) * ∑ y ∈ P i, (w y : ℝ) * dist y (C i) ^ z) := by
          have heq : ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal *
              unconstrainedCostSet (P i) w z (insert x B) =
              (unconstrainedCostSet (P i) w z B / ΦX) *
                ((∑ x ∈ P i, (w x : ℝ) * pointDistPow z x B *
                    unconstrainedCostSet (P i) w z (insert x B)) /
                  unconstrainedCostSet (P i) w z B) := by
            rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [dzSamplePMF_apply_toReal hcost_pos (hPsub i hx)]
            dsimp only [ΦX]
            field_simp [hPi_pos.ne', hcost_pos.ne']
          rw [heq]
          exact mul_le_mul_of_nonneg_left hcov_i (by positivity)
        have h1t : 0 ≤ 1 + harmonicReal t := by linarith [harmonicReal_nonneg t]
        have hsum_le : ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal * E x ≤
            (∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal) *
              ((ΦC + (2 : ℝ) ^ (2 * z) * (optU - ∑ y ∈ P i, (w y : ℝ) * dist y (C i) ^ z)) *
                (1 + harmonicReal t) +
              (if U.card = 1 then 0 else
                (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((U.card : ℝ) - 1)) *
                  (ΦU - unconstrainedCostSet (P i) w z B))) +
            (∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal *
              unconstrainedCostSet (P i) w z (insert x B)) * (1 + harmonicReal t) := by
          calc
            ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal * E x
                ≤ ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal *
                    ((ΦC + unconstrainedCostSet (P i) w z (insert x B) +
                      (2 : ℝ) ^ (2 * z) * (optU - ∑ y ∈ P i, (w y : ℝ) * dist y (C i) ^ z)) *
                        (1 + harmonicReal t) +
                      (if U.card = 1 then 0 else
                        (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((U.card : ℝ) - 1)) *
                          (ΦU - unconstrainedCostSet (P i) w z B))) :=
              Finset.sum_le_sum fun x hx ↦
                mul_le_mul_of_nonneg_left (hEx_i x hx) ENNReal.toReal_nonneg
            _ = _ := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hsum_pi] at hsum_le
        have hmul_ins := mul_le_mul_of_nonneg_right hsum_ins h1t
        have hcomb : (unconstrainedCostSet (P i) w z B / ΦX) *
              ((ΦC + (2 : ℝ) ^ (2 * z) * (optU - ∑ y ∈ P i, (w y : ℝ) * dist y (C i) ^ z)) *
                (1 + harmonicReal t) +
              (if U.card = 1 then 0 else
                (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((U.card : ℝ) - 1)) *
                  (ΦU - unconstrainedCostSet (P i) w z B))) +
            ((unconstrainedCostSet (P i) w z B / ΦX) *
              ((2 : ℝ) ^ (2 * z) * ∑ y ∈ P i, (w y : ℝ) * dist y (C i) ^ z)) *
              (1 + harmonicReal t) =
            (unconstrainedCostSet (P i) w z B / ΦX) *
              ((ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t)) +
            (if U.card = 1 then 0 else
              (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((U.card : ℝ) - 1)) *
                ((unconstrainedCostSet (P i) w z B / ΦX) *
                  (ΦU - unconstrainedCostSet (P i) w z B))) := by
          split_ifs <;> ring
        linarith
    have huncov_bound : ∑ i ∈ U, ∑ x ∈ P i, ((dzSamplePMF X w hw z B) x).toReal * E x ≤
        (ΦU / ΦX) * ((ΦC + (2 : ℝ) ^ (2 * z) * optU) * (1 + harmonicReal t) +
          (((U.card : ℝ) - ((t + 1 : ℕ) : ℝ)) / (U.card : ℝ)) * ΦU) := by
      have hsum_hi := Finset.sum_le_sum hi_bound
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div] at hsum_hi
      have hcs := uncov_cs_step U (fun i ↦ unconstrainedCostSet (P i) w z B) hcost_pos htU
      linarith
    simp only [hU_ne0, ↓reduceIte]
    have hcomb := av_combine_step (z := z) hΦC_nn hoptU_nn (hΦX_eq ▸ hcost_pos) htU
    rw [← hΦX_eq] at hcomb
    linarith

/-- Full `k`-means++ `PMF` on `(X, w, z, k)` for `k > 0`. -/
noncomputable def kmeansPPPMF {𝒳 : Type*} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x) (z k : ℕ) : PMF (Finset 𝒳) :=
  (weightedPMF X w hw).bind fun b₀ ↦ kmeansPPChainPMF X w hw z (k - 1) {b₀}

theorem kmeansPPPMF_support {𝒳 : Type*} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x) (z k : ℕ) (hk : 0 < k)
    {B : Finset 𝒳} (hB : B ∈ (kmeansPPPMF X w hw z k).support) :
    B ⊆ X ∧ B.Nonempty ∧ B.card ≤ k := by
  unfold kmeansPPPMF at hB
  rw [PMF.mem_support_bind_iff] at hB
  obtain ⟨b₀, hb₀, hB'⟩ := hB
  have hb₀X : b₀ ∈ X := mem_of_mem_support_weightedPMF hb₀
  have hsup := kmeansPPChainPMF_support X w hw z (k - 1) {b₀}
    (Finset.singleton_subset_iff.mpr hb₀X) (Finset.singleton_nonempty b₀) B hB'
  refine ⟨hsup.1, hsup.2.1, ?_⟩
  have h1 : ({b₀} : Finset 𝒳).card = 1 := Finset.card_singleton b₀
  omega

/-- **Arthur–Vassilvitskii (2007) Theorem** for `z ∈ {1, 2}`: the expected unconstrained cost of
`k`-means++ is at most `2^(2z) * (1 + H_{k-1})` times the cost of ANY `k`-tuple of centers `C`. -/
theorem kmeansPPPMF_expect_le_unconstrainedCost {𝒳 : Type*} [MetricSpace 𝒳] [DecidableEq 𝒳]
    {z k : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k) (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (hw : 0 < ∑ x ∈ X, w x) (C : Fin k → 𝒳) :
    ∑ B ∈ X.powerset, ((kmeansPPPMF X w hw z k) B).toReal * unconstrainedCostSet X w z B ≤
      (2 : ℝ) ^ (2 * z) * (1 + harmonicReal (k - 1)) * unconstrainedCost X w z C := by
  have hex_i : ∀ x : 𝒳, ∃ i : Fin k, dist x (C i) ^ z =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun j ↦ dist x (C j) ^ z := by
    intro x
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
    obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun j ↦ dist x (C j) ^ z) hne
    exact ⟨i, le_antisymm (Finset.le_inf' hne _ hmin) (Finset.inf'_le _ (Finset.mem_univ i))⟩
  choose owner howner using hex_i
  let P : Fin k → Finset 𝒳 := fun i ↦ X.filter fun x ↦ owner x = i
  have hpart : ∀ x ∈ X, ∃! i : Fin k, x ∈ P i := by
    intro x hx
    refine ⟨owner x, Finset.mem_filter.mpr ⟨hx, rfl⟩, ?_⟩
    intro j hj
    exact (Finset.mem_filter.mp hj).2.symm
  have hPsub : ∀ i : Fin k, P i ⊆ X := fun i ↦ Finset.filter_subset _ _
  have hopt_eq : ∑ i : Fin k, ∑ x ∈ P i, (w x : ℝ) * dist x (C i) ^ z =
      unconstrainedCost X w z C := by
    rw [unconstrainedCost_eq_sum hk, sum_partition_fin hpart hPsub]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    have ho : owner x = i := (Finset.mem_filter.mp hx).2
    rw [← ho, howner x]
  have hexp : ∑ B ∈ X.powerset, ((kmeansPPPMF X w hw z k) B).toReal *
      unconstrainedCostSet X w z B =
      ∑ b₀ ∈ X, ((weightedPMF X w hw) b₀).toReal *
        ∑ B ∈ X.powerset, ((kmeansPPChainPMF X w hw z (k - 1) {b₀}) B).toReal *
          unconstrainedCostSet X w z B := by
    unfold kmeansPPPMF
    refine finset_expect_bind (s := X) (t := X.powerset) ?_ ?_ _
    · intro b₀ hb₀; exact mem_of_mem_support_weightedPMF hb₀
    · intro b₀ hb₀ B hB
      exact Finset.mem_powerset.mpr
        (kmeansPPChainPMF_support X w hw z (k - 1) {b₀}
          (Finset.singleton_subset_iff.mpr hb₀) (Finset.singleton_nonempty b₀) B hB).1
  rw [hexp, sum_partition_fin hpart hPsub]
  have hcluster : ∀ i : Fin k,
      ∑ b₀ ∈ P i, ((weightedPMF X w hw) b₀).toReal *
        ∑ B ∈ X.powerset, ((kmeansPPChainPMF X w hw z (k - 1) {b₀}) B).toReal *
          unconstrainedCostSet X w z B ≤
      ((∑ x ∈ P i, (w x : ℝ)) / ∑ y ∈ X, (w y : ℝ)) *
        ((2 : ℝ) ^ (2 * z) * (1 + harmonicReal (k - 1)) * unconstrainedCost X w z C) := by
    intro i
    by_cases hwPi : 0 < ∑ x ∈ P i, w x
    · let U : Finset (Fin k) := ({i} : Finset (Fin k))ᶜ
      have hU_card : U.card = k - 1 := by simp [U, Finset.card_compl, Fintype.card_fin]
      have hUc : Uᶜ = {i} := compl_compl _
      have hb₀_le : ∀ b₀ ∈ P i,
          ∑ B ∈ X.powerset, ((kmeansPPChainPMF X w hw z (k - 1) {b₀}) B).toReal *
            unconstrainedCostSet X w z B ≤
          (unconstrainedCostSet (P i) w z {b₀} +
            (2 : ℝ) ^ (2 * z) * ∑ j ∈ U, ∑ x ∈ P j, (w x : ℝ) * dist x (C j) ^ z) *
              (1 + harmonicReal (k - 1)) := by
        intro b₀ hb₀
        have hih := kmeansPPChainPMF_expect_le hz X w hw P C hpart hPsub (k - 1) U {b₀}
          (Finset.singleton_subset_iff.mpr (hPsub i hb₀))
          (Finset.singleton_nonempty b₀) (by omega)
        rw [hUc, Finset.sum_singleton] at hih
        have hrem0 : (if U.card = 0 then (0 : ℝ) else
            (((U.card : ℝ) - ((k - 1 : ℕ) : ℝ)) / (U.card : ℝ)) *
              ∑ j ∈ U, unconstrainedCostSet (P j) w z {b₀}) = 0 := by
          split_ifs with h0
          · rfl
          · rw [hU_card, sub_self, zero_div, zero_mul]
        rw [hrem0, add_zero] at hih
        exact hih
      have hWPi_pos : (0 : ℝ) < ∑ x ∈ P i, (w x : ℝ) := by
        rw [← NNReal.coe_sum]; exact NNReal.coe_pos.mpr hwPi
      have hWX_pos : (0 : ℝ) < ∑ y ∈ X, (w y : ℝ) := by
        rw [← NNReal.coe_sum]; exact NNReal.coe_pos.mpr hw
      have hfirst := expect_first_center_le hz (P i) w hwPi (C i)
      rw [weightedPMF_expect] at hfirst
      have h2z_le : (2 : ℝ) ^ z ≤ (2 : ℝ) ^ (2 * z) := by rcases hz with rfl | rfl <;> norm_num
      have hfirst2 : (∑ b₀ ∈ P i, (w b₀ : ℝ) * unconstrainedCostSet (P i) w z {b₀}) /
          ∑ x ∈ P i, (w x : ℝ) ≤
          (2 : ℝ) ^ (2 * z) * ∑ x ∈ P i, (w x : ℝ) * dist x (C i) ^ z :=
        hfirst.trans (mul_le_mul_of_nonneg_right h2z_le
          (Finset.sum_nonneg fun _ _ ↦ by positivity))
      have h1k : 0 ≤ 1 + harmonicReal (k - 1) := by linarith [harmonicReal_nonneg (k - 1)]
      have hsum_opt : (∑ x ∈ P i, (w x : ℝ) * dist x (C i) ^ z) +
          (∑ j ∈ U, ∑ x ∈ P j, (w x : ℝ) * dist x (C j) ^ z) = unconstrainedCost X w z C := by
        rw [← hopt_eq, ← Finset.sum_singleton
          (f := fun j ↦ ∑ x ∈ P j, (w x : ℝ) * dist x (C j) ^ z), ← hUc, add_comm]
        exact Finset.sum_add_sum_compl U _
      have hprob : ∀ b₀ ∈ P i, ((weightedPMF X w hw) b₀).toReal =
          (w b₀ : ℝ) / ∑ y ∈ X, (w y : ℝ) := by
        intro b₀ hb₀
        rw [weightedPMF_apply_toReal]
        simp [hPsub i hb₀]
      calc
        ∑ b₀ ∈ P i, ((weightedPMF X w hw) b₀).toReal *
            ∑ B ∈ X.powerset, ((kmeansPPChainPMF X w hw z (k - 1) {b₀}) B).toReal *
              unconstrainedCostSet X w z B
            ≤ ∑ b₀ ∈ P i, ((w b₀ : ℝ) / ∑ y ∈ X, (w y : ℝ)) *
                ((unconstrainedCostSet (P i) w z {b₀} +
                  (2 : ℝ) ^ (2 * z) * ∑ j ∈ U, ∑ x ∈ P j, (w x : ℝ) * dist x (C j) ^ z) *
                    (1 + harmonicReal (k - 1))) :=
          Finset.sum_le_sum fun b₀ hb₀ ↦ by
            rw [← hprob b₀ hb₀]
            exact mul_le_mul_of_nonneg_left (hb₀_le b₀ hb₀) ENNReal.toReal_nonneg
        _ = ((∑ x ∈ P i, (w x : ℝ)) / ∑ y ∈ X, (w y : ℝ)) *
              (((∑ b₀ ∈ P i, (w b₀ : ℝ) * unconstrainedCostSet (P i) w z {b₀}) /
                  ∑ x ∈ P i, (w x : ℝ) +
                (2 : ℝ) ^ (2 * z) * ∑ j ∈ U, ∑ x ∈ P j, (w x : ℝ) * dist x (C j) ^ z) *
                  (1 + harmonicReal (k - 1))) := by
          have h1 : ∑ b₀ ∈ P i, ((w b₀ : ℝ) / ∑ y ∈ X, (w y : ℝ)) *
              ((unconstrainedCostSet (P i) w z {b₀} +
                (2 : ℝ) ^ (2 * z) * ∑ j ∈ U, ∑ x ∈ P j, (w x : ℝ) * dist x (C j) ^ z) *
                  (1 + harmonicReal (k - 1))) =
              ((∑ b₀ ∈ P i, (w b₀ : ℝ) * unconstrainedCostSet (P i) w z {b₀}) /
                  ∑ y ∈ X, (w y : ℝ) +
                ((∑ b₀ ∈ P i, (w b₀ : ℝ)) / ∑ y ∈ X, (w y : ℝ)) *
                  ((2 : ℝ) ^ (2 * z) * ∑ j ∈ U, ∑ x ∈ P j, (w x : ℝ) * dist x (C j) ^ z)) *
                (1 + harmonicReal (k - 1)) := by
            rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun b₀ _ ↦ by ring
          rw [h1]
          field_simp [hWPi_pos.ne', hWX_pos.ne']
        _ ≤ ((∑ x ∈ P i, (w x : ℝ)) / ∑ y ∈ X, (w y : ℝ)) *
              (((2 : ℝ) ^ (2 * z) * ∑ x ∈ P i, (w x : ℝ) * dist x (C i) ^ z +
                (2 : ℝ) ^ (2 * z) * ∑ j ∈ U, ∑ x ∈ P j, (w x : ℝ) * dist x (C j) ^ z) *
                  (1 + harmonicReal (k - 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) h1k) (by positivity)
        _ = ((∑ x ∈ P i, (w x : ℝ)) / ∑ y ∈ X, (w y : ℝ)) *
              ((2 : ℝ) ^ (2 * z) * (1 + harmonicReal (k - 1)) * unconstrainedCost X w z C) := by
          rw [← mul_add, hsum_opt]
          ring
    · push Not at hwPi
      have h0 : ∑ x ∈ P i, w x = 0 := le_antisymm hwPi bot_le
      have hall : ∀ x ∈ P i, w x = 0 := Finset.sum_eq_zero_iff.mp h0
      have hlhs0 : ∑ b₀ ∈ P i, ((weightedPMF X w hw) b₀).toReal *
          ∑ B ∈ X.powerset, ((kmeansPPChainPMF X w hw z (k - 1) {b₀}) B).toReal *
            unconstrainedCostSet X w z B = 0 := by
        refine Finset.sum_eq_zero fun b₀ hb₀ ↦ ?_
        rw [weightedPMF_apply_toReal]
        simp [hPsub i hb₀, hall b₀ hb₀]
      have hrhs0 : ∑ x ∈ P i, (w x : ℝ) = 0 := Finset.sum_eq_zero fun x hx ↦ by simp [hall x hx]
      rw [hlhs0, hrhs0, zero_div, zero_mul]
  calc
    ∑ i : Fin k, ∑ b₀ ∈ P i, ((weightedPMF X w hw) b₀).toReal *
        ∑ B ∈ X.powerset, ((kmeansPPChainPMF X w hw z (k - 1) {b₀}) B).toReal *
          unconstrainedCostSet X w z B
        ≤ ∑ i : Fin k, ((∑ x ∈ P i, (w x : ℝ)) / ∑ y ∈ X, (w y : ℝ)) *
            ((2 : ℝ) ^ (2 * z) * (1 + harmonicReal (k - 1)) * unconstrainedCost X w z C) :=
      Finset.sum_le_sum fun i _ ↦ hcluster i
    _ = ((∑ i : Fin k, ∑ x ∈ P i, (w x : ℝ)) / ∑ y ∈ X, (w y : ℝ)) *
          ((2 : ℝ) ^ (2 * z) * (1 + harmonicReal (k - 1)) * unconstrainedCost X w z C) := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
    _ = (2 : ℝ) ^ (2 * z) * (1 + harmonicReal (k - 1)) * unconstrainedCost X w z C := by
      have hW : ∑ i : Fin k, ∑ x ∈ P i, (w x : ℝ) = ∑ y ∈ X, (w y : ℝ) :=
        (sum_partition_fin hpart hPsub (fun y ↦ (w y : ℝ))).symm
      have hWX_pos : (0 : ℝ) < ∑ y ∈ X, (w y : ℝ) := by
        rw [← NNReal.coe_sum]; exact NNReal.coe_pos.mpr hw
      rw [hW, div_self hWX_pos.ne', one_mul]

/-- **Arthur–Vassilvitskii expectation bound** against `unconstrainedOpt inst z`. -/
theorem kmeansPPPMF_expect_le {𝒳 : Type*} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (inst : ClusteringInstance 𝒳) {z : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < inst.k)
    (hF : inst.facilities.Nonempty) (hw : 0 < ∑ x ∈ inst.clients, inst.weight x) :
    ∑ B ∈ inst.clients.powerset,
        ((kmeansPPPMF inst.clients inst.weight hw z inst.k) B).toReal *
          unconstrainedCostSet inst.clients inst.weight z B ≤
      (2 : ℝ) ^ (2 * z) * (1 + harmonicReal (inst.k - 1)) * unconstrainedOpt inst z := by
  have hfac_pos : 0 < (2 : ℝ) ^ (2 * z) * (1 + harmonicReal (inst.k - 1)) := by
    have h1 : 0 < 1 + harmonicReal (inst.k - 1) := by linarith [harmonicReal_nonneg (inst.k - 1)]
    positivity
  rw [← div_le_iff₀' hfac_pos]
  refine le_unconstrainedOpt_of_forall inst z hF fun C _ ↦ ?_
  rw [div_le_iff₀' hfac_pos]
  exact kmeansPPPMF_expect_le_unconstrainedCost hz hk inst.clients inst.weight hw C

/-- Approximation factor `β(z, k) = 2 * 2^(2z) * (1 + H_{k-1})` achieved with probability `≥ 1/2`
by a single run of `k`-means++. -/
noncomputable def kmeansPPFactor (z k : ℕ) : ℝ :=
  2 * (2 : ℝ) ^ (2 * z) * (1 + harmonicReal (k - 1))

theorem kmeansPPFactor_pos (z k : ℕ) : 0 < kmeansPPFactor z k := by
  unfold kmeansPPFactor
  have : 0 < 1 + harmonicReal (k - 1) := by linarith [harmonicReal_nonneg (k - 1)]
  positivity

theorem kmeansPPFactor_le (z k : ℕ) (hz : z = 1 ∨ z = 2) :
    kmeansPPFactor z k ≤ 32 * ((k : ℝ) + 1) := by
  unfold kmeansPPFactor
  have hH : harmonicReal (k - 1) ≤ (k : ℝ) :=
    (harmonicReal_le_nat (k - 1)).trans (Nat.cast_le.mpr (Nat.sub_le k 1))
  have h2z : (2 : ℝ) ^ (2 * z) ≤ 16 := by rcases hz with rfl | rfl <;> norm_num
  have h1 : 0 ≤ 1 + harmonicReal (k - 1) := by linarith [harmonicReal_nonneg (k - 1)]
  nlinarith

/-- Single `k`-means++ trial failure probability is at most `1 / 2`. -/
theorem kmeansPPPMF_prob_bad_le_half {𝒳 : Type*} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (inst : ClusteringInstance 𝒳) {z : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < inst.k)
    (hF : inst.facilities.Nonempty) (hw : 0 < ∑ x ∈ inst.clients, inst.weight x) :
    ((kmeansPPPMF inst.clients inst.weight hw z inst.k).toOuterMeasure
      { B | kmeansPPFactor z inst.k * unconstrainedOpt inst z <
        unconstrainedCostSet inst.clients inst.weight z B }).toReal ≤ 1 / 2 := by
  have hsupp : ∀ B ∈ (kmeansPPPMF inst.clients inst.weight hw z inst.k).support,
      B ∈ inst.clients.powerset := fun B hB ↦
    Finset.mem_powerset.mpr (kmeansPPPMF_support inst.clients inst.weight hw z inst.k hk hB).1
  by_cases hopt0 : unconstrainedOpt inst z = 0
  · have hexp0 : ∑ B ∈ inst.clients.powerset,
        ((kmeansPPPMF inst.clients inst.weight hw z inst.k) B).toReal *
          unconstrainedCostSet inst.clients inst.weight z B = 0 := by
      have hle := kmeansPPPMF_expect_le inst hz hk hF hw
      rw [hopt0, mul_zero] at hle
      exact le_antisymm hle (Finset.sum_nonneg fun B _ ↦
        mul_nonneg ENNReal.toReal_nonneg (unconstrainedCostSet_nonneg ..))
    have hprob0 : ((kmeansPPPMF inst.clients inst.weight hw z inst.k).toOuterMeasure
        { B | 0 < unconstrainedCostSet inst.clients inst.weight z B }).toReal = 0 := by
      rw [toOuterMeasure_toReal_eq_sum_filter hsupp]
      refine Finset.sum_eq_zero fun B hB ↦ ?_
      have hmem := (Finset.mem_filter.mp hB).1
      have hgt : 0 < unconstrainedCostSet inst.clients inst.weight z B :=
        (Finset.mem_filter.mp hB).2
      have hterm0 : ((kmeansPPPMF inst.clients inst.weight hw z inst.k) B).toReal *
          unconstrainedCostSet inst.clients inst.weight z B = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun B' _ ↦
          mul_nonneg ENNReal.toReal_nonneg (unconstrainedCostSet_nonneg ..)).mp hexp0 B hmem
      rcases mul_eq_zero.mp hterm0 with hp0 | hc0
      · exact hp0
      · linarith
    rw [hopt0, mul_zero, hprob0]
    norm_num
  · have hopt_pos : 0 < unconstrainedOpt inst z :=
      lt_of_le_of_ne (unconstrainedOpt_nonneg inst z) (Ne.symm hopt0)
    have ht_pos : 0 < kmeansPPFactor z inst.k * unconstrainedOpt inst z :=
      mul_pos (kmeansPPFactor_pos z inst.k) hopt_pos
    have hmono : { B | kmeansPPFactor z inst.k * unconstrainedOpt inst z <
        unconstrainedCostSet inst.clients inst.weight z B } ⊆
        { B | kmeansPPFactor z inst.k * unconstrainedOpt inst z ≤
        unconstrainedCostSet inst.clients inst.weight z B } := by
      intro B hB
      simp only [Set.mem_ofPred_eq] at hB ⊢
      exact le_of_lt hB
    calc
      ((kmeansPPPMF inst.clients inst.weight hw z inst.k).toOuterMeasure
          { B | kmeansPPFactor z inst.k * unconstrainedOpt inst z <
            unconstrainedCostSet inst.clients inst.weight z B }).toReal
          ≤ ((kmeansPPPMF inst.clients inst.weight hw z inst.k).toOuterMeasure
              { B | kmeansPPFactor z inst.k * unconstrainedOpt inst z ≤
                unconstrainedCostSet inst.clients inst.weight z B }).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((kmeansPPPMF inst.clients inst.weight hw z inst.k).toOuterMeasure.mono hmono)
      _ ≤ (∑ B ∈ inst.clients.powerset,
            ((kmeansPPPMF inst.clients inst.weight hw z inst.k) B).toReal *
              unconstrainedCostSet inst.clients inst.weight z B) /
            (kmeansPPFactor z inst.k * unconstrainedOpt inst z) :=
        markov_finset_pmf hsupp (fun B _ ↦ unconstrainedCostSet_nonneg ..) ht_pos
      _ ≤ ((2 : ℝ) ^ (2 * z) * (1 + harmonicReal (inst.k - 1)) * unconstrainedOpt inst z) /
            (kmeansPPFactor z inst.k * unconstrainedOpt inst z) :=
        div_le_div_of_nonneg_right (kmeansPPPMF_expect_le inst hz hk hF hw) ht_pos.le
      _ = 1 / 2 := by
        unfold kmeansPPFactor
        have h1 : (1 + harmonicReal (inst.k - 1)) ≠ 0 := by
          linarith [harmonicReal_nonneg (inst.k - 1)]
        have h2 : ((2 : ℝ) ^ (2 * z)) ≠ 0 := by positivity
        field_simp [h1, h2, hopt_pos.ne']

/-- `MetricProg` executing `t` adaptive `D^z`-sampling steps while maintaining the exact distance
table `cur : 𝒳 → ℝ` (costing `2 * t * |X|` oracle queries and sampling scans). -/
noncomputable def kmeansPPChainProg {𝒳 : Type u} [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x) (z : ℕ) :
    ℕ → Finset 𝒳 → (𝒳 → ℝ) → MetricProg 𝒳 (Finset 𝒳 × (𝒳 → ℝ))
  | 0, B, cur => .ret (B, cur)
  | t + 1, B, cur =>
      .sample X (dzSamplePMFOfTable X w hw fun x ↦ cur x ^ z)
        (fun _ hx ↦ mem_of_mem_support_dzSamplePMFOfTable hx) fun b ↦
          (MetricProg.updateMinDistList b cur X.toList).bind fun nxt ↦
            kmeansPPChainProg X w hw z t (insert b B) nxt

theorem kmeansPPChainProg_cost_le {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x) (z : ℕ) :
    ∀ (t : ℕ) (B : Finset 𝒳) (cur : 𝒳 → ℝ),
      (kmeansPPChainProg X w hw z t B cur).cost ≤ 2 * t * X.card
  | 0, _, _ => by simp [kmeansPPChainProg]
  | t + 1, B, cur => by
    simp only [kmeansPPChainProg, MetricProg.cost_sample]
    have hsup : (X.sup fun b ↦ ((MetricProg.updateMinDistList b cur X.toList).bind fun nxt ↦
        kmeansPPChainProg X w hw z t (insert b B) nxt).cost) ≤ X.card + 2 * t * X.card := by
      refine Finset.sup_le fun b _ ↦ ?_
      have hbind := MetricProg.cost_bind_le (MetricProg.updateMinDistList b cur X.toList)
        (fun nxt ↦ kmeansPPChainProg X w hw z t (insert b B) nxt)
        (fun nxt ↦ kmeansPPChainProg_cost_le X w hw z t (insert b B) nxt)
      rw [MetricProg.updateMinDistList_cost, Finset.length_toList] at hbind
      exact hbind
    calc
      X.card + _ ≤ X.card + (X.card + 2 * t * X.card) := Nat.add_le_add_left hsup _
      _ = 2 * (t + 1) * X.card := by ring

/-- Exact table-invariant evaluation of `kmeansPPChainProg`: its center-set marginal equals
`kmeansPPChainPMF`, and every output pair `(B', cur')` satisfies `cur' x ^ z = pointDistPow z x B'`
for all `x ∈ X`. -/
theorem kmeansPPChainProg_eval {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x) (z : ℕ) :
    ∀ (t : ℕ) (B : Finset 𝒳) (cur : 𝒳 → ℝ), B.Nonempty →
      (∀ x ∈ X, 0 ≤ cur x ∧ cur x ^ z = pointDistPow z x B) →
      ((kmeansPPChainProg X w hw z t B cur).eval.map Prod.fst =
        kmeansPPChainPMF X w hw z t B) ∧
      (∀ p ∈ (kmeansPPChainProg X w hw z t B cur).eval.support,
        ∀ x ∈ X, 0 ≤ p.2 x ∧ p.2 x ^ z = pointDistPow z x p.1)
  | 0, B, cur, _, hcur => by
    refine ⟨by simp [kmeansPPChainProg, kmeansPPChainPMF], ?_⟩
    intro p hp x hx
    simp only [kmeansPPChainProg, MetricProg.eval_ret, PMF.mem_support_pure_iff] at hp
    subst hp
    exact hcur x hx
  | t + 1, B, cur, hBne, hcur => by
    have hdz_eq : dzSamplePMFOfTable X w hw (fun x ↦ cur x ^ z) = dzSamplePMF X w hw z B :=
      dzSamplePMFOfTable_eq_dzSamplePMF fun x hx ↦ (hcur x hx).2
    have hstep_inv : ∀ b : 𝒳, ∃ nxt : 𝒳 → ℝ,
        (MetricProg.updateMinDistList b cur X.toList).eval = PMF.pure nxt ∧
        ∀ x ∈ X, 0 ≤ nxt x ∧ nxt x ^ z = pointDistPow z x (insert b B) := by
      intro b
      obtain ⟨nxt, heval, hnxt⟩ := MetricProg.updateMinDistList_eval b cur X.toList
      refine ⟨nxt, heval, fun x hx ↦ ?_⟩
      have hmx : nxt x = min (cur x) (dist x b) := hnxt x (Finset.mem_toList.mpr hx)
      rw [hmx]
      refine ⟨le_min (hcur x hx).1 dist_nonneg, ?_⟩
      have hpow_min : min (cur x) (dist x b) ^ z = min (cur x ^ z) (dist x b ^ z) := by
        rcases le_total (cur x) (dist x b) with hle | hle
        · rw [min_eq_left hle, min_eq_left (pow_le_pow_left₀ (hcur x hx).1 hle z)]
        · rw [min_eq_right hle, min_eq_right (pow_le_pow_left₀ dist_nonneg hle z)]
      rw [hpow_min, (hcur x hx).2]
      have hinsNe : (insert b B).Nonempty := ⟨b, Finset.mem_insert_self b B⟩
      apply le_antisymm
      · obtain ⟨y, hy, hyq⟩ := exists_mem_pointDistPow_eq z x hinsNe
        rw [← hyq]
        rcases Finset.mem_insert.mp hy with rfl | hyB
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (pointDistPow_le z x hyB)
      · exact le_min (pointDistPow_mono_subset z x hBne (Finset.subset_insert b B))
          (pointDistPow_le z x (Finset.mem_insert_self b B))
    choose nxt hnxt_eval hnxt_inv using hstep_inv
    constructor
    · simp only [kmeansPPChainProg, kmeansPPChainPMF, MetricProg.eval_sample, MetricProg.eval_bind,
        hdz_eq, PMF.map_bind]
      congr 1
      funext b
      rw [hnxt_eval b, PMF.pure_bind]
      exact (kmeansPPChainProg_eval X w hw z t (insert b B) (nxt b)
        ⟨b, Finset.mem_insert_self b B⟩ (hnxt_inv b)).1
    · intro p hp x hx
      simp only [kmeansPPChainProg, MetricProg.eval_sample, MetricProg.eval_bind,
        PMF.mem_support_bind_iff] at hp
      obtain ⟨b, _, q, hq, hp'⟩ := hp
      rw [hnxt_eval b, PMF.mem_support_pure_iff] at hq
      subst hq
      exact (kmeansPPChainProg_eval X w hw z t (insert b B) (nxt b)
        ⟨b, Finset.mem_insert_self b B⟩ (hnxt_inv b)).2 p hp' x hx

/-- Full `k`-means++ `MetricProg` returning `(B, cur)` with `cost ≤ 2 * k * |X|`. -/
noncomputable def kmeansPPProg {𝒳 : Type u} [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x) (z k : ℕ) :
    MetricProg 𝒳 (Finset 𝒳 × (𝒳 → ℝ)) :=
  .sample X (weightedPMF X w hw) (fun _ hx ↦ mem_of_mem_support_weightedPMF hx) fun b₀ ↦
    (initDistList b₀ X.toList).bind fun cur₀ ↦
      kmeansPPChainProg X w hw z (k - 1) {b₀} cur₀

theorem kmeansPPProg_cost_le {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x) (z k : ℕ) (hk : 0 < k) :
    (kmeansPPProg X w hw z k).cost ≤ 2 * k * X.card := by
  simp only [kmeansPPProg, MetricProg.cost_sample]
  have hsup : (X.sup fun b₀ ↦ ((initDistList b₀ X.toList).bind fun cur₀ ↦
      kmeansPPChainProg X w hw z (k - 1) {b₀} cur₀).cost) ≤ X.card + 2 * (k - 1) * X.card := by
    refine Finset.sup_le fun b₀ _ ↦ ?_
    have hbind := MetricProg.cost_bind_le (initDistList b₀ X.toList)
      (fun cur₀ ↦ kmeansPPChainProg X w hw z (k - 1) {b₀} cur₀)
      (fun cur₀ ↦ kmeansPPChainProg_cost_le X w hw z (k - 1) {b₀} cur₀)
    rw [initDistList_cost, Finset.length_toList] at hbind
    exact hbind
  have hle : X.card + (X.card + 2 * (k - 1) * X.card) = 2 * k * X.card := by
    cases k with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; ring
  exact (Nat.add_le_add_left hsup _).trans hle.le

theorem kmeansPPProg_eval {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x) (z k : ℕ) :
    ((kmeansPPProg X w hw z k).eval.map Prod.fst = kmeansPPPMF X w hw z k) ∧
    (∀ p ∈ (kmeansPPProg X w hw z k).eval.support,
      ∀ x ∈ X, 0 ≤ p.2 x ∧ p.2 x ^ z = pointDistPow z x p.1) := by
  have hinit : ∀ b₀ : 𝒳, ∃ cur₀ : 𝒳 → ℝ,
      (initDistList b₀ X.toList).eval = PMF.pure cur₀ ∧
      ∀ x ∈ X, 0 ≤ cur₀ x ∧ cur₀ x ^ z = pointDistPow z x {b₀} := by
    intro b₀
    obtain ⟨cur₀, heval, hcur₀⟩ := initDistList_eval b₀ X.toList
    refine ⟨cur₀, heval, fun x hx ↦ ?_⟩
    have hcx : cur₀ x = dist x b₀ := hcur₀ x (Finset.mem_toList.mpr hx)
    rw [hcx]
    refine ⟨dist_nonneg, ?_⟩
    obtain ⟨y, hy, hyq⟩ := exists_mem_pointDistPow_eq z x (Finset.singleton_nonempty b₀)
    rw [Finset.mem_singleton.mp hy] at hyq
    exact hyq
  choose cur₀ hcur₀_eval hcur₀_inv using hinit
  constructor
  · simp only [kmeansPPProg, kmeansPPPMF, MetricProg.eval_sample, MetricProg.eval_bind,
      PMF.map_bind]
    congr 1
    funext b₀
    rw [hcur₀_eval b₀, PMF.pure_bind]
    exact (kmeansPPChainProg_eval X w hw z (k - 1) {b₀} (cur₀ b₀)
      (Finset.singleton_nonempty b₀) (hcur₀_inv b₀)).1
  · intro p hp x hx
    simp only [kmeansPPProg, MetricProg.eval_sample, MetricProg.eval_bind,
      PMF.mem_support_bind_iff] at hp
    obtain ⟨b₀, _, q, hq, hp'⟩ := hp
    rw [hcur₀_eval b₀, PMF.mem_support_pure_iff] at hq
    subst hq
    exact (kmeansPPChainProg_eval X w hw z (k - 1) {b₀} (cur₀ b₀)
      (Finset.singleton_nonempty b₀) (hcur₀_inv b₀)).2 p hp' x hx

/-- Boosted `k`-means++ `MetricProg` running `r + 1` independent trials and returning the
trial `(B, cur)` minimizing `∑ x ∈ X, w(x) · cur(x)^z` (cost `≤ 2 * (r + 1) * k * |X|`). -/
noncomputable def boostedKMeansPPProg {𝒳 : Type u} [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x) (z k : ℕ) :
    ℕ → MetricProg 𝒳 (Finset 𝒳 × (𝒳 → ℝ))
  | 0 => kmeansPPProg X w hw z k
  | r + 1 =>
      (kmeansPPProg X w hw z k).bind fun p₁ ↦
        (boostedKMeansPPProg X w hw z k r).map fun p₂ ↦
          if ∑ x ∈ X, (w x : ℝ) * p₁.2 x ^ z ≤ ∑ x ∈ X, (w x : ℝ) * p₂.2 x ^ z then p₁ else p₂

theorem boostedKMeansPPProg_cost_le {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x) (z k : ℕ) (hk : 0 < k) (r : ℕ) :
    (boostedKMeansPPProg X w hw z k r).cost ≤ 2 * (r + 1) * k * X.card := by
  induction r with
  | zero =>
    simpa [boostedKMeansPPProg] using kmeansPPProg_cost_le X w hw z k hk
  | succ r ih =>
    simp only [boostedKMeansPPProg]
    have hbind := MetricProg.cost_bind_le (B := 2 * (r + 1) * k * X.card) (kmeansPPProg X w hw z k)
      (fun p₁ ↦ (boostedKMeansPPProg X w hw z k r).map fun p₂ ↦
        if ∑ x ∈ X, (w x : ℝ) * p₁.2 x ^ z ≤ ∑ x ∈ X, (w x : ℝ) * p₂.2 x ^ z then p₁ else p₂)
      (fun p₁ ↦ by rw [MetricProg.cost_map_eq]; exact ih)
    have h1 := kmeansPPProg_cost_le X w hw z k hk
    calc
      ((kmeansPPProg X w hw z k).bind fun p₁ ↦
          (boostedKMeansPPProg X w hw z k r).map fun p₂ ↦
            if ∑ x ∈ X, (w x : ℝ) * p₁.2 x ^ z ≤ ∑ x ∈ X, (w x : ℝ) * p₂.2 x ^ z
            then p₁ else p₂).cost
          ≤ (kmeansPPProg X w hw z k).cost + 2 * (r + 1) * k * X.card := hbind
      _ ≤ 2 * k * X.card + 2 * (r + 1) * k * X.card := Nat.add_le_add_right h1 _
      _ = 2 * (r + 1 + 1) * k * X.card := by ring

theorem boostedKMeansPPProg_support {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (hw : 0 < ∑ x ∈ X, w x) (z k : ℕ) (hk : 0 < k) (r : ℕ)
    {p : Finset 𝒳 × (𝒳 → ℝ)} (hp : p ∈ (boostedKMeansPPProg X w hw z k r).eval.support) :
    p.1 ⊆ X ∧ p.1.Nonempty ∧ p.1.card ≤ k ∧
    (∀ x ∈ X, 0 ≤ p.2 x ∧ p.2 x ^ z = pointDistPow z x p.1) := by
  induction r generalizing p with
  | zero =>
    have hinv := (kmeansPPProg_eval X w hw z k).2 p hp
    have hBsupp : p.1 ∈ (kmeansPPPMF X w hw z k).support := by
      rw [← (kmeansPPProg_eval X w hw z k).1, PMF.mem_support_map_iff]
      exact ⟨p, hp, rfl⟩
    have hB := kmeansPPPMF_support X w hw z k hk hBsupp
    exact ⟨hB.1, hB.2.1, hB.2.2, hinv⟩
  | succ r ih =>
    simp only [boostedKMeansPPProg, MetricProg.eval_bind, MetricProg.eval_map,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hp
    split_ifs
    · have hinv := (kmeansPPProg_eval X w hw z k).2 p₁ hp₁
      have hBsupp : p₁.1 ∈ (kmeansPPPMF X w hw z k).support := by
        rw [← (kmeansPPProg_eval X w hw z k).1, PMF.mem_support_map_iff]
        exact ⟨p₁, hp₁, rfl⟩
      have hB := kmeansPPPMF_support X w hw z k hk hBsupp
      exact ⟨hB.1, hB.2.1, hB.2.2, hinv⟩
    · exact ih hp₂

/-- Helper: event probability under independent `PMF.bind` of a `min`-selection multiplies the
failure probabilities. -/
private theorem toOuterMeasure_bind_min_bad {α : Type*} (p q : PMF α) (f : α → ℝ) (T : ℝ) :
    ((p.bind fun a ↦ q.map fun b ↦ if f a ≤ f b then a else b).toOuterMeasure
      { x | T < f x }).toReal =
      (p.toOuterMeasure { a | T < f a }).toReal * (q.toOuterMeasure { b | T < f b }).toReal := by
  have hbind : (p.bind fun a ↦ q.map fun b ↦ if f a ≤ f b then a else b).toOuterMeasure
      { x | T < f x } =
      p.toOuterMeasure { a | T < f a } * q.toOuterMeasure { b | T < f b } := by
    rw [PMF.toOuterMeasure_bind_apply]
    have hpt : ∀ a : α, (q.map fun b ↦ if f a ≤ f b then a else b).toOuterMeasure { x | T < f x } =
        if T < f a then q.toOuterMeasure { b | T < f b } else 0 := by
      intro a
      rw [PMF.toOuterMeasure_map_apply]
      split_ifs with ha
      · congr 1
        ext b
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        split_ifs with hab
        · exact ⟨fun _ ↦ lt_of_lt_of_le ha hab, fun _ ↦ ha⟩
        · rfl
      · have hemp : (fun b ↦ if f a ≤ f b then a else b) ⁻¹' { x | T < f x } = ∅ := by
          ext b
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          split_ifs with hab
          · exact ha
          · push Not at ha hab
            linarith
        simp [hemp]
    simp_rw [hpt]
    have hrew : ∑' a : α, p a * (if T < f a then q.toOuterMeasure { b | T < f b } else 0) =
        (∑' a : α, ({ a | T < f a } : Set α).indicator p a) *
          q.toOuterMeasure { b | T < f b } := by
      rw [← ENNReal.tsum_mul_right]
      congr 1
      funext a
      by_cases ha : T < f a <;> simp [Set.indicator, ha]
    rw [hrew, ← PMF.toOuterMeasure_apply]
  rw [hbind, ENNReal.toReal_mul]

/-- **Boosted `k`-means++ high-probability theorem**: running `r + 1` independent trials of
`k`-means++ yields a center set `B ⊆ X` of size `≤ k` whose cost exceeds
`kmeansPPFactor z k * unconstrainedOpt inst z` with probability at most `(1 / 2) ^ (r + 1)`. -/
theorem boostedKMeansPPProg_prob_bad_le {𝒳 : Type u} [MetricSpace 𝒳] [DecidableEq 𝒳]
    (inst : ClusteringInstance 𝒳) {z : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < inst.k)
    (hF : inst.facilities.Nonempty) (hw : 0 < ∑ x ∈ inst.clients, inst.weight x) (r : ℕ) :
    ((boostedKMeansPPProg inst.clients inst.weight hw z inst.k r).eval.toOuterMeasure
      { p | kmeansPPFactor z inst.k * unconstrainedOpt inst z <
        unconstrainedCostSet inst.clients inst.weight z p.1 }).toReal ≤ (1 / 2 : ℝ) ^ (r + 1) := by
  let costFun : Finset 𝒳 × (𝒳 → ℝ) → ℝ := fun p ↦
    ∑ x ∈ inst.clients, (inst.weight x : ℝ) * p.2 x ^ z
  have hcost_eq : ∀ n : ℕ, ∀ p ∈
      (boostedKMeansPPProg inst.clients inst.weight hw z inst.k n).eval.support,
      costFun p = unconstrainedCostSet inst.clients inst.weight z p.1 := by
    intro n p hp
    have hinv := (boostedKMeansPPProg_support inst.clients inst.weight hw z inst.k hk n hp).2.2.2
    rw [unconstrainedCostSet_eq_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(hinv x hx).2]
  have hset_eq : ∀ n : ℕ,
      ((boostedKMeansPPProg inst.clients inst.weight hw z inst.k n).eval.toOuterMeasure
        { p | kmeansPPFactor z inst.k * unconstrainedOpt inst z <
          unconstrainedCostSet inst.clients inst.weight z p.1 }).toReal =
      ((boostedKMeansPPProg inst.clients inst.weight hw z inst.k n).eval.toOuterMeasure
        { p | kmeansPPFactor z inst.k * unconstrainedOpt inst z < costFun p }).toReal := by
    intro n
    congr 1
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    congr 1
    funext p
    by_cases hp : p ∈ (boostedKMeansPPProg inst.clients inst.weight hw z inst.k n).eval.support
    · simp only [Set.indicator, Set.mem_ofPred_eq, hcost_eq n p hp]
    · rw [PMF.mem_support_iff, not_not] at hp
      simp [Set.indicator, hp]
  rw [hset_eq r]
  induction r with
  | zero =>
    rw [← hset_eq 0, pow_one]
    have hmap : ((kmeansPPProg inst.clients inst.weight hw z inst.k).eval.toOuterMeasure
        { p | kmeansPPFactor z inst.k * unconstrainedOpt inst z <
          unconstrainedCostSet inst.clients inst.weight z p.1 }).toReal =
        ((kmeansPPPMF inst.clients inst.weight hw z inst.k).toOuterMeasure
          { B | kmeansPPFactor z inst.k * unconstrainedOpt inst z <
            unconstrainedCostSet inst.clients inst.weight z B }).toReal := by
      rw [← (kmeansPPProg_eval inst.clients inst.weight hw z inst.k).1,
        PMF.toOuterMeasure_map_apply]
      rfl
    simpa [boostedKMeansPPProg, hmap] using kmeansPPPMF_prob_bad_le_half inst hz hk hF hw
  | succ r ih =>
    simp only [boostedKMeansPPProg, MetricProg.eval_bind, MetricProg.eval_map]
    rw [toOuterMeasure_bind_min_bad _ _ costFun]
    have h0 : ((kmeansPPProg inst.clients inst.weight hw z inst.k).eval.toOuterMeasure
        { p | kmeansPPFactor z inst.k * unconstrainedOpt inst z < costFun p }).toReal ≤ 1 / 2 := by
      change ((boostedKMeansPPProg inst.clients inst.weight hw z inst.k 0).eval.toOuterMeasure
        { p | kmeansPPFactor z inst.k * unconstrainedOpt inst z < costFun p }).toReal ≤ 1 / 2
      rw [← hset_eq 0]
      have hmap : ((kmeansPPProg inst.clients inst.weight hw z inst.k).eval.toOuterMeasure
          { p | kmeansPPFactor z inst.k * unconstrainedOpt inst z <
            unconstrainedCostSet inst.clients inst.weight z p.1 }).toReal =
          ((kmeansPPPMF inst.clients inst.weight hw z inst.k).toOuterMeasure
            { B | kmeansPPFactor z inst.k * unconstrainedOpt inst z <
              unconstrainedCostSet inst.clients inst.weight z B }).toReal := by
        rw [← (kmeansPPProg_eval inst.clients inst.weight hw z inst.k).1,
          PMF.toOuterMeasure_map_apply]
        rfl
      simpa [boostedKMeansPPProg, hmap] using kmeansPPPMF_prob_bad_le_half inst hz hk hF hw
    calc
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (r + 1) :=
        mul_le_mul h0 ih ENNReal.toReal_nonneg (by norm_num)
      _ = (1 / 2 : ℝ) ^ (r + 1 + 1) := by ring

end Papers.arxiv_2305_16890
