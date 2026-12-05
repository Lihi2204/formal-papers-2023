module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragesh Jaiswal, Amit Kumar, "Universal Weak
   Coreset", arXiv:2305.16890, https://arxiv.org/abs/2305.16890. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16890.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map

/-!
# Weighted Finite Sampling, Finite Expectation, and $D^z$-Sampling Helpers

This module provides reusable finite-support `PMF` utilities used across the $k$-means++,
metric center-list, Euclidean center-list, and assignment-preserving coreset constructions:
`weightedPMF`, finite expectations under `PMF.bind`/`PMF.map`, finite Markov inequality,
harmonic numbers, relaxed triangle inequality, Cauchy–Schwarz, and distance-table `MetricProg`
helpers.

## Main definitions

* `Papers.arxiv_2305_16890.weightedPMF`: discrete `PMF` on a `Finset` with nonnegative weights.
* `Papers.arxiv_2305_16890.dzSamplePMFOfTable`, `dzSamplePMF`: one-step $D^z$-sampling `PMF`.
* `Papers.arxiv_2305_16890.harmonicReal`: harmonic number $H_n$.
* `Papers.arxiv_2305_16890.initDistList`: metric-oracle initializer computing distances to a
  first center.

## Main results

* `Papers.arxiv_2305_16890.finset_expect_bind`, `finset_expect_map`, `markov_finset_pmf`:
  finite-support expectation and Markov inequality for `PMF`.
* `Papers.arxiv_2305_16890.sq_sum_le_card_mul_sum_sq`: finite Cauchy–Schwarz inequality.
-/

public section

namespace Papers.arxiv_2305_16890

open scoped BigOperators NNReal ENNReal

universe u

/-- Harmonic number `H_n = ∑_{j=0}^{n-1} 1 / (j + 1)`. -/
noncomputable def harmonicReal (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1)

theorem harmonicReal_zero : harmonicReal 0 = 0 := by
  simp [harmonicReal]

theorem harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + 1 / ((n : ℝ) + 1) := by
  unfold harmonicReal
  rw [Finset.sum_range_succ]

theorem harmonicReal_nonneg (n : ℕ) : 0 ≤ harmonicReal n := by
  unfold harmonicReal
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

theorem harmonicReal_le_nat (n : ℕ) : harmonicReal n ≤ (n : ℝ) := by
  induction n with
  | zero => simp [harmonicReal_zero]
  | succ n ih =>
    rw [harmonicReal_succ, Nat.cast_succ]
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith

/-- Relaxed triangle inequality `(a + b)^z ≤ 2^(z - 1) * (a^z + b^z)` for `z ∈ {1, 2}`. -/
theorem pow_add_le_two_pow {z : ℕ} (hz : z = 1 ∨ z = 2) {a b : ℝ} :
    (a + b) ^ z ≤ (2 : ℝ) ^ (z - 1) * (a ^ z + b ^ z) := by
  rcases hz with rfl | rfl
  · simp
  · norm_num
    nlinarith [sq_nonneg (a - b)]

/-- Finite Cauchy-Schwarz inequality: `(∑ i ∈ U, a i)^2 ≤ U.card * ∑ i ∈ U, (a i)^2`. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (U : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ U, a i) ^ 2 ≤ (U.card : ℝ) * ∑ i ∈ U, a i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ U, ∑ j ∈ U, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ U, ∑ j ∈ U, (a i - a j) ^ 2 =
      2 * ((U.card : ℝ) * ∑ i ∈ U, a i ^ 2 - (∑ i ∈ U, a i) ^ 2) := by
    have h1 : ∀ i ∈ U, ∑ j ∈ U, (a i - a j) ^ 2 =
        (U.card : ℝ) * a i ^ 2 - 2 * a i * (∑ j ∈ U, a j) + ∑ j ∈ U, a j ^ 2 := by
      intro i _
      calc
        ∑ j ∈ U, (a i - a j) ^ 2 = ∑ j ∈ U, (a i ^ 2 - 2 * a i * a j + a j ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ _j ∈ U, a i ^ 2) - (∑ j ∈ U, 2 * a i * a j) + ∑ j ∈ U, a j ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (U.card : ℝ) * a i ^ 2 - 2 * a i * (∑ j ∈ U, a j) + ∑ j ∈ U, a j ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ i ∈ U, 2 * a i * (∑ j ∈ U, a j) = 2 * (∑ i ∈ U, a i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hmid]
    ring
  linarith

/-- Weighted Cauchy-Schwarz for finite nonnegative weights:
`(∑ x ∈ s, w x * f x)^2 ≤ (∑ x ∈ s, w x) * (∑ x ∈ s, w x * f x ^ 2)`. -/
theorem weighted_sq_sum_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x)
    (f : ι → ℝ) :
    (∑ x ∈ s, w x * f x) ^ 2 ≤ (∑ x ∈ s, w x) * ∑ x ∈ s, w x * f x ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, w x * w y * (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y hy ↦
      mul_nonneg (mul_nonneg (hw x hx) (hw y hy)) (sq_nonneg _)
  have hexp : ∑ x ∈ s, ∑ y ∈ s, w x * w y * (f x - f y) ^ 2 =
      2 * ((∑ x ∈ s, w x) * (∑ x ∈ s, w x * f x ^ 2) - (∑ x ∈ s, w x * f x) ^ 2) := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, w x * w y * (f x - f y) ^ 2 =
        (∑ y ∈ s, w y) * (w x * f x ^ 2) - 2 * (w x * f x) * (∑ y ∈ s, w y * f y) +
        w x * (∑ y ∈ s, w y * f y ^ 2) := by
      intro x _
      calc
        ∑ y ∈ s, w x * w y * (f x - f y) ^ 2
            = ∑ y ∈ s, (w y * (w x * f x ^ 2) - 2 * (w x * f x) * (w y * f y) +
                w x * (w y * f y ^ 2)) :=
          Finset.sum_congr rfl fun y _ ↦ by ring
        _ = (∑ y ∈ s, w y * (w x * f x ^ 2)) - (∑ y ∈ s, 2 * (w x * f x) * (w y * f y)) +
              ∑ y ∈ s, w x * (w y * f y ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

/-- Discrete `PMF` supported on a `Finset s` with weights proportional to `w : 𝒳 → ℝ≥0`. -/
noncomputable def weightedPMF {𝒳 : Type*} (s : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (hw : 0 < ∑ x ∈ s, w x) : PMF 𝒳 := by
  classical
  refine ⟨fun x ↦ if x ∈ s then (w x : ℝ≥0∞) / ∑ y ∈ s, (w y : ℝ≥0∞) else 0, ?_⟩
  have hsum_eq : ∑ y ∈ s, (w y : ℝ≥0∞) = ((∑ y ∈ s, w y : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    rfl
  have hne0 : ∑ y ∈ s, (w y : ℝ≥0∞) ≠ 0 := by
    rw [hsum_eq]
    exact ENNReal.coe_ne_zero.mpr hw.ne'
  have hnetop : ∑ y ∈ s, (w y : ℝ≥0∞) ≠ ⊤ := by
    rw [hsum_eq]
    exact ENNReal.coe_ne_top
  have h1 : ∑ x ∈ s, (if x ∈ s then (w x : ℝ≥0∞) / ∑ y ∈ s, (w y : ℝ≥0∞) else 0) = 1 := by
    calc
      ∑ x ∈ s, (if x ∈ s then (w x : ℝ≥0∞) / ∑ y ∈ s, (w y : ℝ≥0∞) else 0)
          = ∑ x ∈ s, (w x : ℝ≥0∞) / ∑ y ∈ s, (w y : ℝ≥0∞) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [hx]
      _ = (∑ x ∈ s, (w x : ℝ≥0∞)) / ∑ y ∈ s, (w y : ℝ≥0∞) := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
      _ = 1 := ENNReal.div_self hne0 hnetop
  rw [← h1]
  exact hasSum_sum_of_ne_finset_zero fun x hx ↦ by simp [hx]

theorem weightedPMF_apply_toReal {𝒳 : Type*} (s : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (hw : 0 < ∑ x ∈ s, w x) (x : 𝒳) :
    ((weightedPMF s w hw) x).toReal =
      by classical exact if x ∈ s then (w x : ℝ) / ∑ y ∈ s, (w y : ℝ) else 0 := by
  classical
  unfold weightedPMF
  change (if x ∈ s then (w x : ℝ≥0∞) / ∑ y ∈ s, (w y : ℝ≥0∞) else 0).toReal = _
  split_ifs with hx
  · have hsum_eq : ∑ y ∈ s, (w y : ℝ≥0∞) = ((∑ y ∈ s, w y : ℝ≥0) : ℝ≥0∞) := by
      push_cast
      rfl
    rw [ENNReal.toReal_div, ENNReal.coe_toReal, hsum_eq, ENNReal.coe_toReal, NNReal.coe_sum]
  · simp

theorem mem_of_mem_support_weightedPMF {𝒳 : Type*} {s : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {hw : 0 < ∑ x ∈ s, w x} {x : 𝒳} (hx : x ∈ (weightedPMF s w hw).support) :
    x ∈ s := by
  classical
  rw [PMF.mem_support_iff] at hx
  by_contra hnot
  apply hx
  unfold weightedPMF
  change (if x ∈ s then (w x : ℝ≥0∞) / ∑ y ∈ s, (w y : ℝ≥0∞) else 0) = 0
  simp [hnot]

/-- Finite sum of probabilities over any `Finset` containing `p.support` equals `1`. -/
theorem finset_sum_pmf_toReal_eq_one {α : Type*} {p : PMF α} {s : Finset α}
    (hs : ∀ a ∈ p.support, a ∈ s) :
    ∑ a ∈ s, (p a).toReal = 1 := by
  have h1 : ∑ a ∈ s, p a = 1 := by
    have hts := p.tsum_coe
    rw [tsum_eq_sum (s := s)] at hts
    · exact hts
    · intro a ha
      by_contra hne
      exact ha (hs a ((PMF.mem_support_iff p a).mpr hne))
  have hfin : ∀ a ∈ s, p a ≠ ⊤ := fun a _ ↦ PMF.apply_ne_top p a
  rw [← ENNReal.toReal_sum hfin, h1, ENNReal.toReal_one]

/-- Finite expectation under `PMF.bind` when supports lie in finite sets `s` and `t`. -/
theorem finset_expect_bind {α β : Type*} {p : PMF α} {K : α → PMF β}
    {s : Finset α} {t : Finset β}
    (hs : ∀ a ∈ p.support, a ∈ s)
    (ht : ∀ a ∈ s, ∀ b ∈ (K a).support, b ∈ t) (g : β → ℝ) :
    ∑ b ∈ t, ((p.bind K) b).toReal * g b =
      ∑ a ∈ s, (p a).toReal * ∑ b ∈ t, (K a b).toReal * g b := by
  have _ := ht
  have hpoint : ∀ b ∈ t, ((p.bind K) b).toReal = ∑ a ∈ s, (p a).toReal * (K a b).toReal := by
    intro b _
    rw [PMF.bind_apply, tsum_eq_sum (s := s)]
    · rw [ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p a)
        (PMF.apply_ne_top (K a) b)]
      refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
    · intro a ha
      have hpa : p a = 0 := by
        by_contra hne
        exact ha (hs a ((PMF.mem_support_iff p a).mpr hne))
      simp [hpa]
  calc
    ∑ b ∈ t, ((p.bind K) b).toReal * g b
        = ∑ b ∈ t, (∑ a ∈ s, (p a).toReal * (K a b).toReal) * g b :=
      Finset.sum_congr rfl fun b hb ↦ by rw [hpoint b hb]
    _ = ∑ b ∈ t, ∑ a ∈ s, (p a).toReal * ((K a b).toReal * g b) :=
      Finset.sum_congr rfl fun b _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ a ∈ s, ∑ b ∈ t, (p a).toReal * ((K a b).toReal * g b) := Finset.sum_comm
    _ = ∑ a ∈ s, (p a).toReal * ∑ b ∈ t, (K a b).toReal * g b :=
      Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum ..).symm

/-- Finite expectation under `PMF.map` when the support lies in `s`. -/
theorem finset_expect_map {α β : Type*} {p : PMF α} {s : Finset α} {t : Finset β}
    {f : α → β} (hs : ∀ a ∈ p.support, a ∈ s) (hft : ∀ a ∈ s, f a ∈ t) (g : β → ℝ) :
    ∑ b ∈ t, ((p.map f) b).toReal * g b = ∑ a ∈ s, (p a).toReal * g (f a) := by
  have hmap : p.map f = p.bind (fun a ↦ PMF.pure (f a)) := rfl
  rw [hmap, finset_expect_bind hs]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    congr 1
    classical
    calc
      ∑ b ∈ t, (PMF.pure (f a) b).toReal * g b
          = ∑ b ∈ t, if b = f a then g b else 0 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [PMF.pure_apply]
        split_ifs <;> simp
      _ = g (f a) := by simp [hft a ha]
  · intro a ha b hb
    rw [PMF.mem_support_pure_iff] at hb
    exact hb ▸ hft a ha

/-- Outer-measure probability of a set equals the finite sum of point masses over its filter. -/
theorem toOuterMeasure_toReal_eq_sum_filter {α : Type*} {p : PMF α} {s : Finset α}
    (hs : ∀ a ∈ p.support, a ∈ s) (E : Set α) :
    (p.toOuterMeasure E).toReal =
      by classical exact ∑ a ∈ s.filter (· ∈ E), (p a).toReal := by
  classical
  rw [PMF.toOuterMeasure_apply]
  have hts : ∑' a : α, E.indicator p a = ∑ a ∈ s, E.indicator p a := by
    apply tsum_eq_sum
    intro a ha
    have hpa : p a = 0 := by
      by_contra hne
      exact ha (hs a ((PMF.mem_support_iff p a).mpr hne))
    by_cases hE : a ∈ E <;> simp [Set.indicator, hE, hpa]
  rw [hts, ENNReal.toReal_sum]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hE : a ∈ E <;> simp [Set.indicator, hE]
  · intro a _
    by_cases hE : a ∈ E
    · simp [Set.indicator, hE, PMF.apply_ne_top p a]
    · simp [Set.indicator, hE]

/-- Finite Markov inequality for a `PMF` supported in a `Finset s`. -/
theorem markov_finset_pmf {α : Type*} {p : PMF α} {s : Finset α}
    (hs : ∀ a ∈ p.support, a ∈ s) {f : α → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a)
    {t : ℝ} (ht : 0 < t) :
    (p.toOuterMeasure { a | t ≤ f a }).toReal ≤ (∑ a ∈ s, (p a).toReal * f a) / t := by
  classical
  rw [toOuterMeasure_toReal_eq_sum_filter hs, le_div_iff₀ ht, Finset.sum_mul]
  calc
    ∑ a ∈ s.filter (fun a ↦ t ≤ f a), (p a).toReal * t
        ≤ ∑ a ∈ s.filter (fun a ↦ t ≤ f a), (p a).toReal * f a := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp ha).2 ENNReal.toReal_nonneg
    _ ≤ ∑ a ∈ s, (p a).toReal * f a := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro a ha _
      exact mul_nonneg ENNReal.toReal_nonneg (hf a ha)

/-- Finite expectation of `g` under `weightedPMF s w hw`. -/
theorem weightedPMF_expect {𝒳 : Type*} (s : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (hw : 0 < ∑ x ∈ s, w x) (g : 𝒳 → ℝ) :
    ∑ x ∈ s, ((weightedPMF s w hw) x).toReal * g x =
      (∑ x ∈ s, (w x : ℝ) * g x) / ∑ y ∈ s, (w y : ℝ) := by
  classical
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [weightedPMF_apply_toReal s w hw x]
  simp only [hx, ↓reduceIte]
  ring

/-- `D^z`-sampling `PMF` on `X` given a distance-power table `d : 𝒳 → ℝ` (falling back to
`weightedPMF X w hw` when the total `D^z` cost is zero). -/
noncomputable def dzSamplePMFOfTable {𝒳 : Type*} (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (hw : 0 < ∑ x ∈ X, w x) (d : 𝒳 → ℝ) : PMF 𝒳 :=
  let wd : 𝒳 → ℝ≥0 := fun x ↦ w x * Real.toNNReal (d x)
  if hwd : 0 < ∑ x ∈ X, wd x then
    weightedPMF X wd hwd
  else
    weightedPMF X w hw

theorem mem_of_mem_support_dzSamplePMFOfTable {𝒳 : Type*} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {hw : 0 < ∑ x ∈ X, w x} {d : 𝒳 → ℝ} {x : 𝒳}
    (hx : x ∈ (dzSamplePMFOfTable X w hw d).support) :
    x ∈ X := by
  unfold dzSamplePMFOfTable at hx
  dsimp only at hx
  split_ifs at hx with hwd
  · exact mem_of_mem_support_weightedPMF hx
  · exact mem_of_mem_support_weightedPMF hx

/-- Canonical `D^z`-sampling distribution relative to a finite center set `B`. -/
noncomputable def dzSamplePMF {𝒳 : Type*} [MetricSpace 𝒳] (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (hw : 0 < ∑ x ∈ X, w x) (z : ℕ) (B : Finset 𝒳) : PMF 𝒳 :=
  dzSamplePMFOfTable X w hw fun x ↦ pointDistPow z x B

theorem mem_of_mem_support_dzSamplePMF {𝒳 : Type*} [MetricSpace 𝒳] {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {hw : 0 < ∑ x ∈ X, w x} {z : ℕ} {B : Finset 𝒳} {x : 𝒳}
    (hx : x ∈ (dzSamplePMF X w hw z B).support) :
    x ∈ X :=
  mem_of_mem_support_dzSamplePMFOfTable hx

theorem dzSamplePMFOfTable_eq_dzSamplePMF {𝒳 : Type*} [MetricSpace 𝒳] {X : Finset 𝒳}
    {w : 𝒳 → ℝ≥0} {hw : 0 < ∑ x ∈ X, w x} {z : ℕ} {B : Finset 𝒳} {cur : 𝒳 → ℝ}
    (hcur : ∀ x ∈ X, cur x ^ z = pointDistPow z x B) :
    dzSamplePMFOfTable X w hw (fun x ↦ cur x ^ z) = dzSamplePMF X w hw z B := by
  classical
  unfold dzSamplePMF dzSamplePMFOfTable
  dsimp only
  have hsum : (∑ x ∈ X, w x * Real.toNNReal (cur x ^ z)) =
      ∑ x ∈ X, w x * Real.toNNReal (pointDistPow z x B) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [hcur x hx]
  have hcongr : ∀ x ∈ X, w x * Real.toNNReal (cur x ^ z) =
      w x * Real.toNNReal (pointDistPow z x B) := fun x hx ↦ by rw [hcur x hx]
  by_cases h1 : 0 < ∑ x ∈ X, w x * Real.toNNReal (cur x ^ z)
  · have h2 : 0 < ∑ x ∈ X, w x * Real.toNNReal (pointDistPow z x B) := hsum ▸ h1
    simp only [h1, h2, ↓reduceDIte]
    ext x
    unfold weightedPMF
    change (if x ∈ X then _ else 0) = (if x ∈ X then _ else 0)
    split_ifs with hx
    · congr 1
      · exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (hcongr x hx)
      · exact Finset.sum_congr rfl fun y hy ↦ congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (hcongr y hy)
    · rfl
  · have h2 : ¬ 0 < ∑ x ∈ X, w x * Real.toNNReal (pointDistPow z x B) := fun h ↦ h1 (hsum.symm ▸ h)
    simp only [h1, h2, ↓reduceDIte]

/-- Auxiliary lemma: `∑ x ∈ X, (w x * Real.toNNReal (pointDistPow z x B) : ℝ) = Φ_z(X, w, B)`. -/
theorem sum_dzWeight_eq_unconstrainedCostSet {𝒳 : Type*} [MetricSpace 𝒳] (X : Finset 𝒳)
    (w : 𝒳 → ℝ≥0) (z : ℕ) (B : Finset 𝒳) :
    (∑ x ∈ X, ((w x * Real.toNNReal (pointDistPow z x B) : ℝ≥0) : ℝ)) =
      unconstrainedCostSet X w z B := by
  rw [unconstrainedCostSet_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (pointDistPow_nonneg z x B)]

theorem dzSamplePMF_apply_toReal {𝒳 : Type*} [MetricSpace 𝒳] {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {hw : 0 < ∑ x ∈ X, w x} {z : ℕ} {B : Finset 𝒳}
    (hcost : 0 < unconstrainedCostSet X w z B) {x : 𝒳} (hx : x ∈ X) :
    ((dzSamplePMF X w hw z B) x).toReal =
      (w x : ℝ) * pointDistPow z x B / unconstrainedCostSet X w z B := by
  have hdz_pos : 0 < ∑ y ∈ X, w y * Real.toNNReal (pointDistPow z y B) := by
    rw [← NNReal.coe_pos, NNReal.coe_sum, sum_dzWeight_eq_unconstrainedCostSet]
    exact hcost
  unfold dzSamplePMF dzSamplePMFOfTable
  dsimp only
  simp only [hdz_pos, ↓reduceDIte]
  rw [weightedPMF_apply_toReal]
  simp only [hx, ↓reduceIte, NNReal.coe_mul, Real.coe_toNNReal _ (pointDistPow_nonneg z x B)]
  congr 1
  rw [← sum_dzWeight_eq_unconstrainedCostSet]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [NNReal.coe_mul]

/-- Query initial distances from every `x ∈ L` to the first center `b₀` (`cost = L.length`). -/
noncomputable def initDistList {𝒳 : Type u} (b₀ : 𝒳) : List 𝒳 → MetricProg 𝒳 (𝒳 → ℝ)
  | [] => .ret fun _ ↦ 0
  | x :: xs =>
      .queryDist x b₀ fun d ↦
        (initDistList b₀ xs).map fun nxt y ↦ by classical exact if y = x then d else nxt y

theorem initDistList_cost {𝒳 : Type u} [MetricSpace 𝒳] (b₀ : 𝒳) (L : List 𝒳) :
    (initDistList b₀ L).cost = L.length := by
  induction L with
  | nil => simp [initDistList]
  | cons x xs ih =>
    simp only [initDistList, MetricProg.cost_queryDist, MetricProg.cost_map_eq, ih,
      List.length_cons]
    omega

theorem initDistList_eval {𝒳 : Type u} [MetricSpace 𝒳] (b₀ : 𝒳) (L : List 𝒳) :
    ∃ cur : 𝒳 → ℝ, (initDistList b₀ L).eval = PMF.pure cur ∧
      ∀ x ∈ L, cur x = dist x b₀ := by
  classical
  induction L with
  | nil => exact ⟨fun _ ↦ 0, by simp [initDistList], fun _ h ↦ nomatch h⟩
  | cons x xs ih =>
    obtain ⟨nxt, heval, hnxt⟩ := ih
    refine ⟨fun y ↦ if y = x then dist x b₀ else nxt y, ?_, ?_⟩
    · simp only [initDistList, MetricProg.eval_queryDist, MetricProg.eval_map, heval, PMF.pure_map]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · simp
      · by_cases hyx : y = x
        · subst hyx; simp
        · simp [hyx, hnxt y hy']

end Papers.arxiv_2305_16890
