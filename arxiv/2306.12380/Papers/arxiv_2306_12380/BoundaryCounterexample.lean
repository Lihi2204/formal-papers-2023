module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir M. Perlaza, Iñaki Esnaola, Gaetan
   Bisson, H. Vincent Poor, "On the Validation of Gibbs Algorithms: Training Datasets, Test
   Datasets and their Aggregation", arXiv:2306.12380 (v1), https://arxiv.org/abs/2306.12380v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12380.Sensitivity
import Mathlib.Analysis.PSeries

/-!
# Sharpness Counterexamples for Boundary Risk and Infinite Relative Entropy

This module establishes the sharpness of two finiteness hypotheses in Lemma 3, Definition 3, and
Theorem 1 of
*On the Validation of Gibbs Algorithms: Training Datasets, Test Datasets and their Aggregation*
(`arXiv:2306.12380v1`):

1. **Infinite $\sigma$-finite prior at the right boundary of $\mathcal{K}_{Q, z}$**
   (`exists_sigmaFinite_boundary_infinite_risk_gibbs`): on $\mathcal{M} = \mathcal{X} =
   \mathcal{Y} = \mathbb{R}$ with Borel counting measure $Q = \sum_{n \ge 2} \delta_n$, prediction
   map $f(\theta, x) = \theta + x$, non-singleton dataset $z = [(0, 0), (1, 1)]$, and nonnegative
   shift-invariant Borel-measurable loss $\ell$ vanishing on the diagonal with dyadic-block values
   $\ell(y_1, y_2) = \log(k^2 2^k)$ when $y_1 - y_2 \in [2^k, 2^{k+1})$ ($k \ge 1$), we have
   $Q(\{\mathsf{L}_z = +\infty\}) = 0$ and $\lambda = 1 \in \mathcal{K}_{Q, z}$ (with finite
   $K_{Q, z}(-1)$), yet $\mathsf{R}_z(P^{(Q, 1)}_{\Theta \mid Z = z}) = +\infty$,
   $D(P^{(Q, 1)}_{\Theta \mid Z = z} \Vert Q) = -\infty$, and
   $\mathsf{S}_{Q, 1}(z, \delta_2) = -\infty \notin (-\infty, +\infty]$.
2. **Mutually absolutely continuous probability measures with infinite relative entropy**
   (`exists_prob_infinite_kl_sensitivity_indeterminate`): on $\mathcal{M} = \mathcal{X} =
   \mathcal{Y} = \mathbb{R}$ with prediction map $f(\theta, x) = \theta + x$, non-singleton dataset
   $z = [(0, 0), (1, 1)]$, bounded $0$-$1$ loss $\ell(y_1, y_2) = \mathbf{1}_{y_1 \ne y_2}$, and
   mutually absolutely continuous probability measures $Q, P$ supported on $\mathbb{N}$ with
   weights proportional to $4^{-n^2}$ and $(n + 1)^{-2}$ respectively, both expected risks
   $\mathsf{R}_z(P^{(Q, 1)}_{\Theta \mid Z = z})$ and $\mathsf{R}_z(P)$ are finite and
   $0 < \mathsf{S}_{Q, 1}(z, P) < +\infty$, yet $D(P \Vert Q) = +\infty$ and
   $D(P \Vert P^{(Q, 1)}_{\Theta \mid Z = z}) = +\infty$, rendering the right-hand side of
   Theorem 1 indeterminate ($\infty - \infty$) and strictly unequal to $\mathsf{S}_{Q, 1}(z, P)$.

## Main declarations

- `Papers.arxiv_2306_12380.exists_sigmaFinite_boundary_infinite_risk_gibbs`: concrete Borel
  counting-measure counterexample at $\lambda = \sup \mathcal{K}_{Q, z}$.
- `Papers.arxiv_2306_12380.exists_prob_infinite_kl_sensitivity_indeterminate`: mutually
  absolutely continuous probability-measure counterexample with bounded $0$-$1$ loss showing the
  sharpness of $D(P \Vert Q) \ne +\infty$ in `sensitivity_eq_mul_boltzmannEntropy`.

## Source correspondence

- `CameraReady-ISIT2023.tex` (`arXiv:2306.12380v1`):
  - Companion sharpness witnesses for Lemma , Definition
    , and Theorem .

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Real InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_12380

section BoundaryCounterexample

/-- Dyadic-block weight $w(n) = (\lfloor \log_2 n \rfloor)^2 \cdot 2^{\lfloor \log_2 n \rfloor}$
on natural numbers, yielding $\sum_{n \ge 2} w(n)^{-1} = \sum_{k \ge 1} k^{-2} < \infty$ while
$\sum_{n \ge 2} w(n)^{-1} \log w(n) \ge (\log 2) \sum_{k \ge 1} k^{-1} = +\infty$. -/
private noncomputable def dyadicWeight (n : ℕ) : ℝ :=
  ((Nat.log 2 n : ℝ) ^ 2) * (2 : ℝ) ^ (Nat.log 2 n)

private lemma dyadicWeight_pos {n : ℕ} (hn : 2 ≤ n) : 0 < dyadicWeight n := by
  have hk : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
  unfold dyadicWeight
  positivity

private lemma one_le_dyadicWeight {n : ℕ} (hn : 2 ≤ n) : 1 ≤ dyadicWeight n := by
  have hk : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
  have hk' : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hk
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n) := one_le_pow₀ (by norm_num)
  unfold dyadicWeight
  nlinarith

/-- Concrete nonnegative shift-invariant Borel-measurable loss on $\mathbb{R}$ vanishing on the
diagonal, equal to $\log w(n)$ whenever $y_1 - y_2 \in [n, n + 1)$ for integers $n \ge 2$. -/
private noncomputable def dyadicBoundaryLoss (y₁ y₂ : ℝ) : ℝ≥0∞ :=
  if y₁ = y₂ then 0 else ENNReal.ofReal (Real.log (dyadicWeight (Int.toNat ⌊y₁ - y₂⌋)))

private lemma dyadicBoundaryLoss_add_one (θ : ℝ) :
    dyadicBoundaryLoss (θ + 1) 1 = dyadicBoundaryLoss θ 0 := by
  simp [dyadicBoundaryLoss]

private lemma measurable_dyadicBoundaryLoss_zero :
    Measurable fun θ : ℝ ↦ dyadicBoundaryLoss θ 0 := by
  simp_rw [dyadicBoundaryLoss, sub_zero]
  have hfloor : Measurable (Int.floor : ℝ → ℤ) := by
    refine measurable_to_countable' fun m ↦ ?_
    have hpre : (Int.floor : ℝ → ℤ) ⁻¹' {m} = Set.Ico (m : ℝ) ((m + 1 : ℤ) : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, Int.floor_eq_iff,
        Int.cast_add, Int.cast_one]
    rw [hpre]
    exact measurableSet_Ico
  have h1 : Measurable fun θ : ℝ ↦ (Int.toNat ⌊θ⌋ : ℕ) :=
    (measurable_from_top (f := Int.toNat)).comp hfloor
  have h2 : Measurable fun θ : ℝ ↦ ENNReal.ofReal (Real.log (dyadicWeight (Int.toNat ⌊θ⌋))) :=
    (measurable_from_top (f := fun n ↦ ENNReal.ofReal (Real.log (dyadicWeight n)))).comp h1
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const h2

/-- Counting measure supported on $\{2, 3, 4, \dots\} \subset \mathbb{R}$, a $\sigma$-finite Borel
prior on $\mathcal{M} = \mathbb{R}$. -/
private noncomputable def natTailCountingPrior : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ Measure.dirac ((n + 2 : ℕ) : ℝ)

private lemma sigmaFinite_natTailCountingPrior : SigmaFinite natTailCountingPrior := by
  refine ⟨⟨⟨fun k : ℕ ↦ Set.Iic (k : ℝ), fun _ ↦ Set.mem_univ _, fun k ↦ ?_, ?_⟩⟩⟩
  · unfold natTailCountingPrior
    rw [Measure.sum_apply _ measurableSet_Iic]
    refine lt_of_le_of_lt
      (tsum_le_tsum (g := fun n : ℕ ↦ if n ≤ k then (1 : ℝ≥0∞) else 0) (fun n ↦ ?_)) ?_
    · rw [Measure.dirac_apply' _ measurableSet_Iic]
      dsimp only
      by_cases hn : n ≤ k
      · rw [ite_eq_left hn]
        exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
      · rw [ite_eq_right hn]
        have hnot : ¬ ((n + 2 : ℕ) : ℝ) ≤ (k : ℝ) :=
          not_le.2 (Nat.cast_lt.2 (by omega : k < n + 2))
        rw [Set.indicator_of_notMem hnot]
    · rw [tsum_eq_sum (s := Finset.range (k + 1))]
      · simp
      · intro n hn
        simp only [Finset.mem_range, not_lt] at hn
        exact ite_eq_right (by omega)
  · exact Set.iUnion_eq_univ_iff.2 fun x ↦ ⟨Nat.ceil (max x 0),
      (le_max_left x 0).trans (Nat.le_ceil _)⟩

private lemma neZero_natTailCountingPrior : NeZero natTailCountingPrior := by
  refine ⟨fun h ↦ ?_⟩
  have h1 : natTailCountingPrior Set.univ = 0 := by simp [h]
  rw [natTailCountingPrior, Measure.sum_apply _ MeasurableSet.univ] at h1
  have hle : Measure.dirac ((0 + 2 : ℕ) : ℝ) Set.univ ≤
      ∑' n : ℕ, Measure.dirac ((n + 2 : ℕ) : ℝ) Set.univ :=
    le_tsum (f := fun n : ℕ ↦ Measure.dirac ((n + 2 : ℕ) : ℝ) Set.univ) 0
  rw [h1, Measure.dirac_apply' _ MeasurableSet.univ] at hle
  simp at hle

private lemma dyadic_inv_block_sum {k : ℕ} (hk : 1 ≤ k) :
    (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (dyadicWeight n)⁻¹) = ((k : ℝ) ^ 2)⁻¹ := by
  have hcard : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
    rw [Nat.card_Ico, pow_succ]
    omega
  have hconst : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      (dyadicWeight n)⁻¹ = (((k : ℝ) ^ 2) * (2 : ℝ) ^ k)⁻¹ := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hlog : Nat.log 2 n = k := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) hn.2)
      · exact Nat.le_log_of_pow_le (by norm_num) hn.1
    simp [dyadicWeight, hlog]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2]

private lemma summable_dyadicWeight_inv : Summable fun n : ℕ ↦ (dyadicWeight (n + 2))⁻¹ := by
  refine summable_of_sum_range_le (c := ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹)
    (fun n ↦ inv_nonneg.2 (dyadicWeight_pos (by omega)).le) (fun N ↦ ?_)
  have hsub : Finset.image (fun n ↦ n + 2) (Finset.range N) ⊆
      (Finset.Ico 1 (N + 3)).biUnion (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
    intro m hm
    rcases Finset.mem_image.1 hm with ⟨n, hn, rfl⟩
    rw [Finset.mem_range] at hn
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 (n + 2), Finset.mem_Ico.2 ⟨?_, ?_⟩, Finset.mem_Ico.2 ⟨?_, ?_⟩⟩
    · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    · exact lt_of_le_of_lt (Nat.log_le_self 2 (n + 2)) (by omega)
    · exact Nat.pow_log_le_self 2 (by omega)
    · exact Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 1 (N + 3)) : Set ℕ)
      (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_Ico] at hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have hle : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  calc ∑ n ∈ Finset.range N, (dyadicWeight (n + 2))⁻¹
      = ∑ m ∈ Finset.image (fun n ↦ n + 2) (Finset.range N), (dyadicWeight m)⁻¹ := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    _ ≤ ∑ m ∈ (Finset.Ico 1 (N + 3)).biUnion (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))),
          (dyadicWeight m)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ by
          rcases Finset.mem_biUnion.1 hm with ⟨k, hk, hmk⟩
          rw [Finset.mem_Ico] at hk hmk
          have hm2 : 2 ≤ m := le_trans (by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.1) hmk.1
          exact inv_nonneg.2 (dyadicWeight_pos hm2).le
    _ = ∑ k ∈ Finset.Ico 1 (N + 3),
          ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (dyadicWeight m)⁻¹ :=
        Finset.sum_biUnion hdisj
    _ = ∑ k ∈ Finset.Ico 1 (N + 3), ((k : ℝ) ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun k hk ↦ dyadic_inv_block_sum (Finset.mem_Ico.1 hk).1
    _ ≤ ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹ := by
        have hs2 : Summable fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹ := by
          simp
        exact hs2.sum_le_tsum _ fun k _ ↦ by positivity

private lemma not_summable_dyadicWeight_inv_mul_log :
    ¬ Summable fun n : ℕ ↦ (dyadicWeight (n + 2))⁻¹ * Real.log (dyadicWeight (n + 2)) := by
  intro hsum
  have hharm : Summable fun k : ℕ ↦ Real.log 2 * ((k : ℝ)⁻¹) := by
    refine summable_of_sum_range_le (c := ∑' n : ℕ,
      (dyadicWeight (n + 2))⁻¹ * Real.log (dyadicWeight (n + 2)))
      (fun k ↦ mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity)) (fun K ↦ ?_)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 1 (K + 1)) : Set ℕ)
        (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxa hxb
      rw [Finset.mem_Ico] at hxa hxb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hle : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have hle : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hgt
        omega
    have hshift : ∀ k ∈ Finset.Ico 1 (K + 1),
        Real.log 2 * ((k : ℝ)⁻¹) ≤
          ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            (dyadicWeight m)⁻¹ * Real.log (dyadicWeight m) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hcard : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
        rw [Nat.card_Ico, pow_succ]
        omega
      have hterm : ∀ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          Real.log 2 * ((k : ℝ) * (2 : ℝ) ^ k)⁻¹ ≤
            (dyadicWeight m)⁻¹ * Real.log (dyadicWeight m) := by
        intro m hm
        rw [Finset.mem_Ico] at hm
        have hlog : Nat.log 2 m = k := by
          apply le_antisymm
          · exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) hm.2)
          · exact Nat.le_log_of_pow_le (by norm_num) hm.1
        have hw : dyadicWeight m = ((k : ℝ) ^ 2) * (2 : ℝ) ^ k := by
          simp [dyadicWeight, hlog]
        rw [hw]
        have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log (((k : ℝ) ^ 2) * (2 : ℝ) ^ k) := by
          rw [← Real.log_pow]
          refine Real.log_le_log (by positivity) ?_
          have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            nlinarith
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
        have hpos : 0 < ((k : ℝ) ^ 2) * (2 : ℝ) ^ k := by positivity
        calc Real.log 2 * ((k : ℝ) * (2 : ℝ) ^ k)⁻¹
            = (((k : ℝ) ^ 2) * (2 : ℝ) ^ k)⁻¹ * ((k : ℝ) * Real.log 2) := by
              have h20 : (2 : ℝ) ^ k ≠ 0 := by positivity
              field_simp [hk_pos.ne', h20]
          _ ≤ (((k : ℝ) ^ 2) * (2 : ℝ) ^ k)⁻¹ * Real.log (((k : ℝ) ^ 2) * (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.2 hpos.le)
      calc Real.log 2 * ((k : ℝ)⁻¹)
          = ∑ _m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
              Real.log 2 * ((k : ℝ) * (2 : ℝ) ^ k)⁻¹ := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            have h20 : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [hk_pos.ne', h20]
        _ ≤ ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
              (dyadicWeight m)⁻¹ * Real.log (dyadicWeight m) :=
            Finset.sum_le_sum hterm
    have hrange_le : ∑ k ∈ Finset.range K, Real.log 2 * ((k : ℝ)⁻¹) ≤
        ∑ k ∈ Finset.Ico 1 (K + 1), Real.log 2 * ((k : ℝ)⁻¹) := by
      rcases K with _ | K
      · simp
      · rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < K + 1)]
        simp only [Nat.cast_zero, inv_zero, mul_zero, zero_add]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right (by omega))
          (fun k _ _ ↦ mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
    let U := (Finset.Ico 1 (K + 1)).biUnion (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    have hU_ge2 : ∀ m ∈ U, 2 ≤ m := by
      intro m hm
      rcases Finset.mem_biUnion.1 hm with ⟨k, hk, hmk⟩
      rw [Finset.mem_Ico] at hk hmk
      exact le_trans (by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.1) hmk.1
    calc ∑ k ∈ Finset.range K, Real.log 2 * ((k : ℝ)⁻¹)
        ≤ ∑ k ∈ Finset.Ico 1 (K + 1), Real.log 2 * ((k : ℝ)⁻¹) := hrange_le
      _ ≤ ∑ k ∈ Finset.Ico 1 (K + 1),
            ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
              (dyadicWeight m)⁻¹ * Real.log (dyadicWeight m) :=
          Finset.sum_le_sum hshift
      _ = ∑ m ∈ U, (dyadicWeight m)⁻¹ * Real.log (dyadicWeight m) :=
          (Finset.sum_biUnion hdisj).symm
      _ = ∑ n ∈ U.image (fun m ↦ m - 2),
            (dyadicWeight (n + 2))⁻¹ * Real.log (dyadicWeight (n + 2)) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun m hm ↦ ?_
            have := hU_ge2 m hm
            have hm2 : m - 2 + 2 = m := by omega
            rw [hm2]
          · intro a ha b hb hab
            dsimp only at hab
            have := hU_ge2 a ha
            have := hU_ge2 b hb
            omega
      _ ≤ ∑' n : ℕ, (dyadicWeight (n + 2))⁻¹ * Real.log (dyadicWeight (n + 2)) :=
          hsum.sum_le_tsum _ fun n _ ↦
            mul_nonneg (inv_nonneg.2 (dyadicWeight_pos (by omega)).le)
              (Real.log_nonneg (one_le_dyadicWeight (by omega)))
  have hnot : ¬ Summable fun k : ℕ ↦ ((k : ℝ)⁻¹) := by
    simpa [one_div] using Real.not_summable_one_div_natCast
  have hdiv0 : Summable fun k : ℕ ↦ ((k : ℝ)⁻¹) := by
    have := hharm.mul_left (Real.log 2)⁻¹
    refine this.congr fun k ↦ ?_
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]
  exact hnot hdiv0

/-- **Boundary sharpness counterexample for Lemma 3, Definition 3, and Theorem 1**: on the real
model
and data spaces $\mathcal{M} = \mathcal{X} = \mathcal{Y} = \mathbb{R}$ with Borel $\sigma$-finite
counting prior $Q = \sum_{n \ge 2} \delta_n$, prediction map $f(\theta, x) = \theta + x$,
nonnegative shift-invariant measurable loss $\ell$ with $\ell(y, y) = 0$ and
$Q(\{\mathsf{L}_z = +\infty\}) = 0$, non-singleton dataset $z = [(0, 0), (1, 1)]$ ($n = 2$), and
$\lambda = 1$:
- $\lambda = 1 \in \mathcal{K}_{Q, z}$ (so $K_{Q, z}(-1)$ is finite and $P^{(Q, 1)}_{\Theta \mid
  Z = z}$ is a well-defined probability measure),
- yet $\mathsf{R}_z(P^{(Q, 1)}_{\Theta \mid Z = z}) = +\infty$ and
  $D(P^{(Q, 1)}_{\Theta \mid Z = z} \Vert Q) = -\infty$,
- so $\mathsf{R}_z(P^{(Q, 1)}_{\Theta \mid Z = z}) + 1 \cdot D(P^{(Q, 1)}_{\Theta \mid Z = z}
  \Vert Q)$ is indeterminate rather than equal to $-K_{Q, z}(-1)$, and
  $\mathsf{S}_{Q, 1}(z, \delta_2) = -\infty \notin (-\infty, +\infty]$. -/
theorem exists_sigmaFinite_boundary_infinite_risk_gibbs :
    ∃ (f : ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ≥0∞) (Q : Measure ℝ) (z : List (ℝ × ℝ)),
      SigmaFinite Q ∧ NeZero Q ∧ 2 ≤ z.length ∧ (∀ y, ℓ y y = 0) ∧
      Measurable (empiricalRisk f ℓ z) ∧
      Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0 ∧
      (1 : ℝ) ∈ admissibleRegSet f ℓ Q z ∧
      logPartitionFun f ℓ Q z (-(1 / 1)) ≠ ⊤ ∧
      logPartitionFun f ℓ Q z (-(1 / 1)) ≠ ⊥ ∧
      expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z 1) = ⊤ ∧
      TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z 1) = ⊥ ∧
      sensitivity f ℓ Q 1 z (Measure.dirac (2 : ℝ)) = ⊥ := by
  let f : ℝ → ℝ → ℝ := fun θ x ↦ θ + x
  let z : List (ℝ × ℝ) := [(0, 0), (1, 1)]
  have hL_eq : ∀ θ : ℝ, empiricalRisk f dyadicBoundaryLoss z θ = dyadicBoundaryLoss θ 0 := by
    intro θ
    rw [empiricalRisk_def]
    simp only [z, f, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      dyadicBoundaryLoss_add_one]
    rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hmeas : Measurable (empiricalRisk f dyadicBoundaryLoss z) := by
    have : empiricalRisk f dyadicBoundaryLoss z = fun θ ↦ dyadicBoundaryLoss θ 0 := funext hL_eq
    rw [this]
    exact measurable_dyadicBoundaryLoss_zero
  have hQfin : natTailCountingPrior {θ | empiricalRisk f dyadicBoundaryLoss z θ = ⊤} = 0 := by
    have hempty : {θ : ℝ | empiricalRisk f dyadicBoundaryLoss z θ = ⊤} = ∅ := by
      ext θ
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, hL_eq, dyadicBoundaryLoss]
      split_ifs <;> simp
    rw [hempty, measure_empty]
  have hL_nat : ∀ n : ℕ, empiricalRisk f dyadicBoundaryLoss z ((n + 2 : ℕ) : ℝ) =
      ENNReal.ofReal (Real.log (dyadicWeight (n + 2))) := by
    intro n
    rw [hL_eq, dyadicBoundaryLoss]
    have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [ite_eq_right hne, sub_zero, Int.floor_natCast, Int.toNat_natCast]
  have hLR_nat : ∀ n : ℕ, empiricalRiskReal f dyadicBoundaryLoss z ((n + 2 : ℕ) : ℝ) =
      Real.log (dyadicWeight (n + 2)) := by
    intro n
    rw [empiricalRiskReal_def, hL_nat,
      ENNReal.toReal_ofReal (Real.log_nonneg (one_le_dyadicWeight (by omega)))]
  have hexp_nat : ∀ n : ℕ, expRisk f dyadicBoundaryLoss z (-(1 / 1)) ((n + 2 : ℕ) : ℝ) =
      ENNReal.ofReal ((dyadicWeight (n + 2))⁻¹) := by
    intro n
    rw [expRisk_eq_ofReal_exp_of_ne_top (by rw [hL_nat]; exact ENNReal.ofReal_ne_top),
      hLR_nat, div_one, neg_one_mul, Real.exp_neg, Real.exp_log (dyadicWeight_pos (by omega))]
  have hZ_lt_top : (∫⁻ θ, expRisk f dyadicBoundaryLoss z (-(1 / 1)) θ ∂natTailCountingPrior) <
      ⊤ := by
    rw [natTailCountingPrior, lintegral_sum_measure]
    simp_rw [lintegral_dirac, hexp_nat]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ inv_nonneg.2 (dyadicWeight_pos (by omega)).le)
      summable_dyadicWeight_inv]
    exact ENNReal.ofReal_lt_top
  have hadm : (1 : ℝ) ∈ admissibleRegSet f dyadicBoundaryLoss natTailCountingPrior z :=
    ⟨zero_lt_one, logPartitionFun_lt_top_iff.2 hZ_lt_top⟩
  have : SigmaFinite natTailCountingPrior := sigmaFinite_natTailCountingPrior
  have : NeZero natTailCountingPrior := neZero_natTailCountingPrior
  have hKeq : logPartitionFun f dyadicBoundaryLoss natTailCountingPrior z (-(1 / 1)) =
      (MeasureTheory.logPartition natTailCountingPrior (1 / 1)
        (empiricalRiskReal f dyadicBoundaryLoss z) : EReal) :=
    logPartitionFun_eq_logPartition hQfin hmeas.aemeasurable hadm
  have hR_top : expectedEmpiricalRisk f dyadicBoundaryLoss z
      (gibbsMeasure f dyadicBoundaryLoss natTailCountingPrior z 1) = ⊤ := by
    rw [expectedEmpiricalRisk_def, gibbsMeasure_def, lintegral_withDensity_eq_lintegral_mul₀]
    · rw [natTailCountingPrior, lintegral_sum_measure]
      simp only [lintegral_dirac, Pi.mul_apply, hexp_nat, hL_nat, mul_assoc]
      have hZinv_pos : (∫⁻ θ', expRisk f dyadicBoundaryLoss z (-(1 / 1)) θ'
          ∂natTailCountingPrior)⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.2 hZ_lt_top.ne
      rw [ENNReal.tsum_mul_left]
      have hdiv : (∑' n : ℕ, ENNReal.ofReal ((dyadicWeight (n + 2))⁻¹) *
          ENNReal.ofReal (Real.log (dyadicWeight (n + 2)))) = ⊤ := by
        by_contra hne_top
        have hEq : (fun n : ℕ ↦ ENNReal.ofReal ((dyadicWeight (n + 2))⁻¹) *
            ENNReal.ofReal (Real.log (dyadicWeight (n + 2)))) =
            fun n : ℕ ↦ ENNReal.ofReal
              ((dyadicWeight (n + 2))⁻¹ * Real.log (dyadicWeight (n + 2))) := by
          ext n
          rw [ENNReal.ofReal_mul (inv_nonneg.2 (dyadicWeight_pos (by omega)).le)]
        rw [hEq] at hne_top
        have hsum_toReal : Summable fun n : ℕ ↦ (ENNReal.ofReal
            ((dyadicWeight (n + 2))⁻¹ * Real.log (dyadicWeight (n + 2)))).toReal :=
          ENNReal.summable_toReal hne_top
        have hsum : Summable fun n : ℕ ↦
            (dyadicWeight (n + 2))⁻¹ * Real.log (dyadicWeight (n + 2)) := by
          refine hsum_toReal.congr fun n ↦ ENNReal.toReal_ofReal ?_
          exact mul_nonneg (inv_nonneg.2 (dyadicWeight_pos (by omega)).le)
            (Real.log_nonneg (one_le_dyadicWeight (by omega)))
        exact not_summable_dyadicWeight_inv_mul_log hsum
      rw [hdiv]
      exact ENNReal.mul_top hZinv_pos
    · refine AEMeasurable.const_mul ?_ _
      have hae := ae_expRisk_eq_ofReal_exp hQfin (-(1 / 1))
      exact (((hmeas.ennreal_toReal.const_mul (-(1 / 1))).exp).ennreal_ofReal).aemeasurable.congr
        hae.symm
    · exact hmeas.aemeasurable
  have hEnt_bot : TauCeti.boltzmannEntropy natTailCountingPrior
      (gibbsMeasure f dyadicBoundaryLoss natTailCountingPrior z 1) = ⊥ := by
    have hGprob : IsProbabilityMeasure
        (gibbsMeasure f dyadicBoundaryLoss natTailCountingPrior z 1) :=
      isProbabilityMeasure_gibbsMeasure hQfin hmeas.aemeasurable hadm
    have hac := gibbsMeasure_absolutelyContinuous f dyadicBoundaryLoss natTailCountingPrior z 1
    rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac]
    have hhint : Integrable (fun θ ↦ Real.exp (-((1 / 1) *
        empiricalRiskReal f dyadicBoundaryLoss z θ))) natTailCountingPrior :=
      ((mem_admissibleRegSet_iff_integrable hQfin hmeas.aemeasurable).1 hadm).2
    have hllr_ae : llr (gibbsMeasure f dyadicBoundaryLoss natTailCountingPrior z 1)
        natTailCountingPrior =ᵐ[gibbsMeasure f dyadicBoundaryLoss natTailCountingPrior z 1]
        fun θ ↦ -empiricalRiskReal f dyadicBoundaryLoss z θ -
          MeasureTheory.logPartition natTailCountingPrior (1 / 1)
            (empiricalRiskReal f dyadicBoundaryLoss z) := by
      refine hac.ae_le ?_
      rw [gibbsMeasure_eq_paperLib_gibbsMeasure hQfin hmeas.aemeasurable hadm]
      filter_upwards [MeasureTheory.log_rnDeriv_gibbsMeasure_self hhint] with θ hθ
      simpa [llr] using hθ
    rw [TauCeti.potentialEnergy_congr_ae hllr_ae, TauCeti.potentialEnergy_eq_bot_iff]
    set C := MeasureTheory.logPartition natTailCountingPrior (1 / 1)
      (empiricalRiskReal f dyadicBoundaryLoss z)
    constructor
    · refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun θ ↦ ?_) (by simp : (∫⁻ _ : ℝ,
        ENNReal.ofReal (max (-C) 0)
        ∂gibbsMeasure f dyadicBoundaryLoss natTailCountingPrior z 1) < ⊤))
      exact ENNReal.ofReal_le_ofReal (by
        have h0 := empiricalRiskReal_nonneg f dyadicBoundaryLoss z θ
        linarith [le_max_left (-C) 0])
    · have hle : ∀ θ, ENNReal.ofReal (empiricalRiskReal f dyadicBoundaryLoss z θ) ≤
          ENNReal.ofReal (-(-empiricalRiskReal f dyadicBoundaryLoss z θ - C)) +
            ENNReal.ofReal (max (-C) 0) := fun θ ↦ by
        by_cases hsign : 0 ≤ empiricalRiskReal f dyadicBoundaryLoss z θ + C
        · rw [show -(-empiricalRiskReal f dyadicBoundaryLoss z θ - C) =
              empiricalRiskReal f dyadicBoundaryLoss z θ + C by ring,
            ← ENNReal.ofReal_add hsign (le_max_right (-C) 0)]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (-C) 0])
        · push Not at hsign
          rw [show -(-empiricalRiskReal f dyadicBoundaryLoss z θ - C) =
              empiricalRiskReal f dyadicBoundaryLoss z θ + C by ring,
            ENNReal.ofReal_of_nonpos hsign.le, zero_add]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (-C) 0])
      by_contra hfin
      have htot : expectedEmpiricalRisk f dyadicBoundaryLoss z
          (gibbsMeasure f dyadicBoundaryLoss natTailCountingPrior z 1) ≠ ⊤ := by
        rw [expectedEmpiricalRisk_def,
          ← lintegral_congr_ae (ae_ofReal_empiricalRiskReal (hac hQfin))]
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono hle) ?_)
        rw [lintegral_add_right _ measurable_const]
        exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hfin, by simp⟩
      exact htot hR_top
  have hSens_bot : sensitivity f dyadicBoundaryLoss natTailCountingPrior 1 z
      (Measure.dirac (2 : ℝ)) = ⊥ := by
    have hL2 : empiricalRisk f dyadicBoundaryLoss z (2 : ℝ) =
        ENNReal.ofReal (Real.log (dyadicWeight 2)) := by
      simpa using hL_nat 0
    rw [sensitivity_of_mem hadm, hR_top, EReal.coe_ennreal_top, expectedEmpiricalRisk_def,
      lintegral_dirac, hL2, EReal.coe_ennreal_ofReal, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
  exact ⟨f, dyadicBoundaryLoss, natTailCountingPrior, z, inferInstance, inferInstance,
    by simp [z], fun y ↦ by simp [dyadicBoundaryLoss], hmeas, hQfin, hadm,
    by rw [hKeq]; exact EReal.coe_ne_top _, by rw [hKeq]; exact EReal.coe_ne_bot _,
    hR_top, hEnt_bot, hSens_bot⟩

end BoundaryCounterexample

section InfiniteKLCounterexample

/-- Bounded $0$-$1$ loss on $\mathbb{R}$, vanishing on the diagonal. -/
private noncomputable def zeroOneLoss (y₁ y₂ : ℝ) : ℝ≥0∞ :=
  if y₁ = y₂ then 0 else 1

/-- Unnormalized rapidly decaying prior weights $4^{-n^2}$ on $\mathbb{N}$. -/
private noncomputable def qRaw (n : ℕ) : ℝ := (4 : ℝ)⁻¹ ^ (n ^ 2)

/-- Unnormalized heavy-tailed target weights $(n + 1)^{-2}$ on $\mathbb{N}$. -/
private noncomputable def pRaw (n : ℕ) : ℝ := (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹

private lemma qRaw_pos (n : ℕ) : 0 < qRaw n := by unfold qRaw; positivity

private lemma pRaw_pos (n : ℕ) : 0 < pRaw n := by unfold pRaw; positivity

private lemma summable_qRaw : Summable qRaw :=
  Summable.of_nonneg_of_le (fun n ↦ (qRaw_pos n).le) (fun n ↦ pow_le_pow_of_le_one
    (by norm_num) (by norm_num) (Nat.le_self_pow (by norm_num) n))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (4 : ℝ)⁻¹ < 1))

private lemma summable_pRaw : Summable pRaw :=
  (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num))

private noncomputable def qTotal : ℝ := ∑' n : ℕ, qRaw n
private noncomputable def pTotal : ℝ := ∑' n : ℕ, pRaw n

private lemma qTotal_bounds : 1 ≤ qTotal ∧ qTotal ≤ 4 / 3 := by
  refine ⟨by simpa [qTotal, qRaw] using summable_qRaw.le_tsum 0 fun n _ ↦ (qRaw_pos n).le, ?_⟩
  have hgeom := summable_geometric_of_lt_one (by norm_num) (by norm_num : (4 : ℝ)⁻¹ < 1)
  have hle : qTotal ≤ ∑' n : ℕ, (4 : ℝ)⁻¹ ^ n := summable_qRaw.tsum_le_tsum
    (fun n ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_self_pow (by norm_num) n))
    hgeom
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (4 : ℝ)⁻¹ < 1)] at hle
  linarith [hle]

private lemma four_thirds_lt_pTotal : 4 / 3 < pTotal := by
  have hsum : (∑ n ∈ Finset.range 3, pRaw n) ≤ pTotal :=
    summable_pRaw.sum_le_tsum (Finset.range 3) fun n _ ↦ (pRaw_pos n).le
  have hval : (∑ n ∈ Finset.range 3, pRaw n) = 49 / 36 := by
    simp [Finset.sum_range_succ, pRaw]; norm_num
  linarith

private lemma qTotal_pos : 0 < qTotal := lt_of_lt_of_le zero_lt_one qTotal_bounds.1
private lemma pTotal_pos : 0 < pTotal := lt_trans (by norm_num) four_thirds_lt_pTotal

private noncomputable def qPrior : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (qRaw n / qTotal) • Measure.dirac (n : ℝ)

private noncomputable def pTarget : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (pRaw n / pTotal) • Measure.dirac (n : ℝ)

private lemma isProbabilityMeasure_sum_dirac {w : ℕ → ℝ} (hpos : ∀ n, 0 < w n)
    (hsum : Summable w) :
    IsProbabilityMeasure
      (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n / (∑' k : ℕ, w k)) • Measure.dirac (n : ℝ)) := by
  have hZpos : 0 < ∑' k : ℕ, w k :=
    lt_of_lt_of_le (hpos 0) (hsum.le_tsum 0 fun n _ ↦ (hpos n).le)
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ div_nonneg (hpos n).le hZpos.le)
    (hsum.div_const _), tsum_div_const, div_self hZpos.ne', ENNReal.ofReal_one]

private lemma ac_sum_dirac {u v : ℕ → ℝ≥0∞} (hv : ∀ n, v n ≠ 0) :
    (Measure.sum fun n : ℕ ↦ u n • Measure.dirac (n : ℝ)) ≪
      (Measure.sum fun n : ℕ ↦ v n • Measure.dirac (n : ℝ)) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [Measure.sum_apply _ hs, tsum_eq_zero_iff] at h0 ⊢
  intro n; have hn := h0 n
  simp only [smul_apply, smul_eq_mul, mul_eq_zero] at hn ⊢
  exact Or.inr (hn.resolve_left (hv n))

private noncomputable def pqRatio (θ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((pRaw (Int.toNat ⌊θ⌋) / pTotal) / (qRaw (Int.toNat ⌊θ⌋) / qTotal))

private lemma measurable_pqRatio : Measurable pqRatio := by
  have hfloor : Measurable (Int.floor : ℝ → ℤ) := by
    refine measurable_to_countable' fun m ↦ ?_
    have hpre : (Int.floor : ℝ → ℤ) ⁻¹' {m} = Set.Ico (m : ℝ) ((m + 1 : ℤ) : ℝ) := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, Int.floor_eq_iff,
        Int.cast_add, Int.cast_one]
    rw [hpre]; exact measurableSet_Ico
  exact (measurable_from_top (f := fun n : ℕ ↦
    ENNReal.ofReal ((pRaw n / pTotal) / (qRaw n / qTotal)))).comp
    ((measurable_from_top (f := Int.toNat)).comp hfloor)

private lemma withDensity_pqRatio_eq_pTarget : qPrior.withDensity pqRatio = pTarget := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, qPrior, lintegral_sum_measure,
    pTarget, Measure.sum_apply _ hs]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_apply, Measure.dirac_apply' _ hs,
    smul_eq_mul, smul_eq_mul]
  by_cases hn : (n : ℝ) ∈ s
  · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn, Pi.one_apply, mul_one,
      pqRatio, Int.floor_natCast, Int.toNat_natCast,
      ← ENNReal.ofReal_mul (div_nonneg (qRaw_pos n).le qTotal_pos.le),
      mul_div_cancel₀ _ (div_pos (qRaw_pos n) qTotal_pos).ne']
  · simp [Set.indicator_of_notMem hn]

private lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    rw [Real.exp_neg] at h1
    nlinarith [Real.exp_pos (1 / 2), mul_inv_cancel₀ (Real.exp_pos (1 / 2)).ne']
  have hexp : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2)]
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) hexp

private lemma log_pqRatio_nat_ge {n : ℕ}
    (hn : 4 + Nat.ceil (max (-Real.log (qTotal / pTotal)) 0) ≤ n) :
    (1 / 16 : ℝ) * ((n : ℝ) + 1) ^ 2 ≤
      Real.log ((pRaw n / pTotal) / (qRaw n / qTotal)) := by
  set x : ℝ := (n : ℝ)
  set C : ℝ := Real.log (qTotal / pTotal)
  have hx4 : (4 : ℝ) ≤ x := by
    simpa [x] using (Nat.cast_le (α := ℝ)).2 (le_trans (Nat.le_add_right 4 _) hn)
  have hxC : -C ≤ x := by
    have hceil' : (Nat.ceil (max (-C) 0) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_left _ 4) hn)
    exact (le_max_left (-C) 0).trans ((Nat.le_ceil _).trans hceil')
  have hrat : (pRaw n / pTotal) / (qRaw n / qTotal) =
      (qTotal / pTotal) * ((4 : ℝ) ^ (n ^ 2) / (x + 1) ^ 2) := by
    simp only [pRaw, qRaw, inv_pow, Nat.cast_add, Nat.cast_one, x]
    field_simp [qTotal_pos.ne', pTotal_pos.ne',
      (by positivity : (4 : ℝ) ^ (n ^ 2) ≠ 0), (by positivity : (x + 1) ^ 2 ≠ 0)]
  have hx1_pos : 0 < x + 1 := by positivity
  rw [hrat, Real.log_mul (div_pos qTotal_pos pTotal_pos).ne'
    (div_pos (pow_pos (by norm_num) _) (sq_pos_of_pos hx1_pos)).ne',
    Real.log_div (pow_pos (by norm_num) _).ne' (sq_pos_of_pos hx1_pos).ne',
    Real.log_pow, Real.log_pow]
  push_cast
  have hlog_x1 : Real.log (x + 1) ≤ x := by linarith [Real.log_le_sub_one_of_pos hx1_pos]
  have h4 : x ^ 2 ≤ x ^ 2 * Real.log 4 := by nlinarith [one_le_log_four, sq_nonneg x]
  have hquad : 0 ≤ x * (x - 4) := by nlinarith
  linarith

private lemma boltzmannEntropy_qPrior_pTarget_eq_top :
    TauCeti.boltzmannEntropy qPrior pTarget = ⊤ := by
  have : IsProbabilityMeasure qPrior := isProbabilityMeasure_sum_dirac qRaw_pos summable_qRaw
  have : IsProbabilityMeasure pTarget := isProbabilityMeasure_sum_dirac pRaw_pos summable_pRaw
  have hPQ : pTarget ≪ qPrior :=
    ac_sum_dirac fun n ↦ (ENNReal.ofReal_pos.2 (div_pos (qRaw_pos n) qTotal_pos)).ne'
  have hrn : pTarget.rnDeriv qPrior =ᵐ[pTarget] pqRatio := by
    refine hPQ.ae_le ?_; rw [← withDensity_pqRatio_eq_pTarget]
    exact Measure.rnDeriv_withDensity qPrior measurable_pqRatio
  have hllr : llr pTarget qPrior =ᵐ[pTarget]
      fun θ ↦ Real.log ((pRaw (Int.toNat ⌊θ⌋) / pTotal) / (qRaw (Int.toNat ⌊θ⌋) / qTotal)) := by
    filter_upwards [hrn] with θ hθ
    rw [llr, hθ, pqRatio, ENNReal.toReal_ofReal]
    exact div_nonneg (div_nonneg (pRaw_pos _).le pTotal_pos.le)
      (div_nonneg (qRaw_pos _).le qTotal_pos.le)
  rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hPQ,
    TauCeti.potentialEnergy_congr_ae hllr, TauCeti.potentialEnergy_eq_top_iff,
    pTarget, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Int.floor_natCast,
    Int.toNat_natCast]
  set N₀ : ℕ := 4 + Nat.ceil (max (-Real.log (qTotal / pTotal)) 0)
  set c : ℝ := 1 / (16 * pTotal)
  have hc_pos : 0 < c := by positivity [pTotal_pos]
  have hterm : ∀ n : ℕ, N₀ ≤ n → ENNReal.ofReal c ≤
      ENNReal.ofReal (pRaw n / pTotal) *
        ENNReal.ofReal (Real.log ((pRaw n / pTotal) / (qRaw n / qTotal))) := by
    intro n hn
    have hp_eq : pRaw n / pTotal = (pTotal * ((n : ℝ) + 1) ^ 2)⁻¹ := by
      simp only [pRaw, Nat.cast_add, Nat.cast_one]
      field_simp [pTotal_pos.ne', (by positivity : ((n : ℝ) + 1) ^ 2 ≠ 0)]
    have hmul := mul_le_mul_of_nonneg_left (log_pqRatio_nat_ge hn)
      (inv_nonneg.2 (mul_nonneg pTotal_pos.le (sq_nonneg ((n : ℝ) + 1))))
    have hsimp : (pTotal * ((n : ℝ) + 1) ^ 2)⁻¹ * ((1 / 16 : ℝ) * ((n : ℝ) + 1) ^ 2) = c := by
      simp only [c]; field_simp [pTotal_pos.ne', (by positivity : ((n : ℝ) + 1) ^ 2 ≠ 0)]
    have hle_prod := hsimp.symm.trans_le hmul
    rw [← hp_eq] at hle_prod
    rw [← ENNReal.ofReal_mul (div_nonneg (pRaw_pos n).le pTotal_pos.le)]
    exact ENNReal.ofReal_le_ofReal hle_prod
  by_contra hne_top
  set S := ∑' n : ℕ, ENNReal.ofReal (pRaw n / pTotal) *
      ENNReal.ofReal (Real.log ((pRaw n / pTotal) / (qRaw n / qTotal)))
  set K : ℕ := Nat.ceil (S.toReal / c) + 1
  have hle : (K : ℝ≥0∞) * ENNReal.ofReal c ≤ S := by
    calc (K : ℝ≥0∞) * ENNReal.ofReal c
        = ∑ _n ∈ Finset.Ico N₀ (N₀ + K), ENNReal.ofReal c := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Ico N₀ (N₀ + K),
            ENNReal.ofReal (pRaw n / pTotal) *
              ENNReal.ofReal (Real.log ((pRaw n / pTotal) / (qRaw n / qTotal))) :=
          Finset.sum_le_sum fun n hn ↦ hterm n (Finset.mem_Ico.1 hn).1
      _ ≤ S := sum_le_tsum _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)] at hle
  have hle' := (ENNReal.ofReal_le_iff_le_toReal hne_top).1 hle
  have h1 : S.toReal / c < (K : ℝ) := by
    calc S.toReal / c ≤ (Nat.ceil (S.toReal / c) : ℝ) := Nat.le_ceil _
      _ < (Nat.ceil (S.toReal / c) : ℝ) + 1 := lt_add_one _
      _ = (K : ℝ) := by simp [K]
  linarith [(div_lt_iff₀ hc_pos).1 h1]

/-- **Sharpness of the finite-relative-entropy hypothesis in Theorem 1**: even for mutually
absolutely continuous Borel probability
measures $Q, P$ on $\mathbb{R}$, a non-singleton dataset $z = [(0, 0), (1, 1)]$, and the bounded
$0$-$1$ loss $\ell(y_1, y_2) = \mathbf{1}_{y_1 \ne y_2}$ (so both expected empirical risks are
finite and $0 < \mathsf{S}_{Q, 1}(z, P) < +\infty$), if $D(P \Vert Q) = +\infty$ then
$D(P \Vert P^{(Q, 1)}_{\Theta \mid Z = z}) = +\infty$ as well, making the right-hand side of
`sensitivity_eq_mul_boltzmannEntropy` indeterminate ($\infty - \infty$) and strictly unequal to
$\mathsf{S}_{Q, 1}(z, P)$. -/
theorem exists_prob_infinite_kl_sensitivity_indeterminate :
    ∃ (f : ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ≥0∞) (Q P : Measure ℝ) (z : List (ℝ × ℝ)),
      IsProbabilityMeasure Q ∧ IsProbabilityMeasure P ∧ P ≪ Q ∧ Q ≪ P ∧
      2 ≤ z.length ∧ (∀ y, ℓ y y = 0) ∧
      Measurable (empiricalRisk f ℓ z) ∧
      Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0 ∧
      (1 : ℝ) ∈ admissibleRegSet f ℓ Q z ∧
      expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z 1) ≠ ⊤ ∧
      expectedEmpiricalRisk f ℓ z P ≠ ⊤ ∧
      TauCeti.boltzmannEntropy Q P = ⊤ ∧
      TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q z 1) P = ⊤ ∧
      (0 : EReal) < sensitivity f ℓ Q 1 z P ∧
      sensitivity f ℓ Q 1 z P < ⊤ ∧
      sensitivity f ℓ Q 1 z P ≠
        ((1 : ℝ) : EReal) *
          (TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z 1) +
            TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q z 1) P -
            TauCeti.boltzmannEntropy Q P) := by
  let f : ℝ → ℝ → ℝ := fun θ x ↦ θ + x
  let z : List (ℝ × ℝ) := [(0, 0), (1, 1)]
  have : IsProbabilityMeasure qPrior := isProbabilityMeasure_sum_dirac qRaw_pos summable_qRaw
  have : IsProbabilityMeasure pTarget := isProbabilityMeasure_sum_dirac pRaw_pos summable_pRaw
  have hPQ : pTarget ≪ qPrior :=
    ac_sum_dirac fun n ↦ (ENNReal.ofReal_pos.2 (div_pos (qRaw_pos n) qTotal_pos)).ne'
  have hQP : qPrior ≪ pTarget :=
    ac_sum_dirac fun n ↦ (ENNReal.ofReal_pos.2 (div_pos (pRaw_pos n) pTotal_pos)).ne'
  have hL_eq : ∀ θ : ℝ, empiricalRisk f zeroOneLoss z θ = if θ = 0 then 0 else 1 := by
    intro θ; rw [empiricalRisk_def]
    simp only [z, f, zeroOneLoss, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.cast_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      add_eq_right]
    split_ifs
    · simp
    · rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hmeas : Measurable (empiricalRisk f zeroOneLoss z) := by
    rw [show empiricalRisk f zeroOneLoss z = fun θ ↦ if θ = 0 then (0 : ℝ≥0∞) else 1 from
      funext hL_eq]
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  have hQfin : qPrior {θ | empiricalRisk f zeroOneLoss z θ = ⊤} = 0 := by
    have hempty : {θ : ℝ | empiricalRisk f zeroOneLoss z θ = ⊤} = ∅ := by
      ext θ; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, hL_eq]
      split_ifs <;> simp
    rw [hempty, measure_empty]
  obtain ⟨hadm, hRG_ne_top⟩ :=
    mem_admissibleRegSet_and_expectedEmpiricalRisk_ne_top_of_isFiniteMeasure
      hQfin hmeas.aemeasurable zero_lt_one
  have hGprob : IsProbabilityMeasure (gibbsMeasure f zeroOneLoss qPrior z 1) :=
    isProbabilityMeasure_gibbsMeasure hQfin hmeas.aemeasurable hadm
  have hR_prob : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      expectedEmpiricalRisk f zeroOneLoss z μ = 1 - μ {0} := fun μ _ ↦ by
    rw [expectedEmpiricalRisk_def,
      show empiricalRisk f zeroOneLoss z = ({0}ᶜ : Set ℝ).indicator 1 from by
        ext θ; rw [hL_eq]; by_cases hθ : θ = 0 <;> simp [hθ],
      lintegral_indicator_one (measurableSet_singleton 0).compl,
      prob_compl_eq_one_sub (measurableSet_singleton 0)]
  have hRP_ne_top : expectedEmpiricalRisk f zeroOneLoss z pTarget ≠ ⊤ := by
    rw [hR_prob pTarget]; exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hEntP_top : TauCeti.boltzmannEntropy qPrior pTarget = ⊤ :=
    boltzmannEntropy_qPrior_pTarget_eq_top
  have hEntG_top :
      TauCeti.boltzmannEntropy (gibbsMeasure f zeroOneLoss qPrior z 1) pTarget = ⊤ := by
    have hint : Integrable
        (fun θ ↦ Real.exp (-((1 / 1) * empiricalRiskReal f zeroOneLoss z θ))) qPrior :=
      ((mem_admissibleRegSet_iff_integrable hQfin hmeas.aemeasurable).1 hadm).2
    have hLP : Integrable (empiricalRiskReal f zeroOneLoss z) pTarget :=
      (integrable_empiricalRiskReal_iff (hPQ hQfin) (hmeas.aemeasurable.mono_ac hPQ)).2 hRP_ne_top
    have htilted := TauCeti.boltzmannEntropy_tilted hint (hLP.const_mul (1 / 1)).neg
    rw [← MeasureTheory.gibbsMeasure_def,
      ← gibbsMeasure_eq_paperLib_gibbsMeasure hQfin hmeas.aemeasurable hadm,
      hEntP_top, EReal.top_sub_coe, EReal.top_add_coe] at htilted
    exact htilted
  have hsingleton : ∀ (w : ℕ → ℝ≥0∞),
      (Measure.sum fun n : ℕ ↦ w n • Measure.dirac (n : ℝ)) {0} = w 0 := fun w ↦ by
    rw [Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_single (0 : ℕ)]
    · simp
    · intro n hn
      rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton 0),
        Set.indicator_of_notMem (by simp [hn] : (n : ℝ) ∉ ({0} : Set ℝ)), smul_zero]
  have hG0_ge : qPrior {0} ≤ gibbsMeasure f zeroOneLoss qPrior z 1 {0} := by
    rw [gibbsMeasure_def, withDensity_apply _ (measurableSet_singleton 0), lintegral_singleton]
    have hZ_le : (∫⁻ θ', expRisk f zeroOneLoss z (-(1 / 1)) θ' ∂qPrior) ≤ 1 := by
      calc (∫⁻ θ', expRisk f zeroOneLoss z (-(1 / 1)) θ' ∂qPrior)
          ≤ ∫⁻ _θ', (1 : ℝ≥0∞) ∂qPrior := lintegral_mono fun θ ↦ by
            rw [expRisk_eq_ofReal_exp_of_ne_top (by rw [hL_eq]; split_ifs <;> simp)]
            exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by
              linarith [empiricalRiskReal_nonneg f zeroOneLoss z θ]))
        _ = 1 := by simp
    have hexp0 : expRisk f zeroOneLoss z (-(1 / 1)) 0 = 1 := by
      rw [expRisk_eq_ofReal_exp_of_ne_top (by rw [hL_eq]; simp), empiricalRiskReal_def, hL_eq]
      simp
    rw [hexp0, mul_one]; exact le_mul_of_one_le_left' (ENNReal.one_le_inv.2 hZ_le)
  have hp0_lt_G0 : pTarget {0} < gibbsMeasure f zeroOneLoss qPrior z 1 {0} := by
    have hq_lt_p : qTotal < pTotal := lt_of_le_of_lt qTotal_bounds.2 four_thirds_lt_pTotal
    have hlt_q0 : pTarget {0} < qPrior {0} := by
      rw [pTarget, hsingleton, qPrior, hsingleton]
      simp only [pRaw, qRaw, zero_add, Nat.cast_one, one_pow, inv_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero]
      exact (ENNReal.ofReal_lt_ofReal_iff (div_pos zero_lt_one qTotal_pos)).2
        (one_div_lt_one_div_of_lt qTotal_pos hq_lt_p)
    exact lt_of_lt_of_le hlt_q0 hG0_ge
  have hRG_lt_RP : expectedEmpiricalRisk f zeroOneLoss z (gibbsMeasure f zeroOneLoss qPrior z 1) <
      expectedEmpiricalRisk f zeroOneLoss z pTarget := by
    rw [hR_prob (gibbsMeasure f zeroOneLoss qPrior z 1), hR_prob pTarget]
    have hG0_le1 : gibbsMeasure f zeroOneLoss qPrior z 1 {0} ≤ 1 := prob_le_one
    have htoReal := (ENNReal.toReal_lt_toReal
      (ne_top_of_lt (lt_of_lt_of_le hp0_lt_G0 hG0_le1))
      (ne_top_of_le_ne_top ENNReal.one_ne_top hG0_le1)).2 hp0_lt_G0
    rw [← ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
      ENNReal.toReal_sub_of_le hG0_le1 ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
    linarith
  have hSens_eq : sensitivity f zeroOneLoss qPrior 1 z pTarget =
      (((expectedEmpiricalRisk f zeroOneLoss z pTarget).toReal -
        (expectedEmpiricalRisk f zeroOneLoss z
          (gibbsMeasure f zeroOneLoss qPrior z 1)).toReal : ℝ) : EReal) := by
    rw [sensitivity_of_mem hadm, ← EReal.coe_ennreal_toReal hRP_ne_top,
      ← EReal.coe_ennreal_toReal hRG_ne_top, EReal.coe_sub]
  have hSens_pos : (0 : EReal) < sensitivity f zeroOneLoss qPrior 1 z pTarget := by
    rw [hSens_eq]; refine EReal.coe_pos.2 ?_
    linarith [(ENNReal.toReal_lt_toReal hRG_ne_top hRP_ne_top).2 hRG_lt_RP]
  refine ⟨f, zeroOneLoss, qPrior, pTarget, z, inferInstance, inferInstance, hPQ, hQP,
    by simp [z], fun y ↦ by simp [zeroOneLoss], hmeas, hQfin, hadm, hRG_ne_top, hRP_ne_top,
    hEntP_top, hEntG_top, hSens_pos, by rw [hSens_eq]; exact EReal.coe_lt_top _, ?_⟩
  rw [hEntP_top, EReal.sub_top, EReal.coe_one, one_mul]
  exact ne_of_gt (lt_trans EReal.bot_lt_zero hSens_pos)

end InfiniteKLCounterexample
end Papers.arxiv_2306_12380
