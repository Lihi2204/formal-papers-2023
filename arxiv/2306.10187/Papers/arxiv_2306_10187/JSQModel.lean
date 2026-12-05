module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange,
Siva Theja Maguluri, "Exponential Tail Bounds on Queues: A Confluence of Non-Asymptotic Heavy
Traffic and Large Deviations", arXiv:2306.10187 (v1), https://arxiv.org/abs/2306.10187. Original
paper copyright (c) 2023 Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange, Siva Theja Maguluri,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.PositiveRecurrence

import PaperLib.Probability.MarkovChain.FosterDrift
import TauCeti.Probability.Kernel.Invariance

/-!
# Continuous-Time Join-the-Shortest-Queue Model, Stability, and Symmetry

This module formalizes the `n`-server continuous-time Join-the-Shortest-Queue (JSQ) Markov chain on
`Fin n → ℕ` from Jhunjhunwala, Hurtado-Lange, and Maguluri (`arXiv:2306.10187v1`). Jobs arrive as a
Poisson process of rate `lam` and are routed uniformly at random among the shortest queues
`jsqArgmin q`, while each server processes jobs independently at exponential rate `mu`.

## Main declarations

* Queue observables and step updates:
  `jsqTotal`, `jsqAvg`, `jsqPerp`, `jsqMin`, `jsqPerpMin`, `jsqArgmin`,
  `jsqArgmin_nonempty`, `sum_jsqPerp_eq_zero`, `jsqPerpMin_le_zero`,
  `jsqPerp_eq_neg_jsqAvg_of_eq_zero`, `jsqTotal_eq_mul_sub_jsqPerp`,
  `jsqTotal_add_single`, `jsqTotal_sub_single`, `jsqPerp_add_single`, `jsqPerp_sub_single`.
* Generator and uniformized Markov kernel:
  `jsqDriftOp`, `jsqKernel`, `instIsMarkovKernelJsqKernel`, `integrable_jsqKernel`,
  `integral_jsqKernel_sub_eq_jsqDriftOp_div`.
* Irreducibility, Foster positive recurrence, stationary distribution, and symmetry:
  `isIrreducible_jsqKernel`, `jsqKernel_isPositiveRecurrent`,
  `existsUnique_jsqKernel_invariant_probabilityMeasure`, `jsqStationaryMeasure`,
  `instIsProbabilityMeasureJsqStationaryMeasure`, `jsqStationaryMeasure_invariant`,
  `jsqStationaryMeasure_unique`, `jsqStationaryMeasure_map_perm`,
  `jsqStationaryMeasure_integral_coord_perp_eq`, `jsqStationaryMeasure_integral_coord_total_eq`,
  `jsqStationaryMeasure_real_coord_eq`,
  `jsqKernel_pow_comp_dirac_zero_gt_eq_zero`, `integrable_jsqKernel_pow_comp_dirac_zero`.

## Source correspondence

In `arXiv:2306.10187v1`:
* `JSQ_cont.tex` (`\label{sec: jsq_cont}`, lines 6–27):
  `jsqTotal`, `jsqAvg`, `jsqPerp`, `jsqMin`, `jsqPerpMin`, `jsqArgmin`, `jsqDriftOp`,
  `jsqKernel`, `isIrreducible_jsqKernel`, `jsqKernel_isPositiveRecurrent`,
  `jsqStationaryMeasure`, `jsqStationaryMeasure_invariant`, `jsqStationaryMeasure_unique`,
  `jsqStationaryMeasure_map_perm`.
* `JSQ_cont_appendix.tex` (`\label{app: jsq_cont}`, lines 12–33, 184–188):
  `integral_jsqKernel_sub_eq_jsqDriftOp_div`, `jsqKernel_pow_comp_dirac_zero_gt_eq_zero`,
  `integrable_jsqKernel_pow_comp_dirac_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10187

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### 1. JSQ State-Space Observables and Step Updates -/

/-- Total queue length `\overline{q} = ∑ i, q i` across all `n` parallel servers. -/
def jsqTotal {n : ℕ} (q : Fin n → ℕ) : ℕ := ∑ i : Fin n, q i

/-- Definitional expansion of `jsqTotal`. -/
theorem jsqTotal_def {n : ℕ} (q : Fin n → ℕ) : jsqTotal q = ∑ i : Fin n, q i := by
  unfold jsqTotal; rfl

@[simp, grind =] theorem jsqTotal_zero (n : ℕ) : jsqTotal (0 : Fin n → ℕ) = 0 := by
  simp [jsqTotal_def]

/-- Every individual server queue length is bounded by `jsqTotal q`. -/
theorem le_jsqTotal {n : ℕ} (q : Fin n → ℕ) (i : Fin n) : q i ≤ jsqTotal q :=
  jsqTotal_def q ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

@[simp, grind =] theorem jsqTotal_eq_zero_iff {n : ℕ} {q : Fin n → ℕ} :
    jsqTotal q = 0 ↔ q = 0 := by
  rw [jsqTotal_def, Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h i _ ↦ by simp [h]⟩

/-- Average queue length `(∑ i, q i) / n` across the `n` servers. -/
def jsqAvg {n : ℕ} (q : Fin n → ℕ) : ℝ := (jsqTotal q : ℝ) / (n : ℝ)

/-- Definitional expansion of `jsqAvg`. -/
theorem jsqAvg_def {n : ℕ} (q : Fin n → ℕ) : jsqAvg q = (jsqTotal q : ℝ) / (n : ℝ) := by
  unfold jsqAvg; rfl

@[simp, grind =] theorem jsqAvg_zero (n : ℕ) : jsqAvg (0 : Fin n → ℕ) = 0 := by simp [jsqAvg_def]

/-- The average queue length is nonnegative. -/
theorem jsqAvg_nonneg {n : ℕ} (q : Fin n → ℕ) : 0 ≤ jsqAvg q := by rw [jsqAvg_def]; positivity

/-- Perpendicular queue-length deviation `q_{⊥ i} = q_i - (1 / n) ∑_j q_j` at server `i`. -/
def jsqPerp {n : ℕ} (q : Fin n → ℕ) (i : Fin n) : ℝ := (q i : ℝ) - jsqAvg q

/-- Definitional expansion of `jsqPerp`. -/
theorem jsqPerp_def {n : ℕ} (q : Fin n → ℕ) (i : Fin n) :
    jsqPerp q i = (q i : ℝ) - jsqAvg q := by unfold jsqPerp; rfl

@[simp, grind =] theorem jsqPerp_zero {n : ℕ} (i : Fin n) :
    jsqPerp (0 : Fin n → ℕ) i = 0 := by simp [jsqPerp_def]

/-- The perpendicular deviations sum to zero across all `n ≥ 1` servers. -/
@[simp, grind =] theorem sum_jsqPerp_eq_zero {n : ℕ} [NeZero n] (q : Fin n → ℕ) :
    ∑ i : Fin n, jsqPerp q i = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [jsqPerp_def, jsqAvg_def, jsqTotal_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
  field_simp [hn]; ring

/-- At an idle server (`q i = 0`), `jsqPerp q i = -jsqAvg q`. -/
theorem jsqPerp_eq_neg_jsqAvg_of_eq_zero {n : ℕ} {q : Fin n → ℕ} {i : Fin n} (hi : q i = 0) :
    jsqPerp q i = -jsqAvg q := by simp [jsqPerp_def, hi]

/-- Algebraic recovery `(jsqTotal q : ℝ) = n * (q i - jsqPerp q i)` for `n ≥ 1`. -/
theorem jsqTotal_eq_mul_sub_jsqPerp {n : ℕ} [NeZero n] (q : Fin n → ℕ) (i : Fin n) :
    (jsqTotal q : ℝ) = (n : ℝ) * ((q i : ℝ) - jsqPerp q i) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [jsqPerp_def, jsqAvg_def]; field_simp [hn]; ring

/-- Minimum queue length `min_i q_i` across `n ≥ 1` servers. -/
def jsqMin {n : ℕ} [NeZero n] (q : Fin n → ℕ) : ℕ := Finset.univ.inf' Finset.univ_nonempty q

/-- Definitional expansion of `jsqMin`. -/
theorem jsqMin_def {n : ℕ} [NeZero n] (q : Fin n → ℕ) :
    jsqMin q = Finset.univ.inf' Finset.univ_nonempty q := by unfold jsqMin; rfl

@[simp, grind =] theorem jsqMin_zero (n : ℕ) [NeZero n] : jsqMin (0 : Fin n → ℕ) = 0 := by
  simp [jsqMin_def]

/-- `jsqMin q` bounds every coordinate from below. -/
theorem jsqMin_le {n : ℕ} [NeZero n] (q : Fin n → ℕ) (i : Fin n) : jsqMin q ≤ q i :=
  jsqMin_def q ▸ Finset.inf'_le q (Finset.mem_univ i)

/-- Universal lower-bound characterization of `jsqMin q`. -/
theorem le_jsqMin_iff {n : ℕ} [NeZero n] {q : Fin n → ℕ} {m : ℕ} :
    m ≤ jsqMin q ↔ ∀ i : Fin n, m ≤ q i := by rw [jsqMin_def, Finset.le_inf'_iff]; simp

/-- The minimum queue length never exceeds the average queue length. -/
theorem jsqMin_le_jsqAvg {n : ℕ} [NeZero n] (q : Fin n → ℕ) : (jsqMin q : ℝ) ≤ jsqAvg q := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [jsqAvg_def, le_div_iff₀ hn, jsqTotal_def, Nat.cast_sum]
  calc (jsqMin q : ℝ) * (n : ℝ) = ∑ _i : Fin n, (jsqMin q : ℝ) := by simp [mul_comm]
    _ ≤ ∑ i : Fin n, (q i : ℝ) := Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (jsqMin_le q i)

/-- If any server is idle (`q i = 0`), then `jsqMin q = 0`. -/
theorem jsqMin_eq_zero_of_eq_zero {n : ℕ} [NeZero n] {q : Fin n → ℕ} {i : Fin n} (hi : q i = 0) :
    jsqMin q = 0 := Nat.eq_zero_of_le_zero ((jsqMin_le q i).trans hi.le)

/-- Minimum perpendicular deviation `q_{⊥,min} = jsqMin q - jsqAvg q`. -/
def jsqPerpMin {n : ℕ} [NeZero n] (q : Fin n → ℕ) : ℝ := (jsqMin q : ℝ) - jsqAvg q

/-- Definitional expansion of `jsqPerpMin`. -/
theorem jsqPerpMin_def {n : ℕ} [NeZero n] (q : Fin n → ℕ) :
    jsqPerpMin q = (jsqMin q : ℝ) - jsqAvg q := by unfold jsqPerpMin; rfl

/-- The minimum perpendicular deviation is nonpositive (`q_{⊥,min} ≤ 0`). -/
theorem jsqPerpMin_le_zero {n : ℕ} [NeZero n] (q : Fin n → ℕ) : jsqPerpMin q ≤ 0 :=
  jsqPerpMin_def q ▸ sub_nonpos.mpr (jsqMin_le_jsqAvg q)

/-- `jsqPerpMin q` bounds every coordinate perpendicular deviation from below. -/
theorem jsqPerpMin_le_jsqPerp {n : ℕ} [NeZero n] (q : Fin n → ℕ) (i : Fin n) :
    jsqPerpMin q ≤ jsqPerp q i := by
  rw [jsqPerpMin_def, jsqPerp_def]; exact sub_le_sub_right (Nat.cast_le.mpr (jsqMin_le q i)) _

/-- At any idle server (`q i = 0`), `jsqPerp q i = jsqPerpMin q`. -/
theorem jsqPerp_eq_jsqPerpMin_of_eq_zero {n : ℕ} [NeZero n] {q : Fin n → ℕ} {i : Fin n}
    (hi : q i = 0) : jsqPerp q i = jsqPerpMin q := by
  rw [jsqPerp_def, jsqPerpMin_def, hi, jsqMin_eq_zero_of_eq_zero hi]

/-- Set of shortest queues `argmin_i q_i` eligible for JSQ routing. -/
def jsqArgmin {n : ℕ} [NeZero n] (q : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ q i = jsqMin q

/-- Definitional expansion of `jsqArgmin`. -/
theorem jsqArgmin_def {n : ℕ} [NeZero n] (q : Fin n → ℕ) :
    jsqArgmin q = Finset.univ.filter fun i ↦ q i = jsqMin q := by unfold jsqArgmin; rfl

@[simp, grind =] theorem mem_jsqArgmin {n : ℕ} [NeZero n] {q : Fin n → ℕ} {i : Fin n} :
    i ∈ jsqArgmin q ↔ q i = jsqMin q := by simp [jsqArgmin_def]

/-- `jsqArgmin q` is always nonempty when `n ≥ 1`. -/
theorem jsqArgmin_nonempty {n : ℕ} [NeZero n] (q : Fin n → ℕ) : (jsqArgmin q).Nonempty := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q
  exact ⟨i, mem_jsqArgmin.mpr ((jsqMin_def q).trans hi).symm⟩

/-- The cardinality of `jsqArgmin q` is strictly positive. -/
theorem card_jsqArgmin_pos {n : ℕ} [NeZero n] (q : Fin n → ℕ) : 0 < (jsqArgmin q).card :=
  Finset.card_pos.mpr (jsqArgmin_nonempty q)

/-- Every server in `jsqArgmin q` realizes `jsqPerpMin q`. -/
theorem jsqPerp_eq_jsqPerpMin_of_mem_jsqArgmin {n : ℕ} [NeZero n] {q : Fin n → ℕ} {i : Fin n}
    (hi : i ∈ jsqArgmin q) : jsqPerp q i = jsqPerpMin q := by
  rw [jsqPerp_def, jsqPerpMin_def, mem_jsqArgmin.mp hi]

/-- Adding a job to server `i` increments `jsqTotal` by `1`. -/
@[simp, grind =] theorem jsqTotal_add_single {n : ℕ} (q : Fin n → ℕ) (i : Fin n) :
    jsqTotal (q + Pi.single i 1) = jsqTotal q + 1 := by
  simp [jsqTotal_def, Pi.add_apply, Finset.sum_add_distrib]

/-- A service completion at a busy server `j` (`0 < q j`) decrements `jsqTotal` by `1`. -/
theorem jsqTotal_sub_single {n : ℕ} {q : Fin n → ℕ} {j : Fin n} (hj : 0 < q j) :
    jsqTotal (q - Pi.single j 1) = jsqTotal q - 1 := by
  let q' : Fin n → ℕ := q - Pi.single j 1
  change jsqTotal q' = jsqTotal q - 1
  rw [jsqTotal_def, jsqTotal_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have heq : ∑ x ∈ Finset.univ.erase j, q' x = ∑ x ∈ Finset.univ.erase j, q x :=
    Finset.sum_congr rfl fun k hk ↦ by
      dsimp [q']; simp only [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), Nat.sub_zero]
  rw [heq]; dsimp [q']; simp only [Pi.single_eq_same]; omega

/-- Step update of `jsqPerp` upon an arrival to server `i`. -/
theorem jsqPerp_add_single {n : ℕ} (q : Fin n → ℕ) (i k : Fin n) :
    jsqPerp (q + Pi.single i 1) k = jsqPerp q k + (if k = i then 1 else 0) - 1 / (n : ℝ) := by
  rw [jsqPerp_def, jsqPerp_def, jsqAvg_def, jsqAvg_def, jsqTotal_add_single, Pi.add_apply]
  by_cases hki : k = i
  · subst hki; simp; ring
  · rw [ite_eq_right hki]; simp [Pi.single_eq_of_ne hki]; ring

/-- Step update of `jsqPerp` upon a departure from a busy server `j` (`0 < q j`). -/
theorem jsqPerp_sub_single {n : ℕ} {q : Fin n → ℕ} {j : Fin n} (hj : 0 < q j)
    (k : Fin n) :
    jsqPerp (q - Pi.single j 1) k = jsqPerp q k - (if k = j then 1 else 0) + 1 / (n : ℝ) := by
  have htot : (jsqTotal (q - Pi.single j 1) : ℝ) = (jsqTotal q : ℝ) - 1 := by
    rw [jsqTotal_sub_single hj,
      Nat.cast_sub (Nat.succ_le_of_lt (hj.trans_le (le_jsqTotal q j))), Nat.cast_one]
  rw [jsqPerp_def, jsqPerp_def, jsqAvg_def, jsqAvg_def, htot, Pi.sub_apply]
  by_cases hkj : k = j
  · subst hkj; simp [Nat.cast_sub (Nat.succ_le_of_lt hj)]; ring
  · rw [ite_eq_right hkj]; simp [Pi.single_eq_of_ne hkj]; ring

/-! ### 2. Continuous-Time Generator and Uniformized Markov Kernel -/

/-- Infinitesimal generator (drift) operator of the continuous-time `n`-server JSQ process with
arrival rate `lam` and per-server service rate `mu`. -/
def jsqDriftOp {n : ℕ} [NeZero n] (lam mu : ℝ) (f : (Fin n → ℕ) → ℝ) (q : Fin n → ℕ) : ℝ :=
  (lam / ((jsqArgmin q).card : ℝ)) *
      (∑ i ∈ jsqArgmin q, (f (q + Pi.single i 1) - f q)) +
    mu * ∑ j : Fin n, if 0 < q j then f (q - Pi.single j 1) - f q else 0

/-- Definitional expansion of `jsqDriftOp`. -/
theorem jsqDriftOp_def {n : ℕ} [NeZero n] (lam mu : ℝ) (f : (Fin n → ℕ) → ℝ) (q : Fin n → ℕ) :
    jsqDriftOp lam mu f q =
      (lam / ((jsqArgmin q).card : ℝ)) *
          (∑ i ∈ jsqArgmin q, (f (q + Pi.single i 1) - f q)) +
        mu * ∑ j : Fin n, if 0 < q j then f (q - Pi.single j 1) - f q else 0 := by
  unfold jsqDriftOp; rfl

/-- Additivity of `jsqDriftOp` in the test function `f`. -/
theorem jsqDriftOp_add {n : ℕ} [NeZero n] (lam mu : ℝ) (f g : (Fin n → ℕ) → ℝ) (q : Fin n → ℕ) :
    jsqDriftOp lam mu (fun x ↦ f x + g x) q = jsqDriftOp lam mu f q + jsqDriftOp lam mu g q := by
  simp only [jsqDriftOp_def]
  have h1 : (∑ i ∈ jsqArgmin q, (f (q + Pi.single i 1) + g (q + Pi.single i 1) - (f q + g q))) =
      (∑ i ∈ jsqArgmin q, (f (q + Pi.single i 1) - f q)) +
        ∑ i ∈ jsqArgmin q, (g (q + Pi.single i 1) - g q) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ j : Fin n, if 0 < q j then
      f (q - Pi.single j 1) + g (q - Pi.single j 1) - (f q + g q) else 0) =
      (∑ j : Fin n, if 0 < q j then f (q - Pi.single j 1) - f q else 0) +
        ∑ j : Fin n, if 0 < q j then g (q - Pi.single j 1) - g q else 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [h1, h2]; ring

/-- Finite-sum linearity of `jsqDriftOp`. -/
theorem jsqDriftOp_finsetSum {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι) (lam mu : ℝ)
    (f : ι → (Fin n → ℕ) → ℝ) (q : Fin n → ℕ) :
    jsqDriftOp lam mu (fun x ↦ ∑ k ∈ s, f k x) q = ∑ k ∈ s, jsqDriftOp lam mu (f k) q := by
  classical
  induction s using Finset.induction with
  | empty => simp [jsqDriftOp_def]
  | insert a s has ih => simp_rw [Finset.sum_insert has]; rw [jsqDriftOp_add, ih]

private def jsqStepMeasure {n : ℕ} [NeZero n] (lam mu : ℝ) (q : Fin n → ℕ) :
    Measure (Fin n → ℕ) :=
  (∑ i ∈ jsqArgmin q,
      ENNReal.ofReal (lam / (((jsqArgmin q).card : ℝ) * (lam + (n : ℝ) * mu))) •
        Measure.dirac (q + Pi.single i 1)) +
    ∑ j : Fin n,
      ENNReal.ofReal (mu / (lam + (n : ℝ) * mu)) •
        Measure.dirac (if 0 < q j then q - Pi.single j 1 else q)

private lemma isProbabilityMeasure_jsqStepMeasure {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (q : Fin n → ℕ) :
    IsProbabilityMeasure (jsqStepMeasure lam mu q) := by
  refine ⟨?_⟩
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hΛ : 0 < lam + (n : ℝ) * mu := add_pos hlam (mul_pos hn hmu)
  have hcard : (0 : ℝ) < ((jsqArgmin q).card : ℝ) := Nat.cast_pos.mpr (card_jsqArgmin_pos q)
  have hw1 : 0 ≤ lam / (((jsqArgmin q).card : ℝ) * (lam + (n : ℝ) * mu)) := by positivity
  have hw2 : 0 ≤ mu / (lam + (n : ℝ) * mu) := by positivity
  simp only [jsqStepMeasure, add_apply, sum_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast ((jsqArgmin q).card), ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hw1) (mul_nonneg (Nat.cast_nonneg _) hw2),
    show ((jsqArgmin q).card : ℝ) * (lam / (((jsqArgmin q).card : ℝ) * (lam + (n : ℝ) * mu))) +
      (n : ℝ) * (mu / (lam + (n : ℝ) * mu)) = 1 by field_simp [hcard.ne', hΛ.ne'],
    ENNReal.ofReal_one]

/-- Uniformized discrete-time Markov transition kernel of the `n`-server JSQ process at
uniformization rate `lam + n * mu`. -/
def jsqKernel {n : ℕ} [NeZero n] {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    Kernel (Fin n → ℕ) (Fin n → ℕ) :=
  Kernel.ofPMF fun q ↦
    have : IsProbabilityMeasure (jsqStepMeasure lam mu q) :=
      isProbabilityMeasure_jsqStepMeasure hlam hmu q
    (jsqStepMeasure lam mu q).toPMF

/-- Explicit finite-Dirac decomposition of `jsqKernel hlam hmu q`. -/
theorem jsqKernel_def {n : ℕ} [NeZero n] {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (q : Fin n → ℕ) :
    jsqKernel (n := n) hlam hmu q =
      (∑ i ∈ jsqArgmin q,
          ENNReal.ofReal (lam / (((jsqArgmin q).card : ℝ) * (lam + (n : ℝ) * mu))) •
            Measure.dirac (q + Pi.single i 1)) +
        ∑ j : Fin n,
          ENNReal.ofReal (mu / (lam + (n : ℝ) * mu)) •
            Measure.dirac (if 0 < q j then q - Pi.single j 1 else q) := by
  have : IsProbabilityMeasure (jsqStepMeasure lam mu q) :=
    isProbabilityMeasure_jsqStepMeasure hlam hmu q
  unfold jsqKernel; rw [Kernel.ofPMF_apply, Measure.toPMF_toMeasure]; rfl

/-- `jsqKernel hlam hmu` is a Markov kernel. -/
instance instIsMarkovKernelJsqKernel {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) : IsMarkovKernel (jsqKernel (n := n) hlam hmu) := by
  unfold jsqKernel; infer_instance

private lemma integrable_finsetSum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every real-valued function on `Fin n → ℕ` is integrable under the finite-support one-step
transition measure `jsqKernel hlam hmu q`. -/
theorem integrable_jsqKernel {n : ℕ} [NeZero n] {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (f : (Fin n → ℕ) → ℝ) (q : Fin n → ℕ) :
    Integrable f (jsqKernel (n := n) hlam hmu q) := by
  have hd (w : ℝ) (x : Fin n → ℕ) : Integrable f (ENNReal.ofReal w • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [jsqKernel_def]
  exact (integrable_finsetSum_measure _ _ fun _ _ ↦ hd _ _).add_measure
    (integrable_finsetSum_measure _ _ fun _ _ ↦ hd _ _)

/-- Exact uniformization drift identity:
`(∫ q', f q' ∂(jsqKernel hlam hmu q)) - f q = jsqDriftOp lam mu f q / (lam + n * mu)`. -/
theorem integral_jsqKernel_sub_eq_jsqDriftOp_div {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (f : (Fin n → ℕ) → ℝ) (q : Fin n → ℕ) :
    (∫ q', f q' ∂(jsqKernel (n := n) hlam hmu q)) - f q =
      jsqDriftOp lam mu f q / (lam + (n : ℝ) * mu) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hΛ : 0 < lam + (n : ℝ) * mu := add_pos hlam (mul_pos hn hmu)
  have hcard : (0 : ℝ) < ((jsqArgmin q).card : ℝ) := Nat.cast_pos.mpr (card_jsqArgmin_pos q)
  have hw1 : 0 ≤ lam / (((jsqArgmin q).card : ℝ) * (lam + (n : ℝ) * mu)) := by positivity
  have hw2 : 0 ≤ mu / (lam + (n : ℝ) * mu) := by positivity
  have hd (w : ℝ) (x : Fin n → ℕ) : Integrable f (ENNReal.ofReal w • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [jsqKernel_def, integral_add_measure
      (integrable_finsetSum_measure _ _ fun _ _ ↦ hd _ _)
      (integrable_finsetSum_measure _ _ fun _ _ ↦ hd _ _),
    integral_finsetSum_measure (fun _ _ ↦ hd _ _),
    integral_finsetSum_measure (fun _ _ ↦ hd _ _)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw1,
    ENNReal.toReal_ofReal hw2, smul_eq_mul, ← Finset.mul_sum]
  have hc := hcard.ne'; have hL := hΛ.ne'
  have hfq : f q = (lam / (((jsqArgmin q).card : ℝ) * (lam + (n : ℝ) * mu))) *
        (∑ _i ∈ jsqArgmin q, f q) +
      (mu / (lam + (n : ℝ) * mu)) * ∑ _j : Fin n, f q := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  conv_lhs => rhs; rw [hfq]
  have hsub1 : (∑ x ∈ jsqArgmin q, f (q + Pi.single x 1)) - (∑ _x ∈ jsqArgmin q, f q) =
      ∑ x ∈ jsqArgmin q, (f (q + Pi.single x 1) - f q) := by rw [Finset.sum_sub_distrib]
  have hsub2 : (∑ x : Fin n, f (if 0 < q x then q - Pi.single x 1 else q)) -
      (∑ _x : Fin n, f q) =
      ∑ x : Fin n, if 0 < q x then f (q - Pi.single x 1) - f q else 0 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [jsqDriftOp_def]
  calc (lam / (((jsqArgmin q).card : ℝ) * (lam + (n : ℝ) * mu))) *
          (∑ x ∈ jsqArgmin q, f (q + Pi.single x 1)) +
        (mu / (lam + (n : ℝ) * mu)) *
          (∑ x : Fin n, f (if 0 < q x then q - Pi.single x 1 else q)) -
        ((lam / (((jsqArgmin q).card : ℝ) * (lam + (n : ℝ) * mu))) *
            (∑ _x ∈ jsqArgmin q, f q) +
          (mu / (lam + (n : ℝ) * mu)) * (∑ _x : Fin n, f q))
      = (lam / (((jsqArgmin q).card : ℝ) * (lam + (n : ℝ) * mu))) *
          ((∑ x ∈ jsqArgmin q, f (q + Pi.single x 1)) - ∑ _x ∈ jsqArgmin q, f q) +
        (mu / (lam + (n : ℝ) * mu)) *
          ((∑ x : Fin n, f (if 0 < q x then q - Pi.single x 1 else q)) - ∑ _x : Fin n, f q) := by
          ring
    _ = ((lam / ((jsqArgmin q).card : ℝ)) *
          (∑ i ∈ jsqArgmin q, (f (q + Pi.single i 1) - f q)) +
        mu * ∑ j : Fin n, if 0 < q j then f (q - Pi.single j 1) - f q else 0) /
          (lam + (n : ℝ) * mu) := by
          rw [hsub1, hsub2]; field_simp

/-! ### 3. Irreducibility, Foster Positive Recurrence, Stationary Law, and Symmetry -/

private lemma jsqKernel_reaches_add_single {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) {q : Fin n → ℕ} {i : Fin n} (hi : i ∈ jsqArgmin q) :
    (jsqKernel (n := n) hlam hmu).Reaches q (q + Pi.single i 1) := by
  refine Kernel.reaches_of_pos ?_
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hΛ : 0 < lam + (n : ℝ) * mu := add_pos hlam (mul_pos hn hmu)
  have hcard : (0 : ℝ) < ((jsqArgmin q).card : ℝ) := Nat.cast_pos.mpr (card_jsqArgmin_pos q)
  have hpos : 0 < ENNReal.ofReal
      (lam / (((jsqArgmin q).card : ℝ) * (lam + (n : ℝ) * mu))) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  rw [jsqKernel_def, add_apply, sum_apply]
  refine (hpos.trans_le ?_).trans_le le_self_add
  have hle := Finset.single_le_sum (f := fun k ↦
    (ENNReal.ofReal (lam / (((jsqArgmin q).card : ℝ) * (lam + (n : ℝ) * mu))) •
      Measure.dirac (q + Pi.single k 1)) {q + Pi.single i 1}) (fun _ _ ↦ by positivity) hi
  rwa [smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul, mul_one] at hle

private lemma jsqKernel_reaches_sub_single {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) {q : Fin n → ℕ} {j : Fin n} (hj : 0 < q j) :
    (jsqKernel (n := n) hlam hmu).Reaches q (q - Pi.single j 1) := by
  refine Kernel.reaches_of_pos ?_
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hΛ : 0 < lam + (n : ℝ) * mu := add_pos hlam (mul_pos hn hmu)
  have hpos : 0 < ENNReal.ofReal (mu / (lam + (n : ℝ) * mu)) :=
    ENNReal.ofReal_pos.mpr (div_pos hmu hΛ)
  rw [jsqKernel_def, add_apply, sum_apply, sum_apply]
  refine (hpos.trans_le ?_).trans_le le_add_self
  have hle := Finset.single_le_sum (f := fun k : Fin n ↦
    (ENNReal.ofReal (mu / (lam + (n : ℝ) * mu)) •
      Measure.dirac (if 0 < q k then q - Pi.single k 1 else q)) {q - Pi.single j 1})
    (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  rwa [ite_eq_left hj, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul,
    mul_one] at hle

private lemma jsqKernel_reaches_of_ge {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) {q q' : Fin n → ℕ} (hle : q' ≤ q) :
    (jsqKernel (n := n) hlam hmu).Reaches q q' := by
  suffices ∀ d : ℕ, ∀ x : Fin n → ℕ, q' ≤ x → (∑ i : Fin n, (x i - q' i)) = d →
      (jsqKernel (n := n) hlam hmu).Reaches x q' from
    this (∑ i : Fin n, (q i - q' i)) q hle rfl
  intro d; induction d with
  | zero =>
    intro x hx hd
    have heq : x = q' := funext fun i ↦ by
      have h0 : x i - q' i = 0 := Finset.sum_eq_zero_iff.mp hd i (Finset.mem_univ i)
      have hxi : q' i ≤ x i := hx i
      omega
    rw [heq]; exact Kernel.Reaches.refl q'
  | succ d ih =>
    intro x hx hd
    obtain ⟨j, -, hj_pos⟩ : ∃ j ∈ (Finset.univ : Finset (Fin n)), 0 < x j - q' j := by
      by_contra! hall
      have h0 : ∑ i : Fin n, (x i - q' i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hall i hi)
      omega
    have hjx : 0 < x j := by omega
    let x' : Fin n → ℕ := x - Pi.single j 1
    refine (jsqKernel_reaches_sub_single hlam hmu hjx).trans (ih x' ?_ ?_)
    · intro i; by_cases hij : i = j
      · subst hij; dsimp [x']; simp only [Pi.single_eq_same]; omega
      · dsimp [x']; simp only [Pi.single_eq_of_ne hij, Nat.sub_zero]; exact hx i
    · have hsum : (∑ i : Fin n, (x' i - q' i)) + 1 = ∑ i : Fin n, (x i - q' i) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        have heq : ∑ i ∈ Finset.univ.erase j, (x' i - q' i) =
            ∑ i ∈ Finset.univ.erase j, (x i - q' i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            dsimp [x']; simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
        rw [heq]; dsimp [x']; simp only [Pi.single_eq_same]; omega
      omega

private lemma jsqKernel_reaches_const_succ {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (k : ℕ) :
    (jsqKernel (n := n) hlam hmu).Reaches (fun _ ↦ k) (fun _ ↦ k + 1) := by
  let fill (S : Finset (Fin n)) : Fin n → ℕ := fun i ↦ if i ∈ S then k + 1 else k
  have hstep : ∀ m ≤ n, ∃ S : Finset (Fin n), S.card = m ∧
      (jsqKernel (n := n) hlam hmu).Reaches (fill ∅) (fill S) := by
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨∅, Finset.card_empty, Kernel.Reaches.refl _⟩
    | succ m ih =>
      intro hm
      obtain ⟨S, hScard, hreach⟩ := ih (Nat.le_of_succ_le hm)
      have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by simp [hScard]; omega
      obtain ⟨i₀, -, hi₀S⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hmin : jsqMin (fill S) = k := le_antisymm
        (by simpa [fill, hi₀S] using jsqMin_le (fill S) i₀)
        (le_jsqMin_iff.mpr fun i ↦ by dsimp [fill]; split_ifs <;> omega)
      have hi₀_arg : i₀ ∈ jsqArgmin (fill S) := by simp [fill, hi₀S, hmin]
      have hupd : fill S + Pi.single i₀ 1 = fill (insert i₀ S) := funext fun i ↦ by
        by_cases hii₀ : i = i₀
        · subst hii₀; simp [fill, hi₀S]
        · simp [fill, hii₀]
      exact ⟨insert i₀ S, Finset.card_insert_of_notMem hi₀S ▸ congrArg (· + 1) hScard,
        hreach.trans (hupd ▸ jsqKernel_reaches_add_single hlam hmu hi₀_arg)⟩
  obtain ⟨S, hScard, hreach⟩ := hstep n le_rfl
  simpa [fill, Finset.eq_univ_of_card S (by simpa using hScard)] using hreach

/-- Counting-measure irreducibility of `jsqKernel hlam hmu` on `Fin n → ℕ` for all `lam, mu > 0`. -/
theorem isIrreducible_jsqKernel {n : ℕ} [NeZero n] {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    Kernel.IsIrreducible Measure.count (jsqKernel (n := n) hlam hmu) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hfill (M : ℕ) : (jsqKernel (n := n) hlam hmu).Reaches 0 (fun _ ↦ M) := by
    induction M with
    | zero => exact Kernel.Reaches.refl 0
    | succ M ih => exact ih.trans (jsqKernel_reaches_const_succ hlam hmu M)
  exact fun q q' ↦ (jsqKernel_reaches_of_ge hlam hmu (fun _ ↦ Nat.zero_le _)).trans
    ((hfill (jsqTotal q')).trans (jsqKernel_reaches_of_ge hlam hmu (le_jsqTotal q')))

/-- Typeclass instance for counting-measure irreducibility of `jsqKernel`. -/
instance instIsIrreducibleJsqKernel {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    Kernel.IsIrreducible Measure.count (jsqKernel (n := n) hlam hmu) :=
  isIrreducible_jsqKernel hlam hmu

private def jsqQuadLyapunov {n : ℕ} (q : Fin n → ℕ) : ℝ := ∑ i : Fin n, (q i : ℝ) ^ 2

private lemma jsqDriftOp_quadLyapunov_le {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (q : Fin n → ℕ) :
    jsqDriftOp lam mu jsqQuadLyapunov q ≤
      -2 * (((n : ℝ) * mu - lam) / (n : ℝ)) * (jsqTotal q : ℝ) + (lam + (n : ℝ) * mu) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hcard : (0 : ℝ) < ((jsqArgmin q).card : ℝ) := Nat.cast_pos.mpr (card_jsqArgmin_pos q)
  have harr_term (i : Fin n) :
      jsqQuadLyapunov (q + Pi.single i 1) - jsqQuadLyapunov q = 2 * (q i : ℝ) + 1 := by
    simp only [jsqQuadLyapunov, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki]) (by simp)]
    simp; ring
  have hdep_term (j : Fin n) (hj : 0 < q j) :
      jsqQuadLyapunov (q - Pi.single j 1) - jsqQuadLyapunov q = -2 * (q j : ℝ) + 1 := by
    simp only [jsqQuadLyapunov, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]) (by simp)]
    simp [Nat.cast_sub (Nat.succ_le_of_lt hj)]; ring
  have harr : (lam / ((jsqArgmin q).card : ℝ)) *
      (∑ i ∈ jsqArgmin q, (jsqQuadLyapunov (q + Pi.single i 1) - jsqQuadLyapunov q)) ≤
      (2 * lam / (n : ℝ)) * (jsqTotal q : ℝ) + lam := by
    have hsum : (∑ i ∈ jsqArgmin q, (jsqQuadLyapunov (q + Pi.single i 1) - jsqQuadLyapunov q)) =
        ((jsqArgmin q).card : ℝ) * (2 * (jsqMin q : ℝ) + 1) := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [harr_term i, mem_jsqArgmin.mp hi]]
      simp; ring
    have hc := hcard.ne'
    rw [hsum, show (lam / ((jsqArgmin q).card : ℝ)) *
      (((jsqArgmin q).card : ℝ) * (2 * (jsqMin q : ℝ) + 1)) = lam * (2 * (jsqMin q : ℝ) + 1) by
      field_simp]
    have hmin := jsqMin_le_jsqAvg q; rw [jsqAvg_def] at hmin
    have hmul := mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ 2 * lam)
    linarith [show (2 * lam) * ((jsqTotal q : ℝ) / (n : ℝ)) =
      (2 * lam / (n : ℝ)) * (jsqTotal q : ℝ) by ring]
  have hdep : mu * (∑ j : Fin n, if 0 < q j then
      jsqQuadLyapunov (q - Pi.single j 1) - jsqQuadLyapunov q else 0) ≤
      -2 * mu * (jsqTotal q : ℝ) + (n : ℝ) * mu := by
    have hle_sum : (∑ j : Fin n, if 0 < q j then
        jsqQuadLyapunov (q - Pi.single j 1) - jsqQuadLyapunov q else 0) ≤
        ∑ j : Fin n, (-2 * (q j : ℝ) + 1) :=
      Finset.sum_le_sum fun j _ ↦ by
        split_ifs with hj
        · rw [hdep_term j hj]
        · have h0 : q j = 0 := by omega
          simp [h0]
    have hmul := mul_le_mul_of_nonneg_left hle_sum hmu.le
    have hrhs : mu * (∑ j : Fin n, (-2 * (q j : ℝ) + 1)) =
        -2 * mu * (jsqTotal q : ℝ) + (n : ℝ) * mu := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_sum, ← jsqTotal_def]
      ring
    linarith
  have hn0 := hn.ne'
  rw [jsqDriftOp_def]
  calc (lam / ((jsqArgmin q).card : ℝ)) *
          (∑ i ∈ jsqArgmin q, (jsqQuadLyapunov (q + Pi.single i 1) - jsqQuadLyapunov q)) +
        mu * (∑ j : Fin n, if 0 < q j then
          jsqQuadLyapunov (q - Pi.single j 1) - jsqQuadLyapunov q else 0)
      ≤ ((2 * lam / (n : ℝ)) * (jsqTotal q : ℝ) + lam) +
          (-2 * mu * (jsqTotal q : ℝ) + (n : ℝ) * mu) := add_le_add harr hdep
    _ = -2 * (((n : ℝ) * mu - lam) / (n : ℝ)) * (jsqTotal q : ℝ) + (lam + (n : ℝ) * mu) := by
          field_simp; ring

/-- **Foster–Lyapunov positive recurrence of the JSQ Markov chain**: whenever `0 < lam`, `0 < mu`,
and `lam < n * mu`, every queue configuration `q : Fin n → ℕ` is positive recurrent under
`jsqKernel hlam hmu`. -/
theorem jsqKernel_isPositiveRecurrent {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) (q₀ : Fin n → ℕ) :
    (jsqKernel (n := n) hlam hmu).IsPositiveRecurrent q₀ := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set Λ : ℝ := lam + (n : ℝ) * mu
  have hΛ : 0 < Λ := add_pos hlam (mul_pos hn hmu)
  set δ : ℝ := 2 * (((n : ℝ) * mu - lam) / (n : ℝ))
  have hδ : 0 < δ := mul_pos two_pos (div_pos (sub_pos.mpr hstab) hn)
  set K : ℕ := Nat.floor (2 * Λ / δ) + 1
  set A : Set (Fin n → ℕ) := {q | jsqTotal q ≤ K}
  have hA_fin : A.Finite :=
    (Set.Finite.pi fun _ : Fin n ↦ Set.finite_Iic K).subset fun q hq i _ ↦
      (le_jsqTotal q i).trans hq
  let Venn : (Fin n → ℕ) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (jsqQuadLyapunov q)
  have hV_nn (q : Fin n → ℕ) : 0 ≤ jsqQuadLyapunov q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htop_eq (q : Fin n → ℕ) :
      (jsqKernel (n := n) hlam hmu).transitionOp Venn q =
        ENNReal.ofReal (∫ q', jsqQuadLyapunov q' ∂(jsqKernel (n := n) hlam hmu q)) := by
    rw [Kernel.transitionOp_apply, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_jsqKernel hlam hmu jsqQuadLyapunov q) (ae_of_all _ hV_nn)]
  refine Kernel.isPositiveRecurrent_of_foster (jsqKernel (n := n) hlam hmu) A hA_fin
    ⟨0, by simp [A]⟩ 1 zero_lt_one ENNReal.one_ne_top Venn (fun q hqA ↦ ?_)
    (fun a _ ↦ by rw [htop_eq a]; exact ENNReal.ofReal_ne_top) q₀
  have hqK : (K : ℝ) ≤ (jsqTotal q : ℝ) := by exact_mod_cast (not_le.mp hqA).le
  have h2Λ : 2 * Λ ≤ δ * (jsqTotal q : ℝ) := by
    have hlt : 2 * Λ / δ < (K : ℝ) := by
      dsimp only [K]; push_cast; exact Nat.lt_floor_add_one (2 * Λ / δ)
    linarith [(div_lt_iff₀ hδ).mp (hlt.trans_le hqK)]
  have hdrift_le : jsqDriftOp lam mu jsqQuadLyapunov q ≤ -Λ := by
    have h1 := jsqDriftOp_quadLyapunov_le hlam hmu q
    linarith [show -2 * (((n : ℝ) * mu - lam) / (n : ℝ)) * (jsqTotal q : ℝ) =
      -(δ * (jsqTotal q : ℝ)) by dsimp only [δ]; ring]
  have hint_le : 1 + ∫ q', jsqQuadLyapunov q' ∂(jsqKernel (n := n) hlam hmu q) ≤
      jsqQuadLyapunov q := by
    have hstep := integral_jsqKernel_sub_eq_jsqDriftOp_div hlam hmu jsqQuadLyapunov q
    linarith [(div_le_iff₀ hΛ).mpr (by linarith : jsqDriftOp lam mu jsqQuadLyapunov q ≤ -1 * Λ)]
  rw [htop_eq q, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (integral_nonneg hV_nn)]
  exact ENNReal.ofReal_le_ofReal hint_le

/-- Existence and uniqueness of the stationary probability measure of `jsqKernel hlam hmu`
in the stability region `lam < n * mu`. -/
theorem existsUnique_jsqKernel_invariant_probabilityMeasure {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) :
    ∃! ν : Measure (Fin n → ℕ),
      IsProbabilityMeasure ν ∧ (jsqKernel (n := n) hlam hmu).Invariant ν := by
  have hpr := jsqKernel_isPositiveRecurrent hlam hmu hstab 0
  exact ⟨(jsqKernel (n := n) hlam hmu).excursionProbMeasure 0,
    ⟨hpr.isProbabilityMeasure_excursionProbMeasure, hpr.invariant_excursionProbMeasure⟩,
    fun _ ⟨hprob, hinv⟩ ↦ by have := hprob; exact hinv.eq_excursionProbMeasure 0⟩

/-- Unique stationary probability measure `π_n` of the `n`-server continuous-time JSQ system
(totalized to `Measure.dirac 0` outside `0 < n ∧ 0 < lam ∧ 0 < mu ∧ lam < n * mu`). -/
def jsqStationaryMeasure (n : ℕ) (lam mu : ℝ) : Measure (Fin n → ℕ) :=
  if h : 0 < n ∧ 0 < lam ∧ 0 < mu ∧ lam < (n : ℝ) * mu then
    have : NeZero n := ⟨h.1.ne'⟩
    (jsqKernel (n := n) h.2.1 h.2.2.1).excursionProbMeasure 0
  else Measure.dirac 0

/-- Definitional expansion of `jsqStationaryMeasure`. -/
theorem jsqStationaryMeasure_def (n : ℕ) (lam mu : ℝ) :
    jsqStationaryMeasure n lam mu =
      if h : 0 < n ∧ 0 < lam ∧ 0 < mu ∧ lam < (n : ℝ) * mu then
        have : NeZero n := ⟨h.1.ne'⟩
        (jsqKernel (n := n) h.2.1 h.2.2.1).excursionProbMeasure 0
      else Measure.dirac 0 := by unfold jsqStationaryMeasure; rfl

/-- Outside the stability region, `jsqStationaryMeasure` reduces to `Measure.dirac 0`. -/
theorem jsqStationaryMeasure_of_not_stable {n : ℕ} {lam mu : ℝ}
    (h : ¬ (0 < n ∧ 0 < lam ∧ 0 < mu ∧ lam < (n : ℝ) * mu)) :
    jsqStationaryMeasure n lam mu = Measure.dirac 0 := by
  rw [jsqStationaryMeasure_def, dite_eq_right h]

/-- `jsqStationaryMeasure n lam mu` is a probability measure for all `(n, lam, mu)`. -/
instance instIsProbabilityMeasureJsqStationaryMeasure (n : ℕ) (lam mu : ℝ) :
    IsProbabilityMeasure (jsqStationaryMeasure n lam mu) := by
  rw [jsqStationaryMeasure_def]; split_ifs with h
  · have : NeZero n := ⟨h.1.ne'⟩
    exact (jsqKernel_isPositiveRecurrent h.2.1 h.2.2.1 h.2.2.2
      0).isProbabilityMeasure_excursionProbMeasure
  · infer_instance

/-- Stationarity (`Kernel.Invariant`) of `jsqStationaryMeasure` under `jsqKernel`. -/
theorem jsqStationaryMeasure_invariant {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu) :
    (jsqKernel (n := n) hlam hmu).Invariant (jsqStationaryMeasure n lam mu) := by
  rw [jsqStationaryMeasure_def, dite_eq_left ⟨NeZero.pos n, hlam, hmu, hstab⟩]
  exact (jsqKernel_isPositiveRecurrent hlam hmu hstab 0).invariant_excursionProbMeasure

/-- Uniqueness of `jsqStationaryMeasure` as the unique invariant probability measure of
`jsqKernel hlam hmu` when `lam < n * mu`. -/
theorem jsqStationaryMeasure_unique {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hstab : lam < (n : ℝ) * mu)
    {ν : Measure (Fin n → ℕ)} [IsProbabilityMeasure ν]
    (hν : (jsqKernel (n := n) hlam hmu).Invariant ν) :
    ν = jsqStationaryMeasure n lam mu :=
  hν.eq_of_isProbabilityMeasure (jsqStationaryMeasure_invariant hlam hmu hstab)

private lemma jsqKernel_map_perm {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (σ : Equiv.Perm (Fin n)) (q : Fin n → ℕ) :
    (jsqKernel (n := n) hlam hmu q).map (fun x i ↦ x (σ i)) =
      jsqKernel (n := n) hlam hmu (fun i ↦ q (σ i)) := by
  let T : (Fin n → ℕ) → (Fin n → ℕ) := fun x i ↦ x (σ i)
  have hT_meas : Measurable T := Measurable.of_discrete
  have his_iff (i k : Fin n) : i = σ.symm k ↔ σ i = k :=
    ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  have hmin : jsqMin (T q) = jsqMin q := le_antisymm
    (le_jsqMin_iff.mpr fun i ↦ by simpa [T] using jsqMin_le (T q) (σ.symm i))
    (le_jsqMin_iff.mpr fun i ↦ jsqMin_le q (σ i))
  have harg : jsqArgmin (T q) = (jsqArgmin q).map σ.symm.toEmbedding := by
    ext i; simp only [mem_jsqArgmin, Finset.mem_map_equiv, Equiv.symm_symm, T, hmin]
  have hcard : (jsqArgmin (T q)).card = (jsqArgmin q).card := by rw [harg, Finset.card_map]
  have hadd (k : Fin n) : T (q + Pi.single k 1) = T q + Pi.single (σ.symm k) 1 := funext fun i ↦ by
    simp only [T, Pi.add_apply]; congr 1
    by_cases his : i = σ.symm k
    · rw [(his_iff i k).mp his, his]; simp
    · simp [Pi.single_eq_of_ne (mt (his_iff i k).mpr his), Pi.single_eq_of_ne his]
  have hsub (k : Fin n) : T (if 0 < q k then q - Pi.single k 1 else q) =
      if 0 < (T q) (σ.symm k) then T q - Pi.single (σ.symm k) 1 else T q := by
    have hqk : (T q) (σ.symm k) = q k := by simp [T]
    rw [hqk]; split_ifs with hk
    · ext i; simp only [T, Pi.sub_apply]; congr 1
      by_cases his : i = σ.symm k
      · rw [(his_iff i k).mp his, his]; simp
      · simp [Pi.single_eq_of_ne (mt (his_iff i k).mpr his), Pi.single_eq_of_ne his]
    · rfl
  ext A hA
  have hdirac (w : ℝ) (z : Fin n → ℕ) :
      (ENNReal.ofReal w • Measure.dirac z) (T ⁻¹' A) =
        (ENNReal.ofReal w • Measure.dirac (T z)) A := by
    rw [smul_apply, smul_apply, Measure.dirac_apply' _ (hA.preimage hT_meas),
      Measure.dirac_apply' _ hA]; rfl
  change (jsqKernel (n := n) hlam hmu q).map T A = jsqKernel (n := n) hlam hmu (T q) A
  rw [Measure.map_apply hT_meas hA, jsqKernel_def, jsqKernel_def, hcard]
  simp only [add_apply, sum_apply]
  congr 1
  · rw [harg, Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hdirac, hadd k, Equiv.coe_toEmbedding]
  · rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hdirac, hsub (σ k), Equiv.symm_apply_apply]

/-- **Server-permutation invariance of the JSQ stationary distribution**: permuting server indices
by any `σ : Equiv.Perm (Fin n)` leaves `jsqStationaryMeasure n lam mu` unchanged. -/
theorem jsqStationaryMeasure_map_perm (n : ℕ) (lam mu : ℝ) (σ : Equiv.Perm (Fin n)) :
    (jsqStationaryMeasure n lam mu).map (fun q i ↦ q (σ i)) = jsqStationaryMeasure n lam mu := by
  let T : (Fin n → ℕ) → (Fin n → ℕ) := fun q i ↦ q (σ i)
  have hT_meas : Measurable T := Measurable.of_discrete
  change (jsqStationaryMeasure n lam mu).map T = jsqStationaryMeasure n lam mu
  by_cases h : 0 < n ∧ 0 < lam ∧ 0 < mu ∧ lam < (n : ℝ) * mu
  · obtain ⟨hn, hlam, hmu, hstab⟩ := h
    have : NeZero n := ⟨hn.ne'⟩
    set ν := jsqStationaryMeasure n lam mu
    have hν_inv := jsqStationaryMeasure_invariant hlam hmu hstab
    have : IsProbabilityMeasure (ν.map T) :=
      ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine jsqStationaryMeasure_unique hlam hmu hstab ?_
    rw [Kernel.Invariant]
    ext A hA
    rw [Measure.bind_apply hA (jsqKernel hlam hmu).aemeasurable,
      MeasureTheory.lintegral_map ((jsqKernel hlam hmu).measurable_coe hA) hT_meas]
    have hpt (q : Fin n → ℕ) : jsqKernel (n := n) hlam hmu (T q) A =
        jsqKernel (n := n) hlam hmu q (T ⁻¹' A) := by
      rw [← jsqKernel_map_perm hlam hmu σ q, Measure.map_apply hT_meas hA]
    simp_rw [hpt]
    rw [← Measure.bind_apply (hA.preimage hT_meas) (jsqKernel hlam hmu).aemeasurable,
      hν_inv.def, Measure.map_apply hT_meas hA]
  · rw [jsqStationaryMeasure_of_not_stable h]
    ext A hA
    rw [Measure.map_apply hT_meas hA, Measure.dirac_apply' _ (hA.preimage hT_meas),
      Measure.dirac_apply' _ hA]; rfl

private lemma jsqTotal_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin n → ℕ) :
    jsqTotal (fun k ↦ q (σ k)) = jsqTotal q := by
  rw [jsqTotal_def, jsqTotal_def]; exact Equiv.sum_comp σ q

private lemma jsqPerp_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin n → ℕ) (i : Fin n) :
    jsqPerp (fun k ↦ q (σ k)) i = jsqPerp q (σ i) := by
  simp [jsqPerp_def, jsqAvg_def, jsqTotal_comp_perm]

/-- Coordinate exchangeability for joint functions of `(q i, jsqPerp q i)` under
`jsqStationaryMeasure`. -/
theorem jsqStationaryMeasure_integral_coord_perp_eq (n : ℕ) (lam mu : ℝ)
    (g : ℕ → ℝ → ℝ) (i j : Fin n) :
    (Integrable (fun q ↦ g (q i) (jsqPerp q i)) (jsqStationaryMeasure n lam mu) ↔
      Integrable (fun q ↦ g (q j) (jsqPerp q j)) (jsqStationaryMeasure n lam mu)) ∧
    ∫ q, g (q i) (jsqPerp q i) ∂(jsqStationaryMeasure n lam mu) =
      ∫ q, g (q j) (jsqPerp q j) ∂(jsqStationaryMeasure n lam mu) := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  let T : (Fin n → ℕ) → (Fin n → ℕ) := fun q k ↦ q (σ k)
  have hmap := jsqStationaryMeasure_map_perm n lam mu σ
  let F : (Fin n → ℕ) → ℝ := fun q ↦ g (q i) (jsqPerp q i)
  have hcomp : F ∘ T = fun q ↦ g (q j) (jsqPerp q j) := funext fun q ↦ by
    simp [F, T, σ, jsqPerp_comp_perm]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← hmap]
    rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable, hcomp]
  · conv_lhs => rw [← hmap]
    rw [integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    exact congrArg (∫ q, · q ∂_) hcomp

/-- Coordinate exchangeability for joint functions of `(q i, jsqTotal q)` under
`jsqStationaryMeasure`. -/
theorem jsqStationaryMeasure_integral_coord_total_eq (n : ℕ) (lam mu : ℝ)
    (g : ℕ → ℕ → ℝ) (i j : Fin n) :
    ∫ q, g (q i) (jsqTotal q) ∂(jsqStationaryMeasure n lam mu) =
      ∫ q, g (q j) (jsqTotal q) ∂(jsqStationaryMeasure n lam mu) := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  have hmap := jsqStationaryMeasure_map_perm n lam mu σ
  conv_lhs => rw [← hmap]
  rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  congr 1; ext q; simp [σ, jsqTotal_comp_perm]

/-- Server-coordinate marginal probabilities agree across all servers `i, j : Fin n`. -/
theorem jsqStationaryMeasure_real_coord_eq (n : ℕ) (lam mu : ℝ) (i j : Fin n) (k : ℕ) :
    (jsqStationaryMeasure n lam mu).real {q | q i = k} =
      (jsqStationaryMeasure n lam mu).real {q | q j = k} := by
  have h := jsqStationaryMeasure_integral_coord_total_eq n lam mu
    (fun m _ ↦ if m = k then 1 else 0) i j
  have hind (m : Fin n) : (fun q : Fin n → ℕ ↦ if q m = k then (1 : ℝ) else 0) =
      {q : Fin n → ℕ | q m = k}.indicator 1 := funext fun q ↦ by simp [Set.indicator]
  simpa only [hind, integral_indicator_one MeasurableSet.of_discrete] using h

/-! ### 4. Finite-Support `t`-Step Law and Automatic Integrability from Empty State -/

/-- Starting from the empty queue `0`, the `t`-step JSQ distribution assigns zero mass to states
with `jsqTotal q > t`. -/
theorem jsqKernel_pow_comp_dirac_zero_gt_eq_zero {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (t : ℕ) :
    (((jsqKernel (n := n) hlam hmu ^ t : Kernel (Fin n → ℕ) (Fin n → ℕ)) ∘ₘ
      Measure.dirac 0)) {q | t < jsqTotal q} = 0 := by
  induction t with
  | zero =>
    rw [pow_zero, Kernel.one_def, Measure.id_comp,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  | succ t ih =>
    rw [Nat.add_comm t 1, Kernel.pow_add, pow_one, ← Measure.comp_assoc,
      Measure.bind_apply MeasurableSet.of_discrete (jsqKernel hlam hmu).aemeasurable]
    have hstep_zero {q : Fin n → ℕ} (hq : jsqTotal q ≤ t) :
        jsqKernel (n := n) hlam hmu q {q' | 1 + t < jsqTotal q'} = 0 := by
      rw [jsqKernel_def, add_apply, sum_apply, sum_apply]
      have h1 : ∑ i ∈ jsqArgmin q,
          (ENNReal.ofReal (lam / (((jsqArgmin q).card : ℝ) * (lam + (n : ℝ) * mu))) •
            Measure.dirac (q + Pi.single i 1)) {q' | 1 + t < jsqTotal q'} = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
            Set.indicator_apply, Set.mem_ofPred_eq, jsqTotal_add_single]
          rw [ite_eq_right (by omega), smul_zero]
      have h2 : ∑ j : Fin n,
          (ENNReal.ofReal (mu / (lam + (n : ℝ) * mu)) •
            Measure.dirac (if 0 < q j then q - Pi.single j 1 else q))
              {q' | 1 + t < jsqTotal q'} = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
            Set.indicator_apply, Set.mem_ofPred_eq]
          have hle : jsqTotal (if 0 < q j then q - Pi.single j 1 else q) ≤ 1 + t := by
            split_ifs with hj
            · rw [jsqTotal_sub_single hj]; omega
            · omega
          rw [ite_eq_right (by omega), smul_zero]
      rw [h1, h2, add_zero]
    refine (lintegral_eq_zero_iff ((jsqKernel hlam hmu).measurable_coe
      MeasurableSet.of_discrete)).mpr ?_
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun q hq ↦ ?_) ih
    simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hq ⊢
    by_contra! hle
    exact hq (hstep_zero hle)

/-- Every function `f : (Fin n → ℕ) → ℝ` is integrable under the `t`-step JSQ distribution started
from `0` for every `t : ℕ`. -/
theorem integrable_jsqKernel_pow_comp_dirac_zero {n : ℕ} [NeZero n] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (f : (Fin n → ℕ) → ℝ) (t : ℕ) :
    Integrable f (((jsqKernel (n := n) hlam hmu ^ t : Kernel (Fin n → ℕ) (Fin n → ℕ)) ∘ₘ
      Measure.dirac 0)) := by
  have hfin : {q : Fin n → ℕ | jsqTotal q ≤ t}.Finite :=
    (Set.Finite.pi fun _ : Fin n ↦ Set.finite_Iic t).subset fun q hq i _ ↦
      (le_jsqTotal q i).trans hq
  let M : ℝ := ∑ q ∈ hfin.toFinset, ‖f q‖
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable M ?_
  rw [ae_iff]
  refine measure_mono_null (fun q hq ↦ ?_) (jsqKernel_pow_comp_dirac_zero_gt_eq_zero hlam hmu t)
  simp only [Set.mem_ofPred_eq] at hq ⊢
  by_contra! hle
  exact hq (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (hfin.mem_toFinset.mpr hle))

end Papers.arxiv_2306_10187

end

end
