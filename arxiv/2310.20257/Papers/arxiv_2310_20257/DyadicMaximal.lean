module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Aistleitner, Lorenz Frühwirth,
   Joscha Prochno, "Diophantine conditions in the law of the iterated logarithm for lacunary
   systems", arXiv:2310.20257, https://arxiv.org/abs/2310.20257, DOI:
   https://doi.org/10.1007/s00440-024-01272-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2310_20257.LacunaryChernoff

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Dyadic-Tree Chaining Maximal Inequality for Lacunary Cosine Sums

This module develops the binary dyadic-tree interval decomposition and dyadic-tree chaining maximal
tail inequalities for Hadamard lacunary cosine sums `∑ k, cos(2π a_k x)` on `[0, 1]` and on
equipartition cells `[b / D, (b + 1) / D]`, building on the sharp two-sided Chernoff bounds in
`Papers.arxiv_2310_20257.LacunaryChernoff` and supporting Section 4 of Christoph Aistleitner,
Lorenz Frühwirth, and Joscha Prochno, *Diophantine conditions in the law of the iterated logarithm
for lacunary systems* (`arXiv:2310.20257`, `LiL_Lacunary.tex`).

## Main declarations

* `Papers.arxiv_2310_20257.binary_decomp_Ioc`: exact binary decomposition of `Finset.Ioc M (M +
  k)`
  (`k < 2 ^ r`) into disjoint dyadic blocks at distinct levels `s < r` with node index
  `j s < 2 ^ (r - s)`.
* `Papers.arxiv_2310_20257.lacunaryCosSum_maximal_tail`: dyadic-tree chaining maximal tail
  inequality on `[0, 1]` giving
  `volume.real {x ∈ [0, 1] | ∃ k ≤ 2 ^ r, λ ≤ |∑_{i ∈ Ioc M (M + k)} cos(2π a_i x)|}`
  bounded by `140 * exp(-λ² / (512 * 2^r))`.
* `Papers.arxiv_2310_20257.exists_lacunaryCosSum_maximal_tail`: existential form depending only
  on
  the Hadamard gap ratio `q > 1`.
* `Papers.arxiv_2310_20257.lacunaryCosSum_maximal_tail_Icc_div`: equipartition-cell rescaling on
  `[b / D, (b + 1) / D]` whenever `D ∣ a_i` for `i ∈ Ioc M (M + 2 ^ r)`.
* `Papers.arxiv_2310_20257.exists_dyadicMaximal_witness`: concrete nontrivial dyadic witness
  (`a_k = 2 ^ k`, `q = 2`) verifying simultaneous satisfiability of all hypotheses and bound
  `< 1 / 2`.

## Source correspondence

* `LiL_Lacunary.tex`:
  - Section 4 (`\label{erd-gal-2}`):
    `Papers.arxiv_2310_20257.binary_decomp_Ioc`,
    `Papers.arxiv_2310_20257.lacunaryCosSum_maximal_tail`,
    `Papers.arxiv_2310_20257.exists_lacunaryCosSum_maximal_tail`,
    `Papers.arxiv_2310_20257.lacunaryCosSum_maximal_tail_Icc_div`,
    `Papers.arxiv_2310_20257.exists_dyadicMaximal_witness`.

## Formalization notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_20257

/-- **Binary Dyadic-Tree Interval Decomposition**: for every `M r k : ℕ` with `k < 2 ^ r` and every
`f : ℕ → ℝ`, there exist a level subset `S ⊆ Finset.range r` and node indices `j : ℕ → ℕ` with
`j s < 2 ^ (r - s)` for all `s ∈ S` such that
`∑ i ∈ Ioc M (M + k), f i = ∑ s ∈ S, ∑ i ∈ Ioc (M + j s * 2 ^ s) (M + (j s + 1) * 2 ^ s), f i`. -/
theorem binary_decomp_Ioc (M r : ℕ) {k : ℕ} (hk : k < 2 ^ r) (f : ℕ → ℝ) :
    ∃ (S : Finset ℕ) (j : ℕ → ℕ),
      S ⊆ Finset.range r ∧
      (∀ s ∈ S, j s < 2 ^ (r - s)) ∧
      ∑ i ∈ Finset.Ioc M (M + k), f i =
        ∑ s ∈ S, ∑ i ∈ Finset.Ioc (M + j s * 2 ^ s) (M + (j s + 1) * 2 ^ s), f i := by
  classical
  induction r generalizing M k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨∅, fun _ ↦ 0, Finset.empty_subset _, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
  | succ m ih =>
    by_cases hbit : k < 2 ^ m
    · obtain ⟨S, j, hS, hj, hsum⟩ := ih M hbit
      refine ⟨S, j, hS.trans (Finset.range_mono (Nat.le_succ m)), fun s hs ↦ ?_, hsum⟩
      exact lt_of_lt_of_le (hj s hs) (Nat.pow_le_pow_right (by decide) (by omega))
    · push Not at hbit
      have hk_sub : k - 2 ^ m < 2 ^ m := by rw [pow_succ] at hk; omega
      obtain ⟨S, j, hS, hj, hsum⟩ := ih (M + 2 ^ m) hk_sub
      have hm_notMem : m ∉ S := fun hmS ↦ (Finset.mem_range.mp (hS hmS)).false
      let j' : ℕ → ℕ := fun s ↦ if s = m then 0 else 2 ^ (m - s) + j s
      refine ⟨insert m S, j', ?_, ?_, ?_⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hsS
        · exact Finset.mem_range.mpr (Nat.lt_succ_self s)
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hS hsS)))
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hsS
        · dsimp [j']; simp only [↓reduceIte, Nat.add_sub_cancel_left, pow_one]; omega
        · have hsm : s < m := Finset.mem_range.mp (hS hsS)
          dsimp [j']; rw [ite_eq_right hsm.ne, show m + 1 - s = (m - s) + 1 by omega, pow_succ]
          have := hj s hsS; omega
      · have hsplit : Finset.Ioc M (M + k) =
            Finset.Ioc M (M + 2 ^ m) ∪ Finset.Ioc (M + 2 ^ m) ((M + 2 ^ m) + (k - 2 ^ m)) := by
          ext i; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Ioc M (M + 2 ^ m))
            (Finset.Ioc (M + 2 ^ m) ((M + 2 ^ m) + (k - 2 ^ m))) :=
          Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
            have := Finset.mem_Ioc.mp hi1; have := Finset.mem_Ioc.mp hi2; omega
        rw [hsplit, Finset.sum_union hdisj, hsum, Finset.sum_insert hm_notMem]
        have hhead : ∑ i ∈ Finset.Ioc (M + j' m * 2 ^ m) (M + (j' m + 1) * 2 ^ m), f i =
            ∑ i ∈ Finset.Ioc M (M + 2 ^ m), f i := by dsimp [j']; simp
        have htail : ∑ s ∈ S, ∑ i ∈ Finset.Ioc (M + j' s * 2 ^ s) (M + (j' s + 1) * 2 ^ s), f i =
            ∑ s ∈ S, ∑ i ∈ Finset.Ioc (M + 2 ^ m + j s * 2 ^ s)
              (M + 2 ^ m + (j s + 1) * 2 ^ s), f i := by
          refine Finset.sum_congr rfl fun s hsS ↦ ?_
          have hsm : s < m := Finset.mem_range.mp (hS hsS)
          have h2m : 2 ^ (m - s) * 2 ^ s = 2 ^ m := by rw [← pow_add]; congr 1; omega
          have hlo : M + j' s * 2 ^ s = M + 2 ^ m + j s * 2 ^ s := by
            dsimp [j']; rw [ite_eq_right hsm.ne, add_mul, h2m, add_assoc]
          have hhi : M + (j' s + 1) * 2 ^ s = M + 2 ^ m + (j s + 1) * 2 ^ s := by
            dsimp [j']; rw [ite_eq_right hsm.ne, add_assoc (2 ^ (m - s)), add_mul, h2m, add_assoc]
          rw [hlo, hhi]
        rw [hhead, htail]

private lemma sum_dyadic_weights_le_half (r s₀ : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ s ∈ (Finset.range r).filter (fun s ↦ s₀ < s),
      (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ (r - 1 - s) * lam ≤ lam / 2 := by
  have hsub : ∑ s ∈ (Finset.range r).filter (fun s ↦ s₀ < s), (3 / 4 : ℝ) ^ (r - 1 - s) ≤
      ∑ s ∈ Finset.range r, (3 / 4 : ℝ) ^ (r - 1 - s) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  have hbij : ∑ s ∈ Finset.range r, (3 / 4 : ℝ) ^ (r - 1 - s) =
      ∑ d ∈ Finset.range r, (3 / 4 : ℝ) ^ d := by
    refine Finset.sum_bij (fun s _ ↦ r - 1 - s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro s hs; rw [Finset.mem_range] at hs ⊢; omega
    · intro s₁ hs₁ s₂ hs₂ _; rw [Finset.mem_range] at hs₁ hs₂; omega
    · intro d hd; rw [Finset.mem_range] at hd
      exact ⟨r - 1 - d, Finset.mem_range.mpr (by omega), by omega⟩
  have hsum_le : ∑ d ∈ Finset.range r, (3 / 4 : ℝ) ^ d ≤ 4 := by
    rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1) r,
      show ((3 / 4 : ℝ) ^ r - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ r) by ring]
    have : 0 ≤ (3 / 4 : ℝ) ^ r := by positivity
    linarith
  have hfac : ∑ s ∈ (Finset.range r).filter (fun s ↦ s₀ < s),
      (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ (r - 1 - s) * lam =
      (1 / 8 : ℝ) * lam *
        (∑ s ∈ (Finset.range r).filter (fun s ↦ s₀ < s), (3 / 4 : ℝ) ^ (r - 1 - s)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac]
  have hle4 := hsub.trans (hbij.trans_le hsum_le)
  linarith [mul_le_mul_of_nonneg_left hle4 (by positivity : 0 ≤ (1 / 8 : ℝ) * lam)]

private lemma one_add_div_eight_le_pow_nine_eighths (d : ℕ) :
    (1 : ℝ) + (d : ℝ) / 8 ≤ (9 / 8 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hmul : ((1 : ℝ) + (d : ℝ) / 8) * (9 / 8 : ℝ) ≤ (9 / 8 : ℝ) ^ d * (9 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_right ih (by norm_num)
    linarith

private lemma level_tail_exp_bound {r s : ℕ} (hs_lt : s < r)
    {lam : ℝ} (h1024 : 1024 * (2 : ℝ) ^ r ≤ lam ^ 2) :
    (2 : ℝ) ^ (r - s) * (4 * Real.exp (-(3 / 4 : ℝ) *
      ((1 / 8 : ℝ) * (3 / 4 : ℝ) ^ (r - 1 - s) * lam) ^ 2 / (2 : ℝ) ^ s)) ≤
      8 * ((2 / Real.exp 1) ^ (r - 1 - s)) *
        Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) := by
  set d : ℕ := r - 1 - s
  have hrs_eq : r - s = d + 1 := by omega
  have h2r_eq : (2 : ℝ) ^ r = (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ s := by
    rw [← pow_add]; congr 1; omega
  set u : ℝ := lam ^ 2 / (2 : ℝ) ^ r
  have hu_ge : 1024 ≤ u := (le_div_iff₀ (by positivity)).mpr h1024
  have hexp_eq : -(3 / 4 : ℝ) *
      ((1 / 8 : ℝ) * (3 / 4 : ℝ) ^ d * lam) ^ 2 / (2 : ℝ) ^ s =
      -(3 / 128 : ℝ) * (9 / 8 : ℝ) ^ d * u := by
    have h2s_ne : (2 : ℝ) ^ s ≠ 0 := by positivity
    have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    have h1 : ((1 / 8 : ℝ) * (3 / 4 : ℝ) ^ d * lam) ^ 2 =
        (1 / 64 : ℝ) * (9 / 16 : ℝ) ^ d * lam ^ 2 := by
      calc ((1 / 8 : ℝ) * (3 / 4 : ℝ) ^ d * lam) ^ 2
          = (1 / 64 : ℝ) * (((3 / 4 : ℝ) ^ 2) ^ d) * lam ^ 2 := by
              rw [← pow_mul, mul_comm 2 d, pow_mul]; ring
        _ = (1 / 64 : ℝ) * (9 / 16 : ℝ) ^ d * lam ^ 2 := by norm_num
    have hpow_98 : (9 / 16 : ℝ) ^ d * (2 : ℝ) ^ (d + 1) = 2 * (9 / 8 : ℝ) ^ d := by
      rw [pow_succ', ← mul_assoc, mul_comm ((9 / 16 : ℝ) ^ d) 2, mul_assoc, ← mul_pow]; norm_num
    dsimp [u]; rw [h1, h2r_eq]
    calc
      -(3 / 4 : ℝ) * (1 / 64 * (9 / 16) ^ d * lam ^ 2) / (2 : ℝ) ^ s
        = -(3 / 256 : ℝ) * ((9 / 16 : ℝ) ^ d * (2 : ℝ) ^ (d + 1)) *
            (lam ^ 2 / ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ s)) := by field_simp; ring
      _ = -(3 / 128 : ℝ) * (9 / 8 : ℝ) ^ d *
            (lam ^ 2 / ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ s)) := by rw [hpow_98]; ring
  have hbern := one_add_div_eight_le_pow_nine_eighths d
  have hexp_le : -(3 / 128 : ℝ) * (9 / 8 : ℝ) ^ d * u ≤ -(d : ℝ) - u / 512 := by
    have h98_ge1 : (1 : ℝ) ≤ (9 / 8 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hu_nn : 0 ≤ u := by linarith
    have hp1 : u / 512 ≤ (1 / 512 : ℝ) * (9 / 8 : ℝ) ^ d * u := by nlinarith
    have hp2 : (d : ℝ) ≤ (11 / 512 : ℝ) * (9 / 8 : ℝ) ^ d * u := by
      have hprod : (1 + (d : ℝ) / 8) * 1024 ≤ (9 / 8 : ℝ) ^ d * u :=
        mul_le_mul hbern hu_ge (by norm_num) (by positivity)
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    linarith
  have he_pow : ((Real.exp 1)⁻¹) ^ d = Real.exp (-(d : ℝ)) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul, mul_neg, mul_one]
  rw [hrs_eq, hexp_eq]
  calc
    (2 : ℝ) ^ (d + 1) * (4 * Real.exp (-(3 / 128 : ℝ) * (9 / 8 : ℝ) ^ d * u))
      = 8 * (2 : ℝ) ^ d * Real.exp (-(3 / 128 : ℝ) * (9 / 8 : ℝ) ^ d * u) := by
          rw [pow_succ']; ring
    _ ≤ 8 * (2 : ℝ) ^ d * Real.exp (-(d : ℝ) - u / 512) := by gcongr
    _ = 8 * ((2 : ℝ) ^ d * ((Real.exp 1)⁻¹) ^ d) * Real.exp (-u / 512) := by
          rw [sub_eq_add_neg, Real.exp_add, ← he_pow, neg_div]; ring
    _ = 8 * ((2 / Real.exp 1) ^ d) * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) := by
          rw [← mul_pow, ← div_eq_mul_inv]
          congr 2; dsimp [u]; ring

/-- **Dyadic-Tree Chaining Maximal Inequality on `[0, 1]`**: given `N₀, c₀` satisfying the
`(1 - η)` Chernoff bound at `η = 1 / 4` (exponent `-(3 / 4) λ² / n`), for any `M r s₀ : ℕ` with
`s₀ ≤ r` and any `λ > 0` satisfying `N₀ ≤ 2 ^ s₀`,
`4 * 2 ^ s₀ ≤ λ ≤ c₀ * (4 / 3) ^ (r - s₀) * 2 ^ s₀`, and `1024 * 2 ^ r ≤ λ ^ 2`, the Lebesgue
measure of `{x ∈ [0, 1] | ∃ k ≤ 2 ^ r, λ ≤ |∑_{i ∈ Ioc M (M + k)} cos(2π a_i x)|}` is bounded by
`140 * exp(-λ² / (512 * 2^r))`. -/
theorem lacunaryCosSum_maximal_tail {a : ℕ → ℕ} {N₀ : ℕ} {c₀ : ℝ}
    (hchern : ∀ (M' n : ℕ), N₀ ≤ n → ∀ {lam' : ℝ}, 0 < lam' → lam' ≤ c₀ * (n : ℝ) →
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
          lam' ≤ |∑ i ∈ Finset.Ioc M' (M' + n), Real.cos (2 * Real.pi * (a i : ℝ) * x)|} ≤
        4 * Real.exp (-(3 / 4 : ℝ) * lam' ^ 2 / (n : ℝ)))
    (M r s₀ : ℕ) (hs₀ : s₀ ≤ r) {lam : ℝ}
    (hrN : N₀ ≤ 2 ^ s₀)
    (hlam_lo : 4 * (2 : ℝ) ^ s₀ ≤ lam)
    (hlam_hi : lam ≤ c₀ * (4 / 3 : ℝ) ^ (r - s₀) * (2 : ℝ) ^ s₀)
    (hlam_sq : 1024 * (2 : ℝ) ^ r ≤ lam ^ 2) :
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
        ∃ k ≤ 2 ^ r,
          lam ≤ |∑ i ∈ Finset.Ioc M (M + k), Real.cos (2 * Real.pi * (a i : ℝ) * x)|} ≤
      140 * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) := by
  classical
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have hc₀_pos : 0 < c₀ := by
    have hp : 0 < (4 / 3 : ℝ) ^ (r - s₀) * (2 : ℝ) ^ s₀ := by positivity
    exact pos_of_mul_pos_left (by linarith : 0 < c₀ * ((4 / 3 : ℝ) ^ (r - s₀) * (2 : ℝ) ^ s₀)) hp.le
  let H : Finset ℕ := (Finset.range r).filter (fun s ↦ s₀ < s)
  let w : ℕ → ℝ := fun s ↦ (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ (r - 1 - s) * lam
  let E_top : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 |
    lam ≤ |∑ i ∈ Finset.Ioc M (M + 2 ^ r), Real.cos (2 * Real.pi * (a i : ℝ) * x)|}
  let E_node : ℕ → ℕ → Set ℝ := fun s j ↦ {x ∈ Set.Icc (0 : ℝ) 1 |
    w s ≤ |∑ i ∈ Finset.Ioc (M + j * 2 ^ s) (M + (j + 1) * 2 ^ s),
      Real.cos (2 * Real.pi * (a i : ℝ) * x)|}
  have hsub : {x ∈ Set.Icc (0 : ℝ) 1 |
        ∃ k ≤ 2 ^ r,
          lam ≤ |∑ i ∈ Finset.Ioc M (M + k), Real.cos (2 * Real.pi * (a i : ℝ) * x)|} ⊆
      E_top ∪ ⋃ s ∈ H, ⋃ j ∈ Finset.range (2 ^ (r - s)), E_node s j := by
    intro x ⟨hxI, k, hk_le, hklam⟩
    rcases lt_or_eq_of_le hk_le with hk_lt | rfl
    · refine Or.inr ?_
      obtain ⟨S, j_fn, hS_sub, hj_lt, hdecomp⟩ :=
        binary_decomp_Ioc M r hk_lt (fun i ↦ Real.cos (2 * Real.pi * (a i : ℝ) * x))
      by_contra hnot
      simp only [Set.mem_iUnion, Finset.mem_range, not_exists] at hnot
      have hhigh_lt : ∀ s ∈ S.filter (fun s ↦ s₀ < s),
          |∑ i ∈ Finset.Ioc (M + j_fn s * 2 ^ s) (M + (j_fn s + 1) * 2 ^ s),
            Real.cos (2 * Real.pi * (a i : ℝ) * x)| < w s := fun s hs_mem ↦ by
        have hsS := (Finset.mem_filter.mp hs_mem).1
        have hsH : s ∈ H := Finset.mem_filter.mpr ⟨hS_sub hsS, (Finset.mem_filter.mp hs_mem).2⟩
        have hn_mem := hnot s hsH (j_fn s) (hj_lt s hsS)
        simpa only [E_node, Set.mem_ofPred_eq, hxI, true_and, not_le] using hn_mem
      have hlow_lt : ∑ s ∈ S.filter (· ≤ s₀),
          |∑ i ∈ Finset.Ioc (M + j_fn s * 2 ^ s) (M + (j_fn s + 1) * 2 ^ s),
            Real.cos (2 * Real.pi * (a i : ℝ) * x)| < lam / 2 := by
        have hsum_strict : ∑ s ∈ (Finset.range r).filter (· ≤ s₀), (2 : ℝ) ^ s <
            2 * (2 : ℝ) ^ s₀ := by
          have hsub_r : (Finset.range r).filter (· ≤ s₀) ⊆ Finset.range (s₀ + 1) := fun s hs ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2)
          have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_r
            (f := fun s ↦ (2 : ℝ) ^ s) fun _ _ _ ↦ by positivity
          have hgeom := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (s₀ + 1)
          have hlt2 : ((2 : ℝ) ^ (s₀ + 1) - 1) / (2 - 1) < 2 * (2 : ℝ) ^ s₀ := by
            rw [pow_succ']; linarith
          linarith
        calc
          ∑ s ∈ S.filter (· ≤ s₀),
              |∑ i ∈ Finset.Ioc (M + j_fn s * 2 ^ s) (M + (j_fn s + 1) * 2 ^ s),
                Real.cos (2 * Real.pi * (a i : ℝ) * x)|
            ≤ ∑ s ∈ S.filter (· ≤ s₀), (2 : ℝ) ^ s := Finset.sum_le_sum fun s _ ↦ by
              calc
                |∑ i ∈ Finset.Ioc (M + j_fn s * 2 ^ s) (M + (j_fn s + 1) * 2 ^ s),
                    Real.cos (2 * Real.pi * (a i : ℝ) * x)|
                  ≤ ∑ _i ∈ Finset.Ioc (M + j_fn s * 2 ^ s) (M + (j_fn s + 1) * 2 ^ s), (1 : ℝ) :=
                      (Finset.abs_sum_le_sum_abs _ _).trans
                        (Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _)
                _ = (2 : ℝ) ^ s := by
                      have hhi : M + (j_fn s + 1) * 2 ^ s = (M + j_fn s * 2 ^ s) + 2 ^ s := by ring
                      rw [hhi, Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left]
                      simp
          _ ≤ ∑ s ∈ (Finset.range r).filter (· ≤ s₀), (2 : ℝ) ^ s :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun s hs ↦ Finset.mem_filter.mpr
                  ⟨hS_sub (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩)
                fun _ _ _ ↦ by positivity
          _ < 2 * (2 : ℝ) ^ s₀ := hsum_strict
          _ ≤ lam / 2 := by linarith
      have hhigh_sum_le : ∑ s ∈ S.filter (fun s ↦ s₀ < s),
          |∑ i ∈ Finset.Ioc (M + j_fn s * 2 ^ s) (M + (j_fn s + 1) * 2 ^ s),
            Real.cos (2 * Real.pi * (a i : ℝ) * x)| ≤ lam / 2 :=
        (Finset.sum_le_sum fun s hs ↦ (hhigh_lt s hs).le).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg
            (fun s hs ↦ Finset.mem_filter.mpr
              ⟨hS_sub (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩)
            fun s _ _ ↦ by dsimp [w]; positivity).trans
            (sum_dyadic_weights_le_half r s₀ hlam_pos.le))
      have hS_part : S = S.filter (· ≤ s₀) ∪ S.filter (fun s ↦ s₀ < s) := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hs ↦ (le_or_gt s s₀).imp (fun h ↦ ⟨hs, h⟩) (fun h ↦ ⟨hs, h⟩),
          fun h ↦ h.elim And.left And.left⟩
      have hdisj_part : Disjoint (S.filter (· ≤ s₀)) (S.filter (fun s ↦ s₀ < s)) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦
          not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have htot_le : |∑ i ∈ Finset.Ioc M (M + k), Real.cos (2 * Real.pi * (a i : ℝ) * x)| ≤
          (∑ s ∈ S.filter (· ≤ s₀),
            |∑ i ∈ Finset.Ioc (M + j_fn s * 2 ^ s) (M + (j_fn s + 1) * 2 ^ s),
              Real.cos (2 * Real.pi * (a i : ℝ) * x)|) +
          (∑ s ∈ S.filter (fun s ↦ s₀ < s),
            |∑ i ∈ Finset.Ioc (M + j_fn s * 2 ^ s) (M + (j_fn s + 1) * 2 ^ s),
              Real.cos (2 * Real.pi * (a i : ℝ) * x)|) := by
        rw [hdecomp]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        conv_lhs => rw [hS_part]
        exact Finset.sum_union hdisj_part
      linarith
    · exact Or.inl ⟨hxI, hklam⟩
  have hIcc_ne_top : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  have hfin_rhs : volume (E_top ∪ ⋃ s ∈ H, ⋃ j ∈ Finset.range (2 ^ (r - s)), E_node s j) ≠ ⊤ := by
    refine measure_ne_top_of_subset ?_ hIcc_ne_top
    intro x hx; rcases hx with hx1 | hx2
    · exact hx1.1
    · simp only [Set.mem_iUnion] at hx2; obtain ⟨_, _, _, _, hxj⟩ := hx2; exact hxj.1
  have htop_bound : volume.real E_top ≤ 4 * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) := by
    have hn_top : N₀ ≤ 2 ^ r := hrN.trans (Nat.pow_le_pow_right (by decide) hs₀)
    have hpow_le_2r : (4 / 3 : ℝ) ^ (r - s₀) * (2 : ℝ) ^ s₀ ≤ (2 : ℝ) ^ r := by
      calc (4 / 3 : ℝ) ^ (r - s₀) * (2 : ℝ) ^ s₀ ≤ (2 : ℝ) ^ (r - s₀) * (2 : ℝ) ^ s₀ := by
            gcongr; norm_num
        _ = (2 : ℝ) ^ r := by rw [← pow_add, Nat.sub_add_cancel hs₀]
    have hlam_top : lam ≤ c₀ * ((2 ^ r : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact hlam_hi.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow_le_2r hc₀_pos.le)
    have hc := hchern M (2 ^ r) hn_top hlam_pos hlam_top
    rw [Nat.cast_pow, Nat.cast_ofNat] at hc
    refine hc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hdiff : -lam ^ 2 / (512 * (2 : ℝ) ^ r) - (-(3 / 4 : ℝ) * lam ^ 2 / (2 : ℝ) ^ r) =
        (383 / 512 : ℝ) * (lam ^ 2 / (2 : ℝ) ^ r) := by field_simp; ring
    linarith [show 0 ≤ (383 / 512 : ℝ) * (lam ^ 2 / (2 : ℝ) ^ r) by positivity]
  have hnode_bound : ∀ s ∈ H, ∀ j ∈ Finset.range (2 ^ (r - s)),
      volume.real (E_node s j) ≤ 4 * Real.exp (-(3 / 4 : ℝ) * (w s) ^ 2 / (2 : ℝ) ^ s) := by
    intro s hsH j _
    have hs_lt : s < r := Finset.mem_range.mp (Finset.mem_filter.mp hsH).1
    have hs_gt : s₀ < s := (Finset.mem_filter.mp hsH).2
    have hn_s : N₀ ≤ 2 ^ s := hrN.trans (Nat.pow_le_pow_right (by decide) hs_gt.le)
    have hw_pos : 0 < w s := by dsimp [w]; positivity
    have hw_c₀ : w s ≤ c₀ * ((2 ^ s : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; dsimp [w]
      refine (mul_le_mul_of_nonneg_left hlam_hi (by positivity)).trans ?_
      have hexp_split : r - s₀ = (r - 1 - s) + (s - s₀) + 1 := by omega
      have hcancel : (3 / 4 : ℝ) ^ (r - 1 - s) * (4 / 3 : ℝ) ^ (r - 1 - s) = 1 := by
        rw [← mul_pow]; norm_num
      have hgrow : (4 / 3 : ℝ) ^ (s - s₀) * (2 : ℝ) ^ s₀ ≤ (2 : ℝ) ^ s := by
        calc (4 / 3 : ℝ) ^ (s - s₀) * (2 : ℝ) ^ s₀ ≤ (2 : ℝ) ^ (s - s₀) * (2 : ℝ) ^ s₀ := by
              gcongr; norm_num
          _ = (2 : ℝ) ^ s := by rw [← pow_add, Nat.sub_add_cancel hs_gt.le]
      have halg : (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ (r - 1 - s) *
          (c₀ * (4 / 3 : ℝ) ^ (r - s₀) * (2 : ℝ) ^ s₀) =
          (1 / 6 : ℝ) * c₀ * ((4 / 3 : ℝ) ^ (s - s₀) * (2 : ℝ) ^ s₀) := by
        rw [hexp_split, pow_add, pow_add, pow_one]
        calc
          (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ (r - 1 - s) *
              (c₀ * ((4 / 3 : ℝ) ^ (r - 1 - s) * (4 / 3 : ℝ) ^ (s - s₀) * (4 / 3)) * (2 : ℝ) ^ s₀)
            = (1 / 6 : ℝ) * c₀ * ((3 / 4 : ℝ) ^ (r - 1 - s) * (4 / 3 : ℝ) ^ (r - 1 - s)) *
                ((4 / 3 : ℝ) ^ (s - s₀) * (2 : ℝ) ^ s₀) := by ring
          _ = (1 / 6 : ℝ) * c₀ * ((4 / 3 : ℝ) ^ (s - s₀) * (2 : ℝ) ^ s₀) := by
                rw [hcancel, mul_one]
      rw [halg]
      have : 0 ≤ c₀ * (2 : ℝ) ^ s := by positivity
      linarith [mul_le_mul_of_nonneg_left hgrow (by positivity : 0 ≤ (1 / 6 : ℝ) * c₀)]
    have hEq_set : E_node s j = {x ∈ Set.Icc (0 : ℝ) 1 |
        w s ≤ |∑ i ∈ Finset.Ioc (M + j * 2 ^ s) ((M + j * 2 ^ s) + 2 ^ s),
          Real.cos (2 * Real.pi * (a i : ℝ) * x)|} := by
      dsimp [E_node]; rw [show M + (j + 1) * 2 ^ s = (M + j * 2 ^ s) + 2 ^ s by ring]
    rw [hEq_set]
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hchern (M + j * 2 ^ s) (2 ^ s) hn_s hw_pos hw_c₀
  have hsum_levels : ∑ s ∈ H, ∑ j ∈ Finset.range (2 ^ (r - s)), volume.real (E_node s j) ≤
      136 * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) := by
    calc
      ∑ s ∈ H, ∑ j ∈ Finset.range (2 ^ (r - s)), volume.real (E_node s j)
        ≤ ∑ s ∈ H, (2 : ℝ) ^ (r - s) *
            (4 * Real.exp (-(3 / 4 : ℝ) * (w s) ^ 2 / (2 : ℝ) ^ s)) := by
          refine Finset.sum_le_sum fun s hsH ↦ ?_
          calc ∑ j ∈ Finset.range (2 ^ (r - s)), volume.real (E_node s j)
              ≤ ∑ _j ∈ Finset.range (2 ^ (r - s)),
                  4 * Real.exp (-(3 / 4 : ℝ) * (w s) ^ 2 / (2 : ℝ) ^ s) :=
                Finset.sum_le_sum fun j hj ↦ hnode_bound s hsH j hj
            _ = (2 : ℝ) ^ (r - s) * (4 * Real.exp (-(3 / 4 : ℝ) * (w s) ^ 2 / (2 : ℝ) ^ s)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ H, 8 * ((2 / Real.exp 1) ^ (r - 1 - s)) *
            Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) :=
          Finset.sum_le_sum fun s hsH ↦
            level_tail_exp_bound (Finset.mem_range.mp (Finset.mem_filter.mp hsH).1) hlam_sq
      _ ≤ ∑ s ∈ Finset.range r, 8 * ((2 / Real.exp 1) ^ (r - 1 - s)) *
            Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
            have := Real.exp_pos 1; positivity
      _ = (8 * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r))) *
            ∑ d ∈ Finset.range r, (2 / Real.exp 1) ^ d := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun s _ ↦ r - 1 - s) ?_ ?_ ?_ (fun _ _ ↦ by ring)
          · intro s hs; rw [Finset.mem_range] at hs ⊢; omega
          · intro s₁ hs₁ s₂ hs₂ _; rw [Finset.mem_range] at hs₁ hs₂; omega
          · intro d hd; rw [Finset.mem_range] at hd
            exact ⟨r - 1 - d, Finset.mem_range.mpr (by omega), by omega⟩
      _ ≤ (8 * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r))) * 17 := by
          gcongr
          have he_gt : (17 / 8 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
          have hrat_le : 2 / Real.exp 1 ≤ 16 / 17 := by
            rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith
          calc ∑ d ∈ Finset.range r, (2 / Real.exp 1) ^ d
              ≤ ∑ d ∈ Finset.range r, (16 / 17 : ℝ) ^ d :=
                Finset.sum_le_sum fun d _ ↦ pow_le_pow_left₀ (by positivity) hrat_le d
            _ ≤ 17 := by
                rw [geom_sum_eq (by norm_num : (16 / 17 : ℝ) ≠ 1) r,
                  show ((16 / 17 : ℝ) ^ r - 1) / (16 / 17 - 1) =
                    17 * (1 - (16 / 17 : ℝ) ^ r) by ring]
                have : 0 ≤ (16 / 17 : ℝ) ^ r := by positivity
                linarith
      _ = 136 * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) := by ring
  calc
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
        ∃ k ≤ 2 ^ r,
          lam ≤ |∑ i ∈ Finset.Ioc M (M + k), Real.cos (2 * Real.pi * (a i : ℝ) * x)|}
      ≤ volume.real (E_top ∪ ⋃ s ∈ H, ⋃ j ∈ Finset.range (2 ^ (r - s)), E_node s j) :=
        measureReal_mono hsub hfin_rhs
    _ ≤ volume.real E_top +
          volume.real (⋃ s ∈ H, ⋃ j ∈ Finset.range (2 ^ (r - s)), E_node s j) :=
        measureReal_union_le _ _
    _ ≤ volume.real E_top +
          ∑ s ∈ H, volume.real (⋃ j ∈ Finset.range (2 ^ (r - s)), E_node s j) := by
        gcongr; exact measureReal_biUnion_finset_le H _
    _ ≤ volume.real E_top +
          ∑ s ∈ H, ∑ j ∈ Finset.range (2 ^ (r - s)), volume.real (E_node s j) := by
        gcongr with s _; exact measureReal_biUnion_finset_le _ _
    _ ≤ 4 * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) +
          136 * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) :=
        add_le_add htop_bound hsum_levels
    _ = 140 * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) := by ring

/-- **Existential Dyadic-Tree Chaining Maximal Inequality**: for every Hadamard gap ratio `q > 1`,
there exist constants `N₀ ≥ 1` and `c₀ > 0` depending only on `q` such that for ANY `q`-lacunary
positive integer sequence `a` on `Set.Ici 1`, any `M r s₀ : ℕ` with `s₀ ≤ r`, and any `λ > 0`
satisfying `N₀ ≤ 2 ^ s₀`, `4 * 2 ^ s₀ ≤ λ ≤ c₀ * (4 / 3) ^ (r - s₀) * 2 ^ s₀`, and
`1024 * 2 ^ r ≤ λ ^ 2`, the Lebesgue measure of
`{x ∈ [0, 1] | ∃ k ≤ 2 ^ r, λ ≤ |∑_{i ∈ Ioc M (M + k)} cos(2π a_i x)|}` is bounded by
`140 * exp(-λ² / (512 * 2^r))`. -/
theorem exists_lacunaryCosSum_maximal_tail {q : ℝ} (hq : 1 < q) :
    ∃ (N₀ : ℕ) (c₀ : ℝ), 1 ≤ N₀ ∧ 0 < c₀ ∧
      ∀ (a : ℕ → ℕ), (∀ k ≥ 1, 0 < a k) → (∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) →
      ∀ (M r s₀ : ℕ), s₀ ≤ r → ∀ {lam : ℝ},
        N₀ ≤ 2 ^ s₀ →
        4 * (2 : ℝ) ^ s₀ ≤ lam →
        lam ≤ c₀ * (4 / 3 : ℝ) ^ (r - s₀) * (2 : ℝ) ^ s₀ →
        1024 * (2 : ℝ) ^ r ≤ lam ^ 2 →
          volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
              ∃ k ≤ 2 ^ r,
                lam ≤ |∑ i ∈ Finset.Ioc M (M + k), Real.cos (2 * Real.pi * (a i : ℝ) * x)|} ≤
            140 * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) := by
  obtain ⟨N₀, c₀, hN₀1, hc₀_pos, hchern⟩ :=
    exists_lacunaryCosSum_chernoff hq (η := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨N₀, c₀, hN₀1, hc₀_pos, ?_⟩
  intro a hpos hstep M r s₀ hs₀ lam hrN hlo hhi hsq
  refine lacunaryCosSum_maximal_tail ?_ M r s₀ hs₀ hrN hlo hhi hsq
  intro M' n hn lam' hlam'_pos hlam'_le
  have h := hchern a hpos hstep M' n hn hlam'_pos hlam'_le
  rwa [show -(1 - (1 / 4 : ℝ)) * lam' ^ 2 / (n : ℝ) = -(3 / 4 : ℝ) * lam' ^ 2 / (n : ℝ) by ring]
    at h

/-- **Equipartition-Cell Dyadic-Tree Chaining Maximal Inequality**: if `D > 0` divides `a i` for
every `i ∈ Finset.Ioc M (M + 2 ^ r)`, then on any cell `[b / D, (b + 1) / D]` the maximal tail
measure scales by `1 / D`. -/
theorem lacunaryCosSum_maximal_tail_Icc_div {a : ℕ → ℕ} {q : ℝ}
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ))
    {N₀ : ℕ} {c₀ : ℝ}
    (hchern : ∀ (bSeq : ℕ → ℕ), (∀ k ≥ 1, 0 < bSeq k) →
      (∀ k ≥ 1, q * (bSeq k : ℝ) ≤ (bSeq (k + 1) : ℝ)) →
      ∀ (M' n : ℕ), N₀ ≤ n → ∀ {lam' : ℝ}, 0 < lam' → lam' ≤ c₀ * (n : ℝ) →
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
          lam' ≤ |∑ i ∈ Finset.Ioc M' (M' + n), Real.cos (2 * Real.pi * (bSeq i : ℝ) * x)|} ≤
        4 * Real.exp (-(3 / 4 : ℝ) * lam' ^ 2 / (n : ℝ)))
    (M r s₀ D b : ℕ) (hs₀ : s₀ ≤ r) (hD : 0 < D)
    (hdvd : ∀ i ∈ Finset.Ioc M (M + 2 ^ r), D ∣ a i)
    {lam : ℝ}
    (hrN : N₀ ≤ 2 ^ s₀)
    (hlam_lo : 4 * (2 : ℝ) ^ s₀ ≤ lam)
    (hlam_hi : lam ≤ c₀ * (4 / 3 : ℝ) ^ (r - s₀) * (2 : ℝ) ^ s₀)
    (hlam_sq : 1024 * (2 : ℝ) ^ r ≤ lam ^ 2) :
    volume.real {x ∈ Set.Icc ((b : ℝ) / (D : ℝ)) (((b : ℝ) + 1) / (D : ℝ)) |
        ∃ k ≤ 2 ^ r,
          lam ≤ |∑ i ∈ Finset.Ioc M (M + k), Real.cos (2 * Real.pi * (a i : ℝ) * x)|} ≤
      (140 / (D : ℝ)) * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) := by
  have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  obtain ⟨hb_pos, hb_step, hsum_eq⟩ :=
    shiftedDivSeq_lacunary_props (q := q) hpos hstep h2r_pos hD hdvd
  let bSeq := shiftedDivSeq a q M (2 ^ r) D
  let P_pred : ℝ → Prop := fun y ↦
    ∃ k ≤ 2 ^ r, lam ≤ |∑ j ∈ Finset.Ioc 0 (0 + k), Real.cos (2 * Real.pi * (bSeq j : ℝ) * y)|
  have hP_eq_iUnion : {y : ℝ | P_pred y} =
      ⋃ k ∈ Finset.range (2 ^ r + 1),
        {y : ℝ | lam ≤ |∑ j ∈ Finset.Ioc 0 (0 + k),
          Real.cos (2 * Real.pi * (bSeq j : ℝ) * y)|} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, P_pred,
      exists_prop]
  have hP_meas : MeasurableSet {y : ℝ | P_pred y} := by
    rw [hP_eq_iUnion]
    refine Finset.measurableSet_biUnion _ fun k _ ↦ isClosed_Ici.measurableSet.preimage
      (by fun_prop : Continuous (fun y : ℝ ↦
        |∑ j ∈ Finset.Ioc 0 (0 + k), Real.cos (2 * Real.pi * (bSeq j : ℝ) * y)|)).measurable
  have hP_per : ∀ y : ℝ, P_pred (y + 1) ↔ P_pred y := fun y ↦ by
    dsimp [P_pred]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    have heq : ∑ j ∈ Finset.Ioc 0 (0 + k), Real.cos (2 * Real.pi * (bSeq j : ℝ) * (y + 1)) =
        ∑ j ∈ Finset.Ioc 0 (0 + k), Real.cos (2 * Real.pi * (bSeq j : ℝ) * y) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show 2 * Real.pi * (bSeq j : ℝ) * (y + 1) =
          2 * Real.pi * (bSeq j : ℝ) * y + (bSeq j : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_nat_mul_two_pi]
    rw [heq]
  have hset_congr :
      {x ∈ Set.Icc ((b : ℝ) / (D : ℝ)) (((b : ℝ) + 1) / (D : ℝ)) |
          ∃ k ≤ 2 ^ r,
            lam ≤ |∑ i ∈ Finset.Ioc M (M + k), Real.cos (2 * Real.pi * (a i : ℝ) * x)|} =
      {x ∈ Set.Icc ((b : ℝ) / (D : ℝ)) (((b : ℝ) + 1) / (D : ℝ)) | P_pred ((D : ℝ) * x)} := by
    ext x; simp only [Set.mem_ofPred_eq, P_pred]
    exact and_congr_right fun _ ↦
      exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [hsum_eq hk x]
  rw [hset_congr, volume_real_Icc_cell_eq_div_of_periodic (b := b) hD hP_meas hP_per]
  have hb_max := lacunaryCosSum_maximal_tail (hchern bSeq hb_pos hb_step) 0 r s₀ hs₀
    hrN hlam_lo hlam_hi hlam_sq
  calc
    (1 / (D : ℝ)) * volume.real {x ∈ Set.Icc (0 : ℝ) 1 | P_pred x}
      ≤ (1 / (D : ℝ)) * (140 * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r))) :=
        mul_le_mul_of_nonneg_left hb_max (by positivity)
    _ = (140 / (D : ℝ)) * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) := by ring

/-- Concrete non-vacuity witness for the dyadic maximal inequality on `(ℝ, volume)` using the
dyadic sequence `a k = 2 ^ k` (`q = 2 > 1`), demonstrating active scale `r ≥ 2` and threshold
`λ > 0` where all hypotheses of `exists_lacunaryCosSum_maximal_tail` are simultaneously satisfied
and the resulting exponential tail bound is strictly less than `1 / 2`. -/
theorem exists_dyadicMaximal_witness :
    ∃ (a : ℕ → ℕ) (r : ℕ) (lam : ℝ),
      (∀ k ≥ 1, 0 < a k) ∧
      (∀ k ≥ 1, (2 : ℝ) * (a k : ℝ) ≤ (a (k + 1) : ℝ)) ∧
      2 ≤ r ∧ 0 < lam ∧
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
          ∃ k ≤ 2 ^ r,
            lam ≤ |∑ i ∈ Finset.Ioc 0 (0 + k), Real.cos (2 * Real.pi * (a i : ℝ) * x)|} <
        1 / 2 := by
  obtain ⟨N₀, c₀, hN₀1, hc₀_pos, hmax⟩ := exists_lacunaryCosSum_maximal_tail (q := 2) (by norm_num)
  let C_req : ℝ := max (N₀ : ℝ) (96 / c₀)
  obtain ⟨m_raw, _, hm_pow⟩ := exists_pow_gt_of_one_lt (q := 4 / 3) (by norm_num) C_req
  let m : ℕ := m_raw + 1
  let r : ℕ := 2 * m
  have hrs₀ : m ≤ r := by omega
  have h2m_gt : (4 / 3 : ℝ) ^ m ≤ (2 : ℝ) ^ m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hN₀_le : N₀ ≤ 2 ^ m := by
    have h1 : (N₀ : ℝ) < (2 : ℝ) ^ m :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hm_pow h2m_gt)
    exact_mod_cast h1.le
  let lam : ℝ := c₀ * (4 / 3 : ℝ) ^ m * (2 : ℝ) ^ m
  have hc₀_43 : 96 < c₀ * (4 / 3 : ℝ) ^ m := by
    have := (div_lt_iff₀ hc₀_pos).mp (lt_of_le_of_lt (le_max_right _ _) hm_pow)
    linarith
  have hlam_lo : 4 * (2 : ℝ) ^ m ≤ lam := by
    dsimp [lam]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlam_hi : lam ≤ c₀ * (4 / 3 : ℝ) ^ (r - m) * (2 : ℝ) ^ m := by
    rw [show r - m = m by omega]
  have h2r_eq : (2 : ℝ) ^ r = ((2 : ℝ) ^ m) ^ 2 := by dsimp [r]; rw [mul_comm, pow_mul]
  have hlam_sq_ge : 9216 * (2 : ℝ) ^ r ≤ lam ^ 2 := by
    rw [h2r_eq, show lam ^ 2 = (c₀ * (4 / 3 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ m) ^ 2 by dsimp [lam]; ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hlam_sq : 1024 * (2 : ℝ) ^ r ≤ lam ^ 2 :=
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)).trans
      hlam_sq_ge
  let aSeq : ℕ → ℕ := fun k ↦ 2 ^ k
  have ha_pos : ∀ k ≥ 1, 0 < aSeq k := fun k _ ↦ by dsimp [aSeq]; positivity
  have ha_step : ∀ k ≥ 1, (2 : ℝ) * (aSeq k : ℝ) ≤ (aSeq (k + 1) : ℝ) := fun k _ ↦ by
    dsimp [aSeq]; rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨aSeq, r, lam, ha_pos, ha_step, by omega, by dsimp [lam]; positivity, ?_⟩
  have hbound := hmax aSeq ha_pos ha_step 0 r m hrs₀ hN₀_le hlam_lo hlam_hi hlam_sq
  refine lt_of_le_of_lt hbound ?_
  have hexp_le_neg18 : -lam ^ 2 / (512 * (2 : ℝ) ^ r) ≤ -18 := by
    have hdiv : 18 ≤ lam ^ 2 / (512 * (2 : ℝ) ^ r) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 512 * (2 : ℝ) ^ r)).mpr (by linarith)
    linarith [show -lam ^ 2 / (512 * (2 : ℝ) ^ r) = -(lam ^ 2 / (512 * (2 : ℝ) ^ r)) by ring]
  have hexp18 : Real.exp (-18 : ℝ) < 1 / 280 := by
    have he2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans_le' (by norm_num)
    have hpow18 : (280 : ℝ) < (Real.exp 1) ^ 18 :=
      (by norm_num : (280 : ℝ) < (2 : ℝ) ^ 18).trans
        (pow_lt_pow_left₀ he2 (by norm_num) (by decide))
    rw [show Real.exp (-18 : ℝ) = ((Real.exp 1) ^ 18)⁻¹ by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one, Real.exp_neg], one_div]
    exact inv_strictAnti₀ (by norm_num) hpow18
  have hexp_lt : Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r)) < 1 / 280 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr hexp_le_neg18) hexp18
  linarith

end Papers.arxiv_2310_20257
