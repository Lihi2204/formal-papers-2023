module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Michael Hartglass, Daniel
   Ostrov, Byron Walden, "A Fair Shake: How close can the sum of $n$-sided dice be to a uniform
   distribution?", arXiv:2304.08501 (v1), https://arxiv.org/abs/2304.08501v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08501.Defs
public import Papers.arxiv_2304_08501.TwoDiceInequalities

import Mathlib.Analysis.Real.Sqrt

/-!
# Section 3 Optimal Dice Constructions, Uniqueness Claim, and Theorem 1

This module completes the formalization of Section 3, the
uniqueness Claim, and Theorem 1 of Asgarli, Hartglass, Ostrov, and Walden
(`arXiv:2304.08501v1`):

- **Optimal two-dice pair and minimum distance**: `optimalEndpointDie n`, `optimalInteriorDie n`,
  and `optimalTwoDiceDist n`, verifying that both are symmetric probability distributions for
  $n \ge 2$ and distinct whenever $n \ge 3$.
- **Exact sum distribution and distance value**: closed-form evaluation of `twoDiceSumProb` at
  $2$, $2n$, $n + 1$, and all $j \in \Omega$, yielding `twoDiceUniformDist_optimal` and
  `twoDiceUniformDist_optimal_swap`.
- **Uniqueness Claim**: any pair of probability distributions $(p, q)$ realizing the optimal sum
  probabilities must equal `(optimalEndpointDie n, optimalInteriorDie n)` up to swapping
  (`eq_optimalTwoDice_of_optimal_sumProb`).
- **Theorem 1**: global lower bound (`twoDiceUniformDist_ge_optimal`), characterization of equality
  (`twoDiceUniformDist_eq_optimal_iff`, `twoDiceUniformDist_isMin_iff`), coordinatewise
  characterization (`twoDiceUniformDist_eq_optimal_iff_coords`), and the $n = 3$ benchmark
  (`optimalTwoDice_three`).

## Main declarations

- `Papers.arxiv_2304_08501.optimalEndpointDie`
- `Papers.arxiv_2304_08501.optimalInteriorDie`
- `Papers.arxiv_2304_08501.optimalTwoDiceDist`
- `Papers.arxiv_2304_08501.isProbDist_optimalEndpointDie`
- `Papers.arxiv_2304_08501.isProbDist_optimalInteriorDie`
- `Papers.arxiv_2304_08501.isSymmetricDie_optimalEndpointDie`
- `Papers.arxiv_2304_08501.isSymmetricDie_optimalInteriorDie`
- `Papers.arxiv_2304_08501.optimalEndpointDie_ne_optimalInteriorDie`
- `Papers.arxiv_2304_08501.twoDiceUniformDist_optimal`
- `Papers.arxiv_2304_08501.eq_optimalTwoDice_of_optimal_sumProb`
- `Papers.arxiv_2304_08501.twoDiceUniformDist_ge_optimal`
- `Papers.arxiv_2304_08501.twoDiceUniformDist_eq_optimal_iff`
- `Papers.arxiv_2304_08501.twoDiceUniformDist_isMin_iff`
- `Papers.arxiv_2304_08501.twoDiceUniformDist_eq_optimal_iff_coords`
- `Papers.arxiv_2304_08501.optimalTwoDiceDist_lt_self`
- `Papers.arxiv_2304_08501.optimalTwoDice_three`

## Source correspondence

- `main.tex`:
  - Section 1 (, $n = 3$ example): `twoDiceUniformDist_ge_optimal`,
    `twoDiceUniformDist_eq_optimal_iff`, `optimalTwoDiceDist_lt_self`, `optimalTwoDice_three`.
  - Section 3 (`Theorem 1`, lines 145–152): `optimalEndpointDie`, `optimalInteriorDie`,
    `optimalTwoDiceDist`, `twoDiceUniformDist_isMin_iff`,
    `twoDiceUniformDist_eq_optimal_iff_coords`.
  - Section 3 (Claim and proof, lines 238–290): `eq_optimalTwoDice_of_optimal_sumProb`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_08501

open scoped BigOperators

section Definitions

/-- The endpoint-concentrated optimal $n$-sided die assigning probability $\frac{1}{2}$ to the
extreme faces $1$ and $n$ (indices $0$ and $n - 1$) and $0$ to all interior faces. -/
noncomputable def optimalEndpointDie (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 ∨ i.val = n - 1 then 1 / 2 else 0

/-- Unfolding formula for `optimalEndpointDie`. -/
lemma optimalEndpointDie_def (n : ℕ) :
    optimalEndpointDie n = fun i : Fin n ↦ if i.val = 0 ∨ i.val = n - 1 then 1 / 2 else 0 :=
  rfl

/-- Pointwise evaluation of `optimalEndpointDie`. -/
@[simp, grind =]
lemma optimalEndpointDie_apply (n : ℕ) (i : Fin n) :
    optimalEndpointDie n i = if i.val = 0 ∨ i.val = n - 1 then 1 / 2 else 0 :=
  rfl

/-- The interior-weighted optimal $n$-sided die assigning probability $\frac{2}{3n - 2}$ to the
extreme faces $1$ and $n$ (indices $0$ and $n - 1$) and $\frac{3}{3n - 2}$ to all interior
faces. -/
noncomputable def optimalInteriorDie (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 ∨ i.val = n - 1 then 2 / (3 * (n : ℝ) - 2) else 3 / (3 * (n : ℝ) - 2)

/-- Unfolding formula for `optimalInteriorDie`. -/
lemma optimalInteriorDie_def (n : ℕ) :
    optimalInteriorDie n = fun i : Fin n ↦
      if i.val = 0 ∨ i.val = n - 1 then 2 / (3 * (n : ℝ) - 2) else 3 / (3 * (n : ℝ) - 2) :=
  rfl

/-- Pointwise evaluation of `optimalInteriorDie`. -/
@[simp, grind =]
lemma optimalInteriorDie_apply (n : ℕ) (i : Fin n) :
    optimalInteriorDie n i =
      if i.val = 0 ∨ i.val = n - 1 then 2 / (3 * (n : ℝ) - 2) else 3 / (3 * (n : ℝ) - 2) :=
  rfl

/-- The minimum possible sum-of-squares distance $\frac{1}{2(2n - 1)(3n - 2)}$ from the uniform
sum distribution achievable by two $n$-sided probability dice. -/
noncomputable def optimalTwoDiceDist (n : ℕ) : ℝ :=
  1 / (2 * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) - 2))

/-- Unfolding formula for `optimalTwoDiceDist`. -/
lemma optimalTwoDiceDist_def (n : ℕ) :
    optimalTwoDiceDist n = 1 / (2 * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) - 2)) :=
  rfl

/-- For $n \ge 2$, `optimalTwoDiceDist n` is strictly positive. -/
lemma optimalTwoDiceDist_pos {n : ℕ} (hn : 2 ≤ n) : 0 < optimalTwoDiceDist n := by
  rw [optimalTwoDiceDist_def]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hden : 0 < 2 * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) - 2) := by
    have h1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < 3 * (n : ℝ) - 2 := by linarith
    positivity
  exact one_div_pos.mpr hden

/-- At index $0$ (face $1$), `optimalEndpointDie n` equals $\frac{1}{2}$. -/
lemma optimalEndpointDie_zero {n : ℕ} (hn : 1 ≤ n) :
    optimalEndpointDie n ⟨0, hn⟩ = 1 / 2 := by
  simp

/-- At index $n - 1$ (face $n$), `optimalEndpointDie n` equals $\frac{1}{2}$. -/
lemma optimalEndpointDie_last {n : ℕ} (hn : 1 ≤ n) :
    optimalEndpointDie n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1 / 2 := by
  simp

/-- On interior indices $1 \le i \le n - 2$, `optimalEndpointDie n` equals $0$. -/
lemma optimalEndpointDie_interior {n : ℕ} {i : Fin n} (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ n - 2) :
    optimalEndpointDie n i = 0 := by
  rw [optimalEndpointDie_apply, ite_eq_right_iff]
  intro h
  omega

/-- At index $0$ (face $1$), `optimalInteriorDie n` equals $\frac{2}{3n - 2}$. -/
lemma optimalInteriorDie_zero {n : ℕ} (hn : 1 ≤ n) :
    optimalInteriorDie n ⟨0, hn⟩ = 2 / (3 * (n : ℝ) - 2) := by
  simp

/-- At index $n - 1$ (face $n$), `optimalInteriorDie n` equals $\frac{2}{3n - 2}$. -/
lemma optimalInteriorDie_last {n : ℕ} (hn : 1 ≤ n) :
    optimalInteriorDie n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 2 / (3 * (n : ℝ) - 2) := by
  simp

/-- On interior indices $1 \le i \le n - 2$, `optimalInteriorDie n` equals $\frac{3}{3n - 2}$. -/
lemma optimalInteriorDie_interior {n : ℕ} {i : Fin n} (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ n - 2) :
    optimalInteriorDie n i = 3 / (3 * (n : ℝ) - 2) := by
  rw [optimalInteriorDie_apply, ite_eq_right_iff]
  intro h
  omega

end Definitions

section OptimalProperties

private lemma filter_interior_eq_erase {n : ℕ} (hn : 2 ≤ n) :
    Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2) =
      (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨n - 1, by omega⟩ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hv := congrArg Fin.val h
      dsimp at hv
      omega
    · have hv := congrArg Fin.val h
      dsimp at hv
      omega
  · rintro ⟨h1, h2⟩
    have hv1 : i.val ≠ n - 1 := fun h ↦ h1 (Fin.ext h)
    have hv2 : i.val ≠ 0 := fun h ↦ h2 (Fin.ext h)
    omega

private lemma card_interior_filter {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2)).card = n - 2 := by
  have hlast_ne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨hlast_ne, Finset.mem_univ _⟩
  rw [filter_interior_eq_erase hn, Finset.card_erase_of_mem hlast_mem,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma sum_fin_split_ends {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) =
      f ⟨0, by omega⟩ + f ⟨n - 1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2), f i := by
  have hlast_ne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨hlast_ne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
  rw [← Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩) f hlast_mem]
  rw [filter_interior_eq_erase hn]
  ring

/-- For $n \ge 2$, `optimalEndpointDie n` is a probability distribution on $\mathrm{Fin}\,n$. -/
lemma isProbDist_optimalEndpointDie {n : ℕ} (hn : 2 ≤ n) :
    ProbabilityTheory.IsProbDist (optimalEndpointDie n) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [optimalEndpointDie_apply]
    split_ifs <;> norm_num
  · rw [sum_fin_split_ends hn]
    have hinter :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
          optimalEndpointDie n i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hi2⟩
      exact optimalEndpointDie_interior hi1 hi2
    rw [hinter, optimalEndpointDie_zero (by omega), optimalEndpointDie_last (by omega)]
    ring

/-- For $n \ge 2$, `optimalInteriorDie n` is a probability distribution on $\mathrm{Fin}\,n$. -/
lemma isProbDist_optimalInteriorDie {n : ℕ} (hn : 2 ≤ n) :
    ProbabilityTheory.IsProbDist (optimalInteriorDie n) := by
  have h3n2_pos : (0 : ℝ) < 3 * (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [optimalInteriorDie_apply]
    split_ifs <;> positivity
  · rw [sum_fin_split_ends hn]
    have hinter :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
          optimalInteriorDie n i = ((n : ℝ) - 2) * (3 / (3 * (n : ℝ) - 2)) := by
      have hcongr :
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
            optimalInteriorDie n i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
            (3 / (3 * (n : ℝ) - 2)) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hi2⟩
          exact optimalInteriorDie_interior hi1 hi2
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_interior_filter hn, Nat.cast_sub hn]
      push_cast
      rfl
    rw [hinter, optimalInteriorDie_zero (by omega), optimalInteriorDie_last (by omega)]
    field_simp [h3n2_pos.ne']
    ring

private lemma rev_endpoint_iff (n : ℕ) (i : Fin n) :
    ((Fin.rev i).val = 0 ∨ (Fin.rev i).val = n - 1) ↔ (i.val = 0 ∨ i.val = n - 1) := by
  have hlt : i.val < n := i.isLt
  have hrev : (Fin.rev i).val = n - 1 - i.val := by
    rw [Fin.val_rev]
    omega
  rw [hrev]
  omega

/-- `optimalEndpointDie n` is symmetric for every $n$. -/
lemma isSymmetricDie_optimalEndpointDie (n : ℕ) :
    IsSymmetricDie n (optimalEndpointDie n) := by
  rw [isSymmetricDie_iff]
  intro i
  simp only [optimalEndpointDie_apply, rev_endpoint_iff]

/-- `optimalInteriorDie n` is symmetric for every $n$. -/
lemma isSymmetricDie_optimalInteriorDie (n : ℕ) :
    IsSymmetricDie n (optimalInteriorDie n) := by
  rw [isSymmetricDie_iff]
  intro i
  simp only [optimalInteriorDie_apply, rev_endpoint_iff]

/-- For $n = 2$, the two optimal dice agree and both equal the fair coin. -/
lemma optimalEndpointDie_two_eq_optimalInteriorDie_two :
    optimalEndpointDie 2 = optimalInteriorDie 2 := by
  ext i
  fin_cases i <;> simp <;> norm_num

/-- For $n \ge 3$, the two optimal dice `optimalEndpointDie n` and `optimalInteriorDie n` are
distinct. -/
lemma optimalEndpointDie_ne_optimalInteriorDie {n : ℕ} (hn : 3 ≤ n) :
    optimalEndpointDie n ≠ optimalInteriorDie n := by
  intro heq
  have h1 := congrFun heq ⟨1, by omega⟩
  rw [optimalEndpointDie_interior (by dsimp; omega) (by dsimp; omega),
    optimalInteriorDie_interior (by dsimp; omega) (by dsimp; omega)] at h1
  have h3n2_pos : (0 : ℝ) < 3 * (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hpos : (0 : ℝ) < 3 / (3 * (n : ℝ) - 2) := by positivity
  linarith

end OptimalProperties

section OptimalSumProb

/-- For $n \ge 2$, the optimal dice pair has $c_2 = \frac{1}{3n - 2}$. -/
lemma twoDiceSumProb_optimal_two {n : ℕ} (hn : 2 ≤ n) :
    twoDiceSumProb n (optimalEndpointDie n) (optimalInteriorDie n) 2 =
      1 / (3 * (n : ℝ) - 2) := by
  rw [twoDiceSumProb_two (by omega), optimalEndpointDie_zero (by omega),
    optimalInteriorDie_zero (by omega)]
  ring

/-- For $n \ge 2$, the optimal dice pair has $c_{2n} = \frac{1}{3n - 2}$. -/
lemma twoDiceSumProb_optimal_two_mul {n : ℕ} (hn : 2 ≤ n) :
    twoDiceSumProb n (optimalEndpointDie n) (optimalInteriorDie n) (2 * n) =
      1 / (3 * (n : ℝ) - 2) := by
  rw [twoDiceSumProb_two_mul (by omega), optimalEndpointDie_last (by omega),
    optimalInteriorDie_last (by omega)]
  ring

/-- For $n \ge 2$, the optimal dice pair has $c_{n+1} = \frac{2}{3n - 2}$. -/
lemma twoDiceSumProb_optimal_succ {n : ℕ} (hn : 2 ≤ n) :
    twoDiceSumProb n (optimalEndpointDie n) (optimalInteriorDie n) (n + 1) =
      2 / (3 * (n : ℝ) - 2) := by
  rw [twoDiceSumProb_succ, sum_fin_split_ends hn]
  have hinter :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
        optimalEndpointDie n i * optimalInteriorDie n (Fin.rev i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hi2⟩
    rw [optimalEndpointDie_interior hi1 hi2, zero_mul]
  have hrev0 : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
    ext
    simp [Fin.rev]
  have hrevN : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
    ext
    simp [Fin.rev]
    omega
  rw [hinter, add_zero, hrev0, hrevN]
  rw [optimalEndpointDie_zero (by omega), optimalEndpointDie_last (by omega),
    optimalInteriorDie_zero (by omega), optimalInteriorDie_last (by omega)]
  ring

/-- For $n \ge 2$ and every $j \in \Omega$, the optimal dice pair has
$c_j = \frac{3}{2(3n - 2)}$. -/
lemma twoDiceSumProb_optimal_omega {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : j ∈ omegaSet n) :
    twoDiceSumProb n (optimalEndpointDie n) (optimalInteriorDie n) j =
      3 / (2 * (3 * (n : ℝ) - 2)) := by
  rw [mem_omegaSet_iff] at hj
  rcases hj with ⟨⟨hj2, hj2n⟩, hj_ne2, hj_nen1, hj_ne2n⟩
  rw [twoDiceSumProb_eq_sum_ite, sum_fin_split_ends hn]
  have hinter :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
        (if h : i.val + 2 ≤ j ∧ j ≤ i.val + n + 1 then
          optimalEndpointDie n i * optimalInteriorDie n ⟨j - i.val - 2, by omega⟩
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hi2⟩
    split_ifs
    · rw [optimalEndpointDie_interior hi1 hi2, zero_mul]
    · rfl
  rw [hinter, add_zero]
  have h3n2_ne : 3 * (n : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  rcases lt_or_gt_of_ne hj_nen1 with hj_lt | hj_gt
  · have h1 : (0 : ℕ) + 2 ≤ j ∧ j ≤ 0 + n + 1 := by omega
    have h2 : ¬ ((n - 1) + 2 ≤ j ∧ j ≤ (n - 1) + n + 1) := by omega
    rw [dite_eq_left h1, dite_eq_right h2, add_zero]
    rw [optimalEndpointDie_zero (by omega),
      optimalInteriorDie_interior (i := ⟨j - 0 - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
    field_simp [h3n2_ne]
  · have h1 : ¬ ((0 : ℕ) + 2 ≤ j ∧ j ≤ 0 + n + 1) := by omega
    have h2 : (n - 1) + 2 ≤ j ∧ j ≤ (n - 1) + n + 1 := by omega
    rw [dite_eq_right h1, dite_eq_left h2, zero_add]
    rw [optimalEndpointDie_last (by omega),
      optimalInteriorDie_interior (i := ⟨j - (n - 1) - 2, by omega⟩)
        (by dsimp; omega) (by dsimp; omega)]
    field_simp [h3n2_ne]

/-- For $n \ge 2$, the pair `(optimalEndpointDie n, optimalInteriorDie n)` achieves
`twoDiceUniformDist` equal to `optimalTwoDiceDist n`. -/
lemma twoDiceUniformDist_optimal {n : ℕ} (hn : 2 ≤ n) :
    twoDiceUniformDist n (optimalEndpointDie n) (optimalInteriorDie n) =
      optimalTwoDiceDist n := by
  rw [optimalTwoDiceDist_def]
  exact (twoDiceUniformDist_eq_min_iff_sumProb hn (isProbDist_optimalEndpointDie hn)
    (isProbDist_optimalInteriorDie hn)).mpr
      ⟨twoDiceSumProb_optimal_two hn, twoDiceSumProb_optimal_two_mul hn,
        twoDiceSumProb_optimal_succ hn, fun j hj ↦ twoDiceSumProb_optimal_omega hn hj⟩

/-- For $n \ge 2$, the swapped pair `(optimalInteriorDie n, optimalEndpointDie n)` achieves
`twoDiceUniformDist` equal to `optimalTwoDiceDist n`. -/
lemma twoDiceUniformDist_optimal_swap {n : ℕ} (hn : 2 ≤ n) :
    twoDiceUniformDist n (optimalInteriorDie n) (optimalEndpointDie n) =
      optimalTwoDiceDist n := by
  rw [twoDiceUniformDist_comm, twoDiceUniformDist_optimal hn]

end OptimalSumProb

section UniquenessClaim

private lemma twoDiceSumProb_three {n : ℕ} (hn : 2 ≤ n) (p q : Fin n → ℝ) :
    twoDiceSumProb n p q 3 =
      p ⟨0, by omega⟩ * q ⟨1, by omega⟩ + p ⟨1, by omega⟩ * q ⟨0, by omega⟩ := by
  rw [twoDiceSumProb_eq_sum_ite]
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩
  have ha_ne : a0 ≠ a1 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a0, a1] at hv
    omega
  rw [← Finset.sum_subset (Finset.subset_univ ({a0, a1} : Finset (Fin n)))]
  · rw [Finset.sum_pair ha_ne]
    have h0 : a0.val + 2 ≤ 3 ∧ 3 ≤ a0.val + n + 1 := by dsimp [a0]; omega
    have h1 : a1.val + 2 ≤ 3 ∧ 3 ≤ a1.val + n + 1 := by dsimp [a1]; omega
    rw [dite_eq_left h0, dite_eq_left h1]
    rfl
  · intro a _ ha_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_not
    have ha_ge : 2 ≤ a.val := by
      have hv0 : a.val ≠ 0 := fun h ↦ ha_not.1 (Fin.ext h)
      have hv1 : a.val ≠ 1 := fun h ↦ ha_not.2 (Fin.ext h)
      omega
    exact dite_eq_right (by omega)

private lemma twoDiceSumProb_two_mul_sub_one {n : ℕ} (hn : 2 ≤ n) (p q : Fin n → ℝ) :
    twoDiceSumProb n p q (2 * n - 1) =
      p ⟨n - 2, by omega⟩ * q ⟨n - 1, by omega⟩ + p ⟨n - 1, by omega⟩ * q ⟨n - 2, by omega⟩ := by
  rw [twoDiceSumProb_eq_sum_ite]
  let a0 : Fin n := ⟨n - 2, by omega⟩
  let a1 : Fin n := ⟨n - 1, by omega⟩
  have ha_ne : a0 ≠ a1 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a0, a1] at hv
    omega
  rw [← Finset.sum_subset (Finset.subset_univ ({a0, a1} : Finset (Fin n)))]
  · rw [Finset.sum_pair ha_ne]
    have h0 : a0.val + 2 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ a0.val + n + 1 := by dsimp [a0]; omega
    have h1 : a1.val + 2 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ a1.val + n + 1 := by dsimp [a1]; omega
    rw [dite_eq_left h0, dite_eq_left h1]
    have hq0 : (⟨2 * n - 1 - a0.val - 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
      ext
      dsimp [a0]
      omega
    have hq1 : (⟨2 * n - 1 - a1.val - 2, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := by
      ext
      dsimp [a1]
      omega
    rw [hq0, hq1]
  · intro a _ ha_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_not
    have ha_lt : a.val < n - 2 := by
      have hv0 : a.val ≠ n - 2 := fun h ↦ ha_not.1 (Fin.ext h)
      have hv1 : a.val ≠ n - 1 := fun h ↦ ha_not.2 (Fin.ext h)
      have hlt : a.val < n := a.isLt
      omega
    exact dite_eq_right (by omega)

private lemma eq_optimal_of_p_one_zero {n : ℕ} (hn : 3 ≤ n) {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hp_ends : p ⟨0, by omega⟩ = p ⟨n - 1, by omega⟩)
    (hq_ends : q ⟨0, by omega⟩ = q ⟨n - 1, by omega⟩)
    (hp0_pos : 0 < p ⟨0, by omega⟩) (hq0_pos : 0 < q ⟨0, by omega⟩)
    (h2 : twoDiceSumProb n p q 2 = 1 / (3 * (n : ℝ) - 2))
    (hint : ∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → p i * q (Fin.rev i) = 0)
    (homega : ∀ j ∈ omegaSet n, twoDiceSumProb n p q j = 3 / (2 * (3 * (n : ℝ) - 2)))
    (hp1_zero : p ⟨1, by omega⟩ = 0) :
    p = optimalEndpointDie n ∧ q = optimalInteriorDie n := by
  have h3n2_pos : (0 : ℝ) < 3 * (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hpq0 : p ⟨0, by omega⟩ * q ⟨0, by omega⟩ = 1 / (3 * (n : ℝ) - 2) := by
    rw [← twoDiceSumProb_two (by omega)]
    exact h2
  have homega_mul : ∀ j ∈ omegaSet n,
      twoDiceSumProb n p q j = 3 / 2 * (p ⟨0, by omega⟩ * q ⟨0, by omega⟩) := by
    intro j hj
    rw [homega j hj, hpq0]
    field_simp [h3n2_pos.ne']
  have h3_mem : 3 ∈ omegaSet n := by
    rw [mem_omegaSet_iff]
    omega
  have hq1_eq : q ⟨1, by omega⟩ = 3 / 2 * q ⟨0, by omega⟩ := by
    have hc3 := homega_mul 3 h3_mem
    rw [twoDiceSumProb_three (by omega), hp1_zero, zero_mul, add_zero] at hc3
    have hmul : p ⟨0, by omega⟩ * q ⟨1, by omega⟩ =
        p ⟨0, by omega⟩ * (3 / 2 * q ⟨0, by omega⟩) := by
      linarith
    exact mul_left_cancel₀ hp0_pos.ne' hmul
  have hq1_pos : 0 < q ⟨1, by omega⟩ := by
    rw [hq1_eq]
    positivity
  have hp_last_int : p ⟨n - 2, by omega⟩ = 0 := by
    have hrev : Fin.rev (⟨n - 2, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
      ext
      rw [Fin.val_rev]
      dsimp
      omega
    have hzero := hint ⟨n - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    rw [hrev] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right hq1_pos.ne'
  have hind : ∀ k : ℕ, k ≤ n - 3 →
      (∀ m : ℕ, 1 ≤ m → m ≤ k + 1 → p ⟨n - 1 - m, by omega⟩ = 0) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ k → q ⟨n - 1 - m, by omega⟩ = 3 / 2 * q ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun m hm1 hm2 ↦ ?_, fun m hm1 hm2 ↦ by omega⟩
      have hm_eq : m = 1 := by omega
      subst hm_eq
      exact hp_last_int
    | succ k ih =>
      intro hk_le
      obtain ⟨ih_p, ih_q⟩ := ih (by omega)
      let r : ℕ := k + 1
      have hr_mem_top : 2 * n - r ∈ omegaSet n := by
        rw [mem_omegaSet_iff]
        omega
      have hc_top : twoDiceSumProb n p q (2 * n - r) =
          p ⟨n - 1, by omega⟩ * q ⟨n - 1 - r, by omega⟩ := by
        rw [twoDiceSumProb_eq_sum_ite, Finset.sum_eq_single ⟨n - 1, by omega⟩]
        · have hcond : (n - 1) + 2 ≤ 2 * n - r ∧ 2 * n - r ≤ (n - 1) + n + 1 := by omega
          rw [dite_eq_left hcond]
          congr 2
          ext
          dsimp
          omega
        · intro a _ ha_ne
          by_cases ha_cond : a.val + 2 ≤ 2 * n - r ∧ 2 * n - r ≤ a.val + n + 1
          · rw [dite_eq_left ha_cond]
            have ha_lt : a.val < n - 1 := by
              have hne : a.val ≠ n - 1 := fun h ↦ ha_ne (Fin.ext h)
              have hlt : a.val < n := a.isLt
              omega
            let m : ℕ := n - 1 - a.val
            have ha_eq : a = ⟨n - 1 - m, by omega⟩ := by
              ext
              dsimp [m]
              omega
            have hpa : p a = 0 := by
              rw [ha_eq]
              exact ih_p m (by dsimp [m]; omega) (by dsimp [m]; omega)
            rw [hpa, zero_mul]
          · exact dite_eq_right ha_cond
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hqr_eq : q ⟨n - 1 - r, by omega⟩ = 3 / 2 * q ⟨0, by omega⟩ := by
        have hc := homega_mul (2 * n - r) hr_mem_top
        rw [hc_top, ← hp_ends] at hc
        have hmul : p ⟨0, by omega⟩ * q ⟨n - 1 - r, by omega⟩ =
            p ⟨0, by omega⟩ * (3 / 2 * q ⟨0, by omega⟩) := by
          linarith
        exact mul_left_cancel₀ hp0_pos.ne' hmul
      have hr_mem_bot : n + 1 - r ∈ omegaSet n := by
        rw [mem_omegaSet_iff]
        omega
      have hc_bot : twoDiceSumProb n p q (n + 1 - r) =
          3 / 2 * (p ⟨0, by omega⟩ * q ⟨0, by omega⟩) :=
        homega_mul (n + 1 - r) hr_mem_bot
      let f : Fin n → ℝ := fun a ↦
        if h : a.val + 2 ≤ n + 1 - r ∧ n + 1 - r ≤ a.val + n + 1 then
          p a * q ⟨n + 1 - r - a.val - 2, by omega⟩
        else 0
      have hf_nn : ∀ a : Fin n, 0 ≤ f a := by
        intro a
        dsimp [f]
        split_ifs
        · exact mul_nonneg (hp.nonneg a) (hq.nonneg _)
        · exact le_rfl
      let a0 : Fin n := ⟨0, by omega⟩
      let a1 : Fin n := ⟨n - 2 - r, by omega⟩
      have ha1_ne : a1 ≠ a0 := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [a0, a1] at hv
        omega
      have hfa0 : f a0 = 3 / 2 * (p ⟨0, by omega⟩ * q ⟨0, by omega⟩) := by
        dsimp [f]
        split_ifs with hcond
        · have hq_idx :
              (⟨n + 1 - r - a0.val - 2, by omega⟩ : Fin n) = ⟨n - 1 - r, by omega⟩ := by
            ext
            dsimp [a0]
            omega
          rw [hq_idx, hqr_eq]
          dsimp [a0]
          ring
        · exfalso
          dsimp [a0] at hcond
          omega
      have hfa1 : f a1 = p ⟨n - 2 - r, by omega⟩ * q ⟨1, by omega⟩ := by
        dsimp [f]
        split_ifs with hcond
        · have hq_idx : (⟨n + 1 - r - a1.val - 2, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
            ext
            dsimp [a1]
            omega
          rw [hq_idx]
        · exfalso
          dsimp [a1] at hcond
          omega
      have hsum_eq : ∑ a : Fin n, f a = f a0 := by
        rw [← twoDiceSumProb_eq_sum_ite]
        rw [hc_bot, hfa0]
      have hle_sum : f a0 + f a1 ≤ ∑ a : Fin n, f a := by
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a0)]
        exact add_le_add le_rfl
          (Finset.single_le_sum (fun a _ ↦ hf_nn a)
            (Finset.mem_erase.mpr ⟨ha1_ne, Finset.mem_univ a1⟩))
      have hfa1_zero : f a1 = 0 := le_antisymm (by linarith) (hf_nn a1)
      have hp_next_zero : p ⟨n - 2 - r, by omega⟩ = 0 := by
        rw [hfa1] at hfa1_zero
        exact (mul_eq_zero.mp hfa1_zero).resolve_right hq1_pos.ne'
      refine ⟨fun m hm1 hm2 ↦ ?_, fun m hm1 hm2 ↦ ?_⟩
      · rcases eq_or_lt_of_le hm2 with rfl | hm_lt
        · have hidx : (⟨n - 1 - (k + 1 + 1), by omega⟩ : Fin n) = ⟨n - 2 - r, by omega⟩ := by
            ext
            dsimp [r]
            omega
          rw [hidx]
          exact hp_next_zero
        · exact ih_p m hm1 (by omega)
      · rcases eq_or_lt_of_le hm2 with rfl | hm_lt
        · exact hqr_eq
        · exact ih_q m hm1 (by omega)
  obtain ⟨hp_all, hq_all⟩ := hind (n - 3) le_rfl
  have hp_int : ∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → p i = 0 := by
    intro i hi1 hi2
    have hi_eq : i = ⟨n - 1 - (n - 1 - i.val), by omega⟩ := by
      ext
      dsimp
      omega
    rw [hi_eq]
    exact hp_all (n - 1 - i.val) (by omega) (by omega)
  have hq_int : ∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → q i = 3 / 2 * q ⟨0, by omega⟩ := by
    intro i hi1 hi2
    rcases eq_or_lt_of_le hi1 with hi_eq1 | hi_gt1
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi_eq1.symm
      rw [hi_eq]
      exact hq1_eq
    · have hi_eq : i = ⟨n - 1 - (n - 1 - i.val), by omega⟩ := by
        ext
        dsimp
        omega
      rw [hi_eq]
      exact hq_all (n - 1 - i.val) (by omega) (by omega)
  have hp0_val : p ⟨0, by omega⟩ = 1 / 2 := by
    have hsum := hp.sum_eq_one
    rw [sum_fin_split_ends (by omega)] at hsum
    have hinter :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2), p i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hi2⟩
      exact hp_int i hi1 hi2
    rw [hinter, ← hp_ends] at hsum
    linarith
  have hq0_val : q ⟨0, by omega⟩ = 2 / (3 * (n : ℝ) - 2) := by
    have hsum := hq.sum_eq_one
    rw [sum_fin_split_ends (by omega)] at hsum
    have hinter :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2), q i =
          ((n : ℝ) - 2) * (3 / 2 * q ⟨0, by omega⟩) := by
      have hcongr :
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2), q i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
            (3 / 2 * q ⟨0, by omega⟩) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hi2⟩
          exact hq_int i hi1 hi2
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_interior_filter (by omega),
        Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [hinter, ← hq_ends] at hsum
    have hlin : q ⟨0, by omega⟩ * (3 * (n : ℝ) - 2) = 2 := by linarith
    exact eq_div_of_mul_eq h3n2_pos.ne' hlin
  refine ⟨?_, ?_⟩
  · ext i
    rw [optimalEndpointDie_apply]
    split_ifs with h
    · rcases h with h0 | hN
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hp0_val]
      · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hN, ← hp_ends, hp0_val]
    · exact hp_int i (by omega) (by omega)
  · ext i
    rw [optimalInteriorDie_apply]
    split_ifs with h
    · rcases h with h0 | hN
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hq0_val]
      · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hN, ← hq_ends, hq0_val]
    · rw [hq_int i (by omega) (by omega), hq0_val]
      ring

/-- Any pair of $n$-sided probability dice ($n \ge 2$) achieving the optimal sum probabilities
$c_2 = c_{2n} = \frac{1}{3n - 2}$, $c_{n+1} = \frac{2}{3n - 2}$, and
$c_j = \frac{3}{2(3n - 2)}$ on $\Omega$ must equal `(optimalEndpointDie n, optimalInteriorDie n)`
or its swap. -/
theorem eq_optimalTwoDice_of_optimal_sumProb {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (h2 : twoDiceSumProb n p q 2 = 1 / (3 * (n : ℝ) - 2))
    (h2n : twoDiceSumProb n p q (2 * n) = 1 / (3 * (n : ℝ) - 2))
    (hn1 : twoDiceSumProb n p q (n + 1) = 2 / (3 * (n : ℝ) - 2))
    (homega : ∀ j ∈ omegaSet n,
      twoDiceSumProb n p q j = 3 / (2 * (3 * (n : ℝ) - 2))) :
    (p = optimalEndpointDie n ∧ q = optimalInteriorDie n) ∨
      (p = optimalInteriorDie n ∧ q = optimalEndpointDie n) := by
  have h3n2_pos : (0 : ℝ) < 3 * (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hpq0 : p ⟨0, by omega⟩ * q ⟨0, by omega⟩ = 1 / (3 * (n : ℝ) - 2) := by
    rw [← twoDiceSumProb_two (by omega)]
    exact h2
  have hpqN : p ⟨n - 1, by omega⟩ * q ⟨n - 1, by omega⟩ = 1 / (3 * (n : ℝ) - 2) := by
    rw [← twoDiceSumProb_two_mul (by omega)]
    exact h2n
  have hp0_pos : 0 < p ⟨0, by omega⟩ := by
    have hprod_pos : 0 < p ⟨0, by omega⟩ * q ⟨0, by omega⟩ := by
      rw [hpq0]
      positivity
    refine lt_of_le_of_ne (hp.nonneg _) fun h0 ↦ ?_
    rw [← h0, zero_mul] at hprod_pos
    exact lt_irrefl _ hprod_pos
  have hq0_pos : 0 < q ⟨0, by omega⟩ := by
    have hprod_pos : 0 < p ⟨0, by omega⟩ * q ⟨0, by omega⟩ := by
      rw [hpq0]
      positivity
    refine lt_of_le_of_ne (hq.nonneg _) fun h0 ↦ ?_
    rw [← h0, mul_zero] at hprod_pos
    exact lt_irrefl _ hprod_pos
  have hpN_pos : 0 < p ⟨n - 1, by omega⟩ := by
    have hprod_pos : 0 < p ⟨n - 1, by omega⟩ * q ⟨n - 1, by omega⟩ := by
      rw [hpqN]
      positivity
    refine lt_of_le_of_ne (hp.nonneg _) fun h0 ↦ ?_
    rw [← h0, zero_mul] at hprod_pos
    exact lt_irrefl _ hprod_pos
  have hqN_pos : 0 < q ⟨n - 1, by omega⟩ := by
    have hprod_pos : 0 < p ⟨n - 1, by omega⟩ * q ⟨n - 1, by omega⟩ := by
      rw [hpqN]
      positivity
    refine lt_of_le_of_ne (hq.nonneg _) fun h0 ↦ ?_
    rw [← h0, mul_zero] at hprod_pos
    exact lt_irrefl _ hprod_pos
  have ham_eq :
      twoDiceSumProb n p q (n + 1) =
        2 * Real.sqrt (twoDiceSumProb n p q 2 * twoDiceSumProb n p q (2 * n)) := by
    rw [h2, h2n, hn1, ← sq, Real.sqrt_sq (one_div_nonneg.mpr h3n2_pos.le)]
    ring
  obtain ⟨hint, hcross⟩ := (twoDiceSumProb_succ_eq_two_sqrt_iff hn hp.nonneg hq.nonneg).mp ham_eq
  have hp_ends : p ⟨0, by omega⟩ = p ⟨n - 1, by omega⟩ := by
    have hsq : (p ⟨0, by omega⟩ - p ⟨n - 1, by omega⟩) *
        (p ⟨0, by omega⟩ + p ⟨n - 1, by omega⟩) * q ⟨0, by omega⟩ = 0 := by
      calc
        (p ⟨0, by omega⟩ - p ⟨n - 1, by omega⟩) *
            (p ⟨0, by omega⟩ + p ⟨n - 1, by omega⟩) * q ⟨0, by omega⟩ =
            p ⟨0, by omega⟩ * (p ⟨0, by omega⟩ * q ⟨0, by omega⟩) -
              p ⟨n - 1, by omega⟩ * (p ⟨n - 1, by omega⟩ * q ⟨0, by omega⟩) := by ring
        _ = p ⟨0, by omega⟩ * (p ⟨n - 1, by omega⟩ * q ⟨n - 1, by omega⟩) -
              p ⟨n - 1, by omega⟩ * (p ⟨0, by omega⟩ * q ⟨n - 1, by omega⟩) := by
          rw [hpq0, hpqN, hcross]
        _ = 0 := by ring
    have hsum_pos : 0 < p ⟨0, by omega⟩ + p ⟨n - 1, by omega⟩ := add_pos hp0_pos hpN_pos
    have hsub : p ⟨0, by omega⟩ - p ⟨n - 1, by omega⟩ = 0 :=
      ((mul_eq_zero.mp hsq).resolve_right hq0_pos.ne' |> mul_eq_zero.mp).resolve_right
        hsum_pos.ne'
    linarith
  have hq_ends : q ⟨0, by omega⟩ = q ⟨n - 1, by omega⟩ := by
    have hmul : p ⟨0, by omega⟩ * q ⟨0, by omega⟩ = p ⟨0, by omega⟩ * q ⟨n - 1, by omega⟩ := by
      rw [hpq0, ← hpqN, ← hp_ends]
    exact mul_left_cancel₀ hp0_pos.ne' hmul
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hp0 : p 0 = 1 / 2 := by
      have hsum := hp.sum_eq_one
      rw [Fin.sum_univ_two] at hsum
      have he : p 0 = p 1 := hp_ends
      linarith
    have hq0 : q 0 = 1 / 2 := by
      have hsum := hq.sum_eq_one
      rw [Fin.sum_univ_two] at hsum
      have he : q 0 = q 1 := hq_ends
      linarith
    refine Or.inl ⟨?_, ?_⟩
    · ext i
      fin_cases i
      · simp [hp0]
      · have he : p 0 = p 1 := hp_ends
        simp [← he, hp0]
    · ext i
      fin_cases i
      · simp [hq0]
        norm_num
      · have he : q 0 = q 1 := hq_ends
        simp [← he, hq0]
        norm_num
  · have hrev1 : Fin.rev (⟨1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := by
      ext
      rw [Fin.val_rev]
    have horth1 := hint ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    rw [hrev1] at horth1
    rcases mul_eq_zero.mp horth1 with hp1_zero | hqN2_zero
    · exact Or.inl (eq_optimal_of_p_one_zero hn3 hp hq hp_ends hq_ends hp0_pos hq0_pos
        h2 hint homega hp1_zero)
    · have h2nm1_mem : 2 * n - 1 ∈ omegaSet n := by
        rw [mem_omegaSet_iff]
        omega
      have hc_2nm1 := homega (2 * n - 1) h2nm1_mem
      rw [twoDiceSumProb_two_mul_sub_one (by omega), hqN2_zero, mul_zero, add_zero] at hc_2nm1
      have hpN2_eq : p ⟨n - 2, by omega⟩ = 3 / 2 * p ⟨0, by omega⟩ := by
        have hmul : p ⟨n - 2, by omega⟩ * q ⟨n - 1, by omega⟩ =
            (3 / 2 * p ⟨0, by omega⟩) * q ⟨n - 1, by omega⟩ := by
          calc
            p ⟨n - 2, by omega⟩ * q ⟨n - 1, by omega⟩ = 3 / (2 * (3 * (n : ℝ) - 2)) := hc_2nm1
            _ = 3 / 2 * (1 / (3 * (n : ℝ) - 2)) := by
              field_simp [h3n2_pos.ne']
            _ = 3 / 2 * (p ⟨0, by omega⟩ * q ⟨0, by omega⟩) := by rw [hpq0]
            _ = (3 / 2 * p ⟨0, by omega⟩) * q ⟨n - 1, by omega⟩ := by rw [hq_ends]; ring
        exact mul_right_cancel₀ hqN_pos.ne' hmul
      have hpN2_pos : 0 < p ⟨n - 2, by omega⟩ := by
        rw [hpN2_eq]
        positivity
      have hrevN2 : Fin.rev (⟨n - 2, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext
        rw [Fin.val_rev]
        dsimp
        omega
      have horthN2 := hint ⟨n - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [hrevN2] at horthN2
      have hq1_zero : q ⟨1, by omega⟩ = 0 := (mul_eq_zero.mp horthN2).resolve_left hpN2_pos.ne'
      have hint_swap : ∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → q i * p (Fin.rev i) = 0 := by
        intro i hi1 hi2
        have hrev_lt : (Fin.rev i).val = n - 1 - i.val := by
          rw [Fin.val_rev]
          have hlt : i.val < n := i.isLt
          omega
        have h0 := hint (Fin.rev i) (by omega) (by omega)
        rw [Fin.rev_rev, mul_comm] at h0
        exact h0
      have h2_swap : twoDiceSumProb n q p 2 = 1 / (3 * (n : ℝ) - 2) := by
        rw [twoDiceSumProb_comm]
        exact h2
      have homega_swap : ∀ j ∈ omegaSet n,
          twoDiceSumProb n q p j = 3 / (2 * (3 * (n : ℝ) - 2)) := by
        intro j hj
        rw [twoDiceSumProb_comm]
        exact homega j hj
      obtain ⟨hq_eq, hp_eq⟩ := eq_optimal_of_p_one_zero hn3 hq hp hq_ends hp_ends hq0_pos hp0_pos
        h2_swap hint_swap homega_swap hq1_zero
      exact Or.inr ⟨hp_eq, hq_eq⟩

end UniquenessClaim

section TheoremOne

/-- For $n \ge 2$ and any two probability dice $p, q : \mathrm{Fin}\,n \to \mathbb{R}$,
`optimalTwoDiceDist n ≤ twoDiceUniformDist n p q`. -/
theorem twoDiceUniformDist_ge_optimal {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    optimalTwoDiceDist n ≤ twoDiceUniformDist n p q := by
  rw [optimalTwoDiceDist_def]
  exact twoDiceUniformDist_ge hn hp hq

/-- For $n \ge 2$ and any two probability dice $p, q : \mathrm{Fin}\,n \to \mathbb{R}$,
`twoDiceUniformDist n p q = optimalTwoDiceDist n` if and only if $(p, q)$ equals
`(optimalEndpointDie n, optimalInteriorDie n)` or its swap. -/
theorem twoDiceUniformDist_eq_optimal_iff {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    twoDiceUniformDist n p q = optimalTwoDiceDist n ↔
      (p = optimalEndpointDie n ∧ q = optimalInteriorDie n) ∨
        (p = optimalInteriorDie n ∧ q = optimalEndpointDie n) := by
  constructor
  · intro heq
    rw [optimalTwoDiceDist_def] at heq
    rcases (twoDiceUniformDist_eq_min_iff_sumProb hn hp hq).mp heq with
      ⟨h2, h2n, hn1, homega⟩
    exact eq_optimalTwoDice_of_optimal_sumProb hn hp hq h2 h2n hn1 homega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact twoDiceUniformDist_optimal hn
    · exact twoDiceUniformDist_optimal_swap hn

/-- For $n \ge 2$ and any two probability dice $p, q : \mathrm{Fin}\,n \to \mathbb{R}$,
`twoDiceUniformDist n p q` minimizes the distance across all probability dice pairs if and only if
$(p, q)$ equals `(optimalEndpointDie n, optimalInteriorDie n)` or its swap. -/
theorem twoDiceUniformDist_isMin_iff {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    (∀ p' q' : Fin n → ℝ, ProbabilityTheory.IsProbDist p' → ProbabilityTheory.IsProbDist q' →
      twoDiceUniformDist n p q ≤ twoDiceUniformDist n p' q') ↔
      (p = optimalEndpointDie n ∧ q = optimalInteriorDie n) ∨
        (p = optimalInteriorDie n ∧ q = optimalEndpointDie n) := by
  rw [← twoDiceUniformDist_eq_optimal_iff hn hp hq]
  constructor
  · intro hmin
    have hle : twoDiceUniformDist n p q ≤ optimalTwoDiceDist n := by
      rw [← twoDiceUniformDist_optimal hn]
      exact hmin _ _ (isProbDist_optimalEndpointDie hn) (isProbDist_optimalInteriorDie hn)
    exact le_antisymm hle (twoDiceUniformDist_ge_optimal hn hp hq)
  · intro heq p' q' hp' hq'
    rw [heq]
    exact twoDiceUniformDist_ge_optimal hn hp' hq'

/-- Coordinatewise characterization of the optimal two-dice pairs: for $n \ge 2$ and probability
dice $p, q : \mathrm{Fin}\,n \to \mathbb{R}$, $D$ equals $\frac{1}{2(2n - 1)(3n - 2)}$ if and only
if either $p$ assigns $\frac{1}{2}$ to indices $0$ and $n - 1$ and $0$ elsewhere while $q$
assigns $\frac{2}{3n - 2}$ to indices $0$ and $n - 1$ and $\frac{3}{3n - 2}$ elsewhere, or
vice versa. -/
theorem twoDiceUniformDist_eq_optimal_iff_coords {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    twoDiceUniformDist n p q = 1 / (2 * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) - 2)) ↔
      ((p ⟨0, by omega⟩ = 1 / 2 ∧ p ⟨n - 1, by omega⟩ = 1 / 2 ∧
          ∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → p i = 0) ∧
        (q ⟨0, by omega⟩ = 2 / (3 * (n : ℝ) - 2) ∧ q ⟨n - 1, by omega⟩ = 2 / (3 * (n : ℝ) - 2) ∧
          ∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → q i = 3 / (3 * (n : ℝ) - 2))) ∨
      ((q ⟨0, by omega⟩ = 1 / 2 ∧ q ⟨n - 1, by omega⟩ = 1 / 2 ∧
          ∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → q i = 0) ∧
        (p ⟨0, by omega⟩ = 2 / (3 * (n : ℝ) - 2) ∧ p ⟨n - 1, by omega⟩ = 2 / (3 * (n : ℝ) - 2) ∧
          ∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → p i = 3 / (3 * (n : ℝ) - 2))) := by
  rw [← optimalTwoDiceDist_def, twoDiceUniformDist_eq_optimal_iff hn hp hq]
  have hdie : ∀ r : Fin n → ℝ,
      (r = optimalEndpointDie n ↔
        r ⟨0, by omega⟩ = 1 / 2 ∧ r ⟨n - 1, by omega⟩ = 1 / 2 ∧
          ∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → r i = 0) ∧
      (r = optimalInteriorDie n ↔
        r ⟨0, by omega⟩ = 2 / (3 * (n : ℝ) - 2) ∧ r ⟨n - 1, by omega⟩ = 2 / (3 * (n : ℝ) - 2) ∧
          ∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 → r i = 3 / (3 * (n : ℝ) - 2)) := by
    intro r
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro rfl
      exact ⟨optimalEndpointDie_zero (by omega), optimalEndpointDie_last (by omega),
        fun i hi1 hi2 ↦ optimalEndpointDie_interior hi1 hi2⟩
    · rintro ⟨h0, hN, hint⟩
      ext i
      rw [optimalEndpointDie_apply]
      split_ifs with h
      · rcases h with hi0 | hiN
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, h0]
        · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hiN, hN]
      · exact hint i (by omega) (by omega)
    · rintro rfl
      exact ⟨optimalInteriorDie_zero (by omega), optimalInteriorDie_last (by omega),
        fun i hi1 hi2 ↦ optimalInteriorDie_interior hi1 hi2⟩
    · rintro ⟨h0, hN, hint⟩
      ext i
      rw [optimalInteriorDie_apply]
      split_ifs with h
      · rcases h with hi0 | hiN
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, h0]
        · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hiN, hN]
      · exact hint i (by omega) (by omega)
  rw [(hdie p).1, (hdie q).2, (hdie q).1, (hdie p).2]
  tauto

/-- Explicit $n = 3$ optimal dice vectors and minimum distance $D = \frac{1}{70}$. -/
lemma optimalTwoDice_three :
    optimalEndpointDie 3 = ![1 / 2, 0, 1 / 2] ∧
      optimalInteriorDie 3 = ![2 / 7, 3 / 7, 2 / 7] ∧
      optimalTwoDiceDist 3 = 1 / 70 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp <;> norm_num
  · rw [optimalTwoDiceDist_def]
    norm_num

/-- For $n \ge 3$, no pair of identical probability dice `(p, p)` achieves the minimum
sum-of-squares distance `optimalTwoDiceDist n` (refuting Gasarch and Kruskal's Matlab finding
for $n > 2$). -/
theorem optimalTwoDiceDist_lt_self {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    optimalTwoDiceDist n < twoDiceUniformDist n p p := by
  refine lt_of_le_of_ne (twoDiceUniformDist_ge_optimal (by omega) hp hp) fun heq ↦ ?_
  rcases (twoDiceUniformDist_eq_optimal_iff (by omega) hp hp).mp heq.symm with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact optimalEndpointDie_ne_optimalInteriorDie hn (h1.symm.trans h2)
  · exact optimalEndpointDie_ne_optimalInteriorDie hn (h2.symm.trans h1)

end TheoremOne

end Papers.arxiv_2304_08501
