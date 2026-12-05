module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swarnalipa Datta, Arijit Ghosh, Chandrima
   Kayal, Manaswi Paraashar, Manmatha Roy, "Spectral Norm, Economical Sieve, and Linear
   Invariance Testing of Boolean Functions", arXiv:2308.02662, https://arxiv.org/abs/2308.02662.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2308_02662.Defs
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_02662.BruckSmolensky

/-!
# Hamming Ball Separation: Large Spectral Norm, Small Approximate Spectral Norm

This module formalizes Section 5 of `arXiv:2308.02662` unconditionally under standard Lean axioms,
proving both the Cheung–Hatami–Zhao–Zilberstein (CHZZ) separation for the radius-1 Hamming ball
indicator `𝕀_{1, 0^n}` and the `2^{Ω(n²)}`-function Corollary, together with compiling
counterexamples for two source-paper slips documented in `README.md` (`## Formalization Notes`):

1. `log_alpha_neg_of_mem_Ioc`: `main.tex:820, 826` writes `O(log α)` for `α ∈ (0, 1/2]`, where
   `log α < 0 < 1 - α ≤ ‖𝕀_{1, 0^n}‖_{1, α}`; the intended bound is `O(log(1 / α))`.
2. `hammingBallIndicator_stabilized_by_perm`: `main.tex:834` asserts `M₁ ≠ M₂ → 𝕀_{1,0^n} ∘ M₁ ≠
   𝕀_{1,0^n} ∘ M₂`, which fails for every `n ≥ 2` because all `n!` permutation matrices stabilize
   `𝕀_{1,0^n}`. Quotienting `GL_n(𝔽₂)` by this `n!`-element stabilizer still yields
   `|GL_n(𝔽₂)| / n! ≥ 2^{n(n-1)/2} ≥ 2^{n²/4}` distinct functions, confirming the Corollary.

## Main results

- `Papers.arxiv_2308_02662.fourierCoeff_hammingBallIndicator_zero`: exact Fourier spectrum of
  `𝕀_{1, 0^n}`.
- `Papers.arxiv_2308_02662.chzz_spectralNorm_lower`: `‖𝕀_{1, 0^n}‖₁ ≥ (1/2) √n` for all `n ≥ 1`.
- `Papers.arxiv_2308_02662.chzz_approxSpectralNorm_upper`: `‖𝕀_{1, 0^n}‖_{1, α} ≤ 550 log(1/α)`
  for all `n : ℕ` and `α ∈ (0, 1/2]`, proved unconditionally via scaled Chebyshev–Lagrange
  derivative interpolation.
- `Papers.arxiv_2308_02662.chzz_hammingBall_separation`: combined CHZZ Theorem (`main.tex:817`).
- `Papers.arxiv_2308_02662.log_alpha_neg_of_mem_Ioc`,
  `Papers.arxiv_2308_02662.hammingBallIndicator_stabilized_by_perm`: counterexamples for
  `## Formalization Notes`.
- `Papers.arxiv_2308_02662.many_functions_small_approx_large_spectral`: Section 5 Corollary
  (`main.tex:825-827`) with `2^{n²/4}` distinct functions for every `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2308_02662

open Cslib Cslib.BitString Finset Matrix Polynomial
open scoped BigOperators

/-! ### Part 1: Exact Fourier spectrum and `Ω(√n)` spectral norm lower bound -/

/-- The `i`-th standard basis bitstring (`true` at `i`, `false` elsewhere). -/
private def singleBit {n : ℕ} (i : Fin n) : BitString n :=
  fun j ↦ decide (j = i)

/-- `singleBit` is injective. -/
private theorem singleBit_injective {n : ℕ} : Function.Injective (singleBit (n := n)) := by
  intro i j h
  have hi := congrFun h i
  simp only [singleBit, decide_true] at hi
  exact of_decide_eq_true hi.symm

/-- `weight (singleBit i) = 1`. -/
private theorem weight_singleBit {n : ℕ} (i : Fin n) : weight (singleBit i) = 1 := by
  unfold weight
  simp [singleBit, Finset.filter_eq']

/-- Characterization of the radius-1 Hamming ball around `0`: `weight x ≤ 1 ↔ x = 0 ∨ ∃ i, x = e_i`.
-/
private theorem weight_le_one_iff {n : ℕ} (x : BitString n) :
    weight x ≤ 1 ↔ x = 0 ∨ ∃ i : Fin n, x = singleBit i := by
  constructor
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · left
      funext j
      by_contra hj
      have htrue : x j = true := by cases hxj : x j <;> simp_all
      have hpos : 0 < weight x := Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, htrue⟩⟩
      omega
    · right
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      refine ⟨i, funext fun j ↦ ?_⟩
      have hmem : j ∈ univ.filter (fun k ↦ x k = true) ↔ j = i := by
        rw [hi, mem_singleton]
      simp only [mem_filter, mem_univ, true_and] at hmem
      by_cases hji : j = i
      · subst hji
        simp [singleBit, hmem.mpr rfl]
      · have hnt : x j ≠ true := fun ht ↦ hji (hmem.mp ht)
        have hfalse : x j = false := Bool.eq_false_iff.mpr hnt
        simp [singleBit, hji, hfalse]
  · rintro (rfl | ⟨i, rfl⟩)
    · simp [weight]
    · simp [weight_singleBit]

/-- Evaluation of `chi ℝ S` on a standard basis bitstring `singleBit i`. -/
private theorem chi_singleBit {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    chi ℝ S (singleBit i) = if i ∈ S then -1 else 1 := by
  rw [chi_eq_prod_univ, ← mul_prod_erase univ _ (mem_univ i)]
  have hrest : ∏ j ∈ univ.erase i,
      (if j ∈ S then (-1 : ℝ) ^ (singleBit i j).toNat else 1) = 1 := by
    refine prod_eq_one fun j hj ↦ ?_
    have hne : j ≠ i := (mem_erase.mp hj).1
    simp [singleBit, hne]
  rw [hrest, mul_one]
  by_cases hi : i ∈ S <;> simp [singleBit, hi]

/-- Exact Fourier coefficients of the radius-1 Hamming ball indicator `𝕀_{1, 0^n}`. -/
theorem fourierCoeff_hammingBallIndicator_zero {n : ℕ} (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ signVal (hammingBallIndicator n 0 x)) S =
      (if S = ∅ then (1 : ℝ) else 0) + (2 * (2 * (#S : ℝ) - n - 1)) / (2 : ℝ) ^ n := by
  have hpt (x : BitString n) :
      signVal (hammingBallIndicator n 0 x) = 1 - 2 * (if weight x ≤ 1 then (1 : ℝ) else 0) := by
    rw [signVal_hammingBallIndicator, add_zero]
    split_ifs <;> norm_num
  have hball_eq : univ.filter (fun x : BitString n ↦ weight x ≤ 1) =
      insert (0 : BitString n) (univ.image (singleBit (n := n))) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image, weight_le_one_iff]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
  have h0_notMem : (0 : BitString n) ∉ univ.image (singleBit (n := n)) := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro i hi
    have hw := congrArg weight hi
    rw [weight_singleBit] at hw
    simp [weight] at hw
  have hsum_ball : ∑ x : BitString n, (if weight x ≤ 1 then chi ℝ S x else 0) =
      (n : ℝ) + 1 - 2 * (#S : ℝ) := by
    rw [← sum_filter, hball_eq, sum_insert h0_notMem, sum_image (fun _ _ _ _ h ↦
      singleBit_injective h), chi_zero]
    simp_rw [chi_singleBit]
    have hsplit : ∑ i : Fin n, (if i ∈ S then (-1 : ℝ) else 1) = (n : ℝ) - 2 * (#S : ℝ) := by
      have h1 (i : Fin n) : (if i ∈ S then (-1 : ℝ) else 1) = 1 - 2 * (if i ∈ S then 1 else 0) := by
        split_ifs <;> norm_num
      simp_rw [h1, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sum_boole, Finset.filter_mem_eq_inter, univ_inter]
    linarith
  unfold fourierCoeff
  simp_rw [hpt, sub_mul, one_mul, mul_assoc]
  rw [expect_sub_distrib, expect_chi, ← mul_expect, expect_eq_sum_div_card, card_univ]
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by simp
  rw [hcard]
  have hite : ∑ x : BitString n, (if weight x ≤ 1 then (1 : ℝ) else 0) * chi ℝ S x =
      ∑ x : BitString n, (if weight x ≤ 1 then chi ℝ S x else 0) := by
    refine sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  rw [hite, hsum_ball]
  ring

/-- Absorption identity `(n + 1) C(n, k) = C(n + 1, k + 1) (k + 1)`. -/
private theorem succ_mul_choose_eq : ∀ n k : ℕ,
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => by simp
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
      have ih1 := succ_mul_choose_eq n k
      have ih2 := succ_mul_choose_eq n (k + 1)
      have h1 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      have h2 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      calc (n + 2) * (n + 1).choose (k + 1)
          = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by
              rw [← h1]; ring
        _ = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) + (n + 1).choose (k + 1) := by
              ring
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 2) * (k + 2) +
              (n + 1).choose (k + 1) := by rw [ih1, ih2]
        _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) * (k + 2) := by ring
        _ = (n + 2).choose (k + 2) * (k + 2) := by rw [h2]

/-- De Moivre telescoping identity for partial sums of `(n - 2k) C(n, k)`. -/
private theorem sum_range_sub_two_mul_choose (m' t : ℕ) :
    ∑ k ∈ range (t + 1), (((m' + 1 : ℝ) - 2 * (k : ℝ)) * ((m' + 1).choose k : ℝ)) =
      (m' + 1 : ℝ) * (m'.choose t : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih]
    have hpas : ((m' + 1).choose (t + 1) : ℝ) = (m'.choose t : ℝ) + (m'.choose (t + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ m' t
    have habs : ((m' + 1 : ℝ) * (m'.choose t : ℝ)) =
        ((t + 1 : ℝ) * ((m' + 1).choose (t + 1) : ℝ)) := by
      have hnat : (m' + 1) * m'.choose t = (m' + 1).choose (t + 1) * (t + 1) :=
        succ_mul_choose_eq m' t
      have hR : ((m' + 1 : ℝ) * (m'.choose t : ℝ)) =
          (((m' + 1).choose (t + 1) : ℝ) * (t + 1 : ℝ)) := by exact_mod_cast hnat
      linarith
    push_cast
    calc (m' + 1 : ℝ) * (m'.choose t : ℝ) +
            ((m' + 1 : ℝ) - 2 * ((t : ℝ) + 1)) * ((m' + 1).choose (t + 1) : ℝ)
        = (m' + 1 : ℝ) * (m'.choose t : ℝ) + (m' + 1 : ℝ) * ((m' + 1).choose (t + 1) : ℝ) -
            2 * (((t : ℝ) + 1) * ((m' + 1).choose (t + 1) : ℝ)) := by ring
      _ = (m' + 1 : ℝ) * ((m'.choose t : ℝ) + (m'.choose (t + 1) : ℝ)) -
            (m' + 1 : ℝ) * (m'.choose t : ℝ) := by rw [← habs, hpas]; ring
      _ = (m' + 1 : ℝ) * (m'.choose (t + 1) : ℝ) := by ring

/-- Lower bound on `∑_{k=0}^n C(n, k) |2k - n - 1|` via De Moivre telescoping:
`2 n C(n - 1, n / 2) ≤ ∑_{k=0}^n C(n, k) |2k - n - 1|` for all `n ≥ 1`. -/
private theorem two_mul_choose_le_sum_abs_shift (m' : ℕ) :
    2 * ((m' + 1 : ℝ) * (m'.choose ((m' + 1) / 2) : ℝ)) ≤
      ∑ k ∈ range (m' + 2), ((m' + 1).choose k : ℝ) * |2 * (k : ℝ) - (m' + 1 : ℝ) - 1| := by
  set t := (m' + 1) / 2
  have ht_le : t + 1 ≤ m' + 2 := by omega
  have hsplit := (Finset.sum_range_add_sum_Ico
    (fun k ↦ ((m' + 1).choose k : ℝ) * |2 * (k : ℝ) - (m' + 1 : ℝ) - 1|) ht_le).symm
  rw [hsplit]
  have hlow : ∑ k ∈ range (t + 1),
        ((m' + 1).choose k : ℝ) * |2 * (k : ℝ) - (m' + 1 : ℝ) - 1| =
      (m' + 1 : ℝ) * (m'.choose t : ℝ) + ∑ k ∈ range (t + 1), ((m' + 1).choose k : ℝ) := by
    have hpt (k : ℕ) (hk : k ∈ range (t + 1)) :
        ((m' + 1).choose k : ℝ) * |2 * (k : ℝ) - (m' + 1 : ℝ) - 1| =
          (((m' + 1 : ℝ) - 2 * (k : ℝ)) * ((m' + 1).choose k : ℝ)) + ((m' + 1).choose k : ℝ) := by
      have hk_le : 2 * k ≤ m' + 1 := by rw [mem_range] at hk; omega
      have hneg : 2 * (k : ℝ) - (m' + 1 : ℝ) - 1 ≤ 0 := by
        have : (2 * k : ℝ) ≤ (m' + 1 : ℝ) := by exact_mod_cast hk_le
        linarith
      rw [abs_of_nonpos hneg]
      ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_range_sub_two_mul_choose]
  have hhigh : ∑ k ∈ Ico (t + 1) (m' + 2),
        ((m' + 1).choose k : ℝ) * |2 * (k : ℝ) - (m' + 1 : ℝ) - 1| =
      (m' + 1 : ℝ) * (m'.choose t : ℝ) -
        ∑ k ∈ Ico (t + 1) (m' + 2), ((m' + 1).choose k : ℝ) := by
    have hpt (k : ℕ) (hk : k ∈ Ico (t + 1) (m' + 2)) :
        ((m' + 1).choose k : ℝ) * |2 * (k : ℝ) - (m' + 1 : ℝ) - 1| =
          -(((m' + 1 : ℝ) - 2 * (k : ℝ)) * ((m' + 1).choose k : ℝ)) -
            ((m' + 1).choose k : ℝ) := by
      have hk_ge : m' + 2 ≤ 2 * k := by rw [mem_Ico] at hk; omega
      have hnn : 0 ≤ 2 * (k : ℝ) - (m' + 1 : ℝ) - 1 := by
        have : (m' + 2 : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast hk_ge
        linarith
      rw [abs_of_nonneg hnn]
      ring
    rw [sum_congr rfl hpt, sum_sub_distrib, sum_neg_distrib]
    have htot := sum_range_sub_two_mul_choose m' (m' + 1)
    have hzero : m'.choose (m' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero, mul_zero] at htot
    have hsplit2 := Finset.sum_range_add_sum_Ico
      (fun k ↦ (((m' + 1 : ℝ) - 2 * (k : ℝ)) * ((m' + 1).choose k : ℝ))) ht_le
    rw [sum_range_sub_two_mul_choose, htot] at hsplit2
    linarith
  have htail : ∑ k ∈ Ico (t + 1) (m' + 2), ((m' + 1).choose k : ℝ) ≤
      ∑ k ∈ range (t + 1), ((m' + 1).choose k : ℝ) := by
    have hinj : ∑ k ∈ Ico (t + 1) (m' + 2), ((m' + 1).choose k : ℝ) =
        ∑ j ∈ (Ico (t + 1) (m' + 2)).image (fun k ↦ m' + 1 - k), ((m' + 1).choose j : ℝ) := by
      symm
      refine (sum_image fun a ha b hb hab ↦ ?_).trans (sum_congr rfl fun k hk ↦ ?_)
      · rw [Finset.mem_coe, mem_Ico] at ha hb; omega
      · rw [mem_Ico] at hk
        exact_mod_cast Nat.choose_symm (by omega : k ≤ m' + 1)
    rw [hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    rw [mem_Ico] at hk
    rw [mem_range]
    omega
  linarith

/-- Elementary central binomial lower bound: `(4m + 1) · C(2m, m)² ≥ 16^m` for all `m : ℕ`. -/
private theorem sixteen_pow_le_mul_central_choose_sq (m : ℕ) :
    16 ^ m ≤ (4 * m + 1) * (Nat.choose (2 * m) m) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrel : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
        (4 * m + 2) * Nat.choose (2 * m) m := by
      have h1 : Nat.choose (2 * (m + 1)) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ, Nat.succ_eq_add_one]
        have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
          have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
          simpa [show 2 * m + 1 - m = m + 1 by omega] using this
        omega
      have h2 : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
        have hnat := succ_mul_choose_eq (2 * m) m
        have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
          have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
          simpa [show 2 * m + 1 - m = m + 1 by omega] using this
        calc (m + 1) * Nat.choose (2 * m + 1) m
            = Nat.choose (2 * m + 1) (m + 1) * (m + 1) := by rw [hsym, mul_comm]
          _ = (2 * m + 1) * Nat.choose (2 * m) m := hnat.symm
      calc (m + 1) * Nat.choose (2 * (m + 1)) (m + 1)
          = 2 * ((m + 1) * Nat.choose (2 * m + 1) m) := by rw [h1]; ring
        _ = (4 * m + 2) * Nat.choose (2 * m) m := by rw [h2]; ring
    have hsq : (m + 1) ^ 2 * ((4 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) =
        (4 * m + 5) * (4 * m + 2) ^ 2 * (Nat.choose (2 * m) m) ^ 2 := by
      have : ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 =
          ((4 * m + 2) * Nat.choose (2 * m) m) ^ 2 := congrArg (· ^ 2) hrel
      nlinarith
    have hpoly : 16 * (m + 1) ^ 2 * (4 * m + 1) ≤ (4 * m + 5) * (4 * m + 2) ^ 2 := by
      nlinarith
    have hmul : (m + 1) ^ 2 * 16 ^ (m + 1) ≤
        (m + 1) ^ 2 * ((4 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) := by
      rw [hsq, pow_succ]
      calc (m + 1) ^ 2 * (16 ^ m * 16)
          = 16 * (m + 1) ^ 2 * 16 ^ m := by ring
        _ ≤ 16 * (m + 1) ^ 2 * ((4 * m + 1) * (Nat.choose (2 * m) m) ^ 2) :=
            Nat.mul_le_mul_left _ ih
        _ = (16 * (m + 1) ^ 2 * (4 * m + 1)) * (Nat.choose (2 * m) m) ^ 2 := by ring
        _ ≤ ((4 * m + 5) * (4 * m + 2) ^ 2) * (Nat.choose (2 * m) m) ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Lower bound on `C(n - 1, n / 2) / 2^(n - 1) ≥ 1 / √(3n)` for all `n ≥ 1`. -/
private theorem central_ratio_ge {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (n - 1) ≤ Real.sqrt (3 * (n : ℝ)) * ((n - 1).choose (n / 2) : ℝ) := by
  have hsq : ((2 : ℝ) ^ (n - 1)) ^ 2 ≤ 3 * (n : ℝ) * (((n - 1).choose (n / 2) : ℝ) ^ 2) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      have hpas : (2 * m).choose m = 2 * ((2 * m - 1).choose m) := by
        have h1 : (2 * m).choose m = (2 * m - 1).choose (m - 1) + (2 * m - 1).choose m := by
          simpa [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m),
            Nat.sub_add_cancel hm] using Nat.choose_succ_succ (2 * m - 1) (m - 1)
        have hsym : (2 * m - 1).choose (m - 1) = (2 * m - 1).choose m := by
          have := Nat.choose_symm (n := 2 * m - 1) (k := m) (by omega)
          simpa [show 2 * m - 1 - m = m - 1 by omega] using this
        omega
      have h16 : (16 : ℝ) ^ m ≤ (4 * (m : ℝ) + 1) * ((Nat.choose (2 * m) m : ℝ) ^ 2) := by
        exact_mod_cast sixteen_pow_le_mul_central_choose_sq m
      have hdiv : (m + m) / 2 = m := by omega
      have hsub : m + m - 1 = 2 * m - 1 := by omega
      rw [hdiv, hsub]
      have hpow : ((2 : ℝ) ^ (2 * m - 1)) ^ 2 * 4 = (16 : ℝ) ^ m := by
        have h1 : (2 : ℝ) ^ (2 * m - 1) * 2 = (2 : ℝ) ^ (2 * m) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
        have h2 : ((2 : ℝ) ^ (2 * m)) ^ 2 = (16 : ℝ) ^ m := by
          rw [← pow_mul, show 2 * m * 2 = 4 * m by omega, pow_mul]; norm_num
        rw [← h2, ← h1]; ring
      have hpasR : ((2 * m).choose m : ℝ) = 2 * (((2 * m - 1).choose m : ℝ)) := by
        exact_mod_cast hpas
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h41 : 4 * (m : ℝ) + 1 ≤ 3 * ((m + m : ℕ) : ℝ) := by push_cast; linarith
      have hnn : 0 ≤ (((2 * m - 1).choose m : ℝ) ^ 2) := sq_nonneg _
      rw [hpasR] at h16
      nlinarith
    · have hdiv : (2 * m + 1) / 2 = m := by omega
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hdiv, hsub]
      have h16 : (16 : ℝ) ^ m ≤ (4 * (m : ℝ) + 1) * ((Nat.choose (2 * m) m : ℝ) ^ 2) := by
        exact_mod_cast sixteen_pow_le_mul_central_choose_sq m
      have hpow : ((2 : ℝ) ^ (2 * m)) ^ 2 = (16 : ℝ) ^ m := by
        rw [← pow_mul, show 2 * m * 2 = 4 * m by omega, pow_mul]; norm_num
      have h41 : 4 * (m : ℝ) + 1 ≤ 3 * ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hnn : 0 ≤ ((Nat.choose (2 * m) m : ℝ) ^ 2) := sq_nonneg _
      nlinarith
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (Nat.cast_nonneg _)] at h1
  exact h1

/-- CHZZ spectral norm lower bound (`main.tex:819`): for every `n ≥ 1`,
`‖𝕀_{1, 0^n}‖₁ ≥ (1 / 2) √n`. -/
theorem chzz_spectralNorm_lower {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * Real.sqrt n ≤ spectralNorm (fun x ↦ signVal (hammingBallIndicator n 0 x)) := by
  by_cases hn2 : n ≤ 2
  · have h12 : n = 1 ∨ n = 2 := by omega
    rcases h12 with rfl | rfl
    · have hnorm : (1 : ℝ) ≤ spectralNorm (fun x ↦ signVal (hammingBallIndicator 1 0 x)) :=
        one_le_spectralNorm_bool _
      have hsq : Real.sqrt (1 : ℕ) = 1 := by simp
      rw [hsq]
      linarith
    · have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt2 : Real.sqrt ((2 : ℕ) : ℝ) ≤ 2 := by
        calc Real.sqrt ((2 : ℕ) : ℝ) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := hsqrt4
      calc (1 / 2 : ℝ) * Real.sqrt ((2 : ℕ) : ℝ)
          ≤ (1 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left hsqrt2 (by norm_num)
        _ = 1 := by norm_num
        _ ≤ spectralNorm (fun x ↦ signVal (hammingBallIndicator 2 0 x)) :=
            one_le_spectralNorm_bool _
  · have hn3 : 3 ≤ n := by omega
    set m' := n - 1
    have hn_eq : n = m' + 1 := by omega
    rw [spectralNorm_eq_sum]
    have hsum_all : ∑ S : Finset (Fin n),
          |2 * (2 * (#S : ℝ) - (n : ℝ) - 1)| =
        ∑ k ∈ range (n + 1), (n.choose k : ℝ) * |2 * (2 * (k : ℝ) - (n : ℝ) - 1)| := by
      have hpart : (univ : Finset (Finset (Fin n))) =
          (range (n + 1)).biUnion (fun k ↦ (univ : Finset (Fin n)).powersetCard k) := by
        ext S
        simp only [mem_univ, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and,
          true_iff]
        exact ⟨#S, Nat.lt_succ_of_le (by simpa using card_le_univ S), rfl⟩
      rw [hpart, sum_biUnion]
      · refine sum_congr rfl fun k _ ↦ ?_
        have hconst : ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
              |2 * (2 * (#S : ℝ) - (n : ℝ) - 1)| =
            ∑ _S ∈ (univ : Finset (Fin n)).powersetCard k,
              |2 * (2 * (k : ℝ) - (n : ℝ) - 1)| :=
          sum_congr rfl fun S hS ↦ by rw [(mem_powersetCard.mp hS).2]
        rw [hconst, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro S hS₁ hS₂
        exact hne ((mem_powersetCard.mp hS₁).2.symm.trans (mem_powersetCard.mp hS₂).2)
    have hdrop0 : (2 / (2 : ℝ) ^ n) *
          (∑ k ∈ range (n + 1), (n.choose k : ℝ) * |2 * (k : ℝ) - (n : ℝ) - 1| - ((n : ℝ) + 1)) ≤
        ∑ S : Finset (Fin n),
          |fourierCoeff (fun x ↦ signVal (hammingBallIndicator n 0 x)) S| := by
      have hge_erase : ∑ S ∈ univ.erase ∅,
            |fourierCoeff (fun x ↦ signVal (hammingBallIndicator n 0 x)) S| ≤
          ∑ S : Finset (Fin n),
            |fourierCoeff (fun x ↦ signVal (hammingBallIndicator n 0 x)) S| :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ ↦ abs_nonneg _
      refine le_trans ?_ hge_erase
      have hpt (S : Finset (Fin n)) (hS : S ∈ univ.erase ∅) :
          |fourierCoeff (fun x ↦ signVal (hammingBallIndicator n 0 x)) S| =
            |2 * (2 * (#S : ℝ) - (n : ℝ) - 1)| / (2 : ℝ) ^ n := by
        have hne : S ≠ ∅ := (mem_erase.mp hS).1
        simp only [fourierCoeff_hammingBallIndicator_zero, hne, ↓reduceIte, zero_add]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      rw [sum_congr rfl hpt]
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul]
      have hadd0 := add_sum_erase (univ : Finset (Finset (Fin n)))
        (fun S ↦ |2 * (2 * (#S : ℝ) - (n : ℝ) - 1)|) (mem_univ ∅)
      have h0val : |2 * (2 * ((∅ : Finset (Fin n)).card : ℝ) - (n : ℝ) - 1)| =
          2 * ((n : ℝ) + 1) := by
        simp only [card_empty, Nat.cast_zero]
        have hneg : 2 * (2 * (0 : ℝ) - (n : ℝ) - 1) ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]
        ring
      have hsum2 : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * |2 * (2 * (k : ℝ) - (n : ℝ) - 1)| =
          2 * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * |2 * (k : ℝ) - (n : ℝ) - 1| := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      have hsub_eq : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
            |2 * (2 * (#S : ℝ) - (n : ℝ) - 1)| =
          2 * (∑ k ∈ range (n + 1), (n.choose k : ℝ) * |2 * (k : ℝ) - (n : ℝ) - 1| -
            ((n : ℝ) + 1)) := by
        linarith
      exact le_of_eq (by rw [hsub_eq]; ring)
    have hdem : 2 * ((n : ℝ) * ((n - 1).choose (n / 2) : ℝ)) ≤
        ∑ k ∈ range (n + 1), (n.choose k : ℝ) * |2 * (k : ℝ) - (n : ℝ) - 1| := by
      have h := two_mul_choose_le_sum_abs_shift m'
      have hcast : (m' + 1 : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq.symm
      rw [show m' + 2 = n + 1 by omega, show m' + 1 = n by omega] at h
      simpa [m', hcast] using h
    have hchoose_ge2 : 2 ≤ (n - 1).choose (n / 2) := by
      have hle : (n - 1).choose 1 ≤ (n - 1).choose (n / 2) := by
        have hle_mid : (n - 1).choose 1 ≤ (n - 1).choose ((n - 1) / 2) :=
          Nat.choose_le_middle 1 (n - 1)
        by_cases hev : Even n
        · rcases hev with ⟨m, rfl⟩
          have hsym : (m + m - 1).choose m = (m + m - 1).choose (m - 1) := by
            have := Nat.choose_symm (n := m + m - 1) (k := m) (by omega)
            simpa [show m + m - 1 - m = m - 1 by omega] using this.symm
          have hdiv1 : (m + m) / 2 = m := by omega
          have hdiv2 : (m + m - 1) / 2 = m - 1 := by omega
          rw [hdiv1, hsym, ← hdiv2]
          exact hle_mid
        · have hdiv : n / 2 = (n - 1) / 2 := by
            rcases Nat.not_even_iff_odd.mp hev with ⟨m, rfl⟩
            omega
          rw [hdiv]
          exact hle_mid
      rw [Nat.choose_one_right] at hle
      omega
    have hn1_le : (n : ℝ) + 1 ≤ (n : ℝ) * ((n - 1).choose (n / 2) : ℝ) := by
      have hc : (2 : ℝ) ≤ ((n - 1).choose (n / 2) : ℝ) := by exact_mod_cast hchoose_ge2
      have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      nlinarith
    have hstep1 : (2 * (n : ℝ) * ((n - 1).choose (n / 2) : ℝ)) / (2 : ℝ) ^ n ≤
        (2 / (2 : ℝ) ^ n) *
          (∑ k ∈ range (n + 1), (n.choose k : ℝ) * |2 * (k : ℝ) - (n : ℝ) - 1| -
            ((n : ℝ) + 1)) := by
      have hdiff : (n : ℝ) * ((n - 1).choose (n / 2) : ℝ) ≤
          ∑ k ∈ range (n + 1), (n.choose k : ℝ) * |2 * (k : ℝ) - (n : ℝ) - 1| - ((n : ℝ) + 1) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ n)
      linarith [show (2 / (2 : ℝ) ^ n) * ((n : ℝ) * ((n - 1).choose (n / 2) : ℝ)) =
        (2 * (n : ℝ) * ((n - 1).choose (n / 2) : ℝ)) / (2 : ℝ) ^ n by ring]
    have hpow_eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hcent := central_ratio_ge hn
    have hstep2 : (1 / 2 : ℝ) * Real.sqrt n ≤
        (2 * (n : ℝ) * ((n - 1).choose (n / 2) : ℝ)) / (2 : ℝ) ^ n := by
      rw [hpow_eq, le_div_iff₀ (by positivity)]
      have hsqrt3 : Real.sqrt (3 * (n : ℝ)) = Real.sqrt 3 * Real.sqrt n :=
        Real.sqrt_mul (by norm_num) n
      have hsq3 : Real.sqrt 3 ≤ 2 := by
        have hsqrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := hsqrt4
      have hsqrt_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      calc (1 / 2 : ℝ) * Real.sqrt n * (2 * (2 : ℝ) ^ (n - 1))
          = Real.sqrt n * (2 : ℝ) ^ (n - 1) := by ring
        _ ≤ Real.sqrt n * (Real.sqrt (3 * (n : ℝ)) * ((n - 1).choose (n / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left hcent (Real.sqrt_nonneg _)
        _ = Real.sqrt 3 * (Real.sqrt n * Real.sqrt n) * ((n - 1).choose (n / 2) : ℝ) := by
            rw [hsqrt3]; ring
        _ = Real.sqrt 3 * (n : ℝ) * ((n - 1).choose (n / 2) : ℝ) := by rw [hsqrt_sq]
        _ ≤ 2 * (n : ℝ) * ((n - 1).choose (n / 2) : ℝ) := by
            have : 0 ≤ (n : ℝ) * ((n - 1).choose (n / 2) : ℝ) := by positivity
            nlinarith
    exact (hstep2.trans hstep1).trans hdrop0

/-! ### Part 2: `O(log(1/α))` approximate spectral norm upper bound via Chebyshev–Lagrange -/

/-- Spectral norm of `x ↦ c ^ weight x` equals `1` for every `c ∈ [-1, 1]`. -/
theorem spectralNorm_pow_weight {n : ℕ} {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    spectralNorm (fun x : BitString n ↦ c ^ weight x) = 1 := by
  let coeff (S : Finset (Fin n)) : ℝ := ((1 - c) / 2) ^ (#S) * ((1 + c) / 2) ^ (n - #S)
  have hexp : (fun x : BitString n ↦ c ^ weight x) =
      fun x ↦ ∑ S : Finset (Fin n), coeff S * chi ℝ S x := by
    funext x
    have hprod1 : c ^ weight x = ∏ i : Fin n, (if x i = true then c else 1) := by
      unfold weight
      rw [prod_ite, prod_const_one, mul_one, prod_const]
    have hprod2 : ∏ i : Fin n, (if x i = true then c else 1) =
        ∏ i : Fin n, ((1 - c) / 2 * (-1 : ℝ) ^ (x i).toNat + (1 + c) / 2) := by
      refine prod_congr rfl fun i _ ↦ ?_
      cases x i <;> simp <;> ring
    rw [hprod1, hprod2, Finset.prod_add]
    have hpow : (univ : Finset (Fin n)).powerset = univ := by ext S; simp
    rw [hpow]
    refine sum_congr rfl fun S _ ↦ ?_
    have hchi : ∏ i ∈ S, (-1 : ℝ) ^ (x i).toNat = chi ℝ S x := by
      rw [chi_eq_prod_univ, ← prod_filter, Finset.filter_mem_eq_inter, univ_inter]
    have hcard_sdiff : #(univ \ S) = n - #S := by
      rw [card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin]
    rw [prod_mul_distrib, prod_const, prod_const, hchi, hcard_sdiff]
    simp only [coeff]
    ring
  have hfc (S : Finset (Fin n)) :
      fourierCoeff (fun x : BitString n ↦ c ^ weight x) S = coeff S := by
    rw [hexp, fourierCoeff_sum_mul_chi]
  have hnn (S : Finset (Fin n)) : 0 ≤ coeff S := by
    simp only [coeff]
    have h1 : 0 ≤ (1 - c) / 2 := by linarith
    have h2 : 0 ≤ (1 + c) / 2 := by linarith
    positivity
  rw [spectralNorm_eq_sum]
  have hsum_eq : ∑ S : Finset (Fin n), |fourierCoeff (fun x ↦ c ^ weight x) S| =
      ∑ S : Finset (Fin n), coeff S * chi ℝ S 0 := by
    refine sum_congr rfl fun S _ ↦ ?_
    rw [hfc S, abs_of_nonneg (hnn S), chi_zero, mul_one]
  rw [hsum_eq, ← congrFun hexp 0]
  simp [weight]

/-- Chebyshev angles `θ_j = (2j + 1) π / (4m)` for `j : Fin (2m)`. -/
private noncomputable def chebAngle (m : ℕ) (j : Fin (2 * m)) : ℝ :=
  ((2 * (j.val : ℝ) + 1) * Real.pi) / (4 * (m : ℝ))

/-- Chebyshev nodes `c_j = cos(θ_j)` for `j : Fin (2m)`. -/
private noncomputable def chebNode (m : ℕ) (j : Fin (2 * m)) : ℝ :=
  Real.cos (chebAngle m j)

/-- `0 < chebAngle m j < π`. -/
private theorem chebAngle_mem_Ioo {m : ℕ} (hm : 1 ≤ m) (j : Fin (2 * m)) :
    0 < chebAngle m j ∧ chebAngle m j < Real.pi := by
  unfold chebAngle
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlt : 2 * (j.val : ℝ) + 1 < 4 * (m : ℝ) := by
    have : 2 * j.val + 1 < 4 * m := by omega
    exact_mod_cast this
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

/-- `chebNode m` is injective on `Fin (2 * m)` for `m ≥ 1`. -/
private theorem chebNode_injective {m : ℕ} (hm : 1 ≤ m) : Function.Injective (chebNode m) := by
  intro j₁ j₂ h
  have h1 := chebAngle_mem_Ioo hm j₁
  have h2 := chebAngle_mem_Ioo hm j₂
  have hang : chebAngle m j₁ = chebAngle m j₂ :=
    Real.strictAntiOn_cos.injOn ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ h
  unfold chebAngle at hang
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmul : (2 * (j₁.val : ℝ) + 1) * Real.pi = (2 * (j₂.val : ℝ) + 1) * Real.pi :=
    (div_left_inj₀ (by positivity : (4 * (m : ℝ)) ≠ 0)).mp hang
  have hval : (j₁.val : ℝ) = (j₂.val : ℝ) := by
    have := mul_right_cancel₀ Real.pi_ne_zero hmul
    linarith
  exact Fin.ext (Nat.cast_injective hval)

/-- `chebNode m j ≠ 0` for all `j : Fin (2 * m)`. -/
private theorem chebNode_ne_zero {m : ℕ} (hm : 1 ≤ m) (j : Fin (2 * m)) :
    chebNode m j ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  by_cases hj : j.val < m
  · have hpos : 0 < chebNode m j := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith [(chebAngle_mem_Ioo hm j).1, Real.pi_pos]
      · unfold chebAngle
        have hlt : 2 * (j.val : ℝ) + 1 < 2 * (m : ℝ) := by
          have : 2 * j.val + 1 < 2 * m := by omega
          exact_mod_cast this
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
    exact hpos.ne'
  · have hneg : chebNode m j < 0 := by
      apply Real.cos_neg_of_pi_div_two_lt_of_lt
      · unfold chebAngle
        have hgt : 2 * (m : ℝ) < 2 * (j.val : ℝ) + 1 := by
          have : 2 * m < 2 * j.val + 1 := by omega
          exact_mod_cast this
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [Real.pi_pos]
      · linarith [(chebAngle_mem_Ioo hm j).2, Real.pi_pos]
    exact hneg.ne

/-- Exact Chebyshev–Lagrange derivative weights on `Fin (2 * m)`: exact for `1_{k=1}` on `k < 2m`
and `ℓ₁`-norm at most `6 m`. -/
private theorem exists_cheb_deriv_weights {m : ℕ} (hm : 1 ≤ m) :
    ∃ w : Fin (2 * m) → ℝ,
      (∀ k : ℕ, k < 2 * m →
        ∑ j : Fin (2 * m), w j * (chebNode m j) ^ k = if k = 1 then 1 else 0) ∧
      ∑ j : Fin (2 * m), |w j| ≤ 6 * (m : ℝ) := by
  set D := 2 * m
  set c := chebNode m
  set P : ℝ[X] := Chebyshev.T ℝ (D : ℤ)
  set Q : ℝ[X] := Lagrange.nodal univ c
  have hcinj : Function.Injective c := chebNode_injective hm
  have hc_injOn : Set.InjOn c (univ : Finset (Fin D)) := fun _ _ _ _ h ↦ hcinj h
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  -- Evaluate `P`, `P'` at `0` and at `c j`.
  have hP_eval_node (j : Fin D) : P.eval (c j) = 0 := by
    change (Chebyshev.T ℝ (D : ℤ)).eval (Real.cos (chebAngle m j)) = 0
    rw [Chebyshev.T_real_cos]
    have hang : ((D : ℤ) : ℝ) * chebAngle m j = (j.val : ℝ) * Real.pi + Real.pi / 2 := by
      unfold chebAngle
      push_cast [D]
      field_simp [hm_pos.ne']
      ring
    rw [hang, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have hP_eval_zero : P.eval 0 = (-1 : ℝ) ^ m := by
    rw [← Real.cos_pi_div_two]
    change (Chebyshev.T ℝ (D : ℤ)).eval (Real.cos (Real.pi / 2)) = (-1 : ℝ) ^ m
    rw [Chebyshev.T_real_cos]
    have hang : ((D : ℤ) : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi := by
      push_cast [D]; ring
    rw [hang, Real.cos_nat_mul_pi]
  have hP_ne : P ≠ 0 := by
    intro h0
    have := hP_eval_zero
    rw [h0, eval_zero] at this
    exact (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) this.symm
  have hP'_eval_zero : (Polynomial.derivative P).eval 0 = 0 := by
    change (Polynomial.derivative (Chebyshev.T ℝ (D : ℤ))).eval 0 = 0
    rw [Chebyshev.T_derivative_eq_U, eval_mul, eval_intCast]
    have hU := Chebyshev.U_real_cos (Real.pi / 2) ((D : ℤ) - 1)
    rw [Real.sin_pi_div_two, mul_one, Real.cos_pi_div_two] at hU
    have hang : (((D : ℤ) - 1 : ℤ) + 1 : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi := by
      push_cast [D]; ring
    rw [hU, hang, Real.sin_nat_mul_pi, mul_zero]
  have hP'_eval_node (j : Fin D) :
      (Polynomial.derivative P).eval (c j) * Real.sin (chebAngle m j) =
        (D : ℝ) * (-1 : ℝ) ^ j.val := by
    change (Polynomial.derivative (Chebyshev.T ℝ (D : ℤ))).eval (Real.cos (chebAngle m j)) *
        Real.sin (chebAngle m j) = (D : ℝ) * (-1 : ℝ) ^ j.val
    rw [Chebyshev.T_derivative_eq_U, eval_mul, eval_intCast, mul_assoc, Chebyshev.U_real_cos]
    have hang : (((D : ℤ) - 1 : ℤ) + 1 : ℝ) * chebAngle m j =
        (j.val : ℝ) * Real.pi + Real.pi / 2 := by
      unfold chebAngle
      push_cast [D]
      field_simp [hm_pos.ne']
      ring
    rw [hang, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    push_cast
    rfl
  -- Relate `P = C a * Q` via degree + roots (`eq_of_degree_le_of_eval_index_eq`).
  set a : ℝ := P.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hP_deg : P.degree = (D : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hP_ne, Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hQ_deg : Q.degree = (D : ℕ) := by
    rw [Lagrange.degree_nodal, card_univ, Fintype.card_fin]
  have hPQ : P = C a * Q := by
    refine Polynomial.eq_of_degree_le_of_eval_index_eq univ hc_injOn ?_ ?_ ?_ ?_
    · rw [hP_deg, card_univ, Fintype.card_fin]
    · rw [degree_C_mul ha_ne, hP_deg, hQ_deg]
    · rw [leadingCoeff_mul, leadingCoeff_C,
        (Lagrange.nodal_monic (s := univ) (v := c)).leadingCoeff, mul_one]
    · intro j _
      rw [hP_eval_node j, eval_mul, Lagrange.eval_nodal_at_node (mem_univ j), mul_zero]
  have hQ'_zero : (Polynomial.derivative Q).eval 0 = 0 := by
    have h1 := congrArg (fun p ↦ (Polynomial.derivative p).eval 0) hPQ
    simp only [hP'_eval_zero, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul,
      eval_C] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left ha_ne
  -- Define weights as derivatives of Lagrange basis polynomials at `0`.
  let w : Fin D → ℝ := fun j ↦ (Polynomial.derivative (Lagrange.basis univ c j)).eval 0
  refine ⟨w, ?_, ?_⟩
  · -- Exactness on `X ^ k` for `k < D`.
    intro k hk
    have hdeg : (X ^ k : ℝ[X]).degree < #(univ : Finset (Fin D)) := by
      rw [degree_X_pow, card_univ, Fintype.card_fin]
      exact_mod_cast hk
    have hinterp : (X ^ k : ℝ[X]) = Lagrange.interpolate univ c (fun j ↦ (c j) ^ k) :=
      Lagrange.eq_interpolate_of_eval_eq (fun j ↦ (c j) ^ k) hc_injOn hdeg fun j _ ↦ by simp
    have hderiv := congrArg (fun p ↦ (Polynomial.derivative p).eval 0) hinterp
    rw [Lagrange.interpolate_apply, derivative_sum, ← coe_evalRingHom, map_sum] at hderiv
    simp only [coe_evalRingHom] at hderiv
    have hrhs :
        ∑ j : Fin D, (Polynomial.derivative (C (c j ^ k) * Lagrange.basis univ c j)).eval 0 =
        ∑ j : Fin D, w j * (c j) ^ k := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [derivative_C_mul, eval_mul, eval_C]
      ring
    rw [hrhs] at hderiv
    rw [← hderiv, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    rcases k with _ | _ | k'
    · simp
    · simp
    · simp
  · -- Formula for `|w j|` and `ℓ₁`-norm bound `≤ 6 m`.
    have hw_abs (j : Fin D) :
        |w j| = Real.sin (chebAngle m j) / ((D : ℝ) * (c j) ^ 2) := by
      have hmul_poly : (X - C (c j)) * Lagrange.basis univ c j =
          C (Lagrange.nodalWeight univ c j) * Q := by
        rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_univ j),
          ← Lagrange.nodal_erase_eq_nodal_div (mem_univ j), ← mul_assoc,
          mul_comm (X - C (c j)), mul_assoc, ← Lagrange.nodal_eq_mul_nodal_erase (mem_univ j)]
      have heval0 := congrArg (fun p ↦ p.eval 0) hmul_poly
      simp only [eval_mul, eval_sub, eval_X, eval_C, zero_sub] at heval0
      have hderiv0 := congrArg (fun p ↦ (Polynomial.derivative p).eval 0) hmul_poly
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        zero_mul, zero_add, eval_add, eval_mul, eval_sub, eval_X, eval_C, zero_sub,
        hQ'_zero, mul_zero] at hderiv0
      have hLj0 : (Lagrange.basis univ c j).eval 0 = c j * w j := by linarith
      rw [hLj0] at heval0
      have hQ0 : a * Q.eval 0 = (-1 : ℝ) ^ m := by
        have := congrArg (fun p ↦ p.eval 0) hPQ
        simpa [hP_eval_zero] using this.symm
      have hQ'j : a * (Polynomial.derivative Q).eval (c j) =
          (Polynomial.derivative P).eval (c j) := by
        have := congrArg (fun p ↦ (Polynomial.derivative p).eval (c j)) hPQ
        simpa [derivative_mul, derivative_C] using this.symm
      have hsin_pos : 0 < Real.sin (chebAngle m j) :=
        Real.sin_pos_of_pos_of_lt_pi (chebAngle_mem_Ioo hm j).1 (chebAngle_mem_Ioo hm j).2
      have hP'j_ne : (Polynomial.derivative P).eval (c j) ≠ 0 := by
        intro h0
        have := hP'_eval_node j
        rw [h0, zero_mul] at this
        have hrhs_ne : (D : ℝ) * (-1 : ℝ) ^ j.val ≠ 0 :=
          mul_ne_zero hD_pos.ne' (pow_ne_zero _ (by norm_num))
        exact hrhs_ne this.symm
      have hQ'j_ne : (Polynomial.derivative Q).eval (c j) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hQ'j
        exact hP'j_ne hQ'j.symm
      have hcj_ne : c j ≠ 0 := chebNode_ne_zero hm j
      rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ j)] at heval0
      have hw_eq : -(c j) ^ 2 * (Polynomial.derivative P).eval (c j) * w j = (-1 : ℝ) ^ m := by
        have h1 : -(c j) ^ 2 * w j = ((Polynomial.derivative Q).eval (c j))⁻¹ * Q.eval 0 := by
          linarith
        have h2 : a * ((Polynomial.derivative Q).eval (c j) * (-(c j) ^ 2 * w j)) =
            (-1 : ℝ) ^ m := by
          rw [h1, ← mul_assoc ((Polynomial.derivative Q).eval (c j)),
            mul_inv_cancel₀ hQ'j_ne, one_mul, hQ0]
        rw [← mul_assoc, hQ'j] at h2
        linarith
      have hw_sin : -(c j) ^ 2 * ((D : ℝ) * (-1 : ℝ) ^ j.val) * w j =
          (-1 : ℝ) ^ m * Real.sin (chebAngle m j) := by
        have h := congrArg (· * Real.sin (chebAngle m j)) hw_eq
        have hlhs : -(c j) ^ 2 * (Polynomial.derivative P).eval (c j) * w j *
            Real.sin (chebAngle m j) =
            -(c j) ^ 2 * ((Polynomial.derivative P).eval (c j) *
              Real.sin (chebAngle m j)) * w j := by
          ring
        rw [hlhs, hP'_eval_node j] at h
        exact h
      have habs_eq := congrArg abs hw_sin
      simp only [abs_mul, abs_neg, abs_pow, abs_one, one_pow, mul_one, one_mul,
        abs_of_pos hD_pos, abs_of_pos hsin_pos, abs_of_nonneg (sq_nonneg (c j))] at habs_eq
      rw [eq_div_iff (by positivity)]
      linarith
    -- Apply Jordan's inequality `sin φ ≥ (2 / π) φ` on `[0, π / 2]`.
    have hjordan (j : Fin D) :
        let r : ℕ := if j.val < m then m - 1 - j.val else j.val - m
        (2 * (r : ℝ) + 1) / (D : ℝ) ≤ |c j| := by
      dsimp only
      by_cases hj : j.val < m
      · simp only [hj, ↓reduceIte]
        have hφ_eq : Real.pi / 2 - chebAngle m j =
            ((2 * ((m - 1 - j.val : ℕ) : ℝ) + 1) * Real.pi) / (4 * (m : ℝ)) := by
          unfold chebAngle
          have hsub : ((m - 1 - j.val : ℕ) : ℝ) = (m : ℝ) - 1 - (j.val : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub hm, Nat.cast_one]
          rw [hsub]
          field_simp [hm_pos.ne']
          ring
        have hφ_nn : 0 ≤ Real.pi / 2 - chebAngle m j := by
          rw [hφ_eq]; positivity
        have hφ_le : Real.pi / 2 - chebAngle m j ≤ Real.pi / 2 := by
          linarith [(chebAngle_mem_Ioo hm j).1]
        have hsin := Real.mul_le_sin hφ_nn hφ_le
        rw [Real.sin_pi_div_two_sub] at hsin
        have hcalc : 2 / Real.pi * (Real.pi / 2 - chebAngle m j) =
            (2 * ((m - 1 - j.val : ℕ) : ℝ) + 1) / (D : ℝ) := by
          rw [hφ_eq]
          push_cast [D]
          field_simp [Real.pi_ne_zero, hm_pos.ne']
          ring
        rw [hcalc] at hsin
        exact hsin.trans (le_abs_self _)
      · simp only [hj, ↓reduceIte]
        have hφ_eq : chebAngle m j - Real.pi / 2 =
            ((2 * ((j.val - m : ℕ) : ℝ) + 1) * Real.pi) / (4 * (m : ℝ)) := by
          unfold chebAngle
          have hsub : ((j.val - m : ℕ) : ℝ) = (j.val : ℝ) - (m : ℝ) :=
            Nat.cast_sub (by omega)
          rw [hsub]
          field_simp [hm_pos.ne']
          ring
        have hφ_nn : 0 ≤ chebAngle m j - Real.pi / 2 := by
          rw [hφ_eq]; positivity
        have hφ_le : chebAngle m j - Real.pi / 2 ≤ Real.pi / 2 := by
          linarith [(chebAngle_mem_Ioo hm j).2]
        have hsin := Real.mul_le_sin hφ_nn hφ_le
        rw [Real.sin_sub_pi_div_two] at hsin
        have hcalc : 2 / Real.pi * (chebAngle m j - Real.pi / 2) =
            (2 * ((j.val - m : ℕ) : ℝ) + 1) / (D : ℝ) := by
          rw [hφ_eq]
          push_cast [D]
          field_simp [Real.pi_ne_zero, hm_pos.ne']
          ring
        rw [hcalc] at hsin
        exact hsin.trans (neg_le_abs _)
    have hw_le (j : Fin D) :
        let r : ℕ := if j.val < m then m - 1 - j.val else j.val - m
        |w j| ≤ (D : ℝ) / (2 * (r : ℝ) + 1) ^ 2 := by
      dsimp only
      rw [hw_abs j]
      set r : ℕ := if j.val < m then m - 1 - j.val else j.val - m
      have hj := hjordan j
      have hsq : ((2 * (r : ℝ) + 1) / (D : ℝ)) ^ 2 ≤ (c j) ^ 2 := by
        rw [← sq_abs (c j)]
        exact pow_le_pow_left₀ (by positivity) hj 2
      have hden : (2 * (r : ℝ) + 1) ^ 2 / (D : ℝ) ≤ (D : ℝ) * (c j) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hsq hD_pos.le
        have hlhs : (D : ℝ) * ((2 * (r : ℝ) + 1) / (D : ℝ)) ^ 2 =
            (2 * (r : ℝ) + 1) ^ 2 / (D : ℝ) := by
          field_simp [hD_pos.ne']
        linarith
      calc Real.sin (chebAngle m j) / ((D : ℝ) * (c j) ^ 2)
          ≤ 1 / ((D : ℝ) * (c j) ^ 2) :=
            div_le_div_of_nonneg_right (Real.sin_le_one _) (by positivity)
        _ ≤ 1 / ((2 * (r : ℝ) + 1) ^ 2 / (D : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) hden
        _ = (D : ℝ) / (2 * (r : ℝ) + 1) ^ 2 := by rw [one_div_div]
    -- Elementary telescoping bound `∑ r ∈ range m, 1 / (2r + 1)² ≤ 3 / 2`.
    have htel : ∀ k : ℕ, ∑ r ∈ range k, (1 : ℝ) / (2 * (r : ℝ) + 1) ^ 2 ≤ 3 / 2 := by
      intro k
      rcases k with _ | k'
      · norm_num
      · have htele (t : ℕ) :
            ∑ r ∈ range t, (1 : ℝ) / (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
              (1 / 2 : ℝ) * (1 - 1 / (2 * (t : ℝ) + 1)) := by
          induction t with
          | zero => norm_num
          | succ t iht =>
            rw [sum_range_succ]
            have hstep : (1 : ℝ) / (2 * ((t + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
                (1 / 2 : ℝ) * (1 / (2 * (t : ℝ) + 1) - 1 / (2 * ((t + 1 : ℕ) : ℝ) + 1)) := by
              have hdiff : (1 / 2 : ℝ) * (1 / (2 * (t : ℝ) + 1) - 1 / (2 * (t : ℝ) + 3)) =
                  1 / ((2 * (t : ℝ) + 1) * (2 * (t : ℝ) + 3)) := by
                field_simp [show (2 * (t : ℝ) + 1) ≠ 0 by positivity,
                  show (2 * (t : ℝ) + 3) ≠ 0 by positivity]
                ring
              have hcast : 2 * ((t + 1 : ℕ) : ℝ) + 1 = 2 * (t : ℝ) + 3 := by push_cast; ring
              rw [hcast, hdiff]
              refine one_div_le_one_div_of_le (by positivity) ?_
              nlinarith
            linarith
        rw [Finset.sum_range_succ']
        have h0 : (1 : ℝ) / (2 * ((0 : ℕ) : ℝ) + 1) ^ 2 = 1 := by norm_num
        rw [h0]
        have h1 := htele k'
        have hnn : (0 : ℝ) ≤ 1 / (2 * (k' : ℝ) + 1) := by positivity
        linarith
    -- Split `Fin (2 * m)` into lower half `j < m` and upper half `j ≥ m`.
    have hsum_split : ∑ j : Fin D, |w j| ≤
        2 * ((D : ℝ) * ∑ r ∈ range m, (1 : ℝ) / (2 * (r : ℝ) + 1) ^ 2) := by
      calc ∑ j : Fin D, |w j|
          ≤ ∑ j : Fin D,
              (D : ℝ) / (2 * ((if j.val < m then m - 1 - j.val else j.val - m : ℕ) : ℝ) + 1) ^ 2 :=
            sum_le_sum fun j _ ↦ hw_le j
        _ = (∑ j ∈ univ.filter (fun j : Fin D ↦ j.val < m),
              (D : ℝ) / (2 * ((m - 1 - j.val : ℕ) : ℝ) + 1) ^ 2) +
            (∑ j ∈ univ.filter (fun j : Fin D ↦ ¬ j.val < m),
              (D : ℝ) / (2 * ((j.val - m : ℕ) : ℝ) + 1) ^ 2) := by
            rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin D ↦ j.val < m)]
            congr 1
            · refine sum_congr rfl fun j hj ↦ by simp [(mem_filter.mp hj).2]
            · refine sum_congr rfl fun j hj ↦ by simp [(mem_filter.mp hj).2]
        _ = (∑ r ∈ range m, (D : ℝ) / (2 * (r : ℝ) + 1) ^ 2) +
            (∑ r ∈ range m, (D : ℝ) / (2 * (r : ℝ) + 1) ^ 2) := by
            congr 1
            · refine Finset.sum_bij (fun j _ ↦ m - 1 - j.val) ?_ ?_ ?_ ?_
              · intro j hj; rw [mem_filter] at hj; rw [mem_range]; omega
              · intro j₁ hj₁ j₂ hj₂ h
                rw [mem_filter] at hj₁ hj₂; exact Fin.ext (by omega)
              · intro r hr
                rw [mem_range] at hr
                refine ⟨⟨m - 1 - r, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                  by dsimp; omega⟩
              · intro _ _; rfl
            · refine Finset.sum_bij (fun j _ ↦ j.val - m) ?_ ?_ ?_ ?_
              · intro j hj; rw [mem_filter] at hj; rw [mem_range]; omega
              · intro j₁ hj₁ j₂ hj₂ h
                rw [mem_filter] at hj₁ hj₂; exact Fin.ext (by omega)
              · intro r hr
                rw [mem_range] at hr
                refine ⟨⟨m + r, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                  by dsimp; omega⟩
              · intro _ _; rfl
        _ = 2 * ((D : ℝ) * ∑ r ∈ range m, (1 : ℝ) / (2 * (r : ℝ) + 1) ^ 2) := by
            simp_rw [div_eq_mul_inv, ← mul_sum, one_mul]
            ring
    have h32 := htel m
    have hD_eq : (D : ℝ) = 2 * (m : ℝ) := by push_cast [D]; ring
    nlinarith

/-- Helper: `24 * m ≤ 2 ^ m` for all `m ≥ 8`. -/
private theorem twentyfour_mul_le_two_pow {m : ℕ} (hm : 8 ≤ m) : 24 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- Helper: triangle inequality for `spectralNorm` of finite sums. -/
private theorem spectralNorm_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → BitString n → ℝ) :
    spectralNorm (fun x ↦ ∑ i ∈ s, F i x) ≤ ∑ i ∈ s, spectralNorm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact le_of_eq (spectralNorm_zero n)
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (spectralNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- CHZZ approximate spectral norm upper bound (`main.tex:820`, corrected to `O(log(1/α))`):
for every `n : ℕ` and every `α ∈ (0, 1/2]`,
`‖𝕀_{1, 0^n}‖_{1, α} ≤ 550 · log(1 / α)`, uniformly in `n`. -/
theorem chzz_approxSpectralNorm_upper (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    approxSpectralNorm α (fun x ↦ signVal (hammingBallIndicator n 0 x)) ≤
      550 * Real.log (1 / α) := by
  set k₀ := Nat.clog 2 (Nat.ceil (1 / α))
  set m := k₀ + 8
  have hm8 : 8 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨w, hw_exact, hw_l1⟩ := exists_cheb_deriv_weights hm1
  let pOne : BitString n → ℝ := fun x ↦
    ∑ j : Fin (2 * m), (2 * w j) * (chebNode m j / 2) ^ weight x
  let G : BitString n → ℝ := fun x ↦ 1 - 2 * ((0 : ℝ) ^ weight x) - 2 * pOne x
  -- Step 1: Verify `IsApprox α (signVal ∘ hammingBallIndicator n 0) G`.
  have hG_approx : IsApprox α (fun x ↦ signVal (hammingBallIndicator n 0 x)) G :=
    isApprox_iff.mpr fun x ↦ by
    rw [signVal_hammingBallIndicator, add_zero]
    by_cases hlt : weight x < 2 * m
    · have hpOne_eq : pOne x = if weight x = 1 then 1 else 0 := by
        simp only [pOne, div_pow]
        have hfac : ∑ j : Fin (2 * m), 2 * w j * (chebNode m j ^ weight x / (2 : ℝ) ^ weight x) =
            (2 / (2 : ℝ) ^ weight x) * ∑ j : Fin (2 * m), w j * chebNode m j ^ weight x := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ ↦ by ring
        rw [hfac, hw_exact (weight x) hlt]
        split_ifs with h1
        · rw [h1]; norm_num
        · ring
      have hGx : G x = if weight x ≤ 1 then -1 else 1 := by
        simp only [G, hpOne_eq]
        rcases Nat.eq_zero_or_pos (weight x) with h0 | hpos
        · simp [h0]; norm_num
        · by_cases h1 : weight x = 1
          · simp [h1]; norm_num
          · have h2 : ¬ weight x ≤ 1 := by omega
            have h0pow : (0 : ℝ) ^ weight x = 0 := zero_pow hpos.ne'
            simp [h1, h2, h0pow]
      rw [hGx, sub_self, abs_zero]
      exact hα0.le
    · have hge : 2 * m ≤ weight x := not_lt.mp hlt
      have hgt1 : ¬ weight x ≤ 1 := by omega
      have hpos : weight x ≠ 0 := by omega
      have hGx : G x = 1 - 2 * pOne x := by
        simp [G, zero_pow hpos]
      rw [ite_eq_right hgt1, hGx]
      have hdiff : (1 : ℝ) - (1 - 2 * pOne x) = 2 * pOne x := by ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hpOne_abs : |pOne x| ≤ 12 * (m : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
        calc |∑ j : Fin (2 * m), 2 * w j * (chebNode m j / 2) ^ weight x|
            ≤ ∑ j : Fin (2 * m), |2 * w j * (chebNode m j / 2) ^ weight x| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin (2 * m), 2 * |w j| * (1 / 2 : ℝ) ^ (2 * m) := by
              refine sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
              have hc_le : |chebNode m j / 2| ≤ 1 / 2 := by
                rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by norm_num)
              have hpow_le : |chebNode m j / 2| ^ weight x ≤ (1 / 2 : ℝ) ^ (2 * m) :=
                (pow_le_pow_left₀ (abs_nonneg _) hc_le (weight x)).trans
                  (pow_le_pow_of_le_one (by positivity) (by norm_num) hge)
              exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = 2 * (∑ j : Fin (2 * m), |w j|) * (1 / 2 : ℝ) ^ (2 * m) := by
              rw [← sum_mul, ← mul_sum]
          _ ≤ 2 * (6 * (m : ℝ)) * (1 / 2 : ℝ) ^ (2 * m) := by gcongr
          _ = 12 * (m : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by ring
      -- Show `24 * m * (1 / 2)^(2m) ≤ α`.
      have h24m : (24 * (m : ℝ)) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast twentyfour_mul_le_two_pow hm8
      have halpha : 1 / α ≤ (2 : ℝ) ^ m := by
        have h1 : 1 / α ≤ (Nat.ceil (1 / α) : ℝ) := Nat.le_ceil _
        have h2 : Nat.ceil (1 / α) ≤ 2 ^ k₀ := Nat.le_pow_clog one_lt_two _
        have h3 : 2 ^ k₀ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact h1.trans (by exact_mod_cast h2.trans h3)
      have hprod : 24 * (m : ℝ) * (1 / α) ≤ (2 : ℝ) ^ (2 * m) := by
        have h2m : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
          rw [← pow_add, two_mul]
        rw [h2m]
        exact mul_le_mul h24m halpha (by positivity) (by positivity)
      have hfin : 24 * (m : ℝ) * (1 / 2 : ℝ) ^ (2 * m) ≤ α := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hprod hα0.le
        have hlhs : 24 * (m : ℝ) * (1 / α) * α = 24 * (m : ℝ) := by field_simp [hα0.ne']
        linarith
      linarith
  -- Step 2: Bound `spectralNorm G ≤ 3 + 24 * m ≤ 550 * log(1 / α)`.
  have hG_norm : spectralNorm G ≤ 3 + 24 * (m : ℝ) := by
    have hrewrite : G = fun x ↦
        ((fun _ : BitString n ↦ (1 : ℝ)) x + ((-2 : ℝ) * (0 : ℝ) ^ weight x)) +
          ((-2 : ℝ) * pOne x) := by
      funext x; simp [G]; ring
    have hnorm1 : spectralNorm (fun _ : BitString n ↦ (1 : ℝ)) = 1 := by
      simpa using spectralNorm_pow_weight (n := n) (c := 1) (by norm_num) (by norm_num)
    have hnorm0 : spectralNorm (fun x : BitString n ↦ (0 : ℝ) ^ weight x) = 1 :=
      spectralNorm_pow_weight (by norm_num) (by norm_num)
    have hnormP : spectralNorm pOne ≤ 12 * (m : ℝ) := by
      calc spectralNorm pOne
          ≤ ∑ j : Fin (2 * m),
              spectralNorm (fun x : BitString n ↦ (2 * w j) * (chebNode m j / 2) ^ weight x) :=
            spectralNorm_sum_le univ _
        _ = ∑ j : Fin (2 * m), |2 * w j| * 1 := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [spectralNorm_const_mul]
            congr 1
            have hc : |chebNode m j| ≤ 1 := Real.abs_cos_le_one (chebAngle m j)
            exact spectralNorm_pow_weight
              (by linarith [(abs_le.mp hc).1]) (by linarith [(abs_le.mp hc).2])
        _ = 2 * ∑ j : Fin (2 * m), |w j| := by
            rw [mul_sum]
            refine sum_congr rfl fun j _ ↦ by
              rw [mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (6 * (m : ℝ)) := by linarith
        _ = 12 * (m : ℝ) := by ring
    rw [hrewrite]
    have h1 := spectralNorm_add_le
      (fun x : BitString n ↦ (1 : ℝ) + (-2 : ℝ) * (0 : ℝ) ^ weight x)
      (fun x : BitString n ↦ (-2 : ℝ) * pOne x)
    have h2 := spectralNorm_add_le
      (fun _ : BitString n ↦ (1 : ℝ)) (fun x : BitString n ↦ (-2 : ℝ) * (0 : ℝ) ^ weight x)
    have h3 : spectralNorm (fun x : BitString n ↦ (-2 : ℝ) * (0 : ℝ) ^ weight x) = 2 := by
      rw [spectralNorm_const_mul, hnorm0]; norm_num
    have h4 : spectralNorm (fun x : BitString n ↦ (-2 : ℝ) * pOne x) = 2 * spectralNorm pOne := by
      rw [spectralNorm_const_mul]; norm_num
    linarith
  -- Step 3: Bound `3 + 24 * (k₀ + 8) ≤ 550 * log(1 / α)`.
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / α) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hα0]; linarith))
  have hk0_le : (k₀ : ℝ) ≤ 6 * Real.log (1 / α) := by
    have hceil_le : (Nat.ceil (1 / α) : ℝ) ≤ 2 / α := by
      have h1 : (Nat.ceil (1 / α) : ℝ) < 1 / α + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (2 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
      have h3 : 2 / α = 1 / α + 1 / α := by ring
      linarith
    rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
    · rw [h0, Nat.cast_zero]; linarith
    · have h1 : k₀ - 1 < k₀ := by omega
      have hpow : (2 : ℝ) ^ (k₀ - 1) < (Nat.ceil (1 / α) : ℝ) := by
        exact_mod_cast (Nat.lt_clog_iff_pow_lt (by norm_num)).mp h1
      have hlog_pow : ((k₀ - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (2 / α) := by
        have hlt := Real.log_lt_log (by positivity) (hpow.trans_le hceil_le)
        rwa [Real.log_pow] at hlt
      have hlog2 : Real.log (2 / α) ≤ 2 * Real.log (1 / α) := by
        rw [show (2 / α : ℝ) = 2 * (1 / α) by ring, Real.log_mul (by norm_num) (by positivity)]
        have := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hα0]; linarith : (2 : ℝ) ≤ 1 / α)
        linarith
      have hsub : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
        rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [hsub] at hlog_pow
      nlinarith [half_le_log_two]
  have hm_cast : (m : ℝ) = (k₀ : ℝ) + 8 := by push_cast [m]; ring
  have hnorm_final : spectralNorm G ≤ 550 * Real.log (1 / α) := by
    rw [hm_cast] at hG_norm
    linarith
  exact (approxSpectralNorm_le hG_approx).trans hnorm_final

/-- Combined CHZZ Theorem (Section 5, `main.tex:817-821`, with corrected `O(log(1/α))`):
the radius-1 Hamming ball indicator `𝕀_{1, 0^n}` has `‖𝕀_{1, 0^n}‖₁ = Ω(√n)` and
`‖𝕀_{1, 0^n}‖_{1, α} = O(log(1 / α))` uniformly in `n` for all `α ∈ (0, 1/2]`. -/
theorem chzz_hammingBall_separation :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      (∀ n : ℕ, 1 ≤ n →
        c * Real.sqrt n ≤ spectralNorm (fun x ↦ signVal (hammingBallIndicator n 0 x))) ∧
      (∀ (n : ℕ) (α : ℝ), 0 < α → α ≤ 1 / 2 →
        approxSpectralNorm α (fun x ↦ signVal (hammingBallIndicator n 0 x)) ≤
          C * Real.log (1 / α)) :=
  ⟨1 / 2, 550, by norm_num, by norm_num,
    fun _ hn ↦ chzz_spectralNorm_lower hn,
    fun n _ hα0 hα1 ↦ chzz_approxSpectralNorm_upper n hα0 hα1⟩

/-! ### Part 3: Counterexamples for `## Formalization Notes` and Section 5 Corollary -/

/-- Counterexample witness for `## Formalization Notes` (`main.tex:820, 826`): for every
`α ∈ (0, 1/2]`, `log α < 0`, whereas `‖𝕀_{1, 0^n}‖_{1, α} ≥ 1 - α ≥ 1/2 > 0`; hence `O(log α)`
is a typo for `O(log(1 / α))`. -/
theorem log_alpha_neg_of_mem_Ioc {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    Real.log α < 0 ∧ ∀ n : ℕ, (1 / 2 : ℝ) ≤
      approxSpectralNorm α (fun x ↦ signVal (hammingBallIndicator n 0 x)) := by
  refine ⟨Real.log_neg hα0 (by linarith), fun n ↦ ?_⟩
  linarith [one_sub_le_approxSpectralNorm_bool hα0.le (hammingBallIndicator n 0)]

/-- `signVal : Bool → ℝ` is injective. -/
private theorem signVal_injective : Function.Injective signVal := by
  intro a b h
  cases a <;> cases b <;> simp at h ⊢ <;> norm_num at h

/-- Counterexample witness for `## Formalization Notes` (`main.tex:834`): for every `n ≥ 2`, there
exists a non-identity matrix `P ∈ GL_n(𝔽₂)` (the transposition swapping coordinates `0` and `1`)
such that `𝕀_{1, 0^n} ∘ P = 𝕀_{1, 0^n}`, refuting the claim in the proof of the Section 5 Corollary
that `M₁ ≠ M₂ → 𝕀_{1, 0^n} ∘ M₁ ≠ 𝕀_{1, 0^n} ∘ M₂`. -/
theorem hammingBallIndicator_stabilized_by_perm {n : ℕ} (hn : 2 ≤ n) :
    ∃ P : GL (Fin n) (ZMod 2), P ≠ 1 ∧
      linearTransform (hammingBallIndicator n 0) P = hammingBallIndicator n 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hA2 : A * A = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, A, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' univ (σ j)]
    simp only [mem_univ, ↓reduceIte, σ, Equiv.swap_apply_self]
  let P : GL (Fin n) (ZMod 2) := ⟨A, A, hA2, hA2⟩
  have hP_ne : P ≠ 1 := by
    intro h1
    have h00 : P.val i0 i0 = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i0 i0 := by
      rw [h1]; rfl
    simp [P, A, σ, h01] at h00
  have hact (x : BitString n) : linearAct P x = x ∘ σ := by
    funext i
    apply (bitEquiv.symm).injective
    have hz := congrFun (toZModSpace_linearAct P x) i
    simp only [toZModSpace_apply] at hz ⊢
    rw [hz]
    simp only [P, A, Matrix.mulVec, dotProduct, Matrix.of_apply, toZModSpace_apply,
      ite_mul, one_mul, zero_mul]
    have heq : ∀ j : Fin n, (i = σ j) ↔ j = σ i := by
      intro j
      constructor
      · intro hij; rw [hij, Equiv.swap_apply_self]
      · intro hji; rw [hji, Equiv.swap_apply_self]
    simp_rw [heq]
    rw [Finset.sum_ite_eq' univ (σ i)]
    simp
  refine ⟨P, hP_ne, ?_⟩
  funext x
  apply signVal_injective
  rw [linearTransform_apply, signVal_hammingBallIndicator, signVal_hammingBallIndicator,
    add_zero, add_zero, hact, weight_comp_equiv]

/-- Exact stabilizer upper bound: every `M ∈ GL_n(𝔽₂)` fixing `𝕀_{1, 0^n}` is a permutation matrix,
so the stabilizer has cardinality at most `n!`. -/
private theorem card_stabilizer_hammingBallIndicator_le_factorial (n : ℕ) :
    #(univ.filter fun M : GL (Fin n) (ZMod 2) ↦
      linearTransform (hammingBallIndicator n 0) M = hammingBallIndicator n 0) ≤ n.factorial := by
  classical
  set Stab := univ.filter fun M : GL (Fin n) (ZMod 2) ↦
    linearTransform (hammingBallIndicator n 0) M = hammingBallIndicator n 0
  -- For `M ∈ Stab` and each column `j`, `M e_j` has Hamming weight `1`, so it equals `e_{σ j}`.
  have hcol_spec (M : GL (Fin n) (ZMod 2)) (hM : M ∈ Stab) (j : Fin n) :
      ∃ i : Fin n, linearAct M (singleBit j) = singleBit i := by
    have hfix := congrArg signVal (congrFun (mem_filter.mp hM).2 (singleBit j))
    rw [linearTransform_apply, signVal_hammingBallIndicator, signVal_hammingBallIndicator,
      add_zero, add_zero, weight_singleBit] at hfix
    have hw_le : weight (linearAct M (singleBit j)) ≤ 1 := by
      by_contra hgt
      simp [hgt] at hfix
      norm_num at hfix
    rcases (weight_le_one_iff (linearAct M (singleBit j))).mp hw_le with h0 | ⟨i, hi⟩
    · exfalso
      have h0' : linearAct M (singleBit j) = linearAct M 0 := by rw [h0, linearAct_zero]
      have heq := (linearActEquiv M).injective (by simpa only [coe_linearActEquiv] using h0')
      have hw := congrArg weight heq
      rw [weight_singleBit] at hw
      simp [weight] at hw
    · exact ⟨i, hi⟩
  -- Define the map `M ↦ (j ↦ i)` into `Equiv.Perm (Fin n)` and prove injectivity on `Stab`.
  let colMap (M : GL (Fin n) (ZMod 2)) : Fin n → Fin n :=
    if hM : M ∈ Stab then fun j ↦ (hcol_spec M hM j).choose else id
  have hcolMap_spec (M : GL (Fin n) (ZMod 2)) (hM : M ∈ Stab) (j : Fin n) :
      linearAct M (singleBit j) = singleBit (colMap M j) := by
    simp only [colMap, hM, ↓reduceDIte]
    exact (hcol_spec M hM j).choose_spec
  have hcolMap_inj (M : GL (Fin n) (ZMod 2)) (hM : M ∈ Stab) : Function.Injective (colMap M) := by
    intro j₁ j₂ heq
    have h1 : linearAct M (singleBit j₁) = linearAct M (singleBit j₂) := by
      rw [hcolMap_spec M hM j₁, hcolMap_spec M hM j₂, heq]
    exact singleBit_injective ((linearActEquiv M).injective
      (by simpa only [coe_linearActEquiv] using h1))
  let toPerm (M : GL (Fin n) (ZMod 2)) : Equiv.Perm (Fin n) :=
    if hM : M ∈ Stab then Equiv.ofBijective (colMap M) (Finite.injective_iff_bijective.mp
      (hcolMap_inj M hM))
    else 1
  have htoPerm_inj : Set.InjOn toPerm (Stab : Set (GL (Fin n) (ZMod 2))) := by
    intro M₁ hM₁ M₂ hM₂ heq
    rw [Finset.mem_coe] at hM₁ hM₂
    have hcm : colMap M₁ = colMap M₂ := by
      funext j
      have h := congrArg (fun e : Equiv.Perm (Fin n) ↦ e j) heq
      simpa only [toPerm, hM₁, hM₂, ↓reduceDIte, Equiv.ofBijective_apply] using h
    apply Units.ext
    ext i j
    have heq_act : linearAct M₁ (singleBit j) = linearAct M₂ (singleBit j) := by
      rw [hcolMap_spec M₁ hM₁ j, hcolMap_spec M₂ hM₂ j, hcm]
    have hz := congrFun (congrArg (toZModSpace (Fin n)) heq_act) i
    rw [toZModSpace_linearAct, toZModSpace_linearAct] at hz
    have hsb (M : GL (Fin n) (ZMod 2)) :
        (M.val.mulVec (toZModSpace (Fin n) (singleBit j))) i = M.val i j := by
      simp only [Matrix.mulVec, dotProduct, toZModSpace_apply, singleBit]
      have hterm (k : Fin n) :
          M.val i k * bitEquiv.symm (decide (k = j)) = if k = j then M.val i k else 0 := by
        by_cases hkj : k = j
        · subst hkj; simp [bitEquiv]
        · simp [hkj, bitEquiv]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' univ j]
      simp
    rwa [hsb M₁, hsb M₂] at hz
  have hcard : #Stab ≤ Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← card_image_of_injOn htoPerm_inj]
    exact card_le_univ _
  simpa [Fintype.card_perm, Fintype.card_fin] using hcard

/-- Elementary factorial upper bound: `n! ≤ 2 ^ (n * (n - 1) / 2)` for all `n : ℕ`. -/
private theorem factorial_le_two_pow_half_mul (n : ℕ) : n.factorial ≤ 2 ^ (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    have hk_le : k + 1 ≤ 2 ^ k := by
      have := Nat.lt_two_pow_self (n := k)
      omega
    have hexp : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
      have hev : 2 ∣ k * (k - 1) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring⟩
      have hmul : (k + 1) * k = 2 * k + k * (k - 1) := by
        rcases k with _ | k'
        · simp
        · simp; ring
      rcases hev with ⟨q, hq⟩
      rw [hmul, hq]
      omega
    calc (k + 1) * k.factorial
        ≤ 2 ^ k * 2 ^ (k * (k - 1) / 2) := Nat.mul_le_mul hk_le ih
      _ = 2 ^ (k + k * (k - 1) / 2) := (pow_add 2 _ _).symm
      _ = 2 ^ ((k + 1) * k / 2) := by rw [hexp]
      _ = 2 ^ ((k + 1) * (k + 1 - 1) / 2) := by simp

/-- Exact lower bound on the `GL_n(𝔽₂)`-orbit size of `𝕀_{1, 0^n}`: for every `n ≥ 2`, the orbit
has cardinality at least `2 ^ (n ^ 2 / 4)` (fixing the permutation-stabilizer gap in
`main.tex:834`). -/
theorem card_orbit_hammingBallIndicator_ge {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (n ^ 2 / 4) ≤
      #(univ.image fun M : GL (Fin n) (ZMod 2) ↦ linearTransform (hammingBallIndicator n 0) M) := by
  classical
  set f₀ := hammingBallIndicator n 0
  set Orbit := univ.image fun M : GL (Fin n) (ZMod 2) ↦ linearTransform f₀ M
  set Stab := univ.filter fun M : GL (Fin n) (ZMod 2) ↦ linearTransform f₀ M = f₀
  -- Every fiber `{M | f₀ ∘ M = h}` has the same size as `Stab` (`≤ n!`).
  have hfiber (h : BooleanFunction n) (hh : h ∈ Orbit) :
      #(univ.filter fun M : GL (Fin n) (ZMod 2) ↦ linearTransform f₀ M = h) = #Stab := by
    obtain ⟨M₀, -, rfl⟩ := mem_image.mp hh
    refine Finset.card_bij (fun M _ ↦ M * M₀⁻¹) ?_ ?_ ?_
    · intro M hM
      have heq := (mem_filter.mp hM).2
      simp only [Stab, mem_filter, mem_univ, true_and]
      rw [← linearTransform_linearTransform, heq, linearTransform_linearTransform, mul_inv_cancel,
        linearTransform_one]
    · intro M₁ _ M₂ _ heq
      exact mul_right_cancel heq
    · intro N hN
      have heq := (mem_filter.mp hN).2
      refine ⟨N * M₀, ?_, by simp [mul_assoc]⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [← linearTransform_linearTransform, heq]
  have htotal : Fintype.card (GL (Fin n) (ZMod 2)) = #Orbit * #Stab := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun M : GL (Fin n) (ZMod 2) ↦ linearTransform f₀ M)
      (s := univ) (t := Orbit) (fun M _ ↦ mem_image_of_mem _ (mem_univ M))
    rw [card_univ] at hsum
    rw [hsum, sum_congr rfl hfiber, sum_const, smul_eq_mul]
  -- Lower bound `|GL_n(𝔽₂)| = ∏_{i < n} (2^n - 2^i) ≥ 2^(n * (n - 1))`.
  have hGL : 2 ^ (n * (n - 1)) ≤ Fintype.card (GL (Fin n) (ZMod 2)) := by
    have hcard := Matrix.card_GL_field (𝔽 := ZMod 2) n
    rw [Nat.card_eq_fintype_card] at hcard
    simp only [ZMod.card] at hcard
    rw [hcard]
    calc 2 ^ (n * (n - 1))
        = 2 ^ ((n - 1) * n) := by rw [mul_comm]
      _ = (2 ^ (n - 1)) ^ n := pow_mul 2 (n - 1) n
      _ = ∏ _i : Fin n, 2 ^ (n - 1) := by rw [prod_const, card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin n, (2 ^ n - 2 ^ i.val) := by
          refine Finset.prod_le_prod fun i _ ↦ ?_
          have hi : i.val ≤ n - 1 := by omega
          have hpow1 : 2 ^ i.val ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) hi
          have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          omega
  -- Combine `2^(n(n-1)) ≤ #Orbit * n! ≤ #Orbit * 2^(n(n-1)/2)`.
  have hstab_le : #Stab ≤ 2 ^ (n * (n - 1) / 2) :=
    (card_stabilizer_hammingBallIndicator_le_factorial n).trans (factorial_le_two_pow_half_mul n)
  have hmul_le : 2 ^ (n * (n - 1)) ≤ #Orbit * 2 ^ (n * (n - 1) / 2) := by
    calc 2 ^ (n * (n - 1))
        ≤ #Orbit * #Stab := htotal ▸ hGL
      _ ≤ #Orbit * 2 ^ (n * (n - 1) / 2) := Nat.mul_le_mul_left _ hstab_le
  have hsplit_exp : n * (n - 1) / 2 + n * (n - 1) / 2 = n * (n - 1) := by
    have hev : Even (n * (n - 1)) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring⟩
    rcases hev with ⟨k, hk⟩
    omega
  have horb_half : 2 ^ (n * (n - 1) / 2) ≤ #Orbit := by
    have h1 : 2 ^ (n * (n - 1) / 2) * 2 ^ (n * (n - 1) / 2) ≤
        #Orbit * 2 ^ (n * (n - 1) / 2) := by
      rwa [← pow_add, hsplit_exp]
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hquad : n ^ 2 / 4 ≤ n * (n - 1) / 2 := by
    have h1 : n ^ 2 ≤ 2 * (n * (n - 1)) := by
      have : n * n ≤ 2 * (n * (n - 1)) := by
        have h2 : n ≤ 2 * (n - 1) := by omega
        calc n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n h2
          _ = 2 * (n * (n - 1)) := by ring
      simpa [sq] using this
    omega
  exact (Nat.pow_le_pow_right (by norm_num) hquad).trans horb_half

/-- Section 5 Corollary (`main.tex:825-827`, with corrected `O(log(1/α))`): for every `n ≥ 2`,
there exists a family `ℱ` of at least `2 ^ (n ^ 2 / 4)` (`2^{Ω(n²)}`) distinct Boolean functions
`f : 𝔽₂ⁿ → {-1, 1}` each satisfying `‖f‖₁ ≥ (1/2) √n` and `‖f‖_{1, α} ≤ 550 log(1 / α)` for all
`α ∈ (0, 1/2]`. -/
theorem many_functions_small_approx_large_spectral :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ ℱ : Finset (BooleanFunction n),
          2 ^ (n ^ 2 / 4) ≤ #ℱ ∧
          ∀ f ∈ ℱ,
            c * Real.sqrt n ≤ spectralNorm (fun x ↦ signVal (f x)) ∧
            ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
              approxSpectralNorm α (fun x ↦ signVal (f x)) ≤ C * Real.log (1 / α) := by
  classical
  refine ⟨1 / 2, 550, by norm_num, by norm_num, fun n hn ↦ ?_⟩
  refine ⟨univ.image fun M : GL (Fin n) (ZMod 2) ↦ linearTransform (hammingBallIndicator n 0) M,
    card_orbit_hammingBallIndicator_ge hn, fun f hf ↦ ?_⟩
  obtain ⟨M, -, rfl⟩ := mem_image.mp hf
  have hfun : (fun x ↦ signVal (linearTransform (hammingBallIndicator n 0) M x)) =
      linearTransform (fun x ↦ signVal (hammingBallIndicator n 0 x)) M := by
    funext x; simp [linearTransform_apply]
  rw [hfun, spectralNorm_linearTransform]
  refine ⟨chzz_spectralNorm_lower (by omega), fun α hα0 hα1 ↦ ?_⟩
  rw [approxSpectralNorm_linearTransform]
  exact chzz_approxSpectralNorm_upper n hα0 hα1

end Papers.arxiv_2308_02662
