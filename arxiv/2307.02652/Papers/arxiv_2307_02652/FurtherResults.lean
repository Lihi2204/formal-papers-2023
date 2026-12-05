module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Bourn, William Q. Erickson,
   "Palindromicity of the numerator of a statistical generating function", arXiv:2307.02652v3,
   https://arxiv.org/abs/2307.02652v3, DOI: https://doi.org/10.1016/j.disc.2024.114336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interlacing.Basic
public import Papers.arxiv_2307_02652.ExplicitFormulas

/-!
# Coefficient-Sum Identity and Real-Rootedness of `N_n(t)`

This module formalizes Section 5 of Bourn and Erickson (*"Palindromicity of the numerator of a
statistical generating function"*, `main.tex`, `arXiv:2307.02652v3`,
lines 560–588), proving both propositions stated there (originally conjectured in an earlier draft
and proved in `[Ding]`) unconditionally under standard Lean axioms:

1. **Evaluation `N_n(1) = S(n - 1)` (Proposition 5.1, )**:
   We establish the two-step binomial absorption identity
   `4 k (n - k) \binom{2n + 2}{2k + 1} = (2n + 2)(2n + 1)\binom{2n}{2k} -
   (2n + 1)\binom{2n + 2}{2k + 1}` in `ℕ` and `ℤ` together with the even/odd binomial sum
   identities `∑_{k=0}^n \binom{2n}{2k} = 2^{2n - 1}` (`1 ≤ n`) and
   `∑_{k=0}^n \binom{2n + 2}{2k + 1} = 2^{2n + 1}`. Combining these with `mul_NPoly_eq_sum_choose`
   and `laHayeSum_eq` / `laHayeSum_eq_sum_choose`, we deduce `eval_one_NPoly_eq_mul_pow`,
   `eval_one_NPoly_eq_laHayeSum`, `eval_one_NPoly_eq_sum_choose`, and the `n = 0..8` table witness
   `NPoly_eval_one_table_witness`.
2. **Real-rootedness of `N_n(t)` (Proposition 5.2)**:
   Using the same binomial absorption identity, we prove the complex polynomial identity
   `mul_X_comp_sq_NPoly_map_complex` expressing `4 (4n + 2) X N_n(X^2)` in terms of
   `(1 + X)^{2n} + (1 - X)^{2n}` and `(1 + X)^{2n + 2} - (1 - X)^{2n + 2}`. Evaluating at
   `I * tan θ` for `θ ∈ (0, π / 2)` and taking imaginary parts yields
   `mul_eval_neg_tan_sq_NPoly_eq`, connecting `N_n(-tan^2 θ)` to the trigonometric function
   `nPolyTrig n θ = (n + 1) sin(2θ) cos(2nθ) - sin((2n + 2)θ)`. For `2 ≤ n`, `nPolyTrig n`
   strictly alternates sign at the grid points `θ_j = j π / (2n)` (`1 ≤ j ≤ n - 1`), so the
   intermediate value theorem produces `n - 2` distinct negative roots `-(tan α_j)^2 < 0` in
   addition to the root `0`. Matching `natDegree = n - 1`, we obtain `splits_NPoly_real` (`1 ≤ n`),
   `nodup_roots_NPoly_real` (`2 ≤ n`), `isNonposRealRooted_NPoly` (`2 ≤ n`), and
   `forall_isRoot_NPoly_real_nonpos` (`2 ≤ n`).
3. **Concrete real-root factorizations and witnesses (`n = 1, 2, 3, 4`)**:
   We prove `NPoly_three_factored`, `roots_NPoly_three_real`, `NPoly_four_factored`,
   `roots_NPoly_four_real`, and the joint witness `NPoly_real_roots_small_witness`.

## Main declarations

- `four_mul_choose_step_absorption_add`, `four_mul_choose_step_absorption_nat`,
  `four_mul_choose_step_absorption_int`.
- `eval_one_NPoly_eq_mul_pow`, `eval_one_NPoly_eq_laHayeSum`, `eval_one_NPoly_eq_sum_choose`,
  `NPoly_eval_one_table_witness`.
- `mul_X_comp_sq_NPoly_map_complex`, `nPolyTrig`, `nPolyTrig_def`, `nPolyTrig_zero_right`,
  `continuous_nPolyTrig`, `mul_eval_neg_tan_sq_NPoly_eq`, `nPolyTrig_div_two_mul_pi`,
  `neg_one_pow_mul_nPolyTrig_pos`, `exists_root_NPoly_mem_Ioo_grid`.
- `nodup_roots_NPoly_real`, `isNonposRealRooted_NPoly`, `splits_NPoly_real`,
  `forall_isRoot_NPoly_real_nonpos`.
- `NPoly_three_factored`, `roots_NPoly_three_real`, `NPoly_four_factored`,
  `roots_NPoly_four_real`, `NPoly_real_roots_small_witness`
  (all in `namespace Papers.arxiv_2307_02652`).

## Source correspondence

Anchored to `main.tex` (Section 5, ,
lines 560–588):

- La Haye sequence and small-`n` numerical evaluation check (lines 563–568):
  `NPoly_eval_one_table_witness`.
- Proposition 5.1 (, lines 572–575):
  `four_mul_choose_step_absorption_add`, `four_mul_choose_step_absorption_nat`,
  `four_mul_choose_step_absorption_int`, `eval_one_NPoly_eq_mul_pow`,
  `eval_one_NPoly_eq_laHayeSum`, `eval_one_NPoly_eq_sum_choose`.
- Proposition 5.2 (real-rootedness of `N_n(t)`, lines 581–583):
  `mul_X_comp_sq_NPoly_map_complex`, `nPolyTrig`, `nPolyTrig_def`, `nPolyTrig_zero_right`,
  `continuous_nPolyTrig`, `mul_eval_neg_tan_sq_NPoly_eq`, `nPolyTrig_div_two_mul_pi`,
  `neg_one_pow_mul_nPolyTrig_pos`, `exists_root_NPoly_mem_Ioo_grid`, `nodup_roots_NPoly_real`,
  `isNonposRealRooted_NPoly`, `splits_NPoly_real`, `forall_isRoot_NPoly_real_nonpos`,
  `NPoly_three_factored`, `roots_NPoly_three_real`, `NPoly_four_factored`,
  `roots_NPoly_four_real`, `NPoly_real_roots_small_witness`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2307_02652

open Combinatorics

/-! ### Step-absorption and parity binomial sum identities -/

/-- Additive `ℕ` form of the two-step binomial absorption identity for `k ≤ n`:
`4 k (n - k) \binom{2n + 2}{2k + 1} + (2n + 1) \binom{2n + 2}{2k + 1} =
(2n + 2) (2n + 1) \binom{2n}{2k}`. -/
theorem four_mul_choose_step_absorption_add {n k : ℕ} (hk : k ≤ n) :
    4 * k * (n - k) * (2 * n + 2).choose (2 * k + 1) +
        (2 * n + 1) * (2 * n + 2).choose (2 * k + 1) =
      (2 * n + 2) * (2 * n + 1) * (2 * n).choose (2 * k) := by
  have hfac : 4 * k * (n - k) + (2 * n + 1) = (2 * (n - k) + 1) * (2 * k + 1) := by
    have hnk : k + (n - k) = n := Nat.add_sub_of_le hk
    calc
      4 * k * (n - k) + (2 * n + 1)
          = 4 * k * (n - k) + (2 * (k + (n - k)) + 1) := by rw [hnk]
      _ = (2 * (n - k) + 1) * (2 * k + 1) := by ring
  have habs1 :
      (2 * k + 1) * (2 * n + 2).choose (2 * k + 1) =
        (2 * n + 2) * (2 * n + 1).choose (2 * k) := by
    have h := Nat.add_one_mul_choose_eq (2 * n + 1) (2 * k)
    linarith
  have habs2 :
      (2 * n + 1).choose (2 * k) * (2 * (n - k) + 1) =
        (2 * n).choose (2 * k) * (2 * n + 1) := by
    have h := Nat.choose_mul_succ_eq (2 * n) (2 * k)
    rw [show 2 * n + 1 - 2 * k = 2 * (n - k) + 1 by omega] at h
    exact h.symm
  calc
    4 * k * (n - k) * (2 * n + 2).choose (2 * k + 1) +
        (2 * n + 1) * (2 * n + 2).choose (2 * k + 1)
        = (4 * k * (n - k) + (2 * n + 1)) * (2 * n + 2).choose (2 * k + 1) := by ring
    _ = (2 * (n - k) + 1) * ((2 * k + 1) * (2 * n + 2).choose (2 * k + 1)) := by
          rw [hfac, mul_assoc]
    _ = (2 * (n - k) + 1) * ((2 * n + 2) * (2 * n + 1).choose (2 * k)) := by rw [habs1]
    _ = (2 * n + 2) * ((2 * n + 1).choose (2 * k) * (2 * (n - k) + 1)) := by ring
    _ = (2 * n + 2) * ((2 * n).choose (2 * k) * (2 * n + 1)) := by rw [habs2]
    _ = (2 * n + 2) * (2 * n + 1) * (2 * n).choose (2 * k) := by ring

/-- Two-step binomial absorption identity in `ℕ` for `k ≤ n`:
`4 k (n - k) \binom{2n + 2}{2k + 1} =
(2n + 2) (2n + 1) \binom{2n}{2k} - (2n + 1) \binom{2n + 2}{2k + 1}`. -/
theorem four_mul_choose_step_absorption_nat {n k : ℕ} (hk : k ≤ n) :
    4 * k * (n - k) * (2 * n + 2).choose (2 * k + 1) =
      (2 * n + 2) * (2 * n + 1) * (2 * n).choose (2 * k) -
        (2 * n + 1) * (2 * n + 2).choose (2 * k + 1) := by
  have h := four_mul_choose_step_absorption_add hk
  omega

/-- Two-step binomial absorption identity in `ℤ` for `k ≤ n`:
`4 k (n - k) \binom{2n + 2}{2k + 1} =
(2n + 2) (2n + 1) \binom{2n}{2k} - (2n + 1) \binom{2n + 2}{2k + 1}`. -/
theorem four_mul_choose_step_absorption_int {n k : ℕ} (hk : k ≤ n) :
    4 * (k : ℤ) * ((n : ℤ) - (k : ℤ)) * ((2 * n + 2).choose (2 * k + 1) : ℤ) =
      (2 * (n : ℤ) + 2) * (2 * (n : ℤ) + 1) * ((2 * n).choose (2 * k) : ℤ) -
        (2 * (n : ℤ) + 1) * ((2 * n + 2).choose (2 * k + 1) : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (four_mul_choose_step_absorption_add hk)
  push_cast [Nat.cast_sub hk] at h
  linarith

private lemma sum_range_pair {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) = ∑ j ∈ Finset.range (2 * m), f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

/-- Odd-index binomial sum identity:
`∑_{k=0}^n \binom{2n + 2}{2k + 1} = 2^{2n + 1}` for every `n : ℕ`. -/
private lemma sum_range_choose_odd (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (2 * n + 2).choose (2 * k + 1) = 2 ^ (2 * n + 1) := by
  have hpascal : ∀ k : ℕ,
      (2 * n + 2).choose (2 * k + 1) =
        (2 * n + 1).choose (2 * k) + (2 * n + 1).choose (2 * k + 1) :=
    fun k ↦ Nat.choose_succ_succ (2 * n + 1) (2 * k)
  simp_rw [hpascal]
  rw [sum_range_pair (fun j ↦ (2 * n + 1).choose j) (n + 1),
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
  exact Nat.sum_range_choose (2 * n + 1)

/-- Even-index binomial sum identity for `1 ≤ n`:
`∑_{k=0}^n \binom{2n}{2k} = 2^{2n - 1}`. -/
private lemma sum_range_choose_even {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (2 * n).choose (2 * k) = 2 ^ (2 * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
    Finset.sum_range_succ, show 2 * (m + 1) = 2 * m + 2 by omega, Nat.choose_self]
  have hodd := sum_range_choose_odd m
  have hpair := sum_range_pair (fun j ↦ (2 * m + 2).choose j) (m + 1)
  rw [Finset.sum_add_distrib, show 2 * (m + 1) = 2 * m + 2 by omega] at hpair
  have htot := Nat.sum_range_choose (2 * m + 2)
  rw [Finset.sum_range_succ, ← hpair, hodd,
    show 2 ^ (2 * m + 2) = 2 * 2 ^ (2 * m + 1) by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ'],
    Nat.choose_self] at htot
  omega

/-! ### Coefficient-sum evaluations `N_n(1) = S(n - 1)` -/

private lemma four_mul_sum_Icc_choose_eq {n : ℕ} (hn : 1 ≤ n) :
    4 * ∑ k ∈ Finset.Icc 1 (n - 1), k * (n - k) * (2 * n + 2).choose (2 * k + 1) =
      4 * (4 * n + 2) * ((n - 1) * 2 ^ (2 * (n - 1) - 1)) := by
  have hsub_ext :
      4 * ∑ k ∈ Finset.Icc 1 (n - 1), k * (n - k) * (2 * n + 2).choose (2 * k + 1) =
        ∑ k ∈ Finset.range (n + 1), 4 * k * (n - k) * (2 * n + 2).choose (2 * k + 1) := by
    rw [Finset.mul_sum]
    have hassoc :
        (∑ k ∈ Finset.Icc 1 (n - 1), 4 * (k * (n - k) * (2 * n + 2).choose (2 * k + 1))) =
          ∑ k ∈ Finset.Icc 1 (n - 1), 4 * k * (n - k) * (2 * n + 2).choose (2 * k + 1) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hassoc]
    have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.range (n + 1) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    refine Finset.sum_subset hsub fun k hk hnk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc] at hnk
    have hk0n : k = 0 ∨ k = n := by omega
    rcases hk0n with rfl | rfl <;> simp
  rw [hsub_ext]
  have hsum_abs :
      (∑ k ∈ Finset.range (n + 1), 4 * k * (n - k) * (2 * n + 2).choose (2 * k + 1)) +
          (2 * n + 1) * ∑ k ∈ Finset.range (n + 1), (2 * n + 2).choose (2 * k + 1) =
        (2 * n + 2) * (2 * n + 1) * ∑ k ∈ Finset.range (n + 1), (2 * n).choose (2 * k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact four_mul_choose_step_absorption_add (by omega)
  rw [sum_range_choose_odd n, sum_range_choose_even hn] at hsum_abs
  have hpow2 : 2 ^ (2 * n + 1) = 4 * 2 ^ (2 * n - 1) := by
    rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, pow_add]
    ring
  have hpow_shift : (n - 1) * 2 ^ (2 * n - 1) = 4 * ((n - 1) * 2 ^ (2 * (n - 1) - 1)) := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · simp
    · rw [show 2 * n - 1 = (2 * (n - 1) - 1) + 2 by omega, pow_add]
      ring
  have hrhs_split :
      (2 * n + 2) * (2 * n + 1) * 2 ^ (2 * n - 1) =
        2 * (2 * n + 1) * ((n - 1) * 2 ^ (2 * n - 1)) +
          (2 * n + 1) * (4 * 2 ^ (2 * n - 1)) := by
    rw [show 2 * n + 2 = 2 * (n - 1) + 4 by omega]
    ring
  rw [hpow2, hrhs_split, hpow_shift] at hsum_abs
  have hlin :
      2 * (2 * n + 1) * (4 * ((n - 1) * 2 ^ (2 * (n - 1) - 1))) =
        4 * (4 * n + 2) * ((n - 1) * 2 ^ (2 * (n - 1) - 1)) := by ring
  omega

/-- Closed evaluation `N_n(1) = (n - 1) 2^{2(n - 1) - 1}` for every positive integer `n`. -/
theorem eval_one_NPoly_eq_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    (NPoly n).eval 1 = ((n - 1 : ℕ) : ℤ) * 2 ^ (2 * (n - 1) - 1) := by
  have heval := congrArg (Polynomial.evalRingHom 1) (mul_NPoly_eq_sum_choose hn)
  simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, map_sum, map_pow,
    Polynomial.eval_X, one_pow, mul_one] at heval
  have h4 := congrArg (Nat.cast (R := ℤ)) (four_mul_sum_Icc_choose_eq hn)
  rw [Nat.cast_mul, Nat.cast_sum, ← heval] at h4
  push_cast at h4
  have hne : (4 : ℤ) * (4 * (n : ℤ) + 2) ≠ 0 := by omega
  apply mul_left_cancel₀ hne
  linarith

/-- For every positive integer `n`, `N_n(1)` equals La Haye's power-set symmetric-difference sum
`laHayeSum (n - 1)`. -/
theorem eval_one_NPoly_eq_laHayeSum {n : ℕ} (hn : 1 ≤ n) :
    (NPoly n).eval 1 = (laHayeSum (n - 1) : ℤ) := by
  rw [eval_one_NPoly_eq_mul_pow hn, laHayeSum_eq (n - 1)]
  push_cast
  rfl

/-- Binomial-sum evaluation `N_n(1) = ∑_{k=1}^{n-1} k \binom{2(n - 1)}{k}` for every positive
integer `n`. -/
theorem eval_one_NPoly_eq_sum_choose {n : ℕ} (hn : 1 ≤ n) :
    (NPoly n).eval 1 = ∑ k ∈ Finset.Icc 1 (n - 1), (k * (2 * (n - 1)).choose k : ℤ) := by
  rw [eval_one_NPoly_eq_laHayeSum hn, laHayeSum_eq_sum_choose (n - 1)]
  push_cast
  rfl

/-- Table evaluation comparing `N_n(1)` and `laHayeSum n` across `n = 0, 1, 2, 3, 4, 5, 6, 7, 8`. -/
theorem NPoly_eval_one_table_witness :
    (NPoly 0).eval 1 = 0 ∧ (NPoly 1).eval 1 = 0 ∧ (NPoly 2).eval 1 = 2 ∧
      (NPoly 3).eval 1 = 16 ∧ (NPoly 4).eval 1 = 96 ∧ (NPoly 5).eval 1 = 512 ∧
      (NPoly 6).eval 1 = 2560 ∧ (NPoly 7).eval 1 = 12288 ∧ (NPoly 8).eval 1 = 57344 ∧
      laHayeSum 0 = 0 ∧ laHayeSum 1 = 2 ∧ laHayeSum 2 = 16 ∧ laHayeSum 3 = 96 ∧
      laHayeSum 4 = 512 ∧ laHayeSum 5 = 2560 ∧ laHayeSum 6 = 12288 ∧
      laHayeSum 7 = 57344 ∧ laHayeSum 8 = 262144 := by
  refine ⟨by rw [NPoly_zero, Polynomial.eval_zero],
    by rw [eval_one_NPoly_eq_mul_pow (by decide)]; norm_num,
    by rw [eval_one_NPoly_eq_mul_pow (by decide)]; norm_num,
    by rw [eval_one_NPoly_eq_mul_pow (by decide)]; norm_num,
    by rw [eval_one_NPoly_eq_mul_pow (by decide)]; norm_num,
    by rw [eval_one_NPoly_eq_mul_pow (by decide)]; norm_num,
    by rw [eval_one_NPoly_eq_mul_pow (by decide)]; norm_num,
    by rw [eval_one_NPoly_eq_mul_pow (by decide)]; norm_num,
    by rw [eval_one_NPoly_eq_mul_pow (by decide)]; norm_num,
    laHayeSum_zero, by rw [laHayeSum_eq]; decide, by rw [laHayeSum_eq]; decide,
    by rw [laHayeSum_eq]; decide, by rw [laHayeSum_eq]; decide, by rw [laHayeSum_eq]; decide,
    by rw [laHayeSum_eq]; decide, by rw [laHayeSum_eq]; decide, by rw [laHayeSum_eq]; decide⟩

/-! ### Complex generating identity and trigonometric evaluation of `N_n(-tan^2 θ)` -/

private lemma coeff_one_sub_X_pow (m j : ℕ) :
    ((1 - Polynomial.X : Polynomial ℂ) ^ m).coeff j = (-1 : ℂ) ^ j * (m.choose j : ℂ) := by
  have h1 : (1 + Polynomial.X : Polynomial ℂ) ^ m =
      ∑ r ∈ Finset.range (m + 1), Polynomial.C (m.choose r : ℂ) * Polynomial.X ^ r := by
    ext r
    rw [Polynomial.coeff_one_add_X_pow, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hr : r < m + 1
    · rw [Finset.sum_eq_single r (fun b _ hne ↦ ite_eq_right hne.symm)
        (fun hnot ↦ absurd (Finset.mem_range.mpr hr) hnot), ite_eq_left rfl]
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < r), Nat.cast_zero]
      refine (Finset.sum_eq_zero fun b hb ↦ ?_).symm
      rw [Finset.mem_range] at hb
      exact ite_eq_right (by omega)
  have hcomp := congrArg (fun p : Polynomial ℂ ↦ p.comp (-Polynomial.X)) h1
  simp only [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
    ← sub_eq_add_neg, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp] at hcomp
  have hneg_pow : ∀ r : ℕ, (-Polynomial.X : Polynomial ℂ) ^ r =
      Polynomial.C ((-1 : ℂ) ^ r) * Polynomial.X ^ r := by
    intro r
    rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
  simp_rw [hneg_pow, ← mul_assoc, ← Polynomial.C_mul] at hcomp
  rw [hcomp, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < m + 1
  · rw [Finset.sum_eq_single j (fun b _ hne ↦ ite_eq_right hne.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr hj) hnot), ite_eq_left rfl, mul_comm]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < j), Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_range] at hb
    exact ite_eq_right (by omega)

private lemma one_add_X_pow_add_one_sub_X_pow (n : ℕ) :
    (1 + Polynomial.X : Polynomial ℂ) ^ (2 * n) +
        (1 - Polynomial.X : Polynomial ℂ) ^ (2 * n) =
      Polynomial.C 2 *
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((2 * n).choose (2 * k) : ℂ) * Polynomial.X ^ (2 * k) := by
  ext m
  rw [Polynomial.coeff_add, Polynomial.coeff_one_add_X_pow, coeff_one_sub_X_pow,
    Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [pow_mul, neg_one_sq, one_pow, one_mul, ← two_mul]
    by_cases hk : k < n + 1
    · rw [Finset.sum_eq_single k (fun b _ hne ↦ ite_eq_right (by omega))
        (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot), ite_eq_left rfl]
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * n < 2 * k), Nat.cast_zero, mul_zero]
      symm
      rw [Finset.sum_eq_zero fun b hb ↦ ?_, mul_zero]
      rw [Finset.mem_range] at hb
      exact ite_eq_right (by omega)
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul, add_neg_cancel]
    symm
    rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right (by omega), mul_zero]

private lemma one_add_X_pow_sub_one_sub_X_pow (n : ℕ) :
    (1 + Polynomial.X : Polynomial ℂ) ^ (2 * n + 2) -
        (1 - Polynomial.X : Polynomial ℂ) ^ (2 * n + 2) =
      Polynomial.C 2 *
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((2 * n + 2).choose (2 * k + 1) : ℂ) * Polynomial.X ^ (2 * k + 1) := by
  ext m
  rw [Polynomial.coeff_sub, Polynomial.coeff_one_add_X_pow, coeff_one_sub_X_pow,
    Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [pow_mul, neg_one_sq, one_pow, one_mul, sub_self]
    symm
    rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right (by omega), mul_zero]
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul, sub_neg_eq_add,
      ← two_mul]
    by_cases hk : k < n + 1
    · rw [Finset.sum_eq_single k (fun b _ hne ↦ ite_eq_right (by omega))
        (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot), ite_eq_left rfl]
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * n + 2 < 2 * k + 1), Nat.cast_zero, mul_zero]
      symm
      rw [Finset.sum_eq_zero fun b hb ↦ ?_, mul_zero]
      rw [Finset.mem_range] at hb
      exact ite_eq_right (by omega)

/-- Closed binomial-power polynomial identity for `N_n(X^2)` over `ℂ` (`1 ≤ n`):
`4 (4n + 2) X N_n(X^2) = \frac{2n + 1}{2} \left((2n + 2) X ((1 + X)^{2n} + (1 - X)^{2n}) -
((1 + X)^{2n + 2} - (1 - X)^{2n + 2})\right)`. -/
theorem mul_X_comp_sq_NPoly_map_complex {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.C (4 * (4 * (n : ℂ) + 2)) * Polynomial.X *
        ((NPoly n).map (Int.castRingHom ℂ)).comp (Polynomial.X ^ 2) =
      Polynomial.C ((2 * (n : ℂ) + 1) / 2) *
        (Polynomial.C (2 * (n : ℂ) + 2) * Polynomial.X *
            ((1 + Polynomial.X) ^ (2 * n) + (1 - Polynomial.X) ^ (2 * n)) -
          ((1 + Polynomial.X) ^ (2 * n + 2) - (1 - Polynomial.X) ^ (2 * n + 2))) := by
  have hmap := congrArg
    (fun p : Polynomial ℤ ↦ (p.map (Int.castRingHom ℂ)).comp (Polynomial.X ^ 2))
    (mul_NPoly_eq_sum_choose hn)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_pow,
    Polynomial.map_X, Int.coe_castRingHom, Int.cast_natCast, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.sum_comp, Polynomial.pow_comp, Polynomial.X_comp,
    ← pow_mul] at hmap
  have hcast4n : (((4 * n + 2 : ℕ) : ℂ)) = 4 * (n : ℂ) + 2 := by push_cast; ring
  rw [hcast4n] at hmap
  have hlhs1 :
      Polynomial.C (4 * (4 * (n : ℂ) + 2)) * Polynomial.X *
          ((NPoly n).map (Int.castRingHom ℂ)).comp (Polynomial.X ^ 2) =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          Polynomial.C ((4 * k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) : ℂ) *
            Polynomial.X ^ (2 * k + 1) := by
    have hsplit_lhs :
        Polynomial.C (4 * (4 * (n : ℂ) + 2)) * Polynomial.X *
            ((NPoly n).map (Int.castRingHom ℂ)).comp (Polynomial.X ^ 2) =
          Polynomial.C 4 * Polynomial.X *
            (Polynomial.C (4 * (n : ℂ) + 2) *
              ((NPoly n).map (Int.castRingHom ℂ)).comp (Polynomial.X ^ 2)) := by
      rw [Polynomial.C_mul]; ring
    rw [hsplit_lhs, hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc4 : (Polynomial.C 4 : Polynomial ℂ) *
        Polynomial.C ((k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) : ℂ) =
        Polynomial.C ((4 * k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) : ℂ) := by
      rw [← Polynomial.C_mul]; congr 1; push_cast; ring
    rw [show Polynomial.C 4 * Polynomial.X *
        (Polynomial.C ((k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) : ℂ) *
          Polynomial.X ^ (2 * k)) =
        (Polynomial.C 4 *
          Polynomial.C ((k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) : ℂ)) *
          (Polynomial.X ^ (2 * k) * Polynomial.X) by ring, hc4, ← pow_succ]
  have hlhs2 :
      (∑ k ∈ Finset.Icc 1 (n - 1),
          Polynomial.C ((4 * k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) : ℂ) *
            Polynomial.X ^ (2 * k + 1)) =
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((4 * k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) : ℂ) *
            Polynomial.X ^ (2 * k + 1) := by
    refine Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnk ↦ ?_
    · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnk
      rcases (by omega : k = 0 ∨ k = n) with rfl | rfl <;> simp
  rw [hlhs1, hlhs2, one_add_X_pow_add_one_sub_X_pow n, one_add_X_pow_sub_one_sub_X_pow n]
  have hc1 : (Polynomial.C ((2 * (n : ℂ) + 1) / 2) : Polynomial ℂ) * Polynomial.C 2 =
      Polynomial.C (2 * (n : ℂ) + 1) := by rw [← Polynomial.C_mul]; congr 1; ring
  have hc2 : (Polynomial.C (2 * (n : ℂ) + 1) : Polynomial ℂ) * Polynomial.C (2 * (n : ℂ) + 2) =
      Polynomial.C ((2 * (n : ℂ) + 2) * (2 * (n : ℂ) + 1)) := by
    rw [← Polynomial.C_mul]; congr 1; ring
  have hrhs_simp :
      Polynomial.C ((2 * (n : ℂ) + 1) / 2) *
          (Polynomial.C (2 * (n : ℂ) + 2) * Polynomial.X *
              (Polynomial.C 2 *
                ∑ k ∈ Finset.range (n + 1),
                  Polynomial.C ((2 * n).choose (2 * k) : ℂ) * Polynomial.X ^ (2 * k)) -
            Polynomial.C 2 *
              ∑ k ∈ Finset.range (n + 1),
                Polynomial.C ((2 * n + 2).choose (2 * k + 1) : ℂ) * Polynomial.X ^ (2 * k + 1)) =
        Polynomial.C ((2 * (n : ℂ) + 2) * (2 * (n : ℂ) + 1)) * Polynomial.X *
            (∑ k ∈ Finset.range (n + 1),
              Polynomial.C ((2 * n).choose (2 * k) : ℂ) * Polynomial.X ^ (2 * k)) -
          Polynomial.C (2 * (n : ℂ) + 1) *
            ∑ k ∈ Finset.range (n + 1),
              Polynomial.C ((2 * n + 2).choose (2 * k + 1) : ℂ) * Polynomial.X ^ (2 * k + 1) := by
    rw [← hc2, ← hc1]; ring
  rw [hrhs_simp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have habs := congrArg (Int.cast (R := ℂ)) (four_mul_choose_step_absorption_int (by omega : k ≤ n))
  have hlhs_k :
      (((4 * k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) : ℂ)) =
        (2 * (n : ℂ) + 2) * (2 * (n : ℂ) + 1) * ((2 * n).choose (2 * k) : ℂ) -
          (2 * (n : ℂ) + 1) * ((2 * n + 2).choose (2 * k + 1) : ℂ) := by
    push_cast [Nat.cast_sub (by omega : k ≤ n)] at habs ⊢; exact habs
  rw [hlhs_k, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul, sub_mul]
  congr 1
  · rw [pow_succ]; ring
  · ring

/-- Polar decomposition `1 + I * tan θ = (cos θ)⁻¹ * exp (θ * I)` for `θ ∈ (0, π / 2)`. -/
private lemma one_add_I_mul_tan_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    1 + Complex.I * (Real.tan θ : ℂ) =
      (Real.cos θ : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) := by
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  field_simp [hcos_ne]

/-- Polar decomposition `1 - I * tan θ = (cos θ)⁻¹ * exp (-θ * I)` for `θ ∈ (0, π / 2)`. -/
private lemma one_sub_I_mul_tan_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    1 - Complex.I * (Real.tan θ : ℂ) =
      (Real.cos θ : ℂ)⁻¹ * Complex.exp (-(θ : ℂ) * Complex.I) := by
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div,
    show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  field_simp [hcos_ne]
  ring

/-- Auxiliary trigonometric function `(n + 1) sin(2θ) cos(2nθ) - sin((2n + 2)θ)` governing the
evaluation of `N_n(-tan^2 θ)` on `(0, π / 2)`. -/
noncomputable def nPolyTrig (n : ℕ) (θ : ℝ) : ℝ :=
  ((n : ℝ) + 1) * Real.sin (2 * θ) * Real.cos (2 * (n : ℝ) * θ) -
    Real.sin ((2 * (n : ℝ) + 2) * θ)

/-- Definitional unfolding of `nPolyTrig`. -/
theorem nPolyTrig_def (n : ℕ) (θ : ℝ) :
    nPolyTrig n θ =
      ((n : ℝ) + 1) * Real.sin (2 * θ) * Real.cos (2 * (n : ℝ) * θ) -
        Real.sin ((2 * (n : ℝ) + 2) * θ) :=
  rfl

/-- At `θ = 0`, `nPolyTrig n 0 = 0` for every `n : ℕ`. -/
@[simp]
theorem nPolyTrig_zero_right (n : ℕ) : nPolyTrig n 0 = 0 := by
  simp [nPolyTrig_def]

/-- For every `n : ℕ`, `nPolyTrig n` is continuous on `ℝ`. -/
theorem continuous_nPolyTrig (n : ℕ) : Continuous (nPolyTrig n) := by
  rw [show nPolyTrig n = fun θ : ℝ ↦
      ((n : ℝ) + 1) * Real.sin (2 * θ) * Real.cos (2 * (n : ℝ) * θ) -
        Real.sin ((2 * (n : ℝ) + 2) * θ) from rfl]
  fun_prop

private lemma eval_map_intCast_complex_ofReal (p : Polynomial ℤ) (x : ℝ) :
    (p.map (Int.castRingHom ℂ)).eval (x : ℂ) =
      (((p.map (Int.castRingHom ℝ)).eval x : ℝ) : ℂ) := by
  have hhom : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) :=
    Subsingleton.elim _ _
  rw [Polynomial.eval_map, Polynomial.eval_map, hhom]
  exact (p.hom_eval₂ (Int.castRingHom ℝ) Complex.ofRealHom x).symm

/-- Trigonometric evaluation of `N_n(-tan^2 θ)` for `1 ≤ n` and `θ ∈ (0, π / 2)`:
`4 (4n + 2) \tan θ (\cos θ)^{2n + 2} N_n(-\tan^2 θ) =
(2n + 1) ((n + 1) \sin(2θ) \cos(2nθ) - \sin((2n + 2)θ))`. -/
theorem mul_eval_neg_tan_sq_NPoly_eq {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    4 * (4 * (n : ℝ) + 2) * Real.tan θ * (Real.cos θ) ^ (2 * n + 2) *
        ((NPoly n).map (Int.castRingHom ℝ)).eval (-(Real.tan θ) ^ 2) =
      (2 * (n : ℝ) + 1) *
        (((n : ℝ) + 1) * Real.sin (2 * θ) * Real.cos (2 * (n : ℝ) * θ) -
          Real.sin ((2 * (n : ℝ) + 2) * θ)) := by
  set z : ℂ := Complex.I * (Real.tan θ : ℂ)
  set c : ℂ := (Real.cos θ : ℂ)
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have hev := congrArg (fun p : Polynomial ℂ ↦ p.eval z * c ^ (2 * n + 2))
    (mul_X_comp_sq_NPoly_map_complex hn)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one] at hev
  have hz_sq : z ^ 2 = ((-(Real.tan θ) ^ 2 : ℝ) : ℂ) := by
    simp only [z, mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [hz_sq, eval_map_intCast_complex_ofReal] at hev
  set evR : ℝ := ((NPoly n).map (Int.castRingHom ℝ)).eval (-(Real.tan θ) ^ 2)
  have hlhs :
      4 * (4 * (n : ℂ) + 2) * z * (evR : ℂ) * c ^ (2 * n + 2) =
        (((4 * (4 * (n : ℝ) + 2) * Real.tan θ * (Real.cos θ) ^ (2 * n + 2) * evR) : ℝ) : ℂ) *
          Complex.I := by
    simp only [z, c, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    ring
  have hpow_pos : ∀ m : ℕ,
      c ^ m * (1 + z) ^ m =
        (Real.cos ((m : ℝ) * θ) : ℂ) + (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I := by
    intro m
    rw [← mul_pow, show 1 + z = c⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) from
        one_add_I_mul_tan_eq hθ,
      mul_inv_cancel_left₀ hc_ne, ← Complex.exp_nat_mul,
      show (m : ℂ) * ((θ : ℂ) * Complex.I) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hpow_neg : ∀ m : ℕ,
      c ^ m * (1 - z) ^ m =
        (Real.cos ((m : ℝ) * θ) : ℂ) - (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I := by
    intro m
    rw [← mul_pow, show 1 - z = c⁻¹ * Complex.exp (-(θ : ℂ) * Complex.I) from
        one_sub_I_mul_tan_eq hθ,
      mul_inv_cancel_left₀ hc_ne, ← Complex.exp_nat_mul,
      show (m : ℂ) * (-(θ : ℂ) * Complex.I) = ((-((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  have hsum_2n :
      c ^ (2 * n) * ((1 + z) ^ (2 * n) + (1 - z) ^ (2 * n)) =
        2 * (Real.cos (2 * (n : ℝ) * θ) : ℂ) := by
    rw [mul_add, hpow_pos (2 * n), hpow_neg (2 * n),
      show ((2 * n : ℕ) : ℝ) * θ = 2 * (n : ℝ) * θ by push_cast; ring]
    ring
  have hdiff_2n2 :
      c ^ (2 * n + 2) * ((1 + z) ^ (2 * n + 2) - (1 - z) ^ (2 * n + 2)) =
        2 * (Real.sin ((2 * (n : ℝ) + 2) * θ) : ℂ) * Complex.I := by
    rw [mul_sub, hpow_pos (2 * n + 2), hpow_neg (2 * n + 2),
      show ((2 * n + 2 : ℕ) : ℝ) * θ = (2 * (n : ℝ) + 2) * θ by push_cast; ring]
    ring
  have hzc2 : z * c ^ 2 = (Real.sin θ * Real.cos θ : ℝ) * Complex.I := by
    simp only [z, c, Real.tan_eq_sin_div_cos, Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [hc_ne]
  have hrhs :
      (2 * (n : ℂ) + 1) / 2 *
          ((2 * (n : ℂ) + 2) * z * ((1 + z) ^ (2 * n) + (1 - z) ^ (2 * n)) -
            ((1 + z) ^ (2 * n + 2) - (1 - z) ^ (2 * n + 2))) *
          c ^ (2 * n + 2) =
        (((2 * (n : ℝ) + 1) *
            (((n : ℝ) + 1) * Real.sin (2 * θ) * Real.cos (2 * (n : ℝ) * θ) -
              Real.sin ((2 * (n : ℝ) + 2) * θ)) : ℝ) : ℂ) * Complex.I := by
    have hsplit : c ^ (2 * n + 2) = c ^ 2 * c ^ (2 * n) := by rw [← pow_add, add_comm]
    calc
      (2 * (n : ℂ) + 1) / 2 *
          ((2 * (n : ℂ) + 2) * z * ((1 + z) ^ (2 * n) + (1 - z) ^ (2 * n)) -
            ((1 + z) ^ (2 * n + 2) - (1 - z) ^ (2 * n + 2))) *
          c ^ (2 * n + 2)
          = (2 * (n : ℂ) + 1) / 2 *
              ((2 * (n : ℂ) + 2) * (z * c ^ 2) *
                  (c ^ (2 * n) * ((1 + z) ^ (2 * n) + (1 - z) ^ (2 * n))) -
                (c ^ 2 * c ^ (2 * n)) * ((1 + z) ^ (2 * n + 2) - (1 - z) ^ (2 * n + 2))) := by
            rw [hsplit]
            ring
      _ = (2 * (n : ℂ) + 1) / 2 *
            ((2 * (n : ℂ) + 2) * ((Real.sin θ * Real.cos θ : ℝ) * Complex.I) *
                (2 * (Real.cos (2 * (n : ℝ) * θ) : ℂ)) -
              2 * (Real.sin ((2 * (n : ℝ) + 2) * θ) : ℂ) * Complex.I) := by
            rw [← hsplit, hzc2, hsum_2n, hdiff_2n2]
      _ = (((2 * (n : ℝ) + 1) *
            (((n : ℝ) + 1) * Real.sin (2 * θ) * Real.cos (2 * (n : ℝ) * θ) -
              Real.sin ((2 * (n : ℝ) + 2) * θ)) : ℝ) : ℂ) * Complex.I := by
            simp only [Real.sin_two_mul, Complex.ofReal_mul, Complex.ofReal_sub,
              Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
            ring
  rw [hlhs, hrhs] at hev
  have him := congrArg Complex.im hev
  rw [Complex.mul_I_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_re] at him
  exact him

/-! ### Grid sign alternation and intermediate-value construction of real roots -/

/-- Grid evaluation of `nPolyTrig n` at `θ_j = j π / (2n)` for `2 ≤ n`:
`nPolyTrig n (j π / (2n)) = n (-1)^j \sin(j π / n)`. -/
theorem nPolyTrig_div_two_mul_pi {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    nPolyTrig n ((j : ℝ) * Real.pi / (2 * (n : ℝ))) =
      (n : ℝ) * (-1 : ℝ) ^ j * Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nPolyTrig_def]
  have h1 : 2 * ((j : ℝ) * Real.pi / (2 * (n : ℝ))) = (j : ℝ) * Real.pi / (n : ℝ) := by
    field_simp [hn0]
  have h2 : 2 * (n : ℝ) * ((j : ℝ) * Real.pi / (2 * (n : ℝ))) = (j : ℝ) * Real.pi := by
    field_simp [hn0]
  have h3 : (2 * (n : ℝ) + 2) * ((j : ℝ) * Real.pi / (2 * (n : ℝ))) =
      (j : ℝ) * Real.pi + (j : ℝ) * Real.pi / (n : ℝ) := by
    field_simp [hn0]
  rw [h1, h2, h3, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  ring

/-- Strict sign alternation of `nPolyTrig n` at the interior grid points `θ_j = j π / (2n)`
(`1 ≤ j ≤ n - 1`) for `2 ≤ n`: `0 < (-1)^j * nPolyTrig n (j π / (2n))`. -/
theorem neg_one_pow_mul_nPolyTrig_pos {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) :
    0 < (-1 : ℝ) ^ j * nPolyTrig n ((j : ℝ) * Real.pi / (2 * (n : ℝ))) := by
  rw [nPolyTrig_div_two_mul_pi hn j]
  have hsq : (-1 : ℝ) ^ j * ((n : ℝ) * (-1 : ℝ) ^ j * Real.sin ((j : ℝ) * Real.pi / (n : ℝ))) =
      (n : ℝ) * Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) := by
    calc
      (-1 : ℝ) ^ j * ((n : ℝ) * (-1 : ℝ) ^ j * Real.sin ((j : ℝ) * Real.pi / (n : ℝ)))
          = ((-1 : ℝ) ^ j) ^ 2 * (n : ℝ) * Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) := by ring
      _ = (n : ℝ) * Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) := by
            rw [← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hsq]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_lt : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
  have harg_pos : 0 < (j : ℝ) * Real.pi / (n : ℝ) :=
    div_pos (mul_pos hj_pos Real.pi_pos) hn_pos
  have harg_lt : (j : ℝ) * Real.pi / (n : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  exact mul_pos hn_pos (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)

/-- On every grid subinterval `(j π / (2n), (j + 1) π / (2n))` with `2 ≤ n` and `1 ≤ j ≤ n - 2`,
there exists `α` where `nPolyTrig n α = 0` and `-(tan α)^2 < 0` is a real root of `N_n(t)`. -/
theorem exists_root_NPoly_mem_Ioo_grid {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n - 2) :
    ∃ α ∈ Set.Ioo ((j : ℝ) * Real.pi / (2 * (n : ℝ)))
        (((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ))),
      nPolyTrig n α = 0 ∧
        ((NPoly n).map (Int.castRingHom ℝ)).IsRoot (-(Real.tan α) ^ 2) ∧
        -(Real.tan α) ^ 2 < 0 := by
  set a : ℝ := (j : ℝ) * Real.pi / (2 * (n : ℝ))
  set b : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ))
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
  have hab : a < b := by
    dsimp only [a, b]
    apply div_lt_div_of_pos_right _ h2n_pos
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    exact_mod_cast Nat.lt_succ_self j
  have ha_pos : 0 < a :=
    div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) h2n_pos
  have hb_lt : b < Real.pi / 2 := by
    dsimp only [b]
    rw [div_lt_div_iff₀ h2n_pos two_pos]
    have hj1_lt : ((j + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
    nlinarith [Real.pi_pos]
  let g : ℝ → ℝ := fun θ ↦ (-1 : ℝ) ^ (j + 1) * nPolyTrig n θ
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (continuous_const.mul (continuous_nPolyTrig n)).continuousOn
  have hga : g a < 0 := by
    have hja := neg_one_pow_mul_nPolyTrig_pos hn hj1 (by omega)
    dsimp only [g, a]
    rw [pow_succ, mul_comm ((-1 : ℝ) ^ j) (-1), mul_assoc, neg_one_mul]; linarith
  have hgb : 0 < g b := by
    simpa only [g, b] using neg_one_pow_mul_nPolyTrig_pos hn (by omega : 1 ≤ j + 1) (by omega)
  obtain ⟨α, hα_mem, hgα⟩ := intermediate_value_Ioo hab.le hg_cont ⟨hga, hgb⟩
  have hne_sign : (-1 : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hphi0 : nPolyTrig n α = 0 := (mul_eq_zero.mp hgα).resolve_left hne_sign
  have hα_Ioo : α ∈ Set.Ioo 0 (Real.pi / 2) := ⟨ha_pos.trans hα_mem.1, hα_mem.2.trans hb_lt⟩
  have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα_Ioo.1 hα_Ioo.2
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα_Ioo.1], hα_Ioo.2⟩
  have hev := mul_eval_neg_tan_sq_NPoly_eq (by omega : 1 ≤ n) hα_Ioo
  rw [← nPolyTrig_def, hphi0, mul_zero] at hev
  have hpref : 0 < 4 * (4 * (n : ℝ) + 2) * Real.tan α * (Real.cos α) ^ (2 * n + 2) := by positivity
  have hroot : ((NPoly n).map (Int.castRingHom ℝ)).IsRoot (-(Real.tan α) ^ 2) := by
    rw [Polynomial.IsRoot.def]; exact (mul_eq_zero.mp hev).resolve_left hpref.ne'
  exact ⟨α, hα_mem, hphi0, hroot, by nlinarith [sq_pos_of_pos htan_pos]⟩

/-! ### Real-rootedness, simple roots, and nonpositivity of all complex roots -/

private lemma NPoly_map_real_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    (NPoly n).map (Int.castRingHom ℝ) ≠ 0 :=
  fun h ↦ NPoly_ne_zero hn
    (Polynomial.map_injective (Int.castRingHom ℝ) (RingHom.injective_int (Int.castRingHom ℝ))
      (h.trans (Polynomial.map_zero _).symm))

private lemma natDegree_NPoly_map_real {n : ℕ} (hn : 1 ≤ n) :
    ((NPoly n).map (Int.castRingHom ℝ)).natDegree = n - 1 := by
  rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ)),
    natDegree_NPoly_eq hn]

private lemma exists_finset_roots_NPoly_real {n : ℕ} (hn : 2 ≤ n) :
    ∃ S : Finset ℝ, ((NPoly n).map (Int.castRingHom ℝ)).roots = S.val ∧
      S.card = n - 1 ∧ 0 ∈ S ∧ ∀ r ∈ S, r ≤ 0 := by
  classical
  have hex : ∀ i : Fin (n - 2),
      ∃ α ∈ Set.Ioo (((i.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)))
          (((i.1 + 2 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ))),
        ((NPoly n).map (Int.castRingHom ℝ)).IsRoot (-(Real.tan α) ^ 2) ∧
          -(Real.tan α) ^ 2 < 0 := fun i ↦ by
    obtain ⟨α, hα, _, hroot, hneg⟩ :=
      exists_root_NPoly_mem_Ioo_grid hn (Nat.le_add_left 1 i.1) (by omega)
    exact ⟨α, by simpa only [Nat.add_assoc] using hα, hroot, hneg⟩
  choose α hα_Ioo hα_root hα_neg using hex
  let r : Fin (n - 2) → ℝ := fun i ↦ -(Real.tan (α i)) ^ 2
  have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
  have hα_bounds : ∀ i : Fin (n - 2), α i ∈ Set.Ioo 0 (Real.pi / 2) := by
    intro i
    have ha_pos : 0 < ((i.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) :=
      div_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos i.1)) Real.pi_pos) h2n_pos
    have hb_lt : ((i.1 + 2 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ h2n_pos two_pos]
      have hi_lt : ((i.1 + 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      rcases eq_or_lt_of_le hi_lt with heq | hlt
      · exfalso
        have := i.isLt
        have hn_eq : i.1 + 2 = n := Nat.cast_injective heq
        omega
      · nlinarith [Real.pi_pos]
    exact ⟨ha_pos.trans (hα_Ioo i).1, (hα_Ioo i).2.trans hb_lt⟩
  have hr_inj : Function.Injective r := by
    intro i₁ i₂ heq
    by_contra hne
    wlog hlt : i₁ < i₂ generalizing i₁ i₂
    · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hgrid : ((i₁.1 + 2 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) ≤
        ((i₂.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) := by
      apply div_le_div_of_nonneg_right _ h2n_pos.le
      apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
      exact_mod_cast (show i₁.1 + 2 ≤ i₂.1 + 1 by have : i₁.1 < i₂.1 := hlt; omega)
    have hα_lt : α i₁ < α i₂ := ((hα_Ioo i₁).2.trans_le hgrid).trans (hα_Ioo i₂).1
    have hb1 := hα_bounds i₁
    have hb2 := hα_bounds i₂
    have htan_pos1 : 0 < Real.tan (α i₁) := Real.tan_pos_of_pos_of_lt_pi_div_two hb1.1 hb1.2
    have htan_lt : Real.tan (α i₁) < Real.tan (α i₂) :=
      Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos, hb1.1], hb1.2⟩
        ⟨by linarith [Real.pi_pos, hb2.1], hb2.2⟩ hα_lt
    have hsq_lt : (Real.tan (α i₁)) ^ 2 < (Real.tan (α i₂)) ^ 2 := by nlinarith
    dsimp only [r] at heq
    linarith
  let S : Finset ℝ := insert 0 (Finset.univ.image r)
  have h0_notMem : (0 : ℝ) ∉ Finset.univ.image r := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i ↦ (hα_neg i).ne
  have hS_card : S.card = n - 1 := by
    rw [Finset.card_insert_of_notMem h0_notMem, Finset.card_image_of_injective _ hr_inj,
      Finset.card_univ, Fintype.card_fin]; omega
  set P : Polynomial ℝ := (NPoly n).map (Int.castRingHom ℝ)
  have hP_ne : P ≠ 0 := NPoly_map_real_ne_zero hn
  have h0_root : P.IsRoot 0 := by
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_map, coeff_NPoly_eq_symmDiffSumDiag]; simp
  have hS_sub : ∀ x ∈ S, x ∈ P.roots := fun x hx ↦ by
    rw [Polynomial.mem_roots hP_ne]
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    exact hx.elim (fun h0 ↦ h0 ▸ h0_root) fun ⟨i, hi⟩ ↦ hi ▸ hα_root i
  have hle_roots : S.val ≤ P.roots := Multiset.le_iff_count.mpr fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Multiset.count_eq_one_of_mem S.nodup hx]
      exact Multiset.one_le_count_iff_mem.mpr (hS_sub x hx)
    · have hx' : x ∉ S.val := hx
      rw [Multiset.count_eq_zero_of_notMem hx']; exact Nat.zero_le _
  obtain ⟨K, hK⟩ := Multiset.le_iff_exists_add.mp hle_roots
  have hcard_le : P.roots.card ≤ n - 1 :=
    (Polynomial.card_roots' P).trans_eq (natDegree_NPoly_map_real (by omega))
  have hK0 : K = 0 := Multiset.card_eq_zero.mp (by
    have hsum_card := congrArg Multiset.card hK
    rw [Multiset.card_add] at hsum_card
    have hScard_val : S.val.card = n - 1 := hS_card
    omega)
  rw [hK0, add_zero] at hK
  refine ⟨S, hK, hS_card, Finset.mem_insert_self 0 _, fun x hx ↦ ?_⟩
  simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
  exact hx.elim (fun h0 ↦ h0.le) fun ⟨i, hi⟩ ↦ hi ▸ (hα_neg i).le

/-- For every `2 ≤ n`, all real roots of `(NPoly n).map (Int.castRingHom ℝ)` are simple. -/
theorem nodup_roots_NPoly_real {n : ℕ} (hn : 2 ≤ n) :
    ((NPoly n).map (Int.castRingHom ℝ)).roots.Nodup := by
  obtain ⟨S, hroots, _, _, _⟩ := exists_finset_roots_NPoly_real hn
  rw [hroots]; exact S.nodup

/-- For every `2 ≤ n`, `(NPoly n).map (Int.castRingHom ℝ)` is nonpositive real-rooted (splits over
`ℝ`, has strictly positive leading coefficient, and all roots are `≤ 0`). -/
theorem isNonposRealRooted_NPoly {n : ℕ} (hn : 2 ≤ n) :
    ((NPoly n).map (Int.castRingHom ℝ)).IsNonposRealRooted := by
  obtain ⟨S, hroots, hcard, _, hnonpos⟩ := exists_finset_roots_NPoly_real hn
  have hsplits : ((NPoly n).map (Int.castRingHom ℝ)).Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots, natDegree_NPoly_map_real (by omega)]; exact hcard
  have hcoeff_nn : ∀ k : ℕ, 0 ≤ ((NPoly n).map (Int.castRingHom ℝ)).coeff k := fun k ↦ by
    rw [Polynomial.coeff_map, Int.coe_castRingHom]; dsimp only
    exact_mod_cast coeff_NPoly_nonneg n k
  have hlead : 0 < ((NPoly n).map (Int.castRingHom ℝ)).leadingCoeff :=
    Polynomial.leadingCoeff_pos_of_coeff_nonneg (NPoly_map_real_ne_zero hn) hcoeff_nn
  refine ⟨⟨hsplits, hlead⟩, fun r hr ↦ ?_⟩
  rw [hroots] at hr; exact hnonpos r hr

/-- For every positive integer `n`, `(NPoly n).map (Int.castRingHom ℝ)` splits completely into
linear factors over `ℝ`. -/
theorem splits_NPoly_real {n : ℕ} (hn : 1 ≤ n) :
    ((NPoly n).map (Int.castRingHom ℝ)).Splits := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · rw [NPoly_one, Polynomial.map_zero]
    exact Polynomial.Splits.of_natDegree_eq_zero Polynomial.natDegree_zero
  · exact (isNonposRealRooted_NPoly hn2).splits

/-- Every complex root `z : ℂ` of `(NPoly n).map (Int.castRingHom ℂ)` for `2 ≤ n` is real and
nonpositive (`z.im = 0 ∧ z.re ≤ 0`). -/
theorem forall_isRoot_NPoly_real_nonpos {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : ((NPoly n).map (Int.castRingHom ℂ)).IsRoot z) :
    z.im = 0 ∧ z.re ≤ 0 := by
  have hnr := isNonposRealRooted_NPoly hn
  have hmap_eq :
      (NPoly n).map (Int.castRingHom ℂ) =
        ((NPoly n).map (Int.castRingHom ℝ)).map Complex.ofRealHom := by
    rw [Polynomial.map_map, Subsingleton.elim (Complex.ofRealHom.comp (Int.castRingHom ℝ))
      (Int.castRingHom ℂ)]
  have hne_C : (NPoly n).map (Int.castRingHom ℂ) ≠ 0 :=
    fun h ↦ NPoly_ne_zero hn
      (Polynomial.map_injective (Int.castRingHom ℂ) (RingHom.injective_int (Int.castRingHom ℂ))
        (h.trans (Polynomial.map_zero _).symm))
  have hmem : z ∈ ((NPoly n).map (Int.castRingHom ℂ)).roots :=
    (Polynomial.mem_roots hne_C).mpr hz
  rw [hmap_eq, hnr.splits.roots_map_of_injective Complex.ofReal_injective,
    Multiset.mem_map] at hmem
  obtain ⟨r, hr, rfl⟩ := hmem
  rw [Complex.ofRealHom_eq_coe]
  exact ⟨Complex.ofReal_im r, by simpa only [Complex.ofReal_re] using hnr.root_le_zero hr⟩

/-! ### Concrete real-root factorizations and witnesses (`n = 1, 2, 3, 4`) -/

/-- Factored form `N_3(t) = 8 t (t + 1)` over `ℤ`. -/
theorem NPoly_three_factored :
    NPoly 3 = 8 * Polynomial.X * (Polynomial.X + 1) := by
  rw [NPoly_three]
  ring

/-- Exact real root multiset of `N_3(t)`: `roots = {0, -1}`. -/
theorem roots_NPoly_three_real :
    ((NPoly 3).map (Int.castRingHom ℝ)).roots = {0, -1} := by
  have hfac :
      (NPoly 3).map (Int.castRingHom ℝ) =
        Polynomial.C 8 * (Polynomial.X * (Polynomial.X - Polynomial.C (-1))) := by
    rw [NPoly_three_factored]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_ofNat, Polynomial.map_X,
      Polynomial.map_one]
    rw [Polynomial.C_neg, Polynomial.C_1, Polynomial.C_ofNat]
    ring
  rw [hfac, Polynomial.roots_C_mul _ (by norm_num : (8 : ℝ) ≠ 0),
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero (-1))),
    Polynomial.roots_X, Polynomial.roots_X_sub_C]
  rfl

/-- Factored form `N_4(t) = 4 t (5 t^2 + 14 t + 5)` over `ℤ`. -/
theorem NPoly_four_factored :
    NPoly 4 = 4 * Polynomial.X * (5 * Polynomial.X ^ 2 + 14 * Polynomial.X + 5) := by
  rw [NPoly_four]
  ring

/-- Exact real root multiset of `N_4(t)`:
`roots = {0, (-7 + 2√6) / 5, (-7 - 2√6) / 5}`. -/
theorem roots_NPoly_four_real :
    ((NPoly 4).map (Int.castRingHom ℝ)).roots =
      {0, (-7 + 2 * Real.sqrt 6) / 5, (-7 - 2 * Real.sqrt 6) / 5} := by
  let r₁ : ℝ := (-7 + 2 * Real.sqrt 6) / 5
  let r₂ : ℝ := (-7 - 2 * Real.sqrt 6) / 5
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hr_sum : r₁ + r₂ = -14 / 5 := by
    dsimp only [r₁, r₂]
    ring
  have hr_prod : r₁ * r₂ = 1 := by
    dsimp only [r₁, r₂]
    calc
      (-7 + 2 * Real.sqrt 6) / 5 * ((-7 - 2 * Real.sqrt 6) / 5)
          = (49 - 4 * Real.sqrt 6 ^ 2) / 25 := by ring
      _ = 1 := by rw [hsq6]; norm_num
  have hquad :
      (5 * Polynomial.X ^ 2 + 14 * Polynomial.X + 5 : Polynomial ℝ) =
        Polynomial.C 5 * ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) := by
    have hexp :
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) =
          Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X +
            Polynomial.C (r₁ * r₂) := by rw [Polynomial.C_add, Polynomial.C_mul]; ring
    have hc14 : (Polynomial.C 5 : Polynomial ℝ) * Polynomial.C (-14 / 5) = -14 := by
      rw [← Polynomial.C_mul, show (5 : ℝ) * (-14 / 5) = -14 by norm_num, Polynomial.C_neg,
        Polynomial.C_ofNat]
    calc
      (5 * Polynomial.X ^ 2 + 14 * Polynomial.X + 5 : Polynomial ℝ)
          = Polynomial.C 5 * Polynomial.X ^ 2 -
              (Polynomial.C 5 * Polynomial.C (-14 / 5)) * Polynomial.X + Polynomial.C 5 := by
            rw [hc14, Polynomial.C_ofNat]; ring
      _ = Polynomial.C 5 * (Polynomial.X ^ 2 - Polynomial.C (-14 / 5) * Polynomial.X + 1) := by
            ring
      _ = Polynomial.C 5 *
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) := by
            rw [hexp, hr_sum, hr_prod, Polynomial.C_1]
  have hfac :
      (NPoly 4).map (Int.castRingHom ℝ) =
        Polynomial.C 20 *
          (Polynomial.X *
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) := by
    rw [NPoly_four_factored]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_ofNat,
      Polynomial.map_X]
    have hc20 : (4 : Polynomial ℝ) * Polynomial.C 5 = Polynomial.C 20 := by
      rw [← Polynomial.C_ofNat 4, ← Polynomial.C_mul]; norm_num
    rw [hquad, show (4 : Polynomial ℝ) * Polynomial.X *
        (Polynomial.C 5 * ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) =
      (4 * Polynomial.C 5) *
        (Polynomial.X * ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) by
        ring, hc20]
  have hne1 : Polynomial.X - Polynomial.C r₁ ≠ 0 := Polynomial.X_sub_C_ne_zero r₁
  have hne2 : Polynomial.X - Polynomial.C r₂ ≠ 0 := Polynomial.X_sub_C_ne_zero r₂
  rw [hfac, Polynomial.roots_C_mul _ (by norm_num : (20 : ℝ) ≠ 0),
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero hne1 hne2)),
    Polynomial.roots_mul (mul_ne_zero hne1 hne2),
    Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- Concrete real-root witness across `n = 1, 2, 3, 4` verifying `Splits`, `IsNonposRealRooted`,
`Nodup`, exact root multisets for `N_1, N_2, N_3, N_4`, strict separation and negativity of the
nonzero roots of `N_4(t)`, and complex-root nonpositivity. -/
theorem NPoly_real_roots_small_witness :
    ((NPoly 1).map (Int.castRingHom ℝ)).Splits ∧
      ((NPoly 1).map (Int.castRingHom ℝ)).roots = 0 ∧
      ((NPoly 2).map (Int.castRingHom ℝ)).IsNonposRealRooted ∧
      ((NPoly 2).map (Int.castRingHom ℝ)).roots = {0} ∧
      ((NPoly 3).map (Int.castRingHom ℝ)).IsNonposRealRooted ∧
      ((NPoly 3).map (Int.castRingHom ℝ)).roots = {0, -1} ∧
      ((NPoly 3).map (Int.castRingHom ℝ)).roots.Nodup ∧
      ((NPoly 4).map (Int.castRingHom ℝ)).IsNonposRealRooted ∧
      ((NPoly 4).map (Int.castRingHom ℝ)).roots =
        {0, (-7 + 2 * Real.sqrt 6) / 5, (-7 - 2 * Real.sqrt 6) / 5} ∧
      ((NPoly 4).map (Int.castRingHom ℝ)).roots.Nodup ∧
      (-7 - 2 * Real.sqrt 6) / 5 < (-7 + 2 * Real.sqrt 6) / 5 ∧
      (-7 + 2 * Real.sqrt 6) / 5 < 0 ∧
      (∀ z : ℂ, ((NPoly 4).map (Int.castRingHom ℂ)).IsRoot z → z.im = 0 ∧ z.re ≤ 0) := by
  have hr1 : ((NPoly 1).map (Int.castRingHom ℝ)).roots = 0 := by
    rw [NPoly_one, Polynomial.map_zero, Polynomial.roots_zero]
  have hr2 : ((NPoly 2).map (Int.castRingHom ℝ)).roots = {0} := by
    rw [NPoly_two, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
      ← Polynomial.C_ofNat, Polynomial.roots_C_mul _ (by norm_num : (2 : ℝ) ≠ 0),
      Polynomial.roots_X]
  have hsqrt_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : 2 * Real.sqrt 6 < 7 := by
    have hsq : (2 * Real.sqrt 6) ^ 2 < 7 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  exact ⟨splits_NPoly_real (by decide), hr1,
    isNonposRealRooted_NPoly (by decide), hr2,
    isNonposRealRooted_NPoly (by decide), roots_NPoly_three_real,
    nodup_roots_NPoly_real (by decide),
    isNonposRealRooted_NPoly (by decide), roots_NPoly_four_real,
    nodup_roots_NPoly_real (by decide),
    by linarith, by linarith,
    fun _ hz ↦ forall_isRoot_NPoly_real_nonpos (by decide) hz⟩

end Papers.arxiv_2307_02652
