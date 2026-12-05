module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Einollahzadeh,
   "Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal",
   arXiv:2309.14958 (v1), https://arxiv.org/abs/2309.14958v1. Original paper copyright (c) 2023
   Mostafa Einollahzadeh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2309_14958.CircleConst

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2309_14958.CircleVariation

/-!
# Weighted Unit-Circle Chord Inequality

This module completes the proof of the sharp weighted pairwise chord-length inequality on the
complex unit circle (using the variational optimality equations from
`Papers.arxiv_2309_14958.CircleVariation`), proves its equality case on the $n$-th roots of
unity, and derives the vector outer-product corollary.

## Main declarations

- `Papers.arxiv_2309_14958.sum_mul_mul_norm_sub_le_circleChordConst`: sharp weighted chord-length
  inequality $\sum_{i,j} d_i d_j |\omega_i - \omega_j| \le \gamma_n (\sum_i d_i)^2$ on the unit
  circle.
- `Papers.arxiv_2309_14958.sum_mul_mul_norm_sub_eq_circleChordConst_of_rootsOfUnity`: equality in
  the weighted chord-length inequality for equal weights on the $n$-th roots of unity.
- `Papers.arxiv_2309_14958.sum_norm_mul_norm_sub_mul_conj_le_circleChordConst`: for
  $x \in \mathbb{C}^n$, $\sum_{i,j} ||x_i x_j| - x_i \bar{x}_j| \le \gamma_n (\sum_i |x_i|)^2$.

## Source correspondence

Formalizes Section 4 (Lemma 5 `\label{clem2}` and Corollary 1 `\label{cor1}`) and Section 6
(`\label{clem2sec}`, Steps 3–4 and induction) of Mostafa Einollahzadeh, *Minimum trace norm of
real symmetric and Hermitian matrices with zero diagonal*, `arXiv:2309.14958v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14958

open Complex Filter Set

/-! ### Section 1: Uniform Weights, Roots-of-Unity Eigenvector, and Induction -/

private lemma sum_ofReal_ite_mul {n : ℕ} (a : Fin n) (g : Fin n → ℂ) :
    (∑ j : Fin n, (((if j = a then (1 : ℝ) else 0) : ℝ) : ℂ) * g j) = g a := by
  have hfun : (fun j : Fin n ↦ (((if j = a then (1 : ℝ) else 0) : ℝ) : ℂ) * g j) =
      fun j ↦ if j = a then g a else 0 := by
    ext j
    by_cases hja : j = a
    · subst hja; simp
    · simp [hja]
  simp_rw [hfun]
  simp

private lemma exp_mul_I_mul_conj (x y : ℝ) :
    exp ((x : ℂ) * I) * starRingEnd ℂ (exp ((y : ℂ) * I)) =
      (Real.cos (x - y) : ℂ) + (Real.sin (x - y) : ℂ) * I := by
  rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, ← exp_add]
  have harg : (x : ℂ) * I + -((y : ℂ) * I) = ((x - y : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, exp_mul_I, ofReal_cos, ofReal_sin]

private lemma skew_matrix_vec_eq {n : ℕ}
    {d : Fin n → ℝ} {θ : Fin n → ℝ} {lam : ℝ}
    (hsin_eq : ∀ i : Fin n,
      (∑ j : Fin n, skewSign i j * d j * Real.sin (θ i - θ j)) = lam / 4)
    (hcos_eq : ∀ i : Fin n,
      (∑ j : Fin n, skewSign i j * d j * Real.cos (θ i - θ j)) = 0)
    (i : Fin n) :
    (∑ j : Fin n, (skewSign i j : ℂ) * (d j : ℂ) * exp ((θ j : ℂ) * I)) =
      -((lam / 4 : ℝ) : ℂ) * I * exp ((θ i : ℂ) * I) := by
  let φ : Fin n → ℂ := fun k ↦ exp ((θ k : ℂ) * I)
  have hcomb :
      (∑ j : Fin n, ((skewSign i j * d j : ℝ) : ℂ) * (φ i * starRingEnd ℂ (φ j))) =
        ((lam / 4 : ℝ) : ℂ) * I := by
    dsimp [φ]
    simp_rw [exp_mul_I_mul_conj, mul_add, ← mul_assoc, ← ofReal_mul, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← ofReal_sum, hcos_eq i, hsin_eq i, ofReal_zero, zero_add]
  have hconj := congrArg (starRingEnd ℂ) hcomb
  simp only [map_sum, map_mul, conj_ofReal, starRingEnd_self_apply, conj_I, mul_neg] at hconj
  have hmul := congrArg (fun z : ℂ ↦ φ i * z) hconj
  have hφ_norm : φ i * starRingEnd ℂ (φ i) = 1 := by
    dsimp [φ]
    rw [mul_conj', norm_exp_ofReal_mul_I]
    norm_num
  have hlhs : φ i * ∑ j : Fin n,
      ((skewSign i j : ℂ) * (d j : ℂ)) * (starRingEnd ℂ (φ i) * φ j) =
      ∑ j : Fin n, (skewSign i j : ℂ) * (d j : ℂ) * φ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc φ i * (((skewSign i j : ℂ) * (d j : ℂ)) * (starRingEnd ℂ (φ i) * φ j))
        = (φ i * starRingEnd ℂ (φ i)) * ((skewSign i j : ℂ) * (d j : ℂ) * φ j) := by ring
      _ = (skewSign i j : ℂ) * (d j : ℂ) * φ j := by rw [hφ_norm, one_mul]
  push_cast at hmul ⊢
  rw [hlhs] at hmul
  dsimp [φ] at hmul ⊢
  linear_combination hmul

private lemma chordSum_weights_uniform_and_skew_eq {m : ℕ}
    {d : Fin (m + 1) → ℝ} {θ : Fin (m + 1) → ℝ}
    (hsum : ∑ i, d i = 1)
    (hstrict : StrictMono θ) (hθ_bounds : ∀ k, 0 ≤ θ k ∧ θ k < Real.pi)
    {lam : ℝ}
    (hsin_eq : ∀ i : Fin (m + 1),
      (∑ j : Fin (m + 1), skewSign i j * d j * Real.sin (θ i - θ j)) = lam / 4)
    (hcos_eq : ∀ i : Fin (m + 1),
      (∑ j : Fin (m + 1), skewSign i j * d j * Real.cos (θ i - θ j)) = 0) :
    (∀ i : Fin (m + 1), d i = 1 / ((m + 1 : ℕ) : ℝ)) ∧
      ∃ μ : ℝ, ∀ i : Fin (m + 1),
        (∑ j : Fin (m + 1), (skewSign i j : ℂ) * exp ((θ j : ℂ) * I)) =
          (μ : ℂ) * I * exp ((θ i : ℂ) * I) := by
  let φ : Fin (m + 1) → ℂ := fun k ↦ exp ((θ k : ℂ) * I)
  have hφ_conj_mul : ∀ i j : Fin (m + 1),
      φ i * starRingEnd ℂ (φ j) =
        (Real.cos (θ i - θ j) : ℂ) + (Real.sin (θ i - θ j) : ℂ) * I := fun i j ↦
    exp_mul_I_mul_conj (θ i) (θ j)
  have hvec_eq : ∀ i : Fin (m + 1),
      (∑ j : Fin (m + 1), (skewSign i j : ℂ) * (d j : ℂ) * φ j) =
        -((lam / 4 : ℝ) : ℂ) * I * φ i :=
    skew_matrix_vec_eq hsin_eq hcos_eq
  have hadj_d : ∀ k : Fin m, d k.succ = d k.castSucc := by
    intro k
    have hdiff := congrArg₂ (· - ·) (hvec_eq k.succ) (hvec_eq k.castSucc)
    simp only [← Finset.sum_sub_distrib] at hdiff
    have hlhs :
        (∑ j : Fin (m + 1),
          ((skewSign k.succ j : ℂ) * (d j : ℂ) * φ j -
            (skewSign k.castSucc j : ℂ) * (d j : ℂ) * φ j)) =
        (d k.castSucc : ℂ) * φ k.castSucc + (d k.succ : ℂ) * φ k.succ := by
      have hrew : ∀ j : Fin (m + 1),
          (skewSign k.succ j : ℂ) * (d j : ℂ) * φ j -
            (skewSign k.castSucc j : ℂ) * (d j : ℂ) * φ j =
          ((skewSign k.succ j - skewSign k.castSucc j : ℝ) : ℂ) * ((d j : ℂ) * φ j) := by
        intro j; push_cast; ring
      simp_rw [hrew, skewSign_succ_sub_castSucc k, ofReal_add, add_mul, Finset.sum_add_distrib]
      rw [sum_ofReal_ite_mul k.castSucc (fun j ↦ (d j : ℂ) * φ j),
        sum_ofReal_ite_mul k.succ (fun j ↦ (d j : ℂ) * φ j)]
    rw [hlhs] at hdiff
    have hrhs_fact :
        -((lam / 4 : ℝ) : ℂ) * I * φ k.succ - -((lam / 4 : ℝ) : ℂ) * I * φ k.castSucc =
          -((lam / 4 : ℝ) : ℂ) * I * (φ k.succ - φ k.castSucc) := by ring
    rw [hrhs_fact] at hdiff
    have hre := congrArg (fun z : ℂ ↦ (z * starRingEnd ℂ (φ k.succ - φ k.castSucc)).re) hdiff
    have hrhs_re :
        ((-((lam / 4 : ℝ) : ℂ) * I * (φ k.succ - φ k.castSucc)) *
          starRingEnd ℂ (φ k.succ - φ k.castSucc)).re = 0 := by
      set w : ℂ := φ k.succ - φ k.castSucc
      let r : ℝ := -(lam / 4 * ‖w‖ ^ 2)
      have hw : (-((lam / 4 : ℝ) : ℂ) * I * w) * starRingEnd ℂ w = (r : ℂ) * I := by
        dsimp [r]
        calc (-((lam / 4 : ℝ) : ℂ) * I * w) * starRingEnd ℂ w
            = -((lam / 4 : ℝ) : ℂ) * (w * starRingEnd ℂ w) * I := by ring
          _ = (((-(lam / 4 * ‖w‖ ^ 2)) : ℝ) : ℂ) * I := by
              rw [mul_conj']; push_cast; ring
      rw [hw, mul_I_re, ofReal_im, neg_zero]
    have hlhs_re :
        (((d k.castSucc : ℂ) * φ k.castSucc + (d k.succ : ℂ) * φ k.succ) *
          starRingEnd ℂ (φ k.succ - φ k.castSucc)).re =
        (d k.succ - d k.castSucc) * (1 - Real.cos (θ k.succ - θ k.castSucc)) := by
      have hre_pair : ∀ a b : Fin (m + 1),
          (φ a * starRingEnd ℂ (φ b)).re = Real.cos (θ a - θ b) := by
        intro a b
        rw [hφ_conj_mul, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      have h11 : (φ k.castSucc * starRingEnd ℂ (φ k.castSucc)).re = 1 := by
        rw [hre_pair, sub_self, Real.cos_zero]
      have h22 : (φ k.succ * starRingEnd ℂ (φ k.succ)).re = 1 := by
        rw [hre_pair, sub_self, Real.cos_zero]
      have h12 : (φ k.castSucc * starRingEnd ℂ (φ k.succ)).re =
          Real.cos (θ k.succ - θ k.castSucc) := by
        rw [hre_pair, ← Real.cos_neg, neg_sub]
      have h21 : (φ k.succ * starRingEnd ℂ (φ k.castSucc)).re =
          Real.cos (θ k.succ - θ k.castSucc) :=
        hre_pair k.succ k.castSucc
      rw [map_sub]
      have hexp :
          ((d k.castSucc : ℂ) * φ k.castSucc + (d k.succ : ℂ) * φ k.succ) *
            (starRingEnd ℂ (φ k.succ) - starRingEnd ℂ (φ k.castSucc)) =
          (d k.castSucc : ℂ) * (φ k.castSucc * starRingEnd ℂ (φ k.succ)) -
            (d k.castSucc : ℂ) * (φ k.castSucc * starRingEnd ℂ (φ k.castSucc)) +
            (d k.succ : ℂ) * (φ k.succ * starRingEnd ℂ (φ k.succ)) -
            (d k.succ : ℂ) * (φ k.succ * starRingEnd ℂ (φ k.castSucc)) := by ring
      rw [hexp]
      simp only [add_re, sub_re, re_ofReal_mul, h11, h22, h12, h21]
      ring
    rw [hlhs_re, hrhs_re] at hre
    have hgap_pos : 0 < θ k.succ - θ k.castSucc := sub_pos.mpr (hstrict k.castSucc_lt_succ)
    have hgap_lt : θ k.succ - θ k.castSucc < Real.pi := by
      linarith [(hθ_bounds k.castSucc).1, (hθ_bounds k.succ).2]
    have hcos_ne : 1 - Real.cos (θ k.succ - θ k.castSucc) ≠ 0 := by
      have hsin_half : 0 < Real.sin ((θ k.succ - θ k.castSucc) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsq := Real.sin_sq_eq_half_sub ((θ k.succ - θ k.castSucc) / 2)
      have h2 : 2 * ((θ k.succ - θ k.castSucc) / 2) = θ k.succ - θ k.castSucc := by ring
      rw [h2] at hsq
      have hpos_sq : 0 < Real.sin ((θ k.succ - θ k.castSucc) / 2) ^ 2 := sq_pos_of_pos hsin_half
      linarith
    have hzero_sub := (mul_eq_zero.mp hre).resolve_right hcos_ne
    linarith
  have hd_const : ∀ i : Fin (m + 1), d i = d 0 := by
    refine Fin.induction rfl ?_
    intro k ih
    exact (hadj_d k).trans ih
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hd_val : ∀ i : Fin (m + 1), d i = 1 / ((m + 1 : ℕ) : ℝ) := by
    have hsum' : ((m + 1 : ℕ) : ℝ) * d 0 = 1 := by
      have := hsum
      simp_rw [hd_const] at this
      simpa using this
    intro i
    rw [hd_const i, eq_div_iff hm1_pos.ne']
    linarith
  refine ⟨hd_val, -((m + 1 : ℕ) : ℝ) * lam / 4, fun i ↦ ?_⟩
  have hi := congrArg (fun z : ℂ ↦ (((m + 1 : ℕ) : ℝ) : ℂ) * z) (hvec_eq i)
  rw [Finset.mul_sum] at hi
  have hlhs_simp :
      (∑ j : Fin (m + 1),
        (((m + 1 : ℕ) : ℝ) : ℂ) * ((skewSign i j : ℂ) * (d j : ℂ) * φ j)) =
      ∑ j : Fin (m + 1), (skewSign i j : ℂ) * φ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hd_val j]
    push_cast
    field_simp [hm1_pos.ne']
  rw [hlhs_simp] at hi
  dsimp [φ] at hi ⊢
  push_cast at hi ⊢
  linear_combination hi

private lemma exp_mul_I_inj_of_abs_sub_lt_two_pi {x y : ℝ}
    (habs : |x - y| < 2 * Real.pi) (hexp : exp ((x : ℂ) * I) = exp ((y : ℂ) * I)) :
    x = y := by
  have hnorm0 : ‖exp ((y : ℂ) * I) - exp ((x : ℂ) * I)‖ = 0 := by simp [hexp]
  have hfac : exp ((y : ℂ) * I) - exp ((x : ℂ) * I) =
      exp ((y : ℂ) * I) * (1 - exp (I * ((x - y : ℝ) : ℂ))) := by
    rw [mul_sub, mul_one, ← exp_add]
    congr 2; push_cast; ring
  rw [hfac, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_sub_rev,
    norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs] at hnorm0
  have hsin0 : Real.sin ((x - y) / 2) = 0 := by
    have := abs_eq_zero.mp hnorm0
    linarith
  rw [abs_lt] at habs
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < Real.sin ((y - x) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hneg_eq : (y - x) / 2 = -((x - y) / 2) := by ring
    rw [hneg_eq, Real.sin_neg, hsin0, neg_zero] at hpos
    exact lt_irrefl 0 hpos
  · have hpos : 0 < Real.sin ((x - y) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [hsin0] at hpos
    exact lt_irrefl 0 hpos

private lemma skew_eigenvector_angles_eq {m : ℕ} (hm : 1 ≤ m)
    {θ : Fin (m + 1) → ℝ} (hθ0 : θ 0 = 0)
    (hstrict : StrictMono θ) (hθ_bounds : ∀ k, 0 ≤ θ k ∧ θ k < Real.pi)
    {μ : ℝ}
    (heig : ∀ i : Fin (m + 1),
      (∑ j : Fin (m + 1), (skewSign i j : ℂ) * exp ((θ j : ℂ) * I)) =
        (μ : ℂ) * I * exp ((θ i : ℂ) * I)) :
    ∀ j : Fin (m + 1), θ j = (j : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) := by
  let φ : Fin (m + 1) → ℂ := fun k ↦ exp ((θ k : ℂ) * I)
  have hφ0 : φ 0 = 1 := by simp [φ, hθ0]
  have hdenom_ne : (1 : ℂ) - (μ : ℂ) * I ≠ 0 := by
    intro h
    have hre := congrArg re h
    simp at hre
  let ζ : ℂ := -(1 + (μ : ℂ) * I) / (1 - (μ : ℂ) * I)
  have hstep : ∀ k : Fin m, φ k.succ = ζ * φ k.castSucc := by
    intro k
    have hdiff := congrArg₂ (· - ·) (heig k.succ) (heig k.castSucc)
    simp only [← Finset.sum_sub_distrib] at hdiff
    have hlhs :
        (∑ j : Fin (m + 1),
          ((skewSign k.succ j : ℂ) * φ j - (skewSign k.castSucc j : ℂ) * φ j)) =
        φ k.castSucc + φ k.succ := by
      have hrew : ∀ j : Fin (m + 1),
          (skewSign k.succ j : ℂ) * φ j - (skewSign k.castSucc j : ℂ) * φ j =
            ((skewSign k.succ j - skewSign k.castSucc j : ℝ) : ℂ) * φ j := by
        intro j; push_cast; ring
      simp_rw [hrew, skewSign_succ_sub_castSucc k, ofReal_add, add_mul, Finset.sum_add_distrib]
      rw [sum_ofReal_ite_mul k.castSucc φ, sum_ofReal_ite_mul k.succ φ]
    change (∑ j : Fin (m + 1),
        ((skewSign k.succ j : ℂ) * φ j - (skewSign k.castSucc j : ℂ) * φ j)) =
      (μ : ℂ) * I * φ k.succ - (μ : ℂ) * I * φ k.castSucc at hdiff
    rw [hlhs] at hdiff
    have hlin : (1 - (μ : ℂ) * I) * φ k.succ = -(1 + (μ : ℂ) * I) * φ k.castSucc := by
      linear_combination hdiff
    dsimp [ζ]
    rw [div_mul_eq_mul_div, eq_div_iff hdenom_ne, mul_comm (φ k.succ)]
    exact hlin
  have hφ_pow : ∀ j : Fin (m + 1), φ j = ζ ^ (j : ℕ) := by
    refine Fin.induction (by simp [hφ0]) ?_
    intro k ih
    rw [hstep k, ih, Fin.val_succ, pow_succ', Fin.val_castSucc]
  have hζ_pow : ζ ^ (m + 1) = -1 := by
    have hrow0 : -((∑ j : Fin (m + 1), φ j) - φ 0) = (μ : ℂ) * I * φ 0 := by
      have h0 := heig 0
      change (∑ j : Fin (m + 1), (skewSign 0 j : ℂ) * φ j) = (μ : ℂ) * I * φ 0 at h0
      have hrew : (∑ j : Fin (m + 1), (skewSign 0 j : ℂ) * φ j) =
          -((∑ j : Fin (m + 1), φ j) - φ 0) := by
        rw [Fin.sum_univ_succAbove _ 0, Fin.sum_univ_succAbove φ 0]
        simp [Finset.sum_neg_distrib]
      rwa [hrew] at h0
    have hrow_last : (∑ j : Fin (m + 1), φ j) - φ (Fin.last m) =
        (μ : ℂ) * I * φ (Fin.last m) := by
      have hl := heig (Fin.last m)
      change (∑ j : Fin (m + 1), (skewSign (Fin.last m) j : ℂ) * φ j) =
          (μ : ℂ) * I * φ (Fin.last m) at hl
      have hrew : (∑ j : Fin (m + 1), (skewSign (Fin.last m) j : ℂ) * φ j) =
          (∑ j : Fin (m + 1), φ j) - φ (Fin.last m) := by
        rw [Fin.sum_univ_succAbove _ (Fin.last m), Fin.sum_univ_succAbove φ (Fin.last m)]
        simp
      rwa [hrew] at hl
    have hsum_rows : φ 0 - φ (Fin.last m) = (μ : ℂ) * I * (φ 0 + φ (Fin.last m)) := by
      linear_combination hrow0 + hrow_last
    rw [hφ0, hφ_pow (Fin.last m), Fin.val_last] at hsum_rows
    have hrel1 : 1 - (μ : ℂ) * I = (1 + (μ : ℂ) * I) * ζ ^ m := by
      linear_combination hsum_rows
    have hζ_def : (1 - (μ : ℂ) * I) * ζ = -(1 + (μ : ℂ) * I) := by
      dsimp [ζ]; exact mul_div_cancel₀ _ hdenom_ne
    have hmul_pow : (1 - (μ : ℂ) * I) * ζ ^ (m + 1) = (1 - (μ : ℂ) * I) * (-1) := by
      calc (1 - (μ : ℂ) * I) * ζ ^ (m + 1)
          = ((1 - (μ : ℂ) * I) * ζ) * ζ ^ m := by rw [pow_succ']; ring
        _ = -(1 + (μ : ℂ) * I) * ζ ^ m := by rw [hζ_def]
        _ = (1 - (μ : ℂ) * I) * (-1) := by rw [neg_mul, ← hrel1]; ring
    exact mul_left_cancel₀ hdenom_ne hmul_pow
  let idx₁ : Fin (m + 1) := ⟨1, by omega⟩
  set β : ℝ := θ idx₁
  have h0_lt_idx₁ : (0 : Fin (m + 1)) < idx₁ := by simp [idx₁, Fin.lt_def]
  have hβ_pos : 0 < β := by simpa [hθ0] using hstrict h0_lt_idx₁
  have hβ_lt_pi : β < Real.pi := (hθ_bounds idx₁).2
  have hζ_eq : ζ = exp ((β : ℂ) * I) := by
    have h1 := hφ_pow idx₁
    simpa [φ, idx₁, β] using h1.symm
  have hθ_linear : ∀ (k : ℕ) (hk : k < m + 1), θ ⟨k, hk⟩ = (k : ℝ) * β := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0eq : (⟨0, hk⟩ : Fin (m + 1)) = 0 := rfl
      simp [h0eq, hθ0]
    | succ k ih =>
      intro hk
      have hk_lt : k < m + 1 := by omega
      have hprev := ih hk_lt
      have hlt_fin : (⟨k, hk_lt⟩ : Fin (m + 1)) < ⟨k + 1, hk⟩ := by simp [Fin.lt_def]
      have hgap_pos : 0 < θ ⟨k + 1, hk⟩ - θ ⟨k, hk_lt⟩ := sub_pos.mpr (hstrict hlt_fin)
      have hgap_lt : θ ⟨k + 1, hk⟩ - θ ⟨k, hk_lt⟩ < Real.pi := by
        linarith [(hθ_bounds ⟨k, hk_lt⟩).1, (hθ_bounds ⟨k + 1, hk⟩).2]
      have habs : |θ ⟨k + 1, hk⟩ - (((k + 1 : ℕ) : ℝ) * β)| < 2 * Real.pi := by
        have hdiff_eq : θ ⟨k + 1, hk⟩ - (((k + 1 : ℕ) : ℝ) * β) =
            (θ ⟨k + 1, hk⟩ - θ ⟨k, hk_lt⟩) - β := by
          rw [hprev]; push_cast; ring
        rw [hdiff_eq, abs_lt]
        constructor <;> linarith [Real.pi_pos]
      have hexp_eq :
          exp ((θ ⟨k + 1, hk⟩ : ℂ) * I) = exp ((((k + 1 : ℕ) : ℝ) * β : ℂ) * I) := by
        have hp := hφ_pow ⟨k + 1, hk⟩
        dsimp [φ] at hp
        rw [hp, hζ_eq, ← exp_nat_mul]
        congr 1; push_cast; ring
      exact exp_mul_I_inj_of_abs_sub_lt_two_pi habs (by simpa using hexp_eq)
  have hm_lt : (m : ℝ) * β < Real.pi := by
    have := hθ_linear m (by omega)
    linarith [(hθ_bounds ⟨m, by omega⟩).2]
  have hm1_β_eq_pi : ((m + 1 : ℕ) : ℝ) * β = Real.pi := by
    have habs : |((m + 1 : ℕ) : ℝ) * β - Real.pi| < 2 * Real.pi := by
      have hpos_m1 : 0 < ((m + 1 : ℕ) : ℝ) * β := by positivity
      have hlt_2pi : ((m + 1 : ℕ) : ℝ) * β < 2 * Real.pi := by
        push_cast; linarith
      rw [abs_lt]
      constructor <;> linarith [Real.pi_pos]
    have hexp_eq :
        exp ((((m + 1 : ℕ) : ℝ) * β : ℂ) * I) = exp ((Real.pi : ℂ) * I) := by
      have hp : exp ((((m + 1 : ℕ) : ℝ) * β : ℂ) * I) = ζ ^ (m + 1) := by
        rw [hζ_eq, ← exp_nat_mul]
        congr 1; push_cast; ring
      rw [hp, hζ_pow, exp_pi_mul_I]
    exact exp_mul_I_inj_of_abs_sub_lt_two_pi habs (by simpa using hexp_eq)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hβ_val : β = Real.pi / ((m + 1 : ℕ) : ℝ) := by
    rw [eq_div_iff hm1_pos.ne']
    linarith
  intro j
  have hj := hθ_linear j.1 j.2
  simpa [hβ_val, mul_div_assoc] using hj

private lemma chordSum_le_on_chordConfigSet :
    ∀ (n : ℕ) {p : (Fin n → ℝ) × (Fin n → ℂ)},
      p ∈ chordConfigSet n → chordSum p.1 p.2 ≤ circleChordConst n
  | 0, p, _ => by simp [chordSum_def]
  | 1, p, _ => by
    have h0 : chordSum p.1 p.2 = 0 := by
      rw [chordSum_def]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Subsingleton.elim i j, sub_self, norm_zero, mul_zero]
    simp [h0]
  | m + 2, p, hp => by
    set M := m + 1
    have hM : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le m)
    have ih : ∀ {q : (Fin M → ℝ) × (Fin M → ℂ)},
        q ∈ chordConfigSet M → chordSum q.1 q.2 ≤ circleChordConst M :=
      fun hq ↦ chordSum_le_on_chordConfigSet M hq
    let d_unif : Fin (M + 1) → ℝ := fun _ ↦ 1 / ((M + 1 : ℕ) : ℝ)
    let α_roots : Fin (M + 1) → ℂ :=
      fun i ↦ exp (2 * Real.pi * (i : ℝ) / ((M + 1 : ℕ) : ℝ) * I)
    have hα_mem : (d_unif, α_roots) ∈ chordConfigSet (M + 1) := by
      rw [mem_chordConfigSet_iff]
      refine ⟨fun _ ↦ by positivity, ?_, fun i ↦ ?_⟩
      · simp only [d_unif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        field_simp [hpos.ne']
      · dsimp [α_roots]
        exact mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * (i : ℝ) / ((M + 1 : ℕ) : ℝ))
    have hα_val : chordSum d_unif α_roots = circleChordConst (M + 1) := by
      rw [chordSum_def]
      have hconst : ∀ i j : Fin (M + 1),
          d_unif i * d_unif j * ‖α_roots i - α_roots j‖ =
            (1 / ((M + 1 : ℕ) : ℝ) ^ 2) * ‖α_roots i - α_roots j‖ := fun _ _ ↦ by
        change (1 / ((M + 1 : ℕ) : ℝ)) * (1 / ((M + 1 : ℕ) : ℝ)) * _ = _
        ring
      simp_rw [hconst, ← Finset.mul_sum]
      change (1 / ((M + 1 : ℕ) : ℝ) ^ 2) *
        (∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
          ‖exp (2 * Real.pi * (i : ℝ) / ((M + 1 : ℕ) : ℝ) * I) -
            exp (2 * Real.pi * (j : ℝ) / ((M + 1 : ℕ) : ℝ) * I)‖) =
        circleChordConst (M + 1)
      rw [sum_norm_sub_rootsOfUnity (M + 1)]
      have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      field_simp [hpos.ne']
    have hcont : ContinuousOn (fun q : (Fin (M + 1) → ℝ) × (Fin (M + 1) → ℂ) ↦
        chordSum q.1 q.2) (chordConfigSet (M + 1)) := by
      simp_rw [chordSum_def]; fun_prop
    obtain ⟨p₀, hp₀, hmax₀⟩ :=
      (isCompact_chordConfigSet (M + 1)).exists_isMaxOn ⟨(d_unif, α_roots), hα_mem⟩ hcont
    obtain ⟨d, ω, θ, hdω_mem, hdω_max, hdω_eq_p₀, hω_eq, hθ0, hmono, hθ_bounds⟩ :=
      exists_normalized_maximizer p₀ hp₀ hmax₀
    have hgt_prev : circleChordConst M < chordSum d ω := by
      have hge_curr : circleChordConst (M + 1) ≤ chordSum d ω := by
        rw [← hα_val, hdω_eq_p₀]
        exact hmax₀ hα_mem
      exact lt_of_lt_of_le (circleChordConst_lt_of_lt hM (Nat.lt_succ_self M)) hge_curr
    have hd_pos : ∀ k : Fin (M + 1), 0 < d k := by
      intro k
      rcases lt_or_eq_of_le ((mem_chordConfigSet_iff.mp hdω_mem).1 k) with hpos | hzero
      · exact hpos
      · obtain ⟨hdel_mem, hdel_val⟩ := chordSum_delete_zero hdω_mem hzero.symm
        have hle := ih hdel_mem
        linarith
    have hω_inj : Function.Injective ω := by
      intro k₁ k₂ heq
      by_contra hne
      obtain ⟨d', hd'_mem, hd'_zero, hd'_val⟩ := chordSum_merge_equal hdω_mem hne heq
      obtain ⟨hdel_mem, hdel_val⟩ := chordSum_delete_zero hd'_mem hd'_zero
      have hle := ih hdel_mem
      linarith
    have hstrict : StrictMono θ := by
      refine hmono.strictMono_of_injective fun i j hij ↦ hω_inj ?_
      rw [hω_eq i, hω_eq j, hij]
    have hord : ∀ a b : Fin (M + 1), a < b → 0 ≤ θ b - θ a ∧ θ b - θ a ≤ Real.pi := by
      intro a b hab
      exact ⟨(sub_pos.mpr (hstrict hab)).le, by linarith [(hθ_bounds a).1, (hθ_bounds b).2]⟩
    set lam : ℝ := 2 * ∑ j : Fin (M + 1), d j * ‖ω 0 - ω j‖
    have hsin_eq : ∀ i : Fin (M + 1),
        (∑ j : Fin (M + 1), skewSign i j * d j * Real.sin (θ i - θ j)) = lam / 4 := by
      intro i
      have hrow := chordSum_rowSum_eq_of_isMaxOn hdω_mem hdω_max hd_pos i 0
      have hrew : ∀ j : Fin (M + 1),
          d j * ‖ω i - ω j‖ = 2 * (skewSign i j * d j * Real.sin (θ i - θ j)) := by
        intro j
        rw [hω_eq i, hω_eq j, norm_exp_eq_two_skewSign_sin hord i j]
        ring
      simp_rw [hrew, ← Finset.mul_sum] at hrow
      dsimp [lam]
      linarith
    have hcos_eq : ∀ i : Fin (M + 1),
        (∑ j : Fin (M + 1), skewSign i j * d j * Real.cos (θ i - θ j)) = 0 :=
      chordSum_cos_eq_zero_of_isMaxOn hdω_mem hdω_max hd_pos hω_eq hstrict hθ_bounds
    obtain ⟨hd_unif, μ, heig⟩ :=
      chordSum_weights_uniform_and_skew_eq (mem_chordConfigSet_iff.mp hdω_mem).2.1
        hstrict hθ_bounds hsin_eq hcos_eq
    have hθ_exact := skew_eigenvector_angles_eq hM hθ0 hstrict hθ_bounds heig
    have hd_eq : d = d_unif := funext hd_unif
    have hω_eq_α : ω = α_roots := by
      ext j
      rw [hω_eq j, hθ_exact j]
      dsimp [α_roots]
      congr 1; push_cast; ring
    calc chordSum p.1 p.2 ≤ chordSum d ω := hdω_max hp
      _ = chordSum d_unif α_roots := by rw [hd_eq, hω_eq_α]
      _ = circleChordConst (M + 1) := hα_val

/-- For nonnegative weights $d_1, \dots, d_n \ge 0$ and points $\omega_1, \dots, \omega_n$ on the
complex unit circle,
$\sum_{i,j} d_i d_j |\omega_i - \omega_j| \le \gamma_n (\sum_i d_i)^2$, where
$\gamma_n = \mathrm{circleChordConst}(n)$. -/
theorem sum_mul_mul_norm_sub_le_circleChordConst {n : ℕ}
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (ω : Fin n → ℂ) (hω : ∀ i, ‖ω i‖ = 1) :
    (∑ i : Fin n, ∑ j : Fin n, d i * d j * ‖ω i - ω j‖) ≤
      circleChordConst n * (∑ i : Fin n, d i) ^ 2 := by
  set S : ℝ := ∑ i : Fin n, d i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hd i
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hd0 : ∀ i : Fin n, d i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hd j).mp hS0.symm i (Finset.mem_univ i)
    simp [hd0, ← hS0]
  · let d' : Fin n → ℝ := fun i ↦ d i / S
    have hmem : (d', ω) ∈ chordConfigSet n := by
      rw [mem_chordConfigSet_iff]
      refine ⟨fun i ↦ div_nonneg (hd i) hS_pos.le, ?_, hω⟩
      dsimp [d']
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      exact div_self hS_pos.ne'
    have hbound := chordSum_le_on_chordConfigSet n hmem
    have hscale :
        (∑ i : Fin n, ∑ j : Fin n, d i * d j * ‖ω i - ω j‖) = S ^ 2 * chordSum d' ω := by
      rw [chordSum_def]
      dsimp [d']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hS_pos.ne']
    rw [hscale, mul_comm (circleChordConst n) (S ^ 2)]
    exact mul_le_mul_of_nonneg_left hbound (sq_nonneg S)

/-- Equality holds in the weighted unit-circle chord inequality when $n \ge 1$, the weights are
equal, and $\{\omega_1, \dots, \omega_n\}$ is the set of $n$-th roots of unity, with constant
$\gamma_n = \mathrm{circleChordConst}(n)$. -/
theorem sum_mul_mul_norm_sub_eq_circleChordConst_of_rootsOfUnity {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → ℝ) (hd : ∀ i j, d i = d j)
    (ω : Fin n → ℂ) (hω_roots : Set.range ω = {z : ℂ | z ^ n = 1}) :
    (∑ i : Fin n, ∑ j : Fin n, d i * d j * ‖ω i - ω j‖) =
      circleChordConst n * (∑ i : Fin n, d i) ^ 2 := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let α : Fin n → ℂ := fun i ↦ exp (2 * Real.pi * (i : ℝ) / (n : ℝ) * I)
  have hα_root : ∀ i : Fin n, α i ^ n = 1 := by
    intro i
    dsimp [α]
    rw [← exp_nat_mul]
    have harg : (n : ℂ) * (2 * ↑Real.pi * (i : ℂ) / (n : ℂ) * I) =
        (i : ℕ) * (2 * ↑Real.pi * I) := by
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      field_simp [hn_ne]
    rw [harg, exp_nat_mul, exp_two_pi_mul_I, one_pow]
  have hα_inj : Function.Injective α := by
    intro i j hij
    dsimp [α] at hij
    have habs : |2 * Real.pi * (i : ℝ) / (n : ℝ) - 2 * Real.pi * (j : ℝ) / (n : ℝ)| <
        2 * Real.pi := by
      have hi_lt : (i : ℝ) < (n : ℝ) := by exact_mod_cast i.2
      have hj_lt : (j : ℝ) < (n : ℝ) := by exact_mod_cast j.2
      have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by positivity
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by positivity
      have hrew : 2 * Real.pi * (i : ℝ) / (n : ℝ) - 2 * Real.pi * (j : ℝ) / (n : ℝ) =
          2 * Real.pi * ((i : ℝ) - (j : ℝ)) / (n : ℝ) := by ring
      rw [hrew, abs_lt]
      constructor
      · rw [lt_div_iff₀ hn_pos]; nlinarith [Real.pi_pos]
      · rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    have hlin := exp_mul_I_inj_of_abs_sub_lt_two_pi habs (by simpa using hij)
    have hmul_eq : 2 * Real.pi * (i : ℝ) = 2 * Real.pi * (j : ℝ) :=
      (div_left_inj₀ hn_pos.ne').mp hlin
    have hij_r : (i : ℝ) = (j : ℝ) := mul_left_cancel₀ (by positivity) hmul_eq
    exact Fin.ext (Nat.cast_injective hij_r)
  have himg_sub : Finset.univ.image α ⊆ Finset.univ.image ω := by
    intro z hz
    rw [Finset.mem_image] at hz ⊢
    obtain ⟨i, _, rfl⟩ := hz
    have hmem : α i ∈ Set.range ω := by
      rw [hω_roots]; exact hα_root i
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, Finset.mem_univ j, hj⟩
  have hcard_α : (Finset.univ.image α).card = n := by
    rw [Finset.card_image_of_injective _ hα_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_ω_le : (Finset.univ.image ω).card ≤ n := by
    simpa using Finset.card_image_le (f := ω) (s := Finset.univ)
  have himg_eq : Finset.univ.image α = Finset.univ.image ω :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hω_inj : Function.Injective ω := by
    have hinjOn : Set.InjOn ω (Finset.univ : Finset (Fin n)) :=
      Finset.card_image_iff.mp (by rw [← himg_eq, hcard_α, Finset.card_univ, Fintype.card_fin])
    exact fun x y hxy ↦ hinjOn (Finset.mem_univ x) (Finset.mem_univ y) hxy
  have hsurj : ∀ j : Fin n, ∃ i : Fin n, α i = ω j := by
    intro j
    have hmem : ω j ∈ Finset.univ.image α := by
      rw [himg_eq]
      exact Finset.mem_image_of_mem ω (Finset.mem_univ j)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, hi⟩
  let f : Fin n → Fin n := fun j ↦ (hsurj j).choose
  have hf_eq : ∀ j : Fin n, α (f j) = ω j := fun j ↦ (hsurj j).choose_spec
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    hω_inj (by rw [← hf_eq j₁, ← hf_eq j₂, h])
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hω_comp : ∀ j : Fin n, ω j = α (σ j) := fun j ↦ (hf_eq j).symm
  have hd_eq : ∀ i : Fin n, d i = d i₀ := fun i ↦ hd i i₀
  simp_rw [hd_eq, hω_comp]
  have hfactor : ∀ i j : Fin n,
      d i₀ * d i₀ * ‖α (σ i) - α (σ j)‖ = d i₀ ^ 2 * ‖α (σ i) - α (σ j)‖ := fun _ _ ↦ by ring
  simp_rw [hfactor, ← Finset.mul_sum]
  have hperm_sum :
      (∑ i : Fin n, ∑ j : Fin n, ‖α (σ i) - α (σ j)‖) =
        ∑ i : Fin n, ∑ j : Fin n, ‖α i - α j‖ := by
    refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
    exact Fintype.sum_equiv σ _ _ fun j ↦ rfl
  rw [hperm_sum]
  change d i₀ ^ 2 *
    (∑ i : Fin n, ∑ j : Fin n,
      ‖exp (2 * Real.pi * (i : ℝ) / (n : ℝ) * I) -
        exp (2 * Real.pi * (j : ℝ) / (n : ℝ) * I)‖) =
    circleChordConst n * (∑ _ : Fin n, d i₀) ^ 2
  rw [sum_norm_sub_rootsOfUnity n]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Section 2: Vector outer-product inequality -/

/-- For every complex vector $x \in \mathbb{C}^n$,
$\sum_{i,j} ||x_i x_j| - x_i \bar{x}_j| \le \gamma_n (\sum_i |x_i|)^2$, where
$\gamma_n = \mathrm{circleChordConst}(n)$. -/
theorem sum_norm_mul_norm_sub_mul_conj_le_circleChordConst {n : ℕ} (x : Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, ‖((‖x i * x j‖ : ℝ) : ℂ) - x i * starRingEnd ℂ (x j)‖) ≤
      circleChordConst n * (∑ i : Fin n, ‖x i‖) ^ 2 := by
  let d : Fin n → ℝ := fun i ↦ ‖x i‖
  let ω : Fin n → ℂ := fun i ↦ exp ((x i).arg * I)
  have hd : ∀ i : Fin n, 0 ≤ d i := fun i ↦ norm_nonneg _
  have hω : ∀ i : Fin n, ‖ω i‖ = 1 := fun i ↦ norm_exp_ofReal_mul_I _
  have hx_polar : ∀ i : Fin n, x i = (d i : ℂ) * ω i := fun i ↦
    (norm_mul_exp_arg_mul_I (x i)).symm
  have hterm : ∀ i j : Fin n,
      ‖((‖x i * x j‖ : ℝ) : ℂ) - x i * starRingEnd ℂ (x j)‖ = d i * d j * ‖ω i - ω j‖ := by
    intro i j
    have hprod_norm : ‖x i * x j‖ = d i * d j := norm_mul (x i) (x j)
    rw [hprod_norm, hx_polar i, hx_polar j, map_mul, conj_ofReal]
    have hωj_conj : ω j * starRingEnd ℂ (ω j) = 1 := by
      rw [mul_conj', hω j]
      norm_num
    have hfac :
        ((d i * d j : ℝ) : ℂ) - ((d i : ℂ) * ω i) * ((d j : ℂ) * starRingEnd ℂ (ω j)) =
          ((d i * d j : ℝ) : ℂ) * ((ω j - ω i) * starRingEnd ℂ (ω j)) := by
      push_cast
      calc (d i : ℂ) * (d j : ℂ) - ((d i : ℂ) * ω i) * ((d j : ℂ) * starRingEnd ℂ (ω j))
          = (d i : ℂ) * (d j : ℂ) * (ω j * starRingEnd ℂ (ω j) - ω i * starRingEnd ℂ (ω j)) := by
              rw [hωj_conj]; ring
        _ = (d i : ℂ) * (d j : ℂ) * ((ω j - ω i) * starRingEnd ℂ (ω j)) := by ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hd i) (hd j)),
      norm_mul, norm_conj, hω j, mul_one, norm_sub_rev]
  simp_rw [hterm]
  exact sum_mul_mul_norm_sub_le_circleChordConst d hd ω hω

end Papers.arxiv_2309_14958
