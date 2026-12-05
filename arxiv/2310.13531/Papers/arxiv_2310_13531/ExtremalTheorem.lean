/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Savchuk, S. O. Chaichenko, A. L.
   Shidlich, "Extremal problems of weighted approximation on the real axis", arXiv:2310.13531,
   https://arxiv.org/abs/2310.13531. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13531.ExtremalApproximation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Polynomial Basis Expansion and Theorem 2.1 (`Teo-inf-An`)

This module completes the formalization of Section 2 (Eq. `(2.34)`–`(2.36)` and Theorem 2.1)
of V. V. Savchuk, S. O. Chaichenko, and A. L. Shidlich, *"Extremal problems of weighted
approximation on the real axis"* (`arXiv:2310.13531v1`):

* **Polynomial representation (`exists_takenakaMalmquist_coeff_of_degree_lt`, Eq. `(2.34)`)**:
  every polynomial $p \in \mathbb{C}[X]$ of degree strictly less than $n$ has the form
  $p(t) = \tau_n(t) \sum_{k < n} b_k \Phi_k(t)$ on $\mathbb{R}$.
* **Bessel / Pythagorean identity (`integral_norm_sq_rationalTarget_sub_sum`)**:
  $\int_{-\infty}^\infty |R_n(t,\lambda) - \sum_{k<n} b_k \Phi_k(t)|^2\,\mathrm{d}t =
   \int_{-\infty}^\infty |R_n(t,\lambda) - S_n(t; R_n)|^2\,\mathrm{d}t +
   \pi \sum_{k<n} |c_k(R_n) - b_k|^2$.
* **Theorem 2.1 (`Teo-inf-An`)**:
  - `weightedL2Functional_ge_exactInfimumValue`,
  - `weightedL2Functional_extremalPolynomial_eq`,
  - `sInf_weightedL2Functional_eq`,
  - `eq_extremalPolynomial_of_weightedL2Functional_eq` (uniqueness of $T_{n-1}$, Eq. `(2.36)`).
-/

open scoped Topology
open Complex Filter MeasureTheory Set Polynomial

@[expose] public section

namespace Papers.arxiv_2310_13531

section Theorem21

private lemma continuous_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | insert i s hi ih =>
    have h1 : (fun t ↦ ∏ j ∈ insert i s, f j t) = fun t ↦ f i t * ∏ j ∈ s, f j t := by
      ext t; exact Finset.prod_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i s hi ih =>
    have h1 : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert i s hi ih =>
    have h1 : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    have hsum_int : Integrable (fun t ↦ ∑ j ∈ s, f j t) :=
      integrable_sum_finset s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd := integral_add (hf i (Finset.mem_insert_self i s)) hsum_int
    rw [h1, hadd, Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma prod_le_prod_finset {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
      (le_trans (hf0 i (Finset.mem_insert_self i s)) (hfg i (Finset.mem_insert_self i s)))

/-- **Polynomial expansion in the Takenaka–Malmquist basis
(Eq. `(2.34)`)**:
for every `p : ℂ[X]` with `p.degree < (n : WithBot ℕ)`, there exist coefficients `b : ℕ → ℂ`
such that $p(t) = \tau_n(t) \sum_{k < n} b_k \Phi_k(t)$ for all $t \in \mathbb{R}$. -/
theorem exists_takenakaMalmquist_coeff_of_degree_lt {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (n : ℕ) {p : ℂ[X]} (hp : p.degree < (n : WithBot ℕ)) :
    ∃ b : ℕ → ℂ, ∀ t : ℝ,
      p.eval (t : ℂ) =
        tauPolyVal a n (t : ℂ) * ∑ k ∈ Finset.range n, b k * takenakaMalmquistReal a k (t : ℂ) := by
  induction n generalizing p with
  | zero =>
    cases h : p.degree with
    | bot =>
      have hp0 : p = 0 := Polynomial.degree_eq_bot.mp h
      subst hp0
      exact ⟨fun _ ↦ 0, fun _ ↦ by simp⟩
    | coe d =>
      rw [h] at hp
      exact absurd hp (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d)))
  | succ n ih =>
    have hbasis_ne : (basisPoly a (n + 1) n).eval (star (a n)) ≠ 0 := by
      simp only [basisPoly_def, Finset.Ico_self, Finset.prod_empty, mul_one, eval_mul, eval_C,
        eval_prod, eval_sub, eval_X]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (ha n)))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero ?_ ?_)
      · rw [blaschkeChi_def]
        split_ifs with h0
        · exact one_ne_zero
        · exact div_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)) h0
      · intro h0
        have him := congrArg Complex.im h0
        simp only [sub_im, Complex.star_def, Complex.conj_im, zero_im] at him
        linarith [ha n, ha j]
    let bn : ℂ := p.eval (star (a n)) / (basisPoly a (n + 1) n).eval (star (a n))
    let q : ℂ[X] := p - C bn * basisPoly a (n + 1) n
    have hq_deg : q.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt hp ?_)
      calc (C bn * basisPoly a (n + 1) n).degree
          ≤ (C bn).degree + (basisPoly a (n + 1) n).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (n : WithBot ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · simp only [basisPoly_def, Finset.Ico_self, Finset.prod_empty, mul_one]
              calc (C ((Real.sqrt (a n).im : ℝ) : ℂ) *
                      ∏ j ∈ Finset.range n, C (blaschkeChi a j) * (X - C (a j))).degree
                  ≤ (C ((Real.sqrt (a n).im : ℝ) : ℂ)).degree +
                      (∏ j ∈ Finset.range n, C (blaschkeChi a j) * (X - C (a j))).degree :=
                    Polynomial.degree_mul_le _ _
                _ ≤ 0 + ∑ _j ∈ Finset.range n, (1 : WithBot ℕ) := by
                    gcongr
                    · exact Polynomial.degree_C_le
                    · refine (Polynomial.degree_prod_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                      calc (C (blaschkeChi a j) * (X - C (a j))).degree
                          ≤ (C (blaschkeChi a j)).degree + (X - C (a j)).degree :=
                            Polynomial.degree_mul_le _ _
                        _ ≤ 0 + 1 := by
                            gcongr
                            · exact Polynomial.degree_C_le
                            · exact (Polynomial.degree_X_sub_C _).le
                _ = (n : WithBot ℕ) := by simp
        _ < ((n + 1 : ℕ) : WithBot ℕ) := by
            rw [zero_add]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
    have hq_root : q.IsRoot (star (a n)) := by
      simp only [Polynomial.IsRoot, q, bn, eval_sub, eval_mul, eval_C]
      rw [div_mul_cancel₀ _ hbasis_ne, sub_self]
    obtain ⟨r, hr_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
    have hr_deg : r.degree < (n : WithBot ℕ) := by
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hmon : (X - C (star (a n))).Monic := Polynomial.monic_X_sub_C _
        have hdeg_mul : ((X - C (star (a n))) * r).degree =
            (X - C (star (a n))).degree + r.degree :=
          Polynomial.degree_mul' (by
            rw [hmon.leadingCoeff, one_mul]
            exact Polynomial.leadingCoeff_ne_zero.mpr hr0)
        rw [hr_eq, hdeg_mul, Polynomial.degree_X_sub_C] at hq_deg
        cases h : r.degree with
        | bot => simp
        | coe d =>
          rw [h, ← WithBot.coe_one, ← WithBot.coe_add] at hq_deg
          have hlt : 1 + d < n + 1 := WithBot.coe_lt_coe.mp hq_deg
          exact WithBot.coe_lt_coe.mpr (Nat.lt_of_succ_lt_succ (by simpa [Nat.add_comm] using hlt))
    obtain ⟨b', hb'⟩ := ih hr_deg
    refine ⟨fun k ↦ if k = n then bn else b' k, fun t ↦ ?_⟩
    have hp_eval : p.eval (t : ℂ) =
        ((t : ℂ) - star (a n)) * r.eval (t : ℂ) + bn * (basisPoly a (n + 1) n).eval (t : ℂ) := by
      have h1 := congrArg (fun f : ℂ[X] ↦ f.eval (t : ℂ)) hr_eq
      simp only [q, eval_sub, eval_mul, eval_C, eval_X] at h1
      linear_combination h1
    rw [hp_eval, hb' t, Finset.sum_range_succ, mul_add]
    have hsum_eq :
        (∑ k ∈ Finset.range n,
          (if k = n then bn else b' k) * takenakaMalmquistReal a k (t : ℂ)) =
        ∑ k ∈ Finset.range n, b' k * takenakaMalmquistReal a k (t : ℂ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [(Finset.mem_range.mp hk).ne, ↓reduceIte]
    simp only [↓reduceIte]
    rw [hsum_eq, eval_basisPoly (Nat.lt_succ_self n) fun j _ ↦
      sub_ne_zero.mp (sub_star_ne_zero_of_im_nonneg (ha j) (by simp))]
    simp only [Nat.succ_eq_add_one, tauPolyVal_succ]
    set S := ∑ k ∈ Finset.range n, b' k * takenakaMalmquistReal a k (t : ℂ)
    ring

private lemma continuous_takenakaMalmquistReal_ofReal {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (k : ℕ) : Continuous (fun t : ℝ ↦ takenakaMalmquistReal a k (t : ℂ)) := by
  simp only [takenakaMalmquistReal_def]
  refine (continuous_const.div ?_ fun t ↦
    sub_star_ne_zero_of_im_nonneg (ha k) (by simp)).mul ?_
  · exact Complex.continuous_ofReal.sub continuous_const
  · exact continuous_prod_finset _ _ fun j _ ↦
      continuous_const.mul ((Complex.continuous_ofReal.sub continuous_const).div
        (Complex.continuous_ofReal.sub continuous_const) fun t ↦
          sub_star_ne_zero_of_im_nonneg (ha j) (by simp))

private lemma continuous_rationalTarget_ofReal {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Continuous (fun t : ℝ ↦ rationalTarget A B lam a n (t : ℂ)) := by
  have hden_ne : ∀ t : ℝ, ((t : ℂ) ^ 2 + (lam : ℂ) ^ 2) ^ 2 * tauPolyVal a n (t : ℂ) ≠ 0 := by
    intro t
    refine mul_ne_zero (pow_ne_zero 2 fun h0 ↦ ?_)
      (tauPolyVal_ne_zero_of_im_nonneg ha n (by simp))
    have hre := congrArg Complex.re h0
    simp only [add_re, sq, mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, zero_re] at hre
    nlinarith [sq_nonneg t, sq_pos_of_pos hlam]
  refine (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).div ?_ hden_ne
  refine (((Complex.continuous_ofReal.pow 2).add continuous_const).pow 2).mul ?_
  exact continuous_prod_finset _ _ fun j _ ↦ Complex.continuous_ofReal.sub continuous_const

private lemma norm_cauchy_bracket_le {lam R : ℝ} (hlam : 0 < lam) (hR : lam ≤ R)
    (A B w sig : ℂ) (hw : ‖w‖ = R) :
    ‖(I * A) / ((lam : ℂ) * w) - (A + I * (lam : ℂ) * B) / w ^ 2 +
        (A + I * (lam : ℂ) * B) / w * sig‖ ≤
      (‖A‖ + ‖B‖) * (2 / lam + 1 + (1 + lam) * ‖sig‖) / R := by
  have hR_pos : 0 < R := lt_of_lt_of_le hlam hR
  have hAB : ‖A + I * (lam : ℂ) * B‖ ≤ (‖A‖ + ‖B‖) * (1 + lam) := by
    have : ‖A + I * (lam : ℂ) * B‖ ≤ ‖A‖ + lam * ‖B‖ := by
      calc ‖A + I * (lam : ℂ) * B‖ ≤ ‖A‖ + ‖I * (lam : ℂ) * B‖ := norm_add_le _ _
        _ = ‖A‖ + lam * ‖B‖ := by
            simp [Complex.norm_real, Real.norm_of_nonneg hlam.le]
    nlinarith [norm_nonneg A, norm_nonneg B, hlam]
  have hAB_div_lam : ‖A + I * (lam : ℂ) * B‖ / lam ≤ (‖A‖ + ‖B‖) * (1 / lam + 1) := by
    rw [div_le_iff₀ hlam]
    have hK : (1 / lam + 1) * lam = 1 + lam := by
      rw [add_mul, one_div_mul_cancel hlam.ne', one_mul]
    calc ‖A + I * (lam : ℂ) * B‖ ≤ (‖A‖ + ‖B‖) * (1 + lam) := hAB
      _ = (‖A‖ + ‖B‖) * ((1 / lam + 1) * lam) := by rw [hK]
      _ = (‖A‖ + ‖B‖) * (1 / lam + 1) * lam := by ring
  have ht1 : ‖(I * A) / ((lam : ℂ) * w)‖ ≤ ‖A‖ / lam / R := by
    rw [norm_div, norm_mul, norm_I, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hlam.le, hw, div_div, mul_comm lam]
  have ht2 : ‖(A + I * (lam : ℂ) * B) / w ^ 2‖ ≤ (‖A‖ + ‖B‖) * (1 / lam + 1) / R := by
    rw [norm_div, norm_pow, hw, sq, ← div_div]
    have h1 : ‖A + I * (lam : ℂ) * B‖ / R ≤ (‖A‖ + ‖B‖) * (1 / lam + 1) :=
      (div_le_div_of_nonneg_left (norm_nonneg _) hlam hR).trans hAB_div_lam
    exact div_le_div_of_nonneg_right h1 hR_pos.le
  have ht3 : ‖(A + I * (lam : ℂ) * B) / w * sig‖ ≤
      (‖A‖ + ‖B‖) * ((1 + lam) * ‖sig‖) / R := by
    rw [norm_mul, norm_div, hw, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hR_pos.le
    calc ‖A + I * (lam : ℂ) * B‖ * ‖sig‖
        ≤ ((‖A‖ + ‖B‖) * (1 + lam)) * ‖sig‖ := by gcongr
      _ = (‖A‖ + ‖B‖) * ((1 + lam) * ‖sig‖) := by ring
  calc _ ≤ ‖(I * A) / ((lam : ℂ) * w)‖ + ‖(A + I * (lam : ℂ) * B) / w ^ 2‖ +
          ‖(A + I * (lam : ℂ) * B) / w * sig‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ ‖A‖ / lam / R + (‖A‖ + ‖B‖) * (1 / lam + 1) / R +
          (‖A‖ + ‖B‖) * ((1 + lam) * ‖sig‖) / R := by gcongr
    _ ≤ (‖A‖ + ‖B‖) * (2 / lam + 1 + (1 + lam) * ‖sig‖) / R := by
        rw [← add_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ hR_pos.le
        have hA_le : ‖A‖ / lam ≤ (‖A‖ + ‖B‖) * (1 / lam) := by
          rw [div_eq_mul_inv, one_div]
          nlinarith [norm_nonneg B, inv_pos.mpr hlam]
        have hring : (‖A‖ + ‖B‖) * (1 / lam) + (‖A‖ + ‖B‖) * (1 / lam + 1) +
            (‖A‖ + ‖B‖) * ((1 + lam) * ‖sig‖) =
            (‖A‖ + ‖B‖) * (2 / lam + 1 + (1 + lam) * ‖sig‖) := by ring
        linarith

/-- **Bessel / Pythagorean identity on $\mathbb{R}$ for $R_n(t, \lambda)$**: for any coefficients
`b : ℕ → ℂ`,
$$\int_{-\infty}^{\infty} \left|R_n(t, \lambda) - \sum_{k < n} b_k \Phi_k(t)\right|^2 \mathrm{d}t
  = \int_{-\infty}^{\infty} |R_n(t, \lambda) - S_n(t; R_n)|^2\,\mathrm{d}t
    + \pi \sum_{k < n} |c_k(R_n) - b_k|^2.$$ -/
private theorem integral_norm_sq_rationalTarget_sub_sum {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (b : ℕ → ℂ) :
    (∫ t : ℝ, ‖rationalTarget A B lam a n (t : ℂ) -
        ∑ k ∈ Finset.range n, b k * takenakaMalmquistReal a k (t : ℂ)‖ ^ 2) =
      (∫ t : ℝ, ‖rationalTarget A B lam a n (t : ℂ) -
          takenakaMalmquistPartialSum a
            (fun s : ℝ ↦ rationalTarget A B lam a n (s : ℂ)) n (t : ℂ)‖ ^ 2) +
        Real.pi * ∑ k ∈ Finset.range n,
          ‖takenakaMalmquistFourierCoeff a
              (fun s : ℝ ↦ rationalTarget A B lam a n (s : ℂ)) k - b k‖ ^ 2 := by
  let f : ℝ → ℂ := fun t ↦ rationalTarget A B lam a n (t : ℂ)
  let Sn : ℝ → ℂ := fun t ↦ takenakaMalmquistPartialSum a f n (t : ℂ)
  let d : ℕ → ℂ := fun k ↦ takenakaMalmquistFourierCoeff a f k - b k
  let D : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.range n, d k * takenakaMalmquistReal a k (t : ℂ)
  have hf_c : Continuous f := continuous_rationalTarget_ofReal ha A B hlam n
  have hSn_c : Continuous Sn := by
    simp only [Sn, takenakaMalmquistPartialSum_def]
    exact continuous_sum_finset _ _ fun k _ ↦
      continuous_const.mul (continuous_takenakaMalmquistReal_ofReal ha k)
  have hD_c : Continuous D :=
    continuous_sum_finset _ _ fun k _ ↦
      continuous_const.mul (continuous_takenakaMalmquistReal_ofReal ha k)
  have hsplit : ∀ t : ℝ,
      f t - ∑ k ∈ Finset.range n, b k * takenakaMalmquistReal a k (t : ℂ) = (f t - Sn t) + D t :=
    fun t ↦ by
      simp only [Sn, D, d, takenakaMalmquistPartialSum_def, sub_mul, Finset.sum_sub_distrib]
      ring
  have hcross_k : ∀ k < n,
      (∫ t : ℝ, (f t - Sn t) * star (takenakaMalmquistReal a k (t : ℂ))) = 0 := by
    intro k hk
    have h_f_int : Integrable (fun t : ℝ ↦ f t * star (takenakaMalmquistReal a k (t : ℂ))) := by
      have hcont : Continuous (fun t : ℝ ↦ f t * star (takenakaMalmquistReal a k (t : ℂ))) :=
        hf_c.mul (continuous_star.comp (continuous_takenakaMalmquistReal_ofReal ha k))
      let tauB : ℝ := ∏ j ∈ Finset.range n, (a j).im
      have htauB_pos : 0 < tauB := Finset.prod_pos fun j _ ↦ ha j
      let K : ℝ := 1 / lam ^ 2 + 1
      let M : ℝ := 2 * (‖A‖ + ‖B‖) * K ^ 2 / tauB * (Real.sqrt (a k).im / (a k).im)
      refine (Integrable.const_mul integrable_inv_one_add_sq M).mono'
        hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
      have hK_pos : 0 < K := by positivity
      have h1t_pos : 0 < 1 + t ^ 2 := by positivity
      have hsq_lb : 1 + t ^ 2 ≤ K * ‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖ := by
        have hre : ((t : ℂ) ^ 2 + (lam : ℂ) ^ 2).re = t ^ 2 + lam ^ 2 := by simp [sq]
        have hle : t ^ 2 + lam ^ 2 ≤ ‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖ := by
          rw [← hre]; exact Complex.re_le_norm _
        have h1 : 1 ≤ (1 / lam ^ 2) * (t ^ 2 + lam ^ 2) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hlam)]; nlinarith [sq_nonneg t]
        nlinarith [sq_nonneg t]
      have hnorm_sq_pos : 0 < ‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖ := by nlinarith
      have htau_lb : tauB ≤ ‖tauPolyVal a n (t : ℂ)‖ := by
        rw [tauPolyVal_def, norm_prod]
        refine prod_le_prod_finset _ _ _ (fun j _ ↦ (ha j).le) fun j _ ↦ ?_
        have him : (a j).im ≤ ((t : ℂ) - star (a j)).im := by simp
        exact him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      have hnum_R : ‖A + B * (t : ℂ)‖ ≤ 2 * (‖A‖ + ‖B‖) * (1 + t ^ 2) := by
        have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t]
        calc ‖A + B * (t : ℂ)‖ ≤ ‖A‖ + ‖B * (t : ℂ)‖ := norm_add_le _ _
          _ = ‖A‖ + ‖B‖ * |t| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 2 * (‖A‖ + ‖B‖) * (1 + t ^ 2) := by
              nlinarith [norm_nonneg A, norm_nonneg B, abs_nonneg t]
      have hR_bound : ‖f t‖ ≤ (2 * (‖A‖ + ‖B‖) * K ^ 2 / tauB) * (1 + t ^ 2)⁻¹ := by
        simp only [f, rationalTarget_def, norm_div, norm_mul, norm_pow]
        rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hnorm_sq_pos) (lt_of_lt_of_le htauB_pos htau_lb))]
        have hden_lb : (1 + t ^ 2) ^ 2 * tauB ≤
            K ^ 2 * (‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖ ^ 2 * ‖tauPolyVal a n (t : ℂ)‖) := by
          calc (1 + t ^ 2) ^ 2 * tauB
              ≤ (K * ‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖) ^ 2 * ‖tauPolyVal a n (t : ℂ)‖ := by gcongr
            _ = K ^ 2 * (‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖ ^ 2 * ‖tauPolyVal a n (t : ℂ)‖) := by ring
        calc ‖A + B * (t : ℂ)‖
            ≤ 2 * (‖A‖ + ‖B‖) * (1 + t ^ 2) := hnum_R
          _ = (2 * (‖A‖ + ‖B‖) / tauB) * ((1 + t ^ 2) ^ 2 * tauB) * (1 + t ^ 2)⁻¹ := by
              field_simp [htauB_pos.ne', h1t_pos.ne']
          _ ≤ (2 * (‖A‖ + ‖B‖) / tauB) *
                (K ^ 2 * (‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖ ^ 2 * ‖tauPolyVal a n (t : ℂ)‖)) *
                (1 + t ^ 2)⁻¹ := by gcongr
          _ = (2 * (‖A‖ + ‖B‖) * K ^ 2 / tauB) * (1 + t ^ 2)⁻¹ *
                (‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖ ^ 2 * ‖tauPolyVal a n (t : ℂ)‖) := by ring
      have hphi_bound : ‖star (takenakaMalmquistReal a k (t : ℂ))‖ ≤
          Real.sqrt (a k).im / (a k).im := by
        rw [norm_star, takenakaMalmquistReal_def, norm_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_blaschkeProd_ofReal ha, mul_one]
        have him : (a k).im ≤ ‖(t : ℂ) - star (a k)‖ := by
          have h1 : (a k).im ≤ ((t : ℂ) - star (a k)).im := by simp
          exact h1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (ha k) him
      rw [norm_mul]
      calc ‖f t‖ * ‖star (takenakaMalmquistReal a k (t : ℂ))‖
          ≤ ((2 * (‖A‖ + ‖B‖) * K ^ 2 / tauB) * (1 + t ^ 2)⁻¹) *
              (Real.sqrt (a k).im / (a k).im) := by gcongr
        _ = M * (1 + t ^ 2)⁻¹ := by simp only [M]; ring
    have h_Sn_int : Integrable (fun t : ℝ ↦ Sn t * star (takenakaMalmquistReal a k (t : ℂ))) := by
      have : (fun t : ℝ ↦ Sn t * star (takenakaMalmquistReal a k (t : ℂ))) =
          fun t : ℝ ↦ ∑ j ∈ Finset.range n,
            takenakaMalmquistFourierCoeff a f j *
              (takenakaMalmquistReal a j (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ))) := by
        ext t; simp only [Sn, takenakaMalmquistPartialSum_def, Finset.sum_mul, mul_assoc]
      rw [this]
      exact integrable_sum_finset _ _ fun j _ ↦
        (integrable_takenakaMalmquistReal_mul_star ha j k).const_mul _
    have h_sub_eq : (fun t : ℝ ↦ (f t - Sn t) * star (takenakaMalmquistReal a k (t : ℂ))) =
        fun t : ℝ ↦ f t * star (takenakaMalmquistReal a k (t : ℂ)) -
          Sn t * star (takenakaMalmquistReal a k (t : ℂ)) := by
      ext t; exact sub_mul _ _ _
    rw [h_sub_eq, integral_sub h_f_int h_Sn_int]
    have hSn_eval : (∫ t : ℝ, Sn t * star (takenakaMalmquistReal a k (t : ℂ))) =
        ∫ t : ℝ, f t * star (takenakaMalmquistReal a k (t : ℂ)) := by
      have : (fun t : ℝ ↦ Sn t * star (takenakaMalmquistReal a k (t : ℂ))) =
          fun t : ℝ ↦ ∑ j ∈ Finset.range n,
            takenakaMalmquistFourierCoeff a f j *
              (takenakaMalmquistReal a j (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ))) := by
        ext t; simp only [Sn, takenakaMalmquistPartialSum_def, Finset.sum_mul, mul_assoc]
      rw [this, integral_sum_finset _ _ fun j _ ↦
        (integrable_takenakaMalmquistReal_mul_star ha j k).const_mul _]
      simp_rw [integral_const_mul]
      have horth : ∀ j ∈ Finset.range n,
          takenakaMalmquistFourierCoeff a f j *
              ∫ t : ℝ, takenakaMalmquistReal a j (t : ℂ) *
                star (takenakaMalmquistReal a k (t : ℂ)) =
            if j = k then ∫ t : ℝ, f t * star (takenakaMalmquistReal a k (t : ℂ)) else 0 := by
        intro j _
        have ho := takenakaMalmquistReal_orthonormal ha j k
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        split_ifs with hjk
        · subst hjk
          simp only [↓reduceIte] at ho
          have hmul := congrArg (fun z : ℂ ↦ (Real.pi : ℂ) * z) ho
          rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul, mul_one] at hmul
          rw [hmul, takenakaMalmquistFourierCoeff_def, mul_comm _ (Real.pi : ℂ), ← mul_assoc,
            mul_inv_cancel₀ hpi, one_mul]
        · simp only [hjk, ↓reduceIte] at ho
          have hmul := congrArg (fun z : ℂ ↦ (Real.pi : ℂ) * z) ho
          rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul, mul_zero] at hmul
          rw [hmul, mul_zero]
      rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq' (Finset.range n) k]
      simp only [Finset.mem_range.mpr hk, ↓reduceIte]
    rw [hSn_eval, sub_self]
  have hD_normSq : (∫ t : ℝ, ‖D t‖ ^ 2) =
      Real.pi * ∑ k ∈ Finset.range n, ‖d k‖ ^ 2 := by
    have hD_sq : ∀ t : ℝ, ((‖D t‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          (d j * star (d k)) *
            (takenakaMalmquistReal a j (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ))) :=
      fun t ↦ by
        rw [← Complex.normSq_eq_norm_sq]
        simp only [Complex.star_def]
        rw [← Complex.mul_conj]
        simp only [D, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    have hC : ((∫ t : ℝ, ‖D t‖ ^ 2 : ℝ) : ℂ) =
        ((Real.pi * ∑ k ∈ Finset.range n, ‖d k‖ ^ 2 : ℝ) : ℂ) := by
      have h_int_ofReal : ((∫ t : ℝ, ‖D t‖ ^ 2 : ℝ) : ℂ) =
          ∫ t : ℝ, ((‖D t‖ ^ 2 : ℝ) : ℂ) := integral_ofReal.symm
      rw [h_int_ofReal]
      simp_rw [hD_sq]
      rw [integral_sum_finset _ _ fun j _ ↦ integrable_sum_finset _ _ fun k _ ↦
        (integrable_takenakaMalmquistReal_mul_star ha j k).const_mul _]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hterm : ∀ j ∈ Finset.range n,
          (∫ t : ℝ, ∑ k ∈ Finset.range n,
            (d j * star (d k)) *
              (takenakaMalmquistReal a j (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ)))) =
          (Real.pi : ℂ) * ((‖d j‖ ^ 2 : ℝ) : ℂ) := by
        intro j hj
        rw [integral_sum_finset _ _ fun k _ ↦
          (integrable_takenakaMalmquistReal_mul_star ha j k).const_mul _]
        simp_rw [integral_const_mul]
        have horth : ∀ k ∈ Finset.range n,
            (d j * star (d k)) *
                ∫ t : ℝ, takenakaMalmquistReal a j (t : ℂ) *
                  star (takenakaMalmquistReal a k (t : ℂ)) =
              if k = j then (Real.pi : ℂ) * ((‖d j‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro k _
          have ho := takenakaMalmquistReal_orthonormal ha j k
          split_ifs with hkj
          · subst hkj
            simp only [↓reduceIte] at ho
            have hmul := congrArg (fun z : ℂ ↦ (Real.pi : ℂ) * z) ho
            rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul, mul_one] at hmul
            rw [hmul]
            simp only [Complex.star_def]
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, mul_comm]
          · simp only [Ne.symm hkj, ↓reduceIte] at ho
            have hmul := congrArg (fun z : ℂ ↦ (Real.pi : ℂ) * z) ho
            rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul, mul_zero] at hmul
            rw [hmul, mul_zero]
        rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq' (Finset.range n) j]
        simp only [hj, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      push_cast
      rfl
    exact Complex.ofReal_injective hC
  have hfSn_int : Integrable (fun t : ℝ ↦ ‖f t - Sn t‖ ^ 2) := by
    let C0 : ℝ := 2 * (‖A‖ + ‖B‖) / (4 * lam ^ 2 * ∏ j ∈ Finset.range n, (a j).im) *
      (2 / lam + 1 + (1 + lam) * ‖sigmaSum a n lam‖)
    refine (Integrable.const_mul integrable_inv_one_add_sq (C0 ^ 2 * (1 / lam ^ 2 + 1))).mono'
      ((hf_c.sub hSn_c).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1t : 0 < 1 + t ^ 2 := by positivity
    have hden_ge : 1 + t ^ 2 ≤ (1 / lam ^ 2 + 1) * (t ^ 2 + lam ^ 2) := by
      have : 1 ≤ (1 / lam ^ 2) * (t ^ 2 + lam ^ 2) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hlam)]; nlinarith [sq_nonneg t]
      nlinarith [sq_nonneg t]
    have htau_ge : (∏ j ∈ Finset.range n, (a j).im) ≤ ‖tauPolyVal a n (I * (lam : ℂ))‖ := by
      rw [tauPolyVal_def, norm_prod]
      refine prod_le_prod_finset _ _ _ (fun j _ ↦ (ha j).le) fun j _ ↦ ?_
      have him : (a j).im ≤ (I * (lam : ℂ) - star (a j)).im := by simp; linarith
      exact him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hnu_ge : (∏ j ∈ Finset.range n, (a j).im) ≤ ‖nuPolyVal a n (-(I * (lam : ℂ)))‖ := by
      rw [← star_tauPolyVal_I_mul, norm_star]; exact htau_ge
    have htauB_pos : 0 < ∏ j ∈ Finset.range n, (a j).im := Finset.prod_pos fun j _ ↦ ha j
    have hblaschke_1 : ‖nuPolyVal a n (t : ℂ) / tauPolyVal a n (t : ℂ)‖ = 1 := by
      rw [norm_div, ← star_tauPolyVal_ofReal, norm_star,
        div_self (norm_ne_zero_iff.mpr (tauPolyVal_ne_zero_of_im_nonneg ha n (by simp)))]
    have hnorm_sub : ‖I * (lam : ℂ) - (t : ℂ)‖ = Real.sqrt (t ^ 2 + lam ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
      simp [Complex.normSq_apply, sq]
    have hnorm_add : ‖I * (lam : ℂ) + (t : ℂ)‖ = Real.sqrt (t ^ 2 + lam ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
      simp [Complex.normSq_apply, sq]
    have hlam_le_sqrt : lam ≤ Real.sqrt (t ^ 2 + lam ^ 2) := by
      rw [← Real.sqrt_sq hlam.le]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t, Real.sq_sqrt (sq_nonneg lam)])
    have hrem_t := rationalTarget_sub_partialSum_ofReal ha A B hlam n t
    change f t - Sn t = _ at hrem_t
    have hnorm_est : ‖f t - Sn t‖ ≤ C0 / Real.sqrt (t ^ 2 + lam ^ 2) := by
      have h1 : ‖(1 / (4 * (lam : ℂ) ^ 2 * tauPolyVal a n (I * (lam : ℂ))))‖ ≤
          1 / (4 * lam ^ 2 * ∏ j ∈ Finset.range n, (a j).im) := by
        rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hlam.le]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
      have h2 : ‖(1 / (4 * (lam : ℂ) ^ 2 * nuPolyVal a n (-(I * (lam : ℂ)))))‖ ≤
          1 / (4 * lam ^ 2 * ∏ j ∈ Finset.range n, (a j).im) := by
        rw [← star_tauPolyVal_I_mul, norm_div, norm_one, norm_mul, norm_mul,
          Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlam.le,
          norm_star]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
      have hbr1 : ‖(I * A) / ((lam : ℂ) * (I * (lam : ℂ) - (t : ℂ))) -
            (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - (t : ℂ)) ^ 2 +
            (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - (t : ℂ)) * sigmaSum a n lam‖ ≤
          (‖A‖ + ‖B‖) * (2 / lam + 1 + (1 + lam) * ‖sigmaSum a n lam‖) /
            Real.sqrt (t ^ 2 + lam ^ 2) :=
        norm_cauchy_bracket_le hlam hlam_le_sqrt A B _ _ hnorm_sub
      have hbr2 : ‖(I * A) / ((lam : ℂ) * (I * (lam : ℂ) + (t : ℂ))) -
            (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + (t : ℂ)) ^ 2 -
            (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + (t : ℂ)) * star (sigmaSum a n lam)‖ ≤
          (‖A‖ + ‖B‖) * (2 / lam + 1 + (1 + lam) * ‖sigmaSum a n lam‖) /
            Real.sqrt (t ^ 2 + lam ^ 2) := by
        have hrew : (I * A) / ((lam : ℂ) * (I * (lam : ℂ) + (t : ℂ))) -
              (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + (t : ℂ)) ^ 2 -
              (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + (t : ℂ)) * star (sigmaSum a n lam) =
            (I * A) / ((lam : ℂ) * (I * (lam : ℂ) + (t : ℂ))) -
              (A + I * (lam : ℂ) * (-B)) / (I * (lam : ℂ) + (t : ℂ)) ^ 2 +
              (A + I * (lam : ℂ) * (-B)) / (I * (lam : ℂ) + (t : ℂ)) *
                (-star (sigmaSum a n lam)) := by ring
        rw [hrew]
        simpa only [norm_neg, norm_star] using
          norm_cauchy_bracket_le hlam hlam_le_sqrt A (-B) _ (-star (sigmaSum a n lam)) hnorm_add
      calc ‖f t - Sn t‖
          ≤ ‖(1 / (4 * (lam : ℂ) ^ 2 * tauPolyVal a n (I * (lam : ℂ))))‖ *
              ‖(I * A) / ((lam : ℂ) * (I * (lam : ℂ) - (t : ℂ))) -
                (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - (t : ℂ)) ^ 2 +
                (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - (t : ℂ)) * sigmaSum a n lam‖ +
            ‖(1 / (4 * (lam : ℂ) ^ 2 * nuPolyVal a n (-(I * (lam : ℂ)))))‖ *
              ‖nuPolyVal a n (t : ℂ) / tauPolyVal a n (t : ℂ)‖ *
              ‖(I * A) / ((lam : ℂ) * (I * (lam : ℂ) + (t : ℂ))) -
                (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + (t : ℂ)) ^ 2 -
                (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + (t : ℂ)) *
                  star (sigmaSum a n lam)‖ := by
            rw [hrem_t]
            exact (norm_add_le _ _).trans (by simp only [norm_mul]; exact le_rfl)
        _ ≤ (1 / (4 * lam ^ 2 * ∏ j ∈ Finset.range n, (a j).im)) *
              ((‖A‖ + ‖B‖) * (2 / lam + 1 + (1 + lam) * ‖sigmaSum a n lam‖) /
                Real.sqrt (t ^ 2 + lam ^ 2)) +
            (1 / (4 * lam ^ 2 * ∏ j ∈ Finset.range n, (a j).im)) * 1 *
              ((‖A‖ + ‖B‖) * (2 / lam + 1 + (1 + lam) * ‖sigmaSum a n lam‖) /
                Real.sqrt (t ^ 2 + lam ^ 2)) := by
            rw [hblaschke_1]; gcongr
        _ = C0 / Real.sqrt (t ^ 2 + lam ^ 2) := by simp only [C0]; ring
    calc ‖f t - Sn t‖ ^ 2
        ≤ (C0 / Real.sqrt (t ^ 2 + lam ^ 2)) ^ 2 := by gcongr
      _ = C0 ^ 2 / (t ^ 2 + lam ^ 2) := by rw [div_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (C0 ^ 2 * (1 / lam ^ 2 + 1)) * (1 + t ^ 2)⁻¹ := by
          rw [div_le_iff₀ (by positivity), mul_assoc (C0 ^ 2 * (1 / lam ^ 2 + 1)),
            inv_mul_eq_div, ← mul_div_assoc, le_div_iff₀ h1t]
          nlinarith [sq_nonneg C0, hden_ge]
  have hD_int : Integrable (fun t : ℝ ↦ ‖D t‖ ^ 2) := by
    let K : ℕ → ℝ := fun k ↦ 1 / (a k).im + 2 + 2 * |(a k).re| / (a k).im
    let C1 : ℝ := ∑ k ∈ Finset.range n, ‖d k‖ * Real.sqrt (a k).im * K k
    refine (Integrable.const_mul integrable_inv_one_add_sq (C1 ^ 2)).mono'
      (hD_c.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1t : 0 < 1 + t ^ 2 := by positivity
    have hD_le : ‖D t‖ ≤ C1 / Real.sqrt (1 + t ^ 2) := by
      calc ‖D t‖ ≤ ∑ k ∈ Finset.range n, ‖d k * takenakaMalmquistReal a k (t : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range n,
              (‖d k‖ * Real.sqrt (a k).im * K k) / Real.sqrt (1 + t ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk := ha k
            rw [norm_mul, takenakaMalmquistReal_def, norm_mul, norm_div, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_blaschkeProd_ofReal ha, mul_one]
            have hnorm_eq : ‖(t : ℂ) - star (a k)‖ =
                Real.sqrt ((t - (a k).re) ^ 2 + (a k).im ^ 2) := by
              rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
              simp [Complex.normSq_apply, sq]
            rw [hnorm_eq, mul_div_assoc', div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_pos.mpr h1t)]
            have hsqrt_le : Real.sqrt (1 + t ^ 2) ≤
                K k * Real.sqrt ((t - (a k).re) ^ 2 + (a k).im ^ 2) := by
              have hsq_le : 1 + t ^ 2 ≤ K k ^ 2 * ((t - (a k).re) ^ 2 + (a k).im ^ 2) := by
                set u : ℝ := t - (a k).re
                set r : ℝ := (a k).re
                set y : ℝ := (a k).im
                have ht_ur : t = u + r := by simp [u, r]
                have h1 : 1 ≤ (1 / y) ^ 2 * (u ^ 2 + y ^ 2) := by
                  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (sq_pos_of_pos hk)]
                  nlinarith [sq_nonneg u]
                have h2 : 2 * u ^ 2 ≤ 4 * (u ^ 2 + y ^ 2) := by nlinarith [sq_nonneg y]
                have h3 : 2 * r ^ 2 ≤ (2 * |r| / y) ^ 2 * (u ^ 2 + y ^ 2) := by
                  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hk)]
                  have habs : |r| ^ 2 = r ^ 2 := sq_abs r
                  nlinarith [sq_nonneg u, sq_nonneg r, sq_pos_of_pos hk, habs]
                have hK_sq : (1 / y) ^ 2 + 4 + (2 * |r| / y) ^ 2 ≤ K k ^ 2 := by
                  have ha1 : 0 ≤ 1 / y := by positivity
                  have ha2 : 0 ≤ 2 * |r| / y := by positivity
                  change (1 / y) ^ 2 + 4 + (2 * |r| / y) ^ 2 ≤ (1 / y + 2 + 2 * |r| / y) ^ 2
                  nlinarith
                have hsum_pos : 0 < u ^ 2 + y ^ 2 := by positivity
                calc 1 + t ^ 2 = 1 + (u + r) ^ 2 := by rw [ht_ur]
                  _ ≤ 1 + 2 * u ^ 2 + 2 * r ^ 2 := by nlinarith [sq_nonneg (u - r)]
                  _ ≤ ((1 / y) ^ 2 + 4 + (2 * |r| / y) ^ 2) * (u ^ 2 + y ^ 2) := by linarith
                  _ ≤ K k ^ 2 * (u ^ 2 + y ^ 2) :=
                      mul_le_mul_of_nonneg_right hK_sq hsum_pos.le
              have hK_nonneg : 0 ≤ K k := by dsimp only [K]; positivity
              calc Real.sqrt (1 + t ^ 2)
                  ≤ Real.sqrt (K k ^ 2 * ((t - (a k).re) ^ 2 + (a k).im ^ 2)) :=
                    Real.sqrt_le_sqrt hsq_le
                _ = K k * Real.sqrt ((t - (a k).re) ^ 2 + (a k).im ^ 2) := by
                    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK_nonneg]
            calc ‖d k‖ * Real.sqrt (a k).im * Real.sqrt (1 + t ^ 2)
                ≤ ‖d k‖ * Real.sqrt (a k).im *
                    (K k * Real.sqrt ((t - (a k).re) ^ 2 + (a k).im ^ 2)) := by gcongr
              _ = ‖d k‖ * Real.sqrt (a k).im * K k *
                    Real.sqrt ((t - (a k).re) ^ 2 + (a k).im ^ 2) := by ring
        _ = C1 / Real.sqrt (1 + t ^ 2) := by rw [← Finset.sum_div]
    calc ‖D t‖ ^ 2 ≤ (C1 / Real.sqrt (1 + t ^ 2)) ^ 2 := by gcongr
      _ = C1 ^ 2 * (1 + t ^ 2)⁻¹ := by
          rw [div_pow, Real.sq_sqrt h1t.le, div_eq_mul_inv]
  have hcross_int_C : Integrable (fun t : ℝ ↦ (f t - Sn t) * star (D t)) := by
    refine (hfSn_int.add hD_int).mono'
      ((hf_c.sub hSn_c).mul (continuous_star.comp hD_c)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    simp only [Pi.add_apply]
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖f t - Sn t‖ - ‖D t‖), norm_nonneg (f t - Sn t), norm_nonneg (D t)]
  have hcross_zero : (∫ t : ℝ, 2 * ((f t - Sn t) * star (D t)).re) = 0 := by
    rw [integral_const_mul]
    have hre : (∫ t : ℝ, ((f t - Sn t) * star (D t)).re) =
        ((∫ t : ℝ, (f t - Sn t) * star (D t))).re := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hcross_int_C
    have hC0 : (∫ t : ℝ, (f t - Sn t) * star (D t)) = 0 := by
      have hexp : (fun t : ℝ ↦ (f t - Sn t) * star (D t)) =
          fun t : ℝ ↦ ∑ k ∈ Finset.range n,
            star (d k) * ((f t - Sn t) * star (takenakaMalmquistReal a k (t : ℂ))) := by
        ext t
        simp only [D, star_sum, star_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have h_term_int : ∀ k ∈ Finset.range n,
          Integrable (fun t : ℝ ↦
            star (d k) * ((f t - Sn t) * star (takenakaMalmquistReal a k (t : ℂ)))) := by
        intro k _
        have hphik_sq : Integrable (fun t : ℝ ↦ ‖takenakaMalmquistReal a k (t : ℂ)‖ ^ 2) :=
          ((integrable_takenakaMalmquistReal_mul_star ha k k).re).congr
            (ae_of_all _ fun t ↦ by
              simp only [RCLike.re_to_complex, Complex.star_def, Complex.mul_conj,
                Complex.ofReal_re, Complex.normSq_eq_norm_sq])
        refine ((hfSn_int.add hphik_sq).mono'
          (((hf_c.sub hSn_c).mul
            (continuous_star.comp
              (continuous_takenakaMalmquistReal_ofReal ha k))).aestronglyMeasurable)
          (ae_of_all _ fun t ↦ ?_)).const_mul _
        simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, Pi.add_apply]
        rw [norm_mul, norm_star]
        nlinarith [sq_nonneg (‖f t - Sn t‖ - ‖takenakaMalmquistReal a k (t : ℂ)‖),
          norm_nonneg (f t - Sn t), norm_nonneg (takenakaMalmquistReal a k (t : ℂ))]
      rw [hexp, integral_sum_finset _ _ h_term_int]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [integral_const_mul, hcross_k k (Finset.mem_range.mp hk), mul_zero]
    rw [hre, hC0, zero_re, mul_zero]
  have hcongr_norm : ∀ t : ℝ,
      ‖f t - ∑ k ∈ Finset.range n, b k * takenakaMalmquistReal a k (t : ℂ)‖ ^ 2 =
        ‖f t - Sn t‖ ^ 2 + ‖D t‖ ^ 2 + 2 * ((f t - Sn t) * star (D t)).re := fun t ↦ by
    rw [hsplit t, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    congr 1
  have hre_int : Integrable (fun t : ℝ ↦ ((f t - Sn t) * star (D t)).re) :=
    Complex.reCLM.integrable_comp hcross_int_C
  have hint12 := integral_add (hfSn_int.add hD_int) (hre_int.const_mul 2)
  dsimp only [Pi.add_apply] at hint12
  change (∫ t : ℝ, ‖f t - ∑ k ∈ Finset.range n, b k * takenakaMalmquistReal a k (t : ℂ)‖ ^ 2) =
    (∫ t : ℝ, ‖f t - Sn t‖ ^ 2) + Real.pi * ∑ k ∈ Finset.range n, ‖d k‖ ^ 2
  rw [integral_congr_ae (ae_of_all _ hcongr_norm), hint12,
    integral_add hfSn_int hD_int, hcross_zero, add_zero, hD_normSq]

private lemma weightedL2_integrand_eq {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B : ℂ) (lam : ℝ) (rho0 : ℂ) (n : ℕ) (S : ℝ → ℂ) (t : ℝ) :
    ‖weightedKernel A B lam (t : ℂ) - tauPolyVal a n (t : ℂ) * S t‖ ^ 2 /
        ‖weightPolyVal rho0 a n (t : ℂ)‖ ^ 2 =
      (‖rho0‖ ^ 2)⁻¹ * ‖rationalTarget A B lam a n (t : ℂ) - S t‖ ^ 2 := by
  have htau : tauPolyVal a n (t : ℂ) ≠ 0 := tauPolyVal_ne_zero_of_im_nonneg ha n (by simp)
  rw [weightedKernel_def, rationalTarget_def, norm_weightPolyVal_ofReal, mul_pow]
  have hdiff : (A + B * (t : ℂ)) / ((t : ℂ) ^ 2 + (lam : ℂ) ^ 2) ^ 2 -
        tauPolyVal a n (t : ℂ) * S t =
      tauPolyVal a n (t : ℂ) *
        ((A + B * (t : ℂ)) / (((t : ℂ) ^ 2 + (lam : ℂ) ^ 2) ^ 2 * tauPolyVal a n (t : ℂ)) -
          S t) := by
    field_simp [htau]
  rw [hdiff, norm_mul, mul_pow, div_eq_mul_inv, mul_inv]
  have htau_norm : ‖tauPolyVal a n (t : ℂ)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr htau)
  field_simp [htau_norm]

/-- **Lower bound for the weighted $L^2(\mathbb{R})$ functional**: for every polynomial
`p : ℂ[X]` with `p.degree < (n : WithBot ℕ)`, the weighted functional satisfies
`exactInfimumValue A B lam a n / ‖rho0‖ ^ 2 ≤ weightedL2Functional A B lam rho0 a n p`. -/
theorem weightedL2Functional_ge_exactInfimumValue {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B lam : ℝ) (hlam : 0 < lam) {rho0 : ℂ} (hrho0 : rho0 ≠ 0) (n : ℕ) {p : ℂ[X]}
    (hp : p.degree < (n : WithBot ℕ)) :
    exactInfimumValue A B lam a n / ‖rho0‖ ^ 2 ≤ weightedL2Functional A B lam rho0 a n p := by
  obtain ⟨b, hb⟩ := exists_takenakaMalmquist_coeff_of_degree_lt ha n hp
  have hcongr : ∀ t : ℝ,
      ‖weightedKernel (A : ℂ) (B : ℂ) lam (t : ℂ) - p.eval (t : ℂ)‖ ^ 2 /
          ‖weightPolyVal rho0 a n (t : ℂ)‖ ^ 2 =
        (‖rho0‖ ^ 2)⁻¹ *
          ‖rationalTarget (A : ℂ) (B : ℂ) lam a n (t : ℂ) -
            ∑ k ∈ Finset.range n, b k * takenakaMalmquistReal a k (t : ℂ)‖ ^ 2 := fun t ↦ by
    rw [hb t]
    exact weightedL2_integrand_eq ha (A : ℂ) (B : ℂ) lam rho0 n
      (fun s : ℝ ↦ ∑ k ∈ Finset.range n, b k * takenakaMalmquistReal a k (s : ℂ)) t
  rw [weightedL2Functional_def, integral_congr_ae (ae_of_all _ hcongr), integral_const_mul,
    integral_norm_sq_rationalTarget_sub_sum ha (A : ℂ) (B : ℂ) hlam n b,
    integral_norm_sq_rationalTarget_sub_partialSum ha A B lam hlam n,
    div_eq_mul_inv, mul_comm (exactInfimumValue _ _ _ _ _)]
  have hnonneg : 0 ≤ Real.pi * ∑ k ∈ Finset.range n,
      ‖takenakaMalmquistFourierCoeff a
          (fun s : ℝ ↦ rationalTarget (A : ℂ) (B : ℂ) lam a n (s : ℂ)) k - b k‖ ^ 2 :=
    mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  have hrho_pos : 0 < (‖rho0‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hrho0))
  nlinarith

/-- **Attainment of the minimum by $T_{n-1}$**:
`extremalPolynomial (A : ℂ) (B : ℂ) lam a n` achieves the exact minimum value
`exactInfimumValue A B lam a n / ‖rho0‖ ^ 2`. -/
theorem weightedL2Functional_extremalPolynomial_eq {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B lam : ℝ) (hlam : 0 < lam) {rho0 : ℂ} (hrho0 : rho0 ≠ 0) (n : ℕ) :
    weightedL2Functional A B lam rho0 a n (extremalPolynomial (A : ℂ) (B : ℂ) lam a n) =
      exactInfimumValue A B lam a n / ‖rho0‖ ^ 2 := by
  have hcongr : ∀ t : ℝ,
      ‖weightedKernel (A : ℂ) (B : ℂ) lam (t : ℂ) -
          (extremalPolynomial (A : ℂ) (B : ℂ) lam a n).eval (t : ℂ)‖ ^ 2 /
          ‖weightPolyVal rho0 a n (t : ℂ)‖ ^ 2 =
        (‖rho0‖ ^ 2)⁻¹ *
          ‖rationalTarget (A : ℂ) (B : ℂ) lam a n (t : ℂ) -
            takenakaMalmquistPartialSum a
              (fun s : ℝ ↦ rationalTarget (A : ℂ) (B : ℂ) lam a n (s : ℂ)) n (t : ℂ)‖ ^ 2 :=
    fun t ↦ by
      rw [eval_extremalPolynomial_of_im_nonneg ha _ _ _ _ (by simp), extremalPolyVal_def]
      exact weightedL2_integrand_eq ha (A : ℂ) (B : ℂ) lam rho0 n
        (fun s : ℝ ↦ takenakaMalmquistPartialSum a
          (fun u : ℝ ↦ rationalTarget (A : ℂ) (B : ℂ) lam a n (u : ℂ)) n (s : ℂ)) t
  have hrho_ne : ‖rho0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hrho0)
  rw [weightedL2Functional_def, integral_congr_ae (ae_of_all _ hcongr), integral_const_mul,
    integral_norm_sq_rationalTarget_sub_partialSum ha A B lam hlam n]
  field_simp [hrho_ne]

/-- **Exact infimum of $\mathcal{F}_n(p, \lambda)$ over $P_{n-1}$**:
$$\inf\{\mathcal{F}_n(p, \lambda) : p \in P_{n-1}\} =
  \frac{\mathrm{exactInfimumValue}(A, B, \lambda, a, n)}{|\rho_0|^2}.$$ -/
theorem sInf_weightedL2Functional_eq {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B lam : ℝ) (hlam : 0 < lam) {rho0 : ℂ} (hrho0 : rho0 ≠ 0) (n : ℕ) :
    sInf {y : ℝ | ∃ p : ℂ[X], p.degree < (n : WithBot ℕ) ∧
        y = weightedL2Functional A B lam rho0 a n p} =
      exactInfimumValue A B lam a n / ‖rho0‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨extremalPolynomial (A : ℂ) (B : ℂ) lam a n,
      degree_extremalPolynomial_lt _ _ _ _ _,
      (weightedL2Functional_extremalPolynomial_eq ha A B lam hlam hrho0 n).symm⟩
    rintro y ⟨p, _, rfl⟩
    rw [weightedL2Functional_def]
    exact integral_nonneg fun t ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  · refine le_csInf ⟨weightedL2Functional A B lam rho0 a n
      (extremalPolynomial (A : ℂ) (B : ℂ) lam a n),
      extremalPolynomial (A : ℂ) (B : ℂ) lam a n, degree_extremalPolynomial_lt _ _ _ _ _, rfl⟩ ?_
    rintro y ⟨p, hp, rfl⟩
    exact weightedL2Functional_ge_exactInfimumValue ha A B lam hlam hrho0 n hp

/-- **Uniqueness of the extremal polynomial**: if `p : ℂ[X]` has
`p.degree < (n : WithBot ℕ)` and achieves the minimum value
`weightedL2Functional A B lam rho0 a n p = exactInfimumValue A B lam a n / ‖rho0‖ ^ 2`, then
`p = extremalPolynomial (A : ℂ) (B : ℂ) lam a n`. -/
theorem eq_extremalPolynomial_of_weightedL2Functional_eq {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B lam : ℝ) (hlam : 0 < lam) {rho0 : ℂ} (hrho0 : rho0 ≠ 0) (n : ℕ) {p : ℂ[X]}
    (hp : p.degree < (n : WithBot ℕ))
    (heq : weightedL2Functional A B lam rho0 a n p =
      exactInfimumValue A B lam a n / ‖rho0‖ ^ 2) :
    p = extremalPolynomial (A : ℂ) (B : ℂ) lam a n := by
  obtain ⟨b, hb⟩ := exists_takenakaMalmquist_coeff_of_degree_lt ha n hp
  have hcongr : ∀ t : ℝ,
      ‖weightedKernel (A : ℂ) (B : ℂ) lam (t : ℂ) - p.eval (t : ℂ)‖ ^ 2 /
          ‖weightPolyVal rho0 a n (t : ℂ)‖ ^ 2 =
        (‖rho0‖ ^ 2)⁻¹ *
          ‖rationalTarget (A : ℂ) (B : ℂ) lam a n (t : ℂ) -
            ∑ k ∈ Finset.range n, b k * takenakaMalmquistReal a k (t : ℂ)‖ ^ 2 := fun t ↦ by
    rw [hb t]
    exact weightedL2_integrand_eq ha (A : ℂ) (B : ℂ) lam rho0 n
      (fun s : ℝ ↦ ∑ k ∈ Finset.range n, b k * takenakaMalmquistReal a k (s : ℂ)) t
  rw [weightedL2Functional_def, integral_congr_ae (ae_of_all _ hcongr), integral_const_mul,
    integral_norm_sq_rationalTarget_sub_sum ha (A : ℂ) (B : ℂ) hlam n b,
    integral_norm_sq_rationalTarget_sub_partialSum ha A B lam hlam n,
    div_eq_mul_inv, mul_comm (exactInfimumValue _ _ _ _ _)] at heq
  have hrho_ne : (‖rho0‖ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hrho0))
  have hsum_zero :
      ∑ k ∈ Finset.range n,
        ‖takenakaMalmquistFourierCoeff a
            (fun s : ℝ ↦ rationalTarget (A : ℂ) (B : ℂ) lam a n (s : ℂ)) k - b k‖ ^ 2 = 0 := by
    have h1 : Real.pi * ∑ k ∈ Finset.range n,
        ‖takenakaMalmquistFourierCoeff a
            (fun s : ℝ ↦ rationalTarget (A : ℂ) (B : ℂ) lam a n (s : ℂ)) k - b k‖ ^ 2 = 0 := by
      have hmul := mul_left_cancel₀ hrho_ne heq
      linarith
    exact (mul_eq_zero.mp h1).resolve_left Real.pi_ne_zero
  have hb_eq : ∀ k ∈ Finset.range n,
      b k = takenakaMalmquistFourierCoeff a
        (fun s : ℝ ↦ rationalTarget (A : ℂ) (B : ℂ) lam a n (s : ℂ)) k := by
    intro k hk
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum_zero k hk
    have hdiff0 : takenakaMalmquistFourierCoeff a
        (fun s : ℝ ↦ rationalTarget (A : ℂ) (B : ℂ) lam a n (s : ℂ)) k - b k = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact (sub_eq_zero.mp hdiff0).symm
  have heval_eq : ∀ t : ℝ,
      p.eval (t : ℂ) = (extremalPolynomial (A : ℂ) (B : ℂ) lam a n).eval (t : ℂ) := by
    intro t
    rw [hb t, eval_extremalPolynomial_of_im_nonneg ha _ _ _ _ (by simp), extremalPolyVal_def,
      takenakaMalmquistPartialSum_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hb_eq k hk]
  have hinf :
      Set.Infinite {z : ℂ | p.eval z = (extremalPolynomial (A : ℂ) (B : ℂ) lam a n).eval z} :=
    Set.infinite_range_of_injective Complex.ofReal_injective |>.mono
      (Set.range_subset_iff.mpr heval_eq)
  exact Polynomial.funext fun z ↦
    Polynomial.eq_of_infinite_eval_eq p (extremalPolynomial (A : ℂ) (B : ℂ) lam a n) hinf ▸ rfl

end Theorem21

end Papers.arxiv_2310_13531
