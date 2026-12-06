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

public import Papers.arxiv_2310_13531.ResidueExpansion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exact Weighted $L^2(\mathbb{R})$ Extremal Approximation Value and Uniqueness

This module formalizes the second half of Section 1 (Eq. `(1.29)` through Theorem 1.2) of
V. V. Savchuk, S. O. Chaichenko, and A. L. Shidlich, *"Extremal problems of weighted approximation
on the real axis"* (`arXiv:2310.13531v1`):

* The weight polynomial $\rho_n(z) = \rho_0 \nu_n(z)$ (Eq. `(1.29)`), weighted quadratic
  approximation functional $\mathcal{F}_n(p, \lambda)$ (Eq. `(1.30)`), pole product
  $\mu_n = \prod_{k < n} (\alpha_k^2 + (\beta_k + \lambda)^2)$, real/imaginary pole sums
  $\mathcal{A}_{n,\lambda}$ and $\mathcal{B}_{n,\lambda}$ (Eq. `(1.32)`), and the
  exact minimum value (Eq. `(1.31)`, including the normalizing factor
  $(16 \lambda^4 |\rho_0|^2)^{-1}$; see `README.md#formalization-notes`).
* Boundary extension of Lemma 1.2 (`rationalTarget_sub_partialSum_ofReal`) to all $t \in \mathbb{R}$
  via radial approach $t + \mathrm{i}/(m+1) \to t$.
* Exact $L^2(\mathbb{R})$ norm-square identity (`integral_norm_sq_rationalTarget_sub_partialSum`,
  Eq. `(1.51)`), proved via upper-half-plane Hardy orthogonality
  (`integral_real_eq_zero_of_isInUpperHalfPlaneHardy_mul_sub_I`) and Cauchy residue evaluations
  for $(\mathrm{i}\lambda - t)^{-p}(-\mathrm{i}\lambda - t)^{-q}$.
* Takenaka–Malmquist polynomial representation (`exists_takenakaMalmquist_coeff_of_degree_lt`,
  Eq. `(1.52)`) for every polynomial $p \in \mathbb{C}[X]$ of degree
  strictly less than $n$.
* **Theorem 1.2 (`Teo-inf-An`)**: $\mathcal{F}_n(p, \lambda) \ge \mathcal{F}_n(T_{n-1}, \lambda)$
  for all $\deg p < n$ (`weightedL2Functional_ge_exactInfimumValue`), exact evaluation at
  `extremalPolynomial` (`weightedL2Functional_extremalPolynomial_eq`), exact infimum
  (`sInf_weightedL2Functional_eq`), and uniqueness of the extremal polynomial
  (`eq_extremalPolynomial_of_weightedL2Functional_eq`).
-/

open scoped Topology
open Complex Filter MeasureTheory Set Polynomial

public section

namespace Papers.arxiv_2310_13531

/-! ### 1. Definitions of $\rho_n$, $\mathcal{F}_n(p, \lambda)$, $\mu_n$,
$\mathcal{A}_{n,\lambda}$, $\mathcal{B}_{n,\lambda}$, and the Exact Infimum Value -/

section ExtremalDefs

/-- The weight polynomial $\rho_n(z) = \rho_0 \nu_n(z) = \rho_0 \prod_{k < n} (z - a_k)$
(Eq. `(1.29)`). -/
@[expose] def weightPolyVal (rho0 : ℂ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  rho0 * nuPolyVal a n z

/-- Definitional unfolding of `weightPolyVal`. -/
theorem weightPolyVal_def (rho0 : ℂ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    weightPolyVal rho0 a n z = rho0 * nuPolyVal a n z :=
  rfl

/-- The weighted $L^2(\mathbb{R})$ approximation functional
$$\mathcal{F}_n(p, \lambda) = \int_{-\infty}^{\infty}
  \left|\frac{A + Bt}{(t^2 + \lambda^2)^2} - p(t)\right|^2
  \frac{\mathrm{d}t}{|\rho_n(t)|^2}$$
(Eq. `(1.30)`). -/
@[expose] noncomputable def weightedL2Functional (A B lam : ℝ) (rho0 : ℂ) (a : ℕ → ℂ) (n : ℕ)
    (p : ℂ[X]) : ℝ :=
  ∫ t : ℝ,
    ‖weightedKernel (A : ℂ) (B : ℂ) lam (t : ℂ) - p.eval (t : ℂ)‖ ^ 2 /
      ‖weightPolyVal rho0 a n (t : ℂ)‖ ^ 2

/-- Definitional unfolding of `weightedL2Functional`. -/
theorem weightedL2Functional_def (A B lam : ℝ) (rho0 : ℂ) (a : ℕ → ℂ) (n : ℕ) (p : ℂ[X]) :
    weightedL2Functional A B lam rho0 a n p =
      ∫ t : ℝ,
        ‖weightedKernel (A : ℂ) (B : ℂ) lam (t : ℂ) - p.eval (t : ℂ)‖ ^ 2 /
          ‖weightPolyVal rho0 a n (t : ℂ)‖ ^ 2 :=
  rfl

/-- The pole-parameter product
$\mu_n = \prod_{k < n} (\alpha_k^2 + (\beta_k + \lambda)^2)$. -/
@[expose] def muProd (a : ℕ → ℂ) (n : ℕ) (lam : ℝ) : ℝ :=
  ∏ k ∈ Finset.range n, ((a k).re ^ 2 + ((a k).im + lam) ^ 2)

/-- Definitional unfolding of `muProd`. -/
theorem muProd_def (a : ℕ → ℂ) (n : ℕ) (lam : ℝ) :
    muProd a n lam = ∏ k ∈ Finset.range n, ((a k).re ^ 2 + ((a k).im + lam) ^ 2) :=
  rfl

/-- The real part $\mathcal{A}_{n,\lambda} = \mathrm{Re}\,\Sigma_{n,\lambda} =
\sum_{k < n} \frac{\alpha_k}{\alpha_k^2 + (\beta_k + \lambda)^2}$ (Eq. `(1.32)`). -/
@[expose] noncomputable def sigmaRe (a : ℕ → ℂ) (n : ℕ) (lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (a k).re / ((a k).re ^ 2 + ((a k).im + lam) ^ 2)

/-- Definitional unfolding of `sigmaRe`. -/
theorem sigmaRe_def (a : ℕ → ℂ) (n : ℕ) (lam : ℝ) :
    sigmaRe a n lam = ∑ k ∈ Finset.range n, (a k).re / ((a k).re ^ 2 + ((a k).im + lam) ^ 2) :=
  rfl

/-- The imaginary part $\mathcal{B}_{n,\lambda} = \mathrm{Im}\,\Sigma_{n,\lambda} =
\sum_{k < n} \frac{\beta_k + \lambda}{\alpha_k^2 + (\beta_k + \lambda)^2}$ (Eq. `(1.32)`). -/
@[expose] noncomputable def sigmaIm (a : ℕ → ℂ) (n : ℕ) (lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, ((a k).im + lam) / ((a k).re ^ 2 + ((a k).im + lam) ^ 2)

/-- Definitional unfolding of `sigmaIm`. -/
theorem sigmaIm_def (a : ℕ → ℂ) (n : ℕ) (lam : ℝ) :
    sigmaIm a n lam =
      ∑ k ∈ Finset.range n, ((a k).im + lam) / ((a k).re ^ 2 + ((a k).im + lam) ^ 2) :=
  rfl

/-- The exact unnormalized $L^2(\mathbb{R})$ norm-square $\int_{-\infty}^\infty
|R_n(t,\lambda) - S_n(t; R_n)|^2\,\mathrm{d}t$ (Eq. `(1.51)`); dividing by
`‖rho0‖ ^ 2` gives $\inf_{\deg p < n} \mathcal{F}_n(p, \lambda)$. -/
@[expose] noncomputable def exactInfimumValue (A B lam : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  (Real.pi / (8 * lam ^ 5 * muProd a n lam)) *
    ((A / lam + lam * B * sigmaRe a n lam) ^ 2 +
      (3 * A ^ 2 + lam ^ 2 * B ^ 2) / (2 * lam ^ 2) +
      ((3 * A ^ 2 + lam ^ 2 * B ^ 2) / lam) * sigmaIm a n lam +
      A ^ 2 * (sigmaRe a n lam) ^ 2 +
      (A ^ 2 + lam ^ 2 * B ^ 2) * (sigmaIm a n lam) ^ 2)

/-- Definitional unfolding of `exactInfimumValue`. -/
theorem exactInfimumValue_def (A B lam : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    exactInfimumValue A B lam a n =
      (Real.pi / (8 * lam ^ 5 * muProd a n lam)) *
        ((A / lam + lam * B * sigmaRe a n lam) ^ 2 +
          (3 * A ^ 2 + lam ^ 2 * B ^ 2) / (2 * lam ^ 2) +
          ((3 * A ^ 2 + lam ^ 2 * B ^ 2) / lam) * sigmaIm a n lam +
          A ^ 2 * (sigmaRe a n lam) ^ 2 +
          (A ^ 2 + lam ^ 2 * B ^ 2) * (sigmaIm a n lam) ^ 2) :=
  rfl

end ExtremalDefs

/-! ### 2. Algebraic Identities for $\Sigma_{n,\lambda}$, $\mu_n$, and $\rho_n$ -/

section AlgebraicIdentities

theorem re_sigmaSum (a : ℕ → ℂ) (n : ℕ) (lam : ℝ) :
    (sigmaSum a n lam).re = sigmaRe a n lam := by
  simp only [sigmaSum_def, sigmaRe_def, Complex.re_sum, div_ofReal_re, add_re, mul_re, I_re,
    zero_mul, I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]

theorem im_sigmaSum (a : ℕ → ℂ) (n : ℕ) (lam : ℝ) :
    (sigmaSum a n lam).im = sigmaIm a n lam := by
  simp only [sigmaSum_def, sigmaIm_def, Complex.im_sum, div_ofReal_im, add_im, mul_im, I_re,
    zero_mul, I_im, Complex.ofReal_re, one_mul, zero_add]

theorem normSq_sigmaSum (a : ℕ → ℂ) (n : ℕ) (lam : ℝ) :
    Complex.normSq (sigmaSum a n lam) = (sigmaRe a n lam) ^ 2 + (sigmaIm a n lam) ^ 2 := by
  rw [Complex.normSq_apply, re_sigmaSum, im_sigmaSum, sq, sq]

theorem normSq_tauPolyVal_I_mul (a : ℕ → ℂ) (n : ℕ) (lam : ℝ) :
    Complex.normSq (tauPolyVal a n (I * (lam : ℂ))) = muProd a n lam := by
  rw [tauPolyVal_def, muProd_def, map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [Complex.normSq_apply, sub_re, mul_re, I_re, zero_mul, I_im, Complex.ofReal_im,
    mul_zero, sub_self, Complex.star_def, Complex.conj_re, zero_sub, neg_mul, sub_im,
    mul_im, Complex.ofReal_re, one_mul, zero_add, Complex.conj_im, sub_neg_eq_add]
  ring

theorem muProd_pos {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im) (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    0 < muProd a n lam := by
  rw [muProd_def]
  refine Finset.prod_pos fun k _ ↦ ?_
  have hk := ha k
  positivity

theorem star_tauPolyVal_I_mul (a : ℕ → ℂ) (n : ℕ) (lam : ℝ) :
    star (tauPolyVal a n (I * (lam : ℂ))) = nuPolyVal a n (-(I * (lam : ℂ))) := by
  simp only [tauPolyVal_def, nuPolyVal_def, star_prod, star_sub, star_mul,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, starRingEnd_self_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  ring

theorem norm_weightPolyVal_ofReal (rho0 : ℂ) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖weightPolyVal rho0 a n (t : ℂ)‖ = ‖rho0‖ * ‖tauPolyVal a n (t : ℂ)‖ := by
  rw [weightPolyVal_def, norm_mul, ← star_tauPolyVal_ofReal, norm_star]

end AlgebraicIdentities

/-! ### 3. Boundary Extension of Lemma 1.2 to $\mathbb{R}$ and $L^2(\mathbb{R})$ Norm-Square -/

section BoundaryAndNormSq

private lemma continuousOn_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {S : Set ℂ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun z ↦ ∏ i ∈ s, f i z) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuousOn_const
  | insert i s hi ih =>
    have h1 : (fun z ↦ ∏ j ∈ insert i s, f j z) = fun z ↦ f i z * ∏ j ∈ s, f j z := by
      ext z; exact Finset.prod_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuous_const
  | insert i s hi ih =>
    have h1 : (fun t ↦ ∏ j ∈ insert i s, f j t) = fun t ↦ f i t * ∏ j ∈ s, f j t := by
      ext t; exact Finset.prod_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma differentiableOn_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {S : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) S) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiableOn_const _
  | insert i s hi ih =>
    have h1 : (fun z ↦ ∏ j ∈ insert i s, f j z) = fun z ↦ f i z * ∏ j ∈ s, f j z := by
      ext z; exact Finset.prod_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | insert i s hi ih =>
    have h1 : (fun w ↦ ∑ j ∈ insert i s, f j w) = fun w ↦ f i w + ∑ j ∈ s, f j w := by
      ext w; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuousAt_const
  | insert i s hi ih =>
    have h1 : (fun w ↦ ∏ j ∈ insert i s, f j w) = fun w ↦ f i w * ∏ j ∈ s, f j w := by
      ext w; exact Finset.prod_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma norm_sub_le_norm_sub_star_of_im_nonneg {a z : ℂ} (ha : 0 < a.im) (hz : 0 ≤ z.im) :
    ‖z - a‖ ≤ ‖z - star a‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, sub_re, sub_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  nlinarith

private lemma prod_norm_blaschke_le_one {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im) (n : ℕ)
    {z : ℂ} (hz : 0 ≤ z.im) :
    ∏ k ∈ Finset.range n, ‖(z - a k) / (z - star (a k))‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hb : ‖(z - a m) / (z - star (a m))‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr
        (sub_star_ne_zero_of_im_nonneg (ha m) hz))).mpr
        (norm_sub_le_norm_sub_star_of_im_nonneg (ha m) hz)
    calc (∏ k ∈ Finset.range m, ‖(z - a k) / (z - star (a k))‖) *
            ‖(z - a m) / (z - star (a m))‖
        ≤ 1 * 1 := mul_le_mul ih hb (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1

/-- Boundary extension of Lemma 1.2 (`lemma-R-S`, Eq. `(1.7)`) to all $t \in \mathbb{R}$:
taking the limit $z_m = t + \frac{\mathrm{i}}{m+1} \to t$ from $\mathbb{C}_+$. -/
theorem rationalTarget_sub_partialSum_ofReal {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (t : ℝ) :
    rationalTarget A B lam a n (t : ℂ) -
        takenakaMalmquistPartialSum a (fun s : ℝ ↦ rationalTarget A B lam a n (s : ℂ)) n (t : ℂ) =
      (1 / (4 * (lam : ℂ) ^ 2 * tauPolyVal a n (I * (lam : ℂ)))) *
        ((I * A) / ((lam : ℂ) * (I * (lam : ℂ) - (t : ℂ))) -
          (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - (t : ℂ)) ^ 2 +
          (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - (t : ℂ)) * sigmaSum a n lam) +
      (1 / (4 * (lam : ℂ) ^ 2 * nuPolyVal a n (-(I * (lam : ℂ))))) *
        (nuPolyVal a n (t : ℂ) / tauPolyVal a n (t : ℂ)) *
        ((I * A) / ((lam : ℂ) * (I * (lam : ℂ) + (t : ℂ))) -
          (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + (t : ℂ)) ^ 2 -
          (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + (t : ℂ)) * star (sigmaSum a n lam)) := by
  let lhs : ℂ → ℂ := fun z ↦
    rationalTarget A B lam a n z -
      takenakaMalmquistPartialSum a (fun s : ℝ ↦ rationalTarget A B lam a n (s : ℂ)) n z
  let rhs : ℂ → ℂ := fun z ↦
    (1 / (4 * (lam : ℂ) ^ 2 * tauPolyVal a n (I * (lam : ℂ)))) *
        ((I * A) / ((lam : ℂ) * (I * (lam : ℂ) - z)) -
          (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - z) ^ 2 +
          (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - z) * sigmaSum a n lam) +
      (1 / (4 * (lam : ℂ) ^ 2 * nuPolyVal a n (-(I * (lam : ℂ))))) *
        (nuPolyVal a n z / tauPolyVal a n z) *
        ((I * A) / ((lam : ℂ) * (I * (lam : ℂ) + z)) -
          (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + z) ^ 2 -
          (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + z) * star (sigmaSum a n lam))
  have hsq_ne : ((t : ℂ) ^ 2 + (lam : ℂ) ^ 2) ^ 2 * tauPolyVal a n (t : ℂ) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 2 fun h0 ↦ ?_)
      (tauPolyVal_ne_zero_of_im_nonneg ha n (by simp))
    have hre := congrArg Complex.re h0
    simp only [add_re, sq, mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, zero_re] at hre
    nlinarith [sq_nonneg t, sq_pos_of_pos hlam]
  have htau_ne : tauPolyVal a n (t : ℂ) ≠ 0 := tauPolyVal_ne_zero_of_im_nonneg ha n (by simp)
  have hsub_ne : I * (lam : ℂ) - (t : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have hadd_ne : I * (lam : ℂ) + (t : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hcont_lhs : ContinuousAt lhs (t : ℂ) := by
    refine ContinuousAt.sub ?_ ?_
    · refine ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt).div ?_
        hsq_ne
      refine (((continuous_id.pow 2).add continuous_const).pow 2).continuousAt.mul ?_
      exact (continuousOn_prod_finset (Finset.range n) (fun k z ↦ z - star (a k))
        fun k _ ↦ (continuous_id.sub continuous_const).continuousOn).continuousAt Filter.univ_mem
    · refine continuousAt_sum_finset (Finset.range n) _ (t : ℂ) (fun k _ ↦
        ContinuousAt.mul continuousAt_const ?_)
      refine (continuousAt_const.div (continuous_id.sub continuous_const).continuousAt
        (sub_star_ne_zero_of_im_nonneg (ha k) (z := (t : ℂ)) (by simp))).mul ?_
      exact continuousAt_prod_finset (Finset.range k)
        (fun j z ↦ blaschkeChi a j * ((z - a j) / (z - star (a j)))) (t : ℂ) fun j _ ↦
          continuousAt_const.mul ((continuous_id.sub continuous_const).continuousAt.div
            (continuous_id.sub continuous_const).continuousAt
            (sub_star_ne_zero_of_im_nonneg (ha j) (z := (t : ℂ)) (by simp)))
  have hcont_rhs : ContinuousAt rhs (t : ℂ) := by
    refine ContinuousAt.add ?_ ?_
    · refine continuousAt_const.mul ((ContinuousAt.sub ?_ ?_).add ?_)
      · exact continuousAt_const.div
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
          (mul_ne_zero hlamC hsub_ne)
      · exact continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2)
          (pow_ne_zero 2 hsub_ne)
      · exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id) hsub_ne).mul
          continuousAt_const
    · refine (continuousAt_const.mul ?_).mul ((ContinuousAt.sub ?_ ?_).sub ?_)
      · refine ContinuousAt.div ?_ ?_ htau_ne
        · exact (continuousOn_prod_finset (Finset.range n) (fun k z ↦ z - a k)
            fun k _ ↦ (continuous_id.sub continuous_const).continuousOn).continuousAt
            Filter.univ_mem
        · exact (continuousOn_prod_finset (Finset.range n) (fun k z ↦ z - star (a k))
            fun k _ ↦ (continuous_id.sub continuous_const).continuousOn).continuousAt
            Filter.univ_mem
      · exact continuousAt_const.div
          (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
          (mul_ne_zero hlamC hadd_ne)
      · exact continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2)
          (pow_ne_zero 2 hadd_ne)
      · exact (continuousAt_const.div (continuousAt_const.add continuousAt_id) hadd_ne).mul
          continuousAt_const
  let rseq : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)⁻¹
  let zseq : ℕ → ℂ := fun m ↦ (t : ℂ) + I * (rseq m : ℂ)
  have hz_tendsto : Tendsto zseq atTop (𝓝 (t : ℂ)) := by
    have hinv_r : Tendsto rseq atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hinv0 : Tendsto (fun m : ℕ ↦ (rseq m : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hinv_r
    have hinv : Tendsto (fun m : ℕ ↦ (rseq m : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      rwa [Complex.ofReal_zero] at hinv0
    simpa [zseq] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have heq_eventually : ∀ᶠ m in atTop, lhs (zseq m) = rhs (zseq m) := by
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (1 / lam) + 1, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hzim : 0 < (zseq m).im := by
      simp only [zseq, add_im, Complex.ofReal_im, mul_im, I_re, zero_mul, I_im,
        Complex.ofReal_re, one_mul, zero_add]
      exact inv_pos.mpr hm_pos
    have hzne : zseq m ≠ I * (lam : ℂ) := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [zseq, add_im, Complex.ofReal_im, mul_im, I_re, zero_mul, I_im,
        Complex.ofReal_re, one_mul, zero_add] at him
      have hceil : 1 / lam ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hm)
      have hlt : 1 / lam < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hinv_lt : rseq m < lam := by
        dsimp only [rseq]
        rw [inv_lt_comm₀ hm_pos hlam, ← one_div]
        exact hlt
      linarith
    exact rationalTarget_sub_partialSum_eq ha A B hlam n hzim hzne
  exact tendsto_nhds_unique (hcont_lhs.tendsto.comp hz_tendsto)
    ((hcont_rhs.tendsto.comp hz_tendsto).congr' (heq_eventually.mono fun _ h ↦ h.symm))

private lemma one_add_norm_le_mul_norm_add_I_mul {lam : ℝ} (hlam : 0 < lam) {w : ℂ}
    (hw : 0 ≤ w.im) :
    1 + ‖w‖ ≤ (1 / lam + 2) * ‖w + I * (lam : ℂ)‖ := by
  have him : lam ≤ ‖w + I * (lam : ℂ)‖ := by
    have h1 : lam ≤ (w + I * (lam : ℂ)).im := by simp [hw]
    exact h1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hw_le : ‖w‖ ≤ 2 * ‖w + I * (lam : ℂ)‖ := by
    calc ‖w‖ = ‖(w + I * (lam : ℂ)) - I * (lam : ℂ)‖ := by ring_nf
      _ ≤ ‖w + I * (lam : ℂ)‖ + ‖I * (lam : ℂ)‖ := norm_sub_le _ _
      _ = ‖w + I * (lam : ℂ)‖ + lam := by simp [abs_of_pos hlam]
      _ ≤ ‖w + I * (lam : ℂ)‖ + ‖w + I * (lam : ℂ)‖ := by linarith
      _ = 2 * ‖w + I * (lam : ℂ)‖ := by ring
  have h1_le : 1 ≤ (1 / lam) * ‖w + I * (lam : ℂ)‖ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlam]
    linarith
  nlinarith

private lemma one_add_norm_le_mul_norm_sub_I_mul {lam : ℝ} (hlam : 0 < lam) {w : ℂ}
    (hw : w.im ≤ 0) :
    1 + ‖w‖ ≤ (1 / lam + 2) * ‖w - I * (lam : ℂ)‖ := by
  have hstar : 0 ≤ (star w).im := by simp [hw]
  have h1 := one_add_norm_le_mul_norm_add_I_mul hlam hstar
  have hconj : star (w - I * (lam : ℂ)) = star w + I * (lam : ℂ) := by
    apply Complex.ext <;> simp
  rw [norm_star, ← hconj, norm_star] at h1
  exact h1

private lemma isInUpperHalfPlaneHardy_inv_add_I_mul {lam : ℝ} (hlam : 0 < lam) :
    IsInUpperHalfPlaneHardy (fun w : ℂ ↦ (w + I * (lam : ℂ))⁻¹) := by
  have hne : ∀ w : ℂ, 0 ≤ w.im → w + I * (lam : ℂ) ≠ 0 := by
    intro w hw h0; have := congrArg Complex.im h0; simp at this; linarith
  refine isInUpperHalfPlaneHardy_of_norm_le_div
    ((continuous_id.add continuous_const).continuousOn.inv₀ hne)
    ((differentiableOn_id.add (differentiableOn_const _)).inv fun w hw ↦ hne w (le_of_lt hw))
    (C := 1 / lam + 2) fun w hw ↦ ?_
  have hlin := one_add_norm_le_mul_norm_add_I_mul hlam hw
  have hpos : 0 < ‖w + I * (lam : ℂ)‖ := norm_pos_iff.mpr (hne w hw)
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hpos (by positivity)]
  linarith

private lemma isInUpperHalfPlaneHardy_inv_add_I_mul_sq {lam : ℝ} (hlam : 0 < lam) :
    IsInUpperHalfPlaneHardy (fun w : ℂ ↦ ((w + I * (lam : ℂ)) ^ 2)⁻¹) := by
  have hne : ∀ w : ℂ, 0 ≤ w.im → (w + I * (lam : ℂ)) ^ 2 ≠ 0 := by
    intro w hw h0
    have h0' : w + I * (lam : ℂ) = 0 := by
      rw [sq, mul_self_eq_zero] at h0; exact h0
    have := congrArg Complex.im h0'; simp at this; linarith
  refine isInUpperHalfPlaneHardy_of_norm_le_div
    (((continuous_id.add continuous_const).pow 2).continuousOn.inv₀ hne)
    (((differentiableOn_id.add (differentiableOn_const _)).pow 2).inv
      fun w hw ↦ hne w (le_of_lt hw))
    (C := (1 / lam + 2) ^ 2) fun w hw ↦ ?_
  have hlin := one_add_norm_le_mul_norm_add_I_mul hlam hw
  have h1w : 0 < 1 + ‖w‖ := by positivity
  have hpos : 0 < ‖w + I * (lam : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by
    intro h0; exact hne w hw (by simp [h0])))
  rw [norm_inv, norm_pow, inv_eq_one_div, div_le_div_iff₀ hpos h1w]
  calc (1 : ℝ) * (1 + ‖w‖) = (1 + ‖w‖) * 1 := by ring
    _ ≤ (1 + ‖w‖) * (1 + ‖w‖) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w]) h1w.le
    _ = (1 + ‖w‖) ^ 2 := by ring
    _ ≤ ((1 / lam + 2) * ‖w + I * (lam : ℂ)‖) ^ 2 :=
        pow_le_pow_left₀ h1w.le hlin 2
    _ = (1 / lam + 2) ^ 2 * ‖w + I * (lam : ℂ)‖ ^ 2 := by ring

private lemma integral_cauchy_pole11 {lam : ℝ} (hlam : 0 < lam) :
    (∫ t : ℝ, ((I * (lam : ℂ) - (t : ℂ)) * (-I * (lam : ℂ) - (t : ℂ)))⁻¹) =
      ((Real.pi / lam : ℝ) : ℂ) := by
  have h := (cauchy_integral_upperHalfPlaneHardy (isInUpperHalfPlaneHardy_inv_add_I_mul hlam)
    (show 0 < (I * (lam : ℂ)).im by simp [hlam])).2
  have hcongr : ∀ t : ℝ,
      ((t : ℂ) + I * (lam : ℂ))⁻¹ / ((t : ℂ) - I * (lam : ℂ)) =
        ((I * (lam : ℂ) - (t : ℂ)) * (-I * (lam : ℂ) - (t : ℂ)))⁻¹ := fun t ↦ by
    have h1 : (t : ℂ) + I * (lam : ℂ) = -(-I * (lam : ℂ) - (t : ℂ)) := by ring
    have h2 : (t : ℂ) - I * (lam : ℂ) = -(I * (lam : ℂ) - (t : ℂ)) := by ring
    rw [h1, h2, div_eq_mul_inv, inv_neg, inv_neg, neg_mul_neg, mul_inv_rev, mul_comm]
  rw [integral_congr_ae (ae_of_all _ hcongr)] at h
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
  have hI : I ≠ 0 := I_ne_zero
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hmul := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ) * I) * z) h
  rw [show (2 * (Real.pi : ℂ) * I) * ((2 * (Real.pi : ℂ) * I)⁻¹ *
      ∫ t : ℝ, ((I * (lam : ℂ) - (t : ℂ)) * (-I * (lam : ℂ) - (t : ℂ)))⁻¹) =
    ∫ t : ℝ, ((I * (lam : ℂ) - (t : ℂ)) * (-I * (lam : ℂ) - (t : ℂ)))⁻¹ by
    field_simp [h2piI]] at hmul
  rw [hmul]
  push_cast
  have hadd : I * (lam : ℂ) + I * (lam : ℂ) = 2 * I * (lam : ℂ) := by ring
  rw [hadd]
  field_simp [hlamC, hI, h2]

private lemma integral_cauchy_pole12 {lam : ℝ} (hlam : 0 < lam) :
    (∫ t : ℝ, ((I * (lam : ℂ) - (t : ℂ)) * (-I * (lam : ℂ) - (t : ℂ)) ^ 2)⁻¹) =
      (Real.pi : ℂ) * I / (2 * (lam : ℂ) ^ 2) := by
  have h := (cauchy_integral_upperHalfPlaneHardy (isInUpperHalfPlaneHardy_inv_add_I_mul_sq hlam)
    (show 0 < (I * (lam : ℂ)).im by simp [hlam])).2
  have hcongr : ∀ t : ℝ,
      (((t : ℂ) + I * (lam : ℂ)) ^ 2)⁻¹ / ((t : ℂ) - I * (lam : ℂ)) =
        -((I * (lam : ℂ) - (t : ℂ)) * (-I * (lam : ℂ) - (t : ℂ)) ^ 2)⁻¹ := fun t ↦ by
    have h1 : ((t : ℂ) + I * (lam : ℂ)) ^ 2 = (-I * (lam : ℂ) - (t : ℂ)) ^ 2 := by ring
    have h2 : (t : ℂ) - I * (lam : ℂ) = -(I * (lam : ℂ) - (t : ℂ)) := by ring
    rw [h1, h2, div_eq_mul_inv, inv_neg, mul_inv_rev, mul_comm, neg_mul, mul_comm]
  rw [integral_congr_ae (ae_of_all _ hcongr), integral_neg] at h
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
  have hI : I ≠ 0 := I_ne_zero
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hmul := congrArg (fun z : ℂ ↦ -(2 * (Real.pi : ℂ) * I) * z) h
  rw [show -(2 * (Real.pi : ℂ) * I) * ((2 * (Real.pi : ℂ) * I)⁻¹ *
      -∫ t : ℝ, ((I * (lam : ℂ) - (t : ℂ)) * (-I * (lam : ℂ) - (t : ℂ)) ^ 2)⁻¹) =
    ∫ t : ℝ, ((I * (lam : ℂ) - (t : ℂ)) * (-I * (lam : ℂ) - (t : ℂ)) ^ 2)⁻¹ by
    field_simp [h2piI]] at hmul
  rw [hmul]
  have hadd : I * (lam : ℂ) + I * (lam : ℂ) = 2 * I * (lam : ℂ) := by ring
  rw [hadd]
  field_simp [hlamC, hI, h2]
  rw [I_sq]

private lemma integral_cauchy_pole21 {lam : ℝ} (hlam : 0 < lam) :
    (∫ t : ℝ, ((I * (lam : ℂ) - (t : ℂ)) ^ 2 * (-I * (lam : ℂ) - (t : ℂ)))⁻¹) =
      -((Real.pi : ℂ) * I / (2 * (lam : ℂ) ^ 2)) := by
  have h := (cauchy_deriv_integral_upperHalfPlaneHardy
    (isInUpperHalfPlaneHardy_inv_add_I_mul hlam)
    (show 0 < (I * (lam : ℂ)).im by simp [hlam])).2
  have hcongr : ∀ t : ℝ,
      ((t : ℂ) + I * (lam : ℂ))⁻¹ / ((t : ℂ) - I * (lam : ℂ)) ^ 2 =
        -((I * (lam : ℂ) - (t : ℂ)) ^ 2 * (-I * (lam : ℂ) - (t : ℂ)))⁻¹ := fun t ↦ by
    have h1 : (t : ℂ) + I * (lam : ℂ) = -(-I * (lam : ℂ) - (t : ℂ)) := by ring
    have h2 : ((t : ℂ) - I * (lam : ℂ)) ^ 2 = (I * (lam : ℂ) - (t : ℂ)) ^ 2 := by ring
    rw [h1, h2, div_eq_mul_inv, inv_neg, mul_inv_rev, mul_comm, mul_neg, mul_comm]
  have hderiv : deriv (fun w : ℂ ↦ (w + I * (lam : ℂ))⁻¹) (I * (lam : ℂ)) =
      -(((2 * I * (lam : ℂ)) ^ 2)⁻¹) := by
    have hne : I * (lam : ℂ) + I * (lam : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hd0 := ((hasDerivAt_id (I * (lam : ℂ))).add_const (I * (lam : ℂ))).inv hne
    have hd : HasDerivAt (fun w : ℂ ↦ (w + I * (lam : ℂ))⁻¹)
        (-1 / (I * (lam : ℂ) + I * (lam : ℂ)) ^ 2) (I * (lam : ℂ)) := hd0
    have hd' : deriv (fun w : ℂ ↦ (w + I * (lam : ℂ))⁻¹) (I * (lam : ℂ)) =
        -1 / (I * (lam : ℂ) + I * (lam : ℂ)) ^ 2 := hd.deriv
    have hadd : I * (lam : ℂ) + I * (lam : ℂ) = 2 * I * (lam : ℂ) := by ring
    rw [hd', hadd, neg_div, one_div]
  rw [integral_congr_ae (ae_of_all _ hcongr), integral_neg, hderiv] at h
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
  have hI : I ≠ 0 := I_ne_zero
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hmul := congrArg (fun z : ℂ ↦ -(2 * (Real.pi : ℂ) * I) * z) h
  rw [show -(2 * (Real.pi : ℂ) * I) * ((2 * (Real.pi : ℂ) * I)⁻¹ *
      -∫ t : ℝ, ((I * (lam : ℂ) - (t : ℂ)) ^ 2 * (-I * (lam : ℂ) - (t : ℂ)))⁻¹) =
    ∫ t : ℝ, ((I * (lam : ℂ) - (t : ℂ)) ^ 2 * (-I * (lam : ℂ) - (t : ℂ)))⁻¹ by
    field_simp [h2piI]] at hmul
  rw [hmul]
  field_simp [hlamC, hI, h2]
  rw [I_sq]; norm_num

private lemma integral_cauchy_pole22 {lam : ℝ} (hlam : 0 < lam) :
    (∫ t : ℝ, ((I * (lam : ℂ) - (t : ℂ)) ^ 2 * (-I * (lam : ℂ) - (t : ℂ)) ^ 2)⁻¹) =
      ((Real.pi / (2 * lam ^ 3) : ℝ) : ℂ) := by
  have h := (cauchy_deriv_integral_upperHalfPlaneHardy
    (isInUpperHalfPlaneHardy_inv_add_I_mul_sq hlam)
    (show 0 < (I * (lam : ℂ)).im by simp [hlam])).2
  have hcongr : ∀ t : ℝ,
      (((t : ℂ) + I * (lam : ℂ)) ^ 2)⁻¹ / ((t : ℂ) - I * (lam : ℂ)) ^ 2 =
        ((I * (lam : ℂ) - (t : ℂ)) ^ 2 * (-I * (lam : ℂ) - (t : ℂ)) ^ 2)⁻¹ := fun t ↦ by
    have h1 : ((t : ℂ) + I * (lam : ℂ)) ^ 2 = (-I * (lam : ℂ) - (t : ℂ)) ^ 2 := by ring
    have h2 : ((t : ℂ) - I * (lam : ℂ)) ^ 2 = (I * (lam : ℂ) - (t : ℂ)) ^ 2 := by ring
    rw [h1, h2, div_eq_mul_inv, mul_inv_rev, mul_comm]
  have hderiv : deriv (fun w : ℂ ↦ ((w + I * (lam : ℂ)) ^ 2)⁻¹) (I * (lam : ℂ)) =
      -(2 * (2 * I * (lam : ℂ))) * (((2 * I * (lam : ℂ)) ^ 2) ^ 2)⁻¹ := by
    have hne : (I * (lam : ℂ) + I * (lam : ℂ)) ^ 2 ≠ 0 := by
      intro h0
      rw [sq, mul_self_eq_zero] at h0
      have := congrArg Complex.im h0; simp at this; linarith
    have hd0 : HasDerivAt (fun w : ℂ ↦ (w + I * (lam : ℂ)) * (w + I * (lam : ℂ)))
        (1 * (I * (lam : ℂ) + I * (lam : ℂ)) + (I * (lam : ℂ) + I * (lam : ℂ)) * 1)
        (I * (lam : ℂ)) :=
      ((hasDerivAt_id (I * (lam : ℂ))).add_const (I * (lam : ℂ))).mul
        ((hasDerivAt_id (I * (lam : ℂ))).add_const (I * (lam : ℂ)))
    have hd1 : HasDerivAt (fun w : ℂ ↦ (w + I * (lam : ℂ)) ^ 2)
        (2 * (I * (lam : ℂ) + I * (lam : ℂ))) (I * (lam : ℂ)) := by
      have hfn : (fun w : ℂ ↦ (w + I * (lam : ℂ)) * (w + I * (lam : ℂ))) =
          fun w : ℂ ↦ (w + I * (lam : ℂ)) ^ 2 := by
        ext w; ring
      have hval : 1 * (I * (lam : ℂ) + I * (lam : ℂ)) + (I * (lam : ℂ) + I * (lam : ℂ)) * 1 =
          2 * (I * (lam : ℂ) + I * (lam : ℂ)) := by ring
      rwa [hfn, hval] at hd0
    have hd2 : HasDerivAt (fun w : ℂ ↦ ((w + I * (lam : ℂ)) ^ 2)⁻¹)
        (-(2 * (I * (lam : ℂ) + I * (lam : ℂ))) / ((I * (lam : ℂ) + I * (lam : ℂ)) ^ 2) ^ 2)
        (I * (lam : ℂ)) :=
      hd1.inv hne
    have hderiv_eq : deriv (fun w : ℂ ↦ ((w + I * (lam : ℂ)) ^ 2)⁻¹) (I * (lam : ℂ)) =
        -(2 * (I * (lam : ℂ) + I * (lam : ℂ))) / ((I * (lam : ℂ) + I * (lam : ℂ)) ^ 2) ^ 2 :=
      hd2.deriv
    have hadd : I * (lam : ℂ) + I * (lam : ℂ) = 2 * I * (lam : ℂ) := by ring
    rw [hderiv_eq, hadd, div_eq_mul_inv]
  rw [integral_congr_ae (ae_of_all _ hcongr), hderiv] at h
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
  have hI : I ≠ 0 := I_ne_zero
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hmul := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ) * I) * z) h
  rw [show (2 * (Real.pi : ℂ) * I) * ((2 * (Real.pi : ℂ) * I)⁻¹ *
      ∫ t : ℝ, ((I * (lam : ℂ) - (t : ℂ)) ^ 2 * (-I * (lam : ℂ) - (t : ℂ)) ^ 2)⁻¹) =
    ∫ t : ℝ, ((I * (lam : ℂ) - (t : ℂ)) ^ 2 * (-I * (lam : ℂ) - (t : ℂ)) ^ 2)⁻¹ by
    field_simp [h2piI]] at hmul
  rw [hmul]
  push_cast
  field_simp [hlamC, hI, h2]
  rw [I_sq]

/-- **Exact $L^2(\mathbb{R})$ norm-square of the remainder $R_n(t, \lambda) - S_n(t; R_n)$**
(Eq. `(1.51)`). -/
theorem integral_norm_sq_rationalTarget_sub_partialSum {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    (∫ t : ℝ, ‖rationalTarget (A : ℂ) (B : ℂ) lam a n (t : ℂ) -
        takenakaMalmquistPartialSum a
          (fun s : ℝ ↦ rationalTarget (A : ℂ) (B : ℂ) lam a n (s : ℂ)) n (t : ℂ)‖ ^ 2) =
      exactInfimumValue A B lam a n := by
  let c₁ : ℂ := ((A : ℂ) * I / (lam : ℂ) +
      ((A : ℂ) + I * (lam : ℂ) * (B : ℂ)) * sigmaSum a n lam) /
    tauPolyVal a n (I * (lam : ℂ))
  let c₂ : ℂ := -((A : ℂ) + I * (lam : ℂ) * (B : ℂ)) / tauPolyVal a n (I * (lam : ℂ))
  let W : ℂ → ℂ := fun z ↦ c₁ / (I * (lam : ℂ) - z) + c₂ / (I * (lam : ℂ) - z) ^ 2
  let Wstar : ℂ → ℂ := fun z ↦
    star c₁ / (-I * (lam : ℂ) - z) + star c₂ / (-I * (lam : ℂ) - z) ^ 2
  let Q : ℂ → ℂ := fun z ↦ (nuPolyVal a n z / tauPolyVal a n z) * Wstar z
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have htau_l : tauPolyVal a n (I * (lam : ℂ)) ≠ 0 :=
    tauPolyVal_ne_zero_of_im_nonneg ha n (by simp [hlam.le])
  have hnu_l : nuPolyVal a n (-(I * (lam : ℂ))) ≠ 0 :=
    nuPolyVal_ne_zero_of_im_nonpos ha n (by simp [hlam.le])
  have hWstar_ofReal : ∀ t : ℝ, Wstar (t : ℂ) = star (W (t : ℂ)) := fun t ↦ by
    simp only [W, Wstar, star_add, star_div₀, star_pow, star_sub, star_mul, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  have hrem_eq : ∀ t : ℝ,
      rationalTarget (A : ℂ) (B : ℂ) lam a n (t : ℂ) -
        takenakaMalmquistPartialSum a
          (fun s : ℝ ↦ rationalTarget (A : ℂ) (B : ℂ) lam a n (s : ℂ)) n (t : ℂ) =
      (1 / (4 * (lam : ℂ) ^ 2)) * (W (t : ℂ) + Q (t : ℂ)) := fun t ↦ by
    rw [rationalTarget_sub_partialSum_ofReal ha (A : ℂ) (B : ℂ) hlam n t]
    have h1 : (1 / (4 * (lam : ℂ) ^ 2 * tauPolyVal a n (I * (lam : ℂ)))) *
          ((I * (A : ℂ)) / ((lam : ℂ) * (I * (lam : ℂ) - (t : ℂ))) -
            ((A : ℂ) + I * (lam : ℂ) * (B : ℂ)) / (I * (lam : ℂ) - (t : ℂ)) ^ 2 +
            ((A : ℂ) + I * (lam : ℂ) * (B : ℂ)) / (I * (lam : ℂ) - (t : ℂ)) * sigmaSum a n lam) =
        (1 / (4 * (lam : ℂ) ^ 2)) * W (t : ℂ) := by
      simp only [W, c₁, c₂]
      field_simp [hlamC, htau_l]
      ring
    have hstarc1 : star c₁ =
        (-(A : ℂ) * I / (lam : ℂ) +
          ((A : ℂ) - I * (lam : ℂ) * (B : ℂ)) * star (sigmaSum a n lam)) /
        nuPolyVal a n (-(I * (lam : ℂ))) := by
      simp only [c₁, star_div₀, star_add, star_mul, star_tauPolyVal_I_mul, Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal]
      ring
    have hstarc2 : star c₂ =
        -((A : ℂ) - I * (lam : ℂ) * (B : ℂ)) / nuPolyVal a n (-(I * (lam : ℂ))) := by
      simp only [c₂, star_div₀, star_neg, star_add, star_mul, star_tauPolyVal_I_mul,
        Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring
    have htau_t : tauPolyVal a n (t : ℂ) ≠ 0 :=
      tauPolyVal_ne_zero_of_im_nonneg ha n (by simp)
    have hne_add : I * (lam : ℂ) + (t : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hne_sub : -I * (lam : ℂ) - (t : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have h2 : (1 / (4 * (lam : ℂ) ^ 2 * nuPolyVal a n (-(I * (lam : ℂ))))) *
          (nuPolyVal a n (t : ℂ) / tauPolyVal a n (t : ℂ)) *
          ((I * (A : ℂ)) / ((lam : ℂ) * (I * (lam : ℂ) + (t : ℂ))) -
            ((A : ℂ) - I * (lam : ℂ) * (B : ℂ)) / (I * (lam : ℂ) + (t : ℂ)) ^ 2 -
            ((A : ℂ) - I * (lam : ℂ) * (B : ℂ)) / (I * (lam : ℂ) + (t : ℂ)) *
              star (sigmaSum a n lam)) =
        (1 / (4 * (lam : ℂ) ^ 2)) * Q (t : ℂ) := by
      simp only [Q, Wstar, hstarc1, hstarc2]
      field_simp [hlamC, hnu_l, htau_t, hne_add, hne_sub]
      ring
    rw [h1, h2, ← mul_add]
  -- Orthogonality ∫ Q(t) * star (W(t)) dt = 0 via H₂(ℂ_+)
  have hQ_ortho : (∫ t : ℝ, Q (t : ℂ) * Wstar (t : ℂ)) = 0 := by
    let H : ℂ → ℂ := fun z ↦ (z - I) * (Q z * Wstar z)
    have hden_tau : ∀ z : ℂ, 0 ≤ z.im → tauPolyVal a n z ≠ 0 :=
      fun z hz ↦ tauPolyVal_ne_zero_of_im_nonneg ha n hz
    have hden_lam : ∀ z : ℂ, 0 ≤ z.im → -I * (lam : ℂ) - z ≠ 0 := by
      intro z hz h0; have := congrArg Complex.im h0; simp at this; linarith
    have hcont : ContinuousOn H {z : ℂ | 0 ≤ z.im} := by
      have hnu_c : ContinuousOn (nuPolyVal a n) {z : ℂ | 0 ≤ z.im} :=
        continuousOn_prod_finset _ _ fun k _ ↦ (continuous_id.sub continuous_const).continuousOn
      have htau_c : ContinuousOn (tauPolyVal a n) {z : ℂ | 0 ≤ z.im} :=
        continuousOn_prod_finset _ _ fun k _ ↦ (continuous_id.sub continuous_const).continuousOn
      have hW_c : ContinuousOn Wstar {z : ℂ | 0 ≤ z.im} :=
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id) hden_lam).add
          (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
            fun z hz ↦ pow_ne_zero 2 (hden_lam z hz))
      exact (continuous_id.sub continuous_const).continuousOn.mul
        (((hnu_c.div htau_c hden_tau).mul hW_c).mul hW_c)
    have hdiff : DifferentiableOn ℂ H {z : ℂ | 0 < z.im} := by
      have hnu_d : DifferentiableOn ℂ (nuPolyVal a n) {z : ℂ | 0 < z.im} :=
        differentiableOn_prod_finset _ _ fun k _ ↦
          differentiableOn_id.sub (differentiableOn_const _)
      have htau_d : DifferentiableOn ℂ (tauPolyVal a n) {z : ℂ | 0 < z.im} :=
        differentiableOn_prod_finset _ _ fun k _ ↦
          differentiableOn_id.sub (differentiableOn_const _)
      have hW_d : DifferentiableOn ℂ Wstar {z : ℂ | 0 < z.im} :=
        ((differentiableOn_const _).div ((differentiableOn_const _).sub differentiableOn_id)
          fun z hz ↦ hden_lam z (le_of_lt hz)).add
          ((differentiableOn_const _).div
            (((differentiableOn_const _).sub differentiableOn_id).pow 2)
            fun z hz ↦ pow_ne_zero 2 (hden_lam z (le_of_lt hz)))
      exact (differentiableOn_id.sub (differentiableOn_const _)).mul
        (((hnu_d.div htau_d fun z hz ↦ hden_tau z (le_of_lt hz)).mul hW_d).mul hW_d)
    let K : ℝ := 1 / lam + 2
    let C0 : ℝ := ‖star c₁‖ * K + ‖star c₂‖ * K ^ 2
    have hH_hardy : IsInUpperHalfPlaneHardy H := by
      refine isInUpperHalfPlaneHardy_of_norm_le_div hcont hdiff (C := C0 ^ 2) fun z hz ↦ ?_
      have hK_pos : 0 < K := by positivity
      have h1z_pos : 0 < 1 + ‖z‖ := by positivity
      have hsub_eq : ‖-I * (lam : ℂ) - z‖ = ‖z + I * (lam : ℂ)‖ := by
        have : -I * (lam : ℂ) - z = -(z + I * (lam : ℂ)) := by ring
        rw [this, norm_neg]
      have hlin : 1 + ‖z‖ ≤ K * ‖-I * (lam : ℂ) - z‖ := by
        rw [hsub_eq]; exact one_add_norm_le_mul_norm_add_I_mul hlam hz
      have hden_pos : 0 < ‖-I * (lam : ℂ) - z‖ := by nlinarith
      have hblaschke_le : ‖nuPolyVal a n z / tauPolyVal a n z‖ ≤ 1 := by
        rw [nuPolyVal_def, tauPolyVal_def, ← Finset.prod_div_distrib, norm_prod]
        exact prod_norm_blaschke_le_one ha n hz
      have hW_le : ‖Wstar z‖ ≤ C0 / (1 + ‖z‖) := by
        have h1 : ‖star c₁ / (-I * (lam : ℂ) - z)‖ ≤ ‖star c₁‖ * K / (1 + ‖z‖) := by
          rw [norm_div, div_le_div_iff₀ hden_pos h1z_pos]
          calc ‖star c₁‖ * (1 + ‖z‖) ≤ ‖star c₁‖ * (K * ‖-I * (lam : ℂ) - z‖) := by gcongr
            _ = ‖star c₁‖ * K * ‖-I * (lam : ℂ) - z‖ := by ring
        have h2 : ‖star c₂ / (-I * (lam : ℂ) - z) ^ 2‖ ≤ ‖star c₂‖ * K ^ 2 / (1 + ‖z‖) := by
          rw [norm_div, norm_pow, div_le_div_iff₀ (sq_pos_of_pos hden_pos) h1z_pos]
          have hsq1 : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ 2 := by
            calc 1 + ‖z‖ = (1 + ‖z‖) * 1 := by ring
              _ ≤ (1 + ‖z‖) * (1 + ‖z‖) :=
                  mul_le_mul_of_nonneg_left (by linarith [norm_nonneg z]) h1z_pos.le
              _ = (1 + ‖z‖) ^ 2 := by ring
          calc ‖star c₂‖ * (1 + ‖z‖)
              ≤ ‖star c₂‖ * (1 + ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left hsq1 (norm_nonneg _)
            _ ≤ ‖star c₂‖ * (K * ‖-I * (lam : ℂ) - z‖) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1z_pos.le hlin 2) (norm_nonneg _)
            _ = ‖star c₂‖ * K ^ 2 * ‖-I * (lam : ℂ) - z‖ ^ 2 := by ring
        calc ‖Wstar z‖ ≤ ‖star c₁ / (-I * (lam : ℂ) - z)‖ +
                ‖star c₂ / (-I * (lam : ℂ) - z) ^ 2‖ := norm_add_le _ _
          _ ≤ ‖star c₁‖ * K / (1 + ‖z‖) + ‖star c₂‖ * K ^ 2 / (1 + ‖z‖) := add_le_add h1 h2
          _ = C0 / (1 + ‖z‖) := by simp only [C0]; ring
      have hC0_nonneg : 0 ≤ C0 := by positivity
      have hzI_le : ‖z - I‖ ≤ 1 + ‖z‖ := by
        calc ‖z - I‖ ≤ ‖z‖ + ‖I‖ := norm_sub_le z I
          _ = 1 + ‖z‖ := by simp [add_comm]
      have hQW_le : ‖nuPolyVal a n z / tauPolyVal a n z‖ * ‖Wstar z‖ * ‖Wstar z‖ ≤
          C0 ^ 2 / (1 + ‖z‖) ^ 2 := by
        calc ‖nuPolyVal a n z / tauPolyVal a n z‖ * ‖Wstar z‖ * ‖Wstar z‖
            ≤ 1 * (C0 / (1 + ‖z‖)) * (C0 / (1 + ‖z‖)) := by gcongr
          _ = C0 ^ 2 / (1 + ‖z‖) ^ 2 := by field_simp [h1z_pos.ne']
      calc ‖H z‖ = ‖z - I‖ * (‖nuPolyVal a n z / tauPolyVal a n z‖ * ‖Wstar z‖ * ‖Wstar z‖) := by
            simp only [H, Q, norm_mul]
        _ ≤ (1 + ‖z‖) * (C0 ^ 2 / (1 + ‖z‖) ^ 2) := by gcongr
        _ = C0 ^ 2 / (1 + ‖z‖) := by field_simp [h1z_pos.ne']
    exact integral_real_eq_zero_of_isInUpperHalfPlaneHardy_mul_sub_I hH_hardy
  -- Integrability and algebraic expansion of W(t) * Wstar(t)
  let p11 : ℝ → ℂ := fun t ↦ ((I * (lam : ℂ) - (t : ℂ)) * (-I * (lam : ℂ) - (t : ℂ)))⁻¹
  let p12 : ℝ → ℂ := fun t ↦ ((I * (lam : ℂ) - (t : ℂ)) * (-I * (lam : ℂ) - (t : ℂ)) ^ 2)⁻¹
  let p21 : ℝ → ℂ := fun t ↦ ((I * (lam : ℂ) - (t : ℂ)) ^ 2 * (-I * (lam : ℂ) - (t : ℂ)))⁻¹
  let p22 : ℝ → ℂ := fun t ↦ ((I * (lam : ℂ) - (t : ℂ)) ^ 2 * (-I * (lam : ℂ) - (t : ℂ)) ^ 2)⁻¹
  have hp11_int : Integrable p11 :=
    (cauchy_integral_upperHalfPlaneHardy (isInUpperHalfPlaneHardy_inv_add_I_mul hlam)
      (show 0 < (I * (lam : ℂ)).im by simp [hlam])).1.congr
      (ae_of_all _ fun t ↦ by
        simp only [p11]
        have h1 : (t : ℂ) + I * (lam : ℂ) = -(-I * (lam : ℂ) - (t : ℂ)) := by ring
        have h2 : (t : ℂ) - I * (lam : ℂ) = -(I * (lam : ℂ) - (t : ℂ)) := by ring
        rw [h1, h2, div_eq_mul_inv, inv_neg, inv_neg, neg_mul_neg, mul_inv_rev, mul_comm])
  have hp12_int : Integrable p12 :=
    (cauchy_integral_upperHalfPlaneHardy (isInUpperHalfPlaneHardy_inv_add_I_mul_sq hlam)
      (show 0 < (I * (lam : ℂ)).im by simp [hlam])).1.neg.congr
      (ae_of_all _ fun t ↦ by
        simp only [Pi.neg_apply, p12]
        have h1 : ((t : ℂ) + I * (lam : ℂ)) ^ 2 = (-I * (lam : ℂ) - (t : ℂ)) ^ 2 := by ring
        have h2 : (t : ℂ) - I * (lam : ℂ) = -(I * (lam : ℂ) - (t : ℂ)) := by ring
        rw [h1, h2, div_eq_mul_inv, inv_neg, mul_inv_rev, mul_comm, neg_mul, mul_comm, neg_neg])
  have hp21_int : Integrable p21 :=
    (cauchy_deriv_integral_upperHalfPlaneHardy (isInUpperHalfPlaneHardy_inv_add_I_mul hlam)
      (show 0 < (I * (lam : ℂ)).im by simp [hlam])).1.neg.congr
      (ae_of_all _ fun t ↦ by
        simp only [Pi.neg_apply, p21]
        have h1 : (t : ℂ) + I * (lam : ℂ) = -(-I * (lam : ℂ) - (t : ℂ)) := by ring
        have h2 : ((t : ℂ) - I * (lam : ℂ)) ^ 2 = (I * (lam : ℂ) - (t : ℂ)) ^ 2 := by ring
        rw [h1, h2, div_eq_mul_inv, inv_neg, mul_inv_rev, mul_comm, mul_neg, mul_comm, neg_neg])
  have hp22_int : Integrable p22 :=
    (cauchy_deriv_integral_upperHalfPlaneHardy (isInUpperHalfPlaneHardy_inv_add_I_mul_sq hlam)
      (show 0 < (I * (lam : ℂ)).im by simp [hlam])).1.congr
      (ae_of_all _ fun t ↦ by
        simp only [p22]
        have h1 : ((t : ℂ) + I * (lam : ℂ)) ^ 2 = (-I * (lam : ℂ) - (t : ℂ)) ^ 2 := by ring
        have h2 : ((t : ℂ) - I * (lam : ℂ)) ^ 2 = (I * (lam : ℂ) - (t : ℂ)) ^ 2 := by ring
        rw [h1, h2, div_eq_mul_inv, mul_inv_rev, mul_comm])
  have hWW_expand : ∀ t : ℝ, W (t : ℂ) * Wstar (t : ℂ) =
      (c₁ * star c₁) * p11 t + (c₁ * star c₂) * p12 t +
        (c₂ * star c₁) * p21 t + (c₂ * star c₂) * p22 t := fun t ↦ by
    simp only [W, Wstar, p11, p12, p21, p22, div_eq_mul_inv, mul_inv]
    ring
  have hWW_int_eval : (∫ t : ℝ, W (t : ℂ) * Wstar (t : ℂ)) =
      (c₁ * star c₁) * ((Real.pi / lam : ℝ) : ℂ) +
        (c₁ * star c₂) * ((Real.pi : ℂ) * I / (2 * (lam : ℂ) ^ 2)) +
        (c₂ * star c₁) * (-((Real.pi : ℂ) * I / (2 * (lam : ℂ) ^ 2))) +
        (c₂ * star c₂) * ((Real.pi / (2 * lam ^ 3) : ℝ) : ℂ) := by
    rw [integral_congr_ae (ae_of_all _ hWW_expand)]
    have h1 := integral_add
      (((hp11_int.const_mul (c₁ * star c₁)).add (hp12_int.const_mul (c₁ * star c₂))).add
        (hp21_int.const_mul (c₂ * star c₁)))
      (hp22_int.const_mul (c₂ * star c₂))
    have h2 := integral_add
      ((hp11_int.const_mul (c₁ * star c₁)).add (hp12_int.const_mul (c₁ * star c₂)))
      (hp21_int.const_mul (c₂ * star c₁))
    have h3 := integral_add
      (hp11_int.const_mul (c₁ * star c₁))
      (hp12_int.const_mul (c₁ * star c₂))
    simp only [Pi.add_apply] at h1 h2 h3
    rw [h1, h2, h3, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_cauchy_pole11 hlam, integral_cauchy_pole12 hlam,
      integral_cauchy_pole21 hlam, integral_cauchy_pole22 hlam]
  have hWW_int : Integrable (fun t : ℝ ↦ W (t : ℂ) * Wstar (t : ℂ)) := by
    refine (((hp11_int.const_mul _).add (hp12_int.const_mul _)).add
      (hp21_int.const_mul _)).add (hp22_int.const_mul _) |>.congr
      (ae_of_all _ fun t ↦ (hWW_expand t).symm)
  have hQW_int : Integrable (fun t : ℝ ↦ Q (t : ℂ) * Wstar (t : ℂ)) := by
    have hdom : Integrable (fun t : ℝ ↦ ‖W (t : ℂ) * Wstar (t : ℂ)‖) := hWW_int.norm
    refine hdom.mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · have hcont_t : Continuous (fun t : ℝ ↦ Q (t : ℂ) * Wstar (t : ℂ)) := by
        have hnu_c : Continuous (fun t : ℝ ↦ nuPolyVal a n (t : ℂ)) :=
          continuous_prod_finset _ _ fun k _ ↦ Complex.continuous_ofReal.sub continuous_const
        have htau_c : Continuous (fun t : ℝ ↦ tauPolyVal a n (t : ℂ)) :=
          continuous_prod_finset _ _ fun k _ ↦ Complex.continuous_ofReal.sub continuous_const
        have hW_c : Continuous (fun t : ℝ ↦ Wstar (t : ℂ)) :=
          (continuous_const.div (continuous_const.sub Complex.continuous_ofReal) fun t ↦ by
            intro h0; have := congrArg Complex.im h0; simp at this; linarith).add
            (continuous_const.div ((continuous_const.sub Complex.continuous_ofReal).pow 2)
              fun t ↦ pow_ne_zero 2 fun h0 ↦ by
                have := congrArg Complex.im h0; simp at this; linarith)
        exact ((hnu_c.div htau_c fun t ↦
          tauPolyVal_ne_zero_of_im_nonneg ha n (by simp)).mul hW_c).mul hW_c
      exact hcont_t.aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_div, ← star_tauPolyVal_ofReal, norm_star,
        div_self (norm_ne_zero_iff.mpr (tauPolyVal_ne_zero_of_im_nonneg ha n (by simp))),
        one_mul, norm_mul, hWstar_ofReal, norm_star]
  -- Pointwise norm-square relation: ‖W + Q‖^2 = 2 * Re(W * Wstar + Q * Wstar)
  have hpt_norm : ∀ t : ℝ,
      ‖rationalTarget (A : ℂ) (B : ℂ) lam a n (t : ℂ) -
          takenakaMalmquistPartialSum a
            (fun s : ℝ ↦ rationalTarget (A : ℂ) (B : ℂ) lam a n (s : ℂ)) n (t : ℂ)‖ ^ 2 =
        (1 / (16 * lam ^ 4)) *
          (2 * (W (t : ℂ) * Wstar (t : ℂ) + Q (t : ℂ) * Wstar (t : ℂ)).re) := fun t ↦ by
    rw [hrem_eq t, norm_mul, mul_pow]
    have hcoeff : ‖(1 / (4 * (lam : ℂ) ^ 2))‖ ^ 2 = 1 / (16 * lam ^ 4) := by
      have : (1 / (4 * (lam : ℂ) ^ 2)) = (((1 / (4 * lam ^ 2) : ℝ) : ℂ)) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    rw [hcoeff]
    congr 1
    have hQnorm : ‖Q (t : ℂ)‖ ^ 2 = ‖W (t : ℂ)‖ ^ 2 := by
      simp only [Q, norm_mul, norm_div, ← star_tauPolyVal_ofReal, norm_star]
      rw [div_self (norm_ne_zero_iff.mpr (tauPolyVal_ne_zero_of_im_nonneg ha n (by simp))),
        one_mul, hWstar_ofReal, norm_star]
    have hWWre : (W (t : ℂ) * Wstar (t : ℂ)).re = ‖W (t : ℂ)‖ ^ 2 := by
      rw [hWstar_ofReal, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    have hnorm_add : ‖W (t : ℂ) + Q (t : ℂ)‖ ^ 2 =
        ‖W (t : ℂ)‖ ^ 2 + ‖Q (t : ℂ)‖ ^ 2 + 2 * (Q (t : ℂ) * star (W (t : ℂ))).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
      congr 1
      simp only [Complex.star_def, mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hnorm_add, hQnorm, add_re, hWWre, hWstar_ofReal]
    ring
  rw [integral_congr_ae (ae_of_all _ hpt_norm), integral_const_mul, integral_const_mul]
  have hre_int : (∫ t : ℝ, (W (t : ℂ) * Wstar (t : ℂ) + Q (t : ℂ) * Wstar (t : ℂ)).re) =
      ((∫ t : ℝ, (W (t : ℂ) * Wstar (t : ℂ) + Q (t : ℂ) * Wstar (t : ℂ)))).re := by
    have hc := Complex.reCLM.integral_comp_comm (hWW_int.add hQW_int)
    simpa only [Complex.reCLM_apply, Pi.add_apply] using hc
  rw [hre_int, integral_add hWW_int hQW_int, hQ_ortho, add_zero, hWW_int_eval]
  -- Evaluate the real part of the quadratic form in c₁, c₂
  have htau_normSq : Complex.normSq (tauPolyVal a n (I * (lam : ℂ))) = muProd a n lam :=
    normSq_tauPolyVal_I_mul a n lam
  have hmu_pos : 0 < muProd a n lam := muProd_pos ha n hlam
  have hden : tauPolyVal a n (I * (lam : ℂ)) * star (tauPolyVal a n (I * (lam : ℂ))) =
      ((muProd a n lam : ℝ) : ℂ) := by
    simp only [Complex.star_def]
    rw [Complex.mul_conj, htau_normSq]
  have h_quad_form :
      ((c₁ * star c₁) * ((Real.pi / lam : ℝ) : ℂ) +
        (c₁ * star c₂) * ((Real.pi : ℂ) * I / (2 * (lam : ℂ) ^ 2)) +
        (c₂ * star c₁) * (-((Real.pi : ℂ) * I / (2 * (lam : ℂ) ^ 2))) +
        (c₂ * star c₂) * ((Real.pi / (2 * lam ^ 3) : ℝ) : ℂ)).re =
      (Real.pi / (lam ^ 3 * muProd a n lam)) *
        ((5 * A ^ 2 + lam ^ 2 * B ^ 2) / 2 +
          2 * A * lam ^ 2 * B * sigmaRe a n lam +
          (3 * A ^ 2 + lam ^ 2 * B ^ 2) * lam * sigmaIm a n lam +
          (A ^ 2 + lam ^ 2 * B ^ 2) * lam ^ 2 *
            ((sigmaRe a n lam) ^ 2 + (sigmaIm a n lam) ^ 2)) := by
    let num1 : ℂ := (A : ℂ) * I / (lam : ℂ) +
      ((A : ℂ) + I * (lam : ℂ) * (B : ℂ)) * sigmaSum a n lam
    let num2 : ℂ := -((A : ℂ) + I * (lam : ℂ) * (B : ℂ))
    have hc1_eq : c₁ = num1 / tauPolyVal a n (I * (lam : ℂ)) := rfl
    have hc2_eq : c₂ = num2 / tauPolyVal a n (I * (lam : ℂ)) := rfl
    have hterm1 : (c₁ * star c₁) * ((Real.pi / lam : ℝ) : ℂ) =
        ((num1 * star num1) * ((Real.pi / lam : ℝ) : ℂ)) / ((muProd a n lam : ℝ) : ℂ) := by
      rw [hc1_eq, star_div₀, div_mul_div_comm, hden, div_mul_eq_mul_div]
    have hterm2 : (c₁ * star c₂) * ((Real.pi : ℂ) * I / (2 * (lam : ℂ) ^ 2)) =
        ((num1 * star num2) * ((Real.pi : ℂ) * I / (2 * (lam : ℂ) ^ 2))) /
          ((muProd a n lam : ℝ) : ℂ) := by
      rw [hc1_eq, hc2_eq, star_div₀, div_mul_div_comm, hden, div_mul_eq_mul_div]
    have hterm3 : (c₂ * star c₁) * (-((Real.pi : ℂ) * I / (2 * (lam : ℂ) ^ 2))) =
        ((num2 * star num1) * (-((Real.pi : ℂ) * I / (2 * (lam : ℂ) ^ 2)))) /
          ((muProd a n lam : ℝ) : ℂ) := by
      rw [hc1_eq, hc2_eq, star_div₀, div_mul_div_comm, hden, div_mul_eq_mul_div]
    have hterm4 : (c₂ * star c₂) * ((Real.pi / (2 * lam ^ 3) : ℝ) : ℂ) =
        ((num2 * star num2) * ((Real.pi / (2 * lam ^ 3) : ℝ) : ℂ)) /
          ((muProd a n lam : ℝ) : ℂ) := by
      rw [hc2_eq, star_div₀, div_mul_div_comm, hden, div_mul_eq_mul_div]
    rw [hterm1, hterm2, hterm3, hterm4, ← add_div, ← add_div, ← add_div, div_ofReal_re]
    have hpi1 : ((Real.pi : ℂ) * I / (2 * (lam : ℂ) ^ 2)) =
        I * (((Real.pi / (2 * lam ^ 2) : ℝ) : ℂ)) := by
      push_cast; field_simp [hlamC]
    rw [hpi1]
    dsimp only [num1, num2]
    simp only [add_re, neg_re, mul_re, div_ofReal_re, add_im, neg_im, mul_im,
      div_ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, I_re, I_im, re_sigmaSum, im_sigmaSum]
    field_simp [hlam.ne', hmu_pos.ne']
    ring
  rw [h_quad_form]
  simp only [exactInfimumValue_def]
  field_simp [hlam.ne', hmu_pos.ne']
  ring

end BoundaryAndNormSq


end Papers.arxiv_2310_13531
