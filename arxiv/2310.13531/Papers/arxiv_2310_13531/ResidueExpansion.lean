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

public import Papers.arxiv_2310_13531.TakenakaMalmquist
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Residue Expansion and Explicit Formulas for the Extremal Polynomial $T_{n-1}(z; \lambda)$

This module formalizes Section 2 (through Lemma 2.2) of V. V. Savchuk, S. O. Chaichenko, and
A. L. Shidlich, *"Extremal problems of weighted approximation on the real axis"*
(`arXiv:2310.13531v1`):

* Pole polynomials $\nu_n(z) = \prod_{k < n} (z - a_k)$ and
  $\tau_n(z) = \prod_{k < n} (z - \overline{a_k})$ (Eq. `(2.1)`).
* The rational target function $R_n(z, \lambda) = \frac{A + Bz}{(z^2 + \lambda^2)^2 \tau_n(z)}$
  (Eq. `(2.2)`) and the pole sum
  $\Sigma_{n,\lambda} = \sum_{k < n}
  \frac{a_k + \mathrm{i}\lambda}{\alpha_k^2 + (\beta_k + \lambda)^2}$
  (Eq. `(2.4)`).
* **Lemma 2.1 (`lemma-R-S`, Eq. `(2.3)`)**: exact remainder formula for
  $R_n(z, \lambda) - S_n(z; R_n)$ for all $z \in \mathbb{C}_+$, proved via Theorem 1.1 and upper-
  and lower-half-plane Cauchy integral formulas.
* **Lemma 2.2 (`lemma-r-T`, Eq. `(2.16)`–`(2.19)`)**: exact remainder formula for
  $\frac{A + Bz}{(z^2 + \lambda^2)^2} - T_{n-1}(z; \lambda)$ and the explicit polynomial
  expression for $T_{n-1}(z; \lambda)$ in terms of $L_{n-1}$ and $M_{n-2}$ (including the
  boundary terms $-(\pm\mathrm{i}\lambda - z)^{-1}$ for pole cancellation; see
  `README.md#formalization-notes`),
  together with the corresponding `ℂ[X]` polynomial of degree strictly less than `n`.
-/

open scoped Topology
open Complex Filter MeasureTheory Set Polynomial

@[expose] public section

namespace Papers.arxiv_2310_13531

/-! ### 1. Definitions of $\nu_n$, $\tau_n$, $R_n$, $\Sigma_{n,\lambda}$, $T_{n-1}$, $L_{n-1}$,
and $M_{n-2}$ -/

section Section2Defs

/-- The numerator pole polynomial $\nu_n(z) = \prod_{k < n} (z - a_k)$ (Eq. `(2.1)`). -/
def nuPolyVal (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n, (z - a k)

/-- Definitional unfolding of `nuPolyVal`. -/
theorem nuPolyVal_def (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    nuPolyVal a n z = ∏ k ∈ Finset.range n, (z - a k) :=
  rfl

/-- The denominator pole polynomial $\tau_n(z) = \prod_{k < n} (z - \overline{a_k})$
(Eq. `(2.1)`). -/
def tauPolyVal (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n, (z - star (a k))

/-- Definitional unfolding of `tauPolyVal`. -/
theorem tauPolyVal_def (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    tauPolyVal a n z = ∏ k ∈ Finset.range n, (z - star (a k)) :=
  rfl

/-- The rational approximation target kernel $\frac{A + Bz}{(z^2 + \lambda^2)^2}$. -/
noncomputable def weightedKernel (A B : ℂ) (lam : ℝ) (z : ℂ) : ℂ :=
  (A + B * z) / (z ^ 2 + (lam : ℂ) ^ 2) ^ 2

/-- Definitional unfolding of `weightedKernel`. -/
theorem weightedKernel_def (A B : ℂ) (lam : ℝ) (z : ℂ) :
    weightedKernel A B lam z = (A + B * z) / (z ^ 2 + (lam : ℂ) ^ 2) ^ 2 :=
  rfl

/-- The weighted rational function
$R_n(z, \lambda) = \frac{A + Bz}{(z^2 + \lambda^2)^2 \tau_n(z)}$ (Eq. `(2.2)`). -/
noncomputable def rationalTarget (A B : ℂ) (lam : ℝ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (A + B * z) / ((z ^ 2 + (lam : ℂ) ^ 2) ^ 2 * tauPolyVal a n z)

/-- Definitional unfolding of `rationalTarget`. -/
theorem rationalTarget_def (A B : ℂ) (lam : ℝ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    rationalTarget A B lam a n z =
      (A + B * z) / ((z ^ 2 + (lam : ℂ) ^ 2) ^ 2 * tauPolyVal a n z) :=
  rfl

/-- The pole-parameter sum
$\Sigma_{n,\lambda} = \sum_{k < n}
\frac{a_k + \mathrm{i}\lambda}{\alpha_k^2 + (\beta_k + \lambda)^2}$
where $a_k = \alpha_k + \mathrm{i}\beta_k$ (Eq. `(2.4)`). -/
noncomputable def sigmaSum (a : ℕ → ℂ) (n : ℕ) (lam : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n,
    (a k + I * (lam : ℂ)) / (((a k).re ^ 2 + ((a k).im + lam) ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `sigmaSum`. -/
theorem sigmaSum_def (a : ℕ → ℂ) (n : ℕ) (lam : ℝ) :
    sigmaSum a n lam =
      ∑ k ∈ Finset.range n,
        (a k + I * (lam : ℂ)) / (((a k).re ^ 2 + ((a k).im + lam) ^ 2 : ℝ) : ℂ) :=
  rfl

/-- The extremal polynomial value $T_{n-1}(z; \lambda) := \tau_n(z) S_n(z; R_n)$
(Eq. `(2.16)`). -/
noncomputable def extremalPolyVal (A B : ℂ) (lam : ℝ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  tauPolyVal a n z *
    takenakaMalmquistPartialSum a (fun t : ℝ ↦ rationalTarget A B lam a n (t : ℂ)) n z

/-- Definitional unfolding of `extremalPolyVal`. -/
theorem extremalPolyVal_def (A B : ℂ) (lam : ℝ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    extremalPolyVal A B lam a n z =
      tauPolyVal a n z *
        takenakaMalmquistPartialSum a (fun t : ℝ ↦ rationalTarget A B lam a n (t : ℂ)) n z :=
  rfl

/-- The divided-difference polynomial $L_{n-1}(z; w)$ (Eq. `(2.17)`, with denominator
$(w - z)\nu_n(w)$ on $\mathbb{C}_-$). -/
noncomputable def lagrangeKernelL (a : ℕ → ℂ) (n : ℕ) (z w : ℂ) : ℂ :=
  if w.im < 0 then
    (nuPolyVal a n w - nuPolyVal a n z) / ((w - z) * nuPolyVal a n w)
  else
    (tauPolyVal a n w - tauPolyVal a n z) / ((w - z) * tauPolyVal a n w)

/-- Definitional unfolding of `lagrangeKernelL`. -/
theorem lagrangeKernelL_def (a : ℕ → ℂ) (n : ℕ) (z w : ℂ) :
    lagrangeKernelL a n z w =
      if w.im < 0 then
        (nuPolyVal a n w - nuPolyVal a n z) / ((w - z) * nuPolyVal a n w)
      else
        (tauPolyVal a n w - tauPolyVal a n z) / ((w - z) * tauPolyVal a n w) :=
  rfl

/-- The second-order divided-difference kernel $M_{n-2}(z; w)$ (Eq. `(2.18)`). -/
noncomputable def quadKernelM (a : ℕ → ℂ) (n : ℕ) (z w : ℂ) : ℂ :=
  if w.im < 0 then
    (nuPolyVal a n w - nuPolyVal a n z) / ((w - z) ^ 2 * nuPolyVal a n w)
  else
    (tauPolyVal a n w - tauPolyVal a n z) / ((w - z) ^ 2 * tauPolyVal a n w)

/-- Definitional unfolding of `quadKernelM`. -/
theorem quadKernelM_def (a : ℕ → ℂ) (n : ℕ) (z w : ℂ) :
    quadKernelM a n z w =
      if w.im < 0 then
        (nuPolyVal a n w - nuPolyVal a n z) / ((w - z) ^ 2 * nuPolyVal a n w)
      else
        (tauPolyVal a n w - tauPolyVal a n z) / ((w - z) ^ 2 * tauPolyVal a n w) :=
  rfl

end Section2Defs

/-! ### 2. Algebraic & Conjugation Properties of $\nu_n$, $\tau_n$, and $\Sigma_{n,\lambda}$ -/

section AlgebraicPrelims

@[simp]
theorem nuPolyVal_zero (a : ℕ → ℂ) (z : ℂ) : nuPolyVal a 0 z = 1 := by
  simp [nuPolyVal_def]

@[simp]
theorem tauPolyVal_zero (a : ℕ → ℂ) (z : ℂ) : tauPolyVal a 0 z = 1 := by
  simp [tauPolyVal_def]

theorem nuPolyVal_succ (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    nuPolyVal a (n + 1) z = nuPolyVal a n z * (z - a n) := by
  simp [nuPolyVal_def, Finset.prod_range_succ]

theorem tauPolyVal_succ (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    tauPolyVal a (n + 1) z = tauPolyVal a n z * (z - star (a n)) := by
  simp [tauPolyVal_def, Finset.prod_range_succ]

theorem nuPolyVal_ne_zero_of_im_nonpos {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (n : ℕ) {z : ℂ} (hz : z.im ≤ 0) : nuPolyVal a n z ≠ 0 := by
  rw [nuPolyVal_def, Finset.prod_ne_zero_iff]
  intro k _
  exact sub_ne_zero_of_im_nonpos (ha k) hz

theorem tauPolyVal_ne_zero_of_im_nonneg {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) : tauPolyVal a n z ≠ 0 := by
  rw [tauPolyVal_def, Finset.prod_ne_zero_iff]
  intro k _
  exact sub_star_ne_zero_of_im_nonneg (ha k) hz

theorem star_nuPolyVal_ofReal (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    star (nuPolyVal a n (t : ℂ)) = tauPolyVal a n (t : ℂ) := by
  simp only [nuPolyVal_def, tauPolyVal_def, star_prod, star_sub, Complex.star_def,
    Complex.conj_ofReal]

theorem star_tauPolyVal_ofReal (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    star (tauPolyVal a n (t : ℂ)) = nuPolyVal a n (t : ℂ) := by
  rw [← star_nuPolyVal_ofReal, star_star]

/-- Factorization $B_n(z) = \left(\prod_{k < n} \chi_k\right) \frac{\nu_n(z)}{\tau_n(z)}$. -/
theorem blaschkeProd_eq_mul_nu_div_tau (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    blaschkeProd a n z =
      (∏ k ∈ Finset.range n, blaschkeChi a k) * (nuPolyVal a n z / tauPolyVal a n z) := by
  rw [blaschkeProd_def, nuPolyVal_def, tauPolyVal_def, Finset.prod_mul_distrib,
    Finset.prod_div_distrib]

/-- Pointwise boundary simplification in Eq. `(2.13)`:
$\overline{B_n(t)} R_n(t, \lambda) =
\left(\prod_{k < n} \overline{\chi_k}\right) \frac{A + Bt}{(t^2 + \lambda^2)^2 \nu_n(t)}$. -/
theorem star_blaschkeProd_mul_rationalTarget_ofReal {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B : ℂ) (lam : ℝ) (n : ℕ) (t : ℝ) :
    star (blaschkeProd a n (t : ℂ)) * rationalTarget A B lam a n (t : ℂ) =
      (∏ k ∈ Finset.range n, star (blaschkeChi a k)) *
        ((A + B * (t : ℂ)) / (((t : ℂ) ^ 2 + (lam : ℂ) ^ 2) ^ 2 * nuPolyVal a n (t : ℂ))) := by
  have htau : tauPolyVal a n (t : ℂ) ≠ 0 := tauPolyVal_ne_zero_of_im_nonneg ha n (by simp)
  have hnu : nuPolyVal a n (t : ℂ) ≠ 0 := nuPolyVal_ne_zero_of_im_nonpos ha n (by simp)
  rw [blaschkeProd_eq_mul_nu_div_tau a n (t : ℂ), rationalTarget_def, star_mul, star_div₀,
    star_nuPolyVal_ofReal, star_tauPolyVal_ofReal, star_prod]
  field_simp [htau, hnu]

/-- Identity `(2.9)` for each summand of $\Sigma_{n,\lambda}$:
$\frac{1}{\mathrm{i}\lambda - \overline{a_k}} =
-\frac{a_k + \mathrm{i}\lambda}{\alpha_k^2 + (\beta_k + \lambda)^2}$. -/
theorem inv_I_mul_sub_star_eq (w : ℂ) (lam : ℝ) (hden : I * (lam : ℂ) - star w ≠ 0) :
    (I * (lam : ℂ) - star w)⁻¹ =
      -((w + I * (lam : ℂ)) / (((w.re ^ 2 + (w.im + lam) ^ 2 : ℝ) : ℂ))) := by
  have hre : ((w.re ^ 2 + (w.im + lam) ^ 2 : ℝ) : ℂ) =
      (w + I * (lam : ℂ)) * (star w - I * (lam : ℂ)) := by
    apply Complex.ext <;> simp [sq] <;> ring
  have hden2 : star w - I * (lam : ℂ) ≠ 0 := by
    intro h0; apply hden; linear_combination -h0
  rw [hre, div_mul_cancel_left₀ _]
  · rw [← inv_neg, neg_sub]
  · intro h0
    apply hden2
    have hconj := congrArg star h0
    simpa [mul_comm, sub_eq_add_neg] using hconj

/-- Sum identity $\sum_{k < n} \frac{1}{\mathrm{i}\lambda - \overline{a_k}} =
-\Sigma_{n,\lambda}$. -/
theorem sum_inv_I_mul_sub_star_eq {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∑ k ∈ Finset.range n, (I * (lam : ℂ) - star (a k))⁻¹) = -sigmaSum a n lam := by
  rw [sigmaSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hden : I * (lam : ℂ) - star (a k) ≠ 0 := by
    refine sub_star_ne_zero_of_im_nonneg (ha k) ?_
    simp [hlam.le]
  exact inv_I_mul_sub_star_eq (a k) lam hden

/-- Conjugate identity `(2.14)`:
$\sum_{k < n} \frac{1}{\mathrm{i}\lambda + a_k} = \overline{\Sigma_{n,\lambda}}$. -/
theorem sum_inv_I_mul_add_eq {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∑ k ∈ Finset.range n, (I * (lam : ℂ) + a k)⁻¹) = star (sigmaSum a n lam) := by
  have h : (∑ k ∈ Finset.range n, (-I * (lam : ℂ) - a k)⁻¹) = -star (sigmaSum a n lam) := by
    simpa [mul_comm] using congrArg star (sum_inv_I_mul_sub_star_eq ha n hlam)
  have h1 : (∑ k ∈ Finset.range n, (-I * (lam : ℂ) - a k)⁻¹) =
      -(∑ k ∈ Finset.range n, (I * (lam : ℂ) + a k)⁻¹) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd : -I * (lam : ℂ) - a k = -(I * (lam : ℂ) + a k) := by ring
    rw [hd, inv_neg]
  rw [h1] at h
  exact neg_inj.mp h

/-- Logarithmic derivative of `tauPolyVal` at `w` when `∀ k < n, w ≠ star (a k)`. -/
theorem hasDerivAt_tauPolyVal (a : ℕ → ℂ) (n : ℕ) {w : ℂ} (hw : ∀ k < n, w ≠ star (a k)) :
    HasDerivAt (tauPolyVal a n)
      (tauPolyVal a n w * ∑ k ∈ Finset.range n, (w - star (a k))⁻¹) w := by
  induction n with
  | zero =>
    simp only [tauPolyVal_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
    exact hasDerivAt_const w 1
  | succ n ih =>
    have hw_n : ∀ k < n, w ≠ star (a k) := fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)
    have hlin : HasDerivAt (fun z : ℂ ↦ z - star (a n)) 1 w :=
      (hasDerivAt_id w).sub_const _
    have hmul := (ih hw_n).mul hlin
    change HasDerivAt (fun z : ℂ ↦ tauPolyVal a n z * (z - star (a n))) _ w at hmul
    have hfun : (fun z : ℂ ↦ tauPolyVal a n z * (z - star (a n))) = tauPolyVal a (n + 1) := by
      ext z; exact (tauPolyVal_succ a n z).symm
    rw [hfun] at hmul
    convert hmul using 1
    rw [tauPolyVal_succ, Finset.sum_range_succ, mul_add, mul_one]
    have hne : w - star (a n) ≠ 0 := sub_ne_zero.mpr (hw n (Nat.lt_succ_self n))
    field_simp [hne]

/-- Logarithmic derivative of `nuPolyVal` at `w` when `∀ k < n, w ≠ a k`. -/
theorem hasDerivAt_nuPolyVal (a : ℕ → ℂ) (n : ℕ) {w : ℂ} (hw : ∀ k < n, w ≠ a k) :
    HasDerivAt (nuPolyVal a n)
      (nuPolyVal a n w * ∑ k ∈ Finset.range n, (w - a k)⁻¹) w := by
  induction n with
  | zero =>
    simp only [nuPolyVal_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
    exact hasDerivAt_const w 1
  | succ n ih =>
    have hw_n : ∀ k < n, w ≠ a k := fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)
    have hlin : HasDerivAt (fun z : ℂ ↦ z - a n) 1 w :=
      (hasDerivAt_id w).sub_const _
    have hmul := (ih hw_n).mul hlin
    change HasDerivAt (fun z : ℂ ↦ nuPolyVal a n z * (z - a n)) _ w at hmul
    have hfun : (fun z : ℂ ↦ nuPolyVal a n z * (z - a n)) = nuPolyVal a (n + 1) := by
      ext z; exact (nuPolyVal_succ a n z).symm
    rw [hfun] at hmul
    convert hmul using 1
    rw [nuPolyVal_succ, Finset.sum_range_succ, mul_add, mul_one]
    have hne : w - a n ≠ 0 := sub_ne_zero.mpr (hw n (Nat.lt_succ_self n))
    field_simp [hne]

end AlgebraicPrelims

/-! ### 3. Hardy Membership and Cauchy Residue Evaluations for $R_n$ and $U_n$ -/

section ResidueEvaluations

private lemma continuous_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∏ i ∈ s, f i t) := by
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

private lemma differentiableOn_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {S : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) S) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun z ↦ ∏ j ∈ insert i s, f j z) = fun z ↦ f i z * ∏ j ∈ s, f j z := by
      ext z; exact Finset.prod_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [h1, integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_sum_finset s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Lower bound `1 + ‖w‖ ≤ (1 / lam + 2) * ‖w + I * lam‖` when `0 < lam` and `0 ≤ w.im`. -/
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

/-- Lower bound `1 + ‖w‖ ≤ (1 / lam + 2) * ‖w - I * lam‖` when `0 < lam` and `w.im ≤ 0`. -/
private lemma one_add_norm_le_mul_norm_sub_I_mul {lam : ℝ} (hlam : 0 < lam) {w : ℂ}
    (hw : w.im ≤ 0) :
    1 + ‖w‖ ≤ (1 / lam + 2) * ‖w - I * (lam : ℂ)‖ := by
  have hstar : 0 ≤ (star w).im := by simp [hw]
  have h1 := one_add_norm_le_mul_norm_add_I_mul hlam hstar
  have hconj : star (w - I * (lam : ℂ)) = star w + I * (lam : ℂ) := by
    apply Complex.ext <;> simp
  rw [norm_star, ← hconj, norm_star] at h1
  exact h1

/-- Auxiliary upper-half-plane function
$f_+(w) = \frac{A + Bw}{(w + \mathrm{i}\lambda)^2 \tau_n(w)}$. -/
noncomputable def auxPlus (A B : ℂ) (lam : ℝ) (a : ℕ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  (A + B * w) / ((w + I * (lam : ℂ)) ^ 2 * tauPolyVal a n w)

/-- Auxiliary lower-half-plane function
$g_-(w) = \frac{A + Bw}{(w - \mathrm{i}\lambda)^2 \nu_n(w) (w - z)}$. -/
noncomputable def auxMinus (A B : ℂ) (lam : ℝ) (a : ℕ → ℂ) (n : ℕ) (z w : ℂ) : ℂ :=
  (A + B * w) / ((w - I * (lam : ℂ)) ^ 2 * nuPolyVal a n w * (w - z))

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      ((hf i (Finset.mem_insert_self i s)).trans (hfg i (Finset.mem_insert_self i s)))

/-- `auxPlus A B lam a n` belongs to $H_2(\mathbb{C}_+)$ for `0 < lam`. -/
theorem isInUpperHalfPlaneHardy_auxPlus {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    IsInUpperHalfPlaneHardy (auxPlus A B lam a n) := by
  have hden_ne : ∀ w : ℂ, 0 ≤ w.im → (w + I * (lam : ℂ)) ^ 2 * tauPolyVal a n w ≠ 0 := by
    intro w hw
    refine mul_ne_zero (pow_ne_zero 2 fun h0 ↦ ?_) (tauPolyVal_ne_zero_of_im_nonneg ha n hw)
    have := congrArg Complex.im h0
    simp at this
    linarith
  have hcont : ContinuousOn (auxPlus A B lam a n) {w : ℂ | 0 ≤ w.im} := by
    refine (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.div ?_ hden_ne
    refine ((continuous_id.add continuous_const).pow 2).continuousOn.mul ?_
    exact continuousOn_prod_finset _ _ fun k _ ↦ (continuous_id.sub continuous_const).continuousOn
  have hdiff : DifferentiableOn ℂ (auxPlus A B lam a n) {w : ℂ | 0 < w.im} := by
    refine ((differentiableOn_const _).add
      ((differentiableOn_const _).mul differentiableOn_id)).div ?_ fun w hw ↦
        hden_ne w (le_of_lt hw)
    refine ((differentiableOn_id.add (differentiableOn_const _)).pow 2).mul ?_
    exact differentiableOn_prod_finset _ _ fun k _ ↦
      differentiableOn_id.sub (differentiableOn_const _)
  have htau_lb : ∀ w : ℂ, 0 ≤ w.im → (∏ k ∈ Finset.range n, (a k).im) ≤ ‖tauPolyVal a n w‖ := by
    intro w hw
    calc ∏ k ∈ Finset.range n, (a k).im
        ≤ ∏ k ∈ Finset.range n, ‖w - star (a k)‖ := by
          refine prod_le_prod_of_nonneg (Finset.range n) _ _ (fun k _ ↦ (ha k).le) fun k _ ↦ ?_
          have him : (a k).im ≤ (w - star (a k)).im := by
            simp only [sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add]
            linarith
          exact him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      _ = ‖tauPolyVal a n w‖ := by rw [tauPolyVal_def, norm_prod]
  let tauB : ℝ := ∏ k ∈ Finset.range n, (a k).im
  have htauB_pos : 0 < tauB := Finset.prod_pos fun k _ ↦ ha k
  let K : ℝ := 1 / lam + 2
  let M : ℝ := (‖A‖ + ‖B‖) * K ^ 2 / tauB
  refine isInUpperHalfPlaneHardy_of_norm_le_div hcont hdiff (C := M) fun w hw ↦ ?_
  have hK_pos : 0 < K := by positivity
  have hlin : 1 + ‖w‖ ≤ K * ‖w + I * (lam : ℂ)‖ := one_add_norm_le_mul_norm_add_I_mul hlam hw
  have hnorm_add_pos : 0 < ‖w + I * (lam : ℂ)‖ := by
    have : 0 < 1 + ‖w‖ := by positivity
    nlinarith
  have hnum : ‖A + B * w‖ ≤ (‖A‖ + ‖B‖) * (1 + ‖w‖) := by
    calc ‖A + B * w‖ ≤ ‖A‖ + ‖B * w‖ := norm_add_le _ _
      _ = ‖A‖ + ‖B‖ * ‖w‖ := by rw [norm_mul]
      _ ≤ (‖A‖ + ‖B‖) * (1 + ‖w‖) := by nlinarith [norm_nonneg A, norm_nonneg B, norm_nonneg w]
  have hden_lb : (1 + ‖w‖) ^ 2 * tauB ≤
      K ^ 2 * (‖w + I * (lam : ℂ)‖ ^ 2 * ‖tauPolyVal a n w‖) := by
    calc (1 + ‖w‖) ^ 2 * tauB
        ≤ (K * ‖w + I * (lam : ℂ)‖) ^ 2 * ‖tauPolyVal a n w‖ := by
          gcongr
          exact htau_lb w hw
      _ = K ^ 2 * (‖w + I * (lam : ℂ)‖ ^ 2 * ‖tauPolyVal a n w‖) := by ring
  have h1w_pos : 0 < 1 + ‖w‖ := by positivity
  rw [auxPlus, norm_div, norm_mul, norm_pow]
  rw [div_le_div_iff₀
    (mul_pos (sq_pos_of_pos hnorm_add_pos) (lt_of_lt_of_le htauB_pos (htau_lb w hw))) h1w_pos]
  calc ‖A + B * w‖ * (1 + ‖w‖)
      ≤ ((‖A‖ + ‖B‖) * (1 + ‖w‖)) * (1 + ‖w‖) := by gcongr
    _ = (‖A‖ + ‖B‖) * (1 + ‖w‖) ^ 2 := by ring
    _ = M * ((1 + ‖w‖) ^ 2 * tauB) / K ^ 2 := by
        simp only [M]; field_simp [hK_pos.ne', htauB_pos.ne']
    _ ≤ M * (K ^ 2 * (‖w + I * (lam : ℂ)‖ ^ 2 * ‖tauPolyVal a n w‖)) / K ^ 2 := by
        gcongr
    _ = M * (‖w + I * (lam : ℂ)‖ ^ 2 * ‖tauPolyVal a n w‖) := by
        field_simp [hK_pos.ne']

/-- Bound `(1 + t^2) ≤ (1 / lam^2 + 1) * ‖(t : ℂ)^2 + (lam : ℂ)^2‖` for `t : ℝ` and `0 < lam`. -/
private lemma one_add_sq_le_mul_norm_sq_add_sq {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    1 + t ^ 2 ≤ (1 / lam ^ 2 + 1) * ‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖ := by
  have hre : ((t : ℂ) ^ 2 + (lam : ℂ) ^ 2).re = t ^ 2 + lam ^ 2 := by
    simp [sq]
  have hle : t ^ 2 + lam ^ 2 ≤ ‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖ := by
    rw [← hre]
    exact Complex.re_le_norm _
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have h1 : 1 ≤ (1 / lam ^ 2) * (t ^ 2 + lam ^ 2) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlam2]
    nlinarith [sq_nonneg t]
  nlinarith [sq_nonneg t]

/-- Integrability of
`t ↦ rationalTarget A B lam a n (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ))`
on `ℝ` for `0 < lam`. -/
private theorem integrable_rationalTarget_mul_star_takenakaMalmquistReal
    {a : ℕ → ℂ} (ha : ∀ j, 0 < (a j).im) (A B : ℂ) {lam : ℝ} (hlam : 0 < lam)
    (n k : ℕ) :
    Integrable (fun t : ℝ ↦
      rationalTarget A B lam a n (t : ℂ) * star (takenakaMalmquistReal a k (t : ℂ))) := by
  have hden_ne : ∀ t : ℝ, ((t : ℂ) ^ 2 + (lam : ℂ) ^ 2) ^ 2 * tauPolyVal a n (t : ℂ) ≠ 0 := by
    intro t
    refine mul_ne_zero (pow_ne_zero 2 fun h0 ↦ ?_)
      (tauPolyVal_ne_zero_of_im_nonneg ha n (by simp))
    have hre := congrArg Complex.re h0
    simp only [add_re, sq, mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, zero_re] at hre
    nlinarith [sq_nonneg t, sq_pos_of_pos hlam]
  have hcont_R : Continuous (fun t : ℝ ↦ rationalTarget A B lam a n (t : ℂ)) := by
    refine (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).div ?_ hden_ne
    refine (((Complex.continuous_ofReal.pow 2).add continuous_const).pow 2).mul ?_
    exact continuous_prod_finset _ _ fun j _ ↦ Complex.continuous_ofReal.sub continuous_const
  have hcont_phi : Continuous (fun t : ℝ ↦ star (takenakaMalmquistReal a k (t : ℂ))) := by
    refine continuous_star.comp ?_
    refine (continuous_const.div ?_ fun t ↦
      sub_star_ne_zero_of_im_nonneg (ha k) (by simp)).mul ?_
    · exact Complex.continuous_ofReal.sub continuous_const
    · exact continuous_prod_finset _ _ fun j _ ↦
        continuous_const.mul ((Complex.continuous_ofReal.sub continuous_const).div
          (Complex.continuous_ofReal.sub continuous_const) fun t ↦
            sub_star_ne_zero_of_im_nonneg (ha j) (by simp))
  have htau_lb : ∀ t : ℝ, (∏ j ∈ Finset.range n, (a j).im) ≤ ‖tauPolyVal a n (t : ℂ)‖ := by
    intro t
    calc ∏ j ∈ Finset.range n, (a j).im
        ≤ ∏ j ∈ Finset.range n, ‖(t : ℂ) - star (a j)‖ :=
        prod_le_prod_of_nonneg (Finset.range n) _ _ (fun j _ ↦ (ha j).le) fun j _ ↦ by
          have him : (a j).im ≤ ((t : ℂ) - star (a j)).im := by
            simp only [sub_im, Complex.ofReal_im, Complex.star_def, Complex.conj_im,
              sub_neg_eq_add]
            linarith
          exact him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      _ = ‖tauPolyVal a n (t : ℂ)‖ := by rw [tauPolyVal_def, norm_prod]
  let tauB : ℝ := ∏ j ∈ Finset.range n, (a j).im
  have htauB_pos : 0 < tauB := Finset.prod_pos fun j _ ↦ ha j
  let K : ℝ := 1 / lam ^ 2 + 1
  let M : ℝ := 2 * (‖A‖ + ‖B‖) * K ^ 2 / tauB * (Real.sqrt (a k).im / (a k).im)
  refine (Integrable.const_mul integrable_inv_one_add_sq M).mono'
    (hcont_R.mul hcont_phi).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  have hK_pos : 0 < K := by positivity
  have h1t_pos : 0 < 1 + t ^ 2 := by positivity
  have hsq_lb : 1 + t ^ 2 ≤ K * ‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖ :=
    one_add_sq_le_mul_norm_sq_add_sq hlam t
  have hnorm_sq_pos : 0 < ‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖ := by nlinarith
  have hnum_R : ‖A + B * (t : ℂ)‖ ≤ 2 * (‖A‖ + ‖B‖) * (1 + t ^ 2) := by
    have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t]
    calc ‖A + B * (t : ℂ)‖ ≤ ‖A‖ + ‖B * (t : ℂ)‖ := norm_add_le _ _
      _ = ‖A‖ + ‖B‖ * |t| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * (‖A‖ + ‖B‖) * (1 + t ^ 2) := by
          nlinarith [norm_nonneg A, norm_nonneg B, abs_nonneg t]
  have hR_bound : ‖rationalTarget A B lam a n (t : ℂ)‖ ≤
      (2 * (‖A‖ + ‖B‖) * K ^ 2 / tauB) * (1 + t ^ 2)⁻¹ := by
    rw [rationalTarget_def, norm_div, norm_mul, norm_pow]
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hnorm_sq_pos)
      (lt_of_lt_of_le htauB_pos (htau_lb t)))]
    have hden_lb : (1 + t ^ 2) ^ 2 * tauB ≤
        K ^ 2 * (‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖ ^ 2 * ‖tauPolyVal a n (t : ℂ)‖) := by
      calc (1 + t ^ 2) ^ 2 * tauB
          ≤ (K * ‖(t : ℂ) ^ 2 + (lam : ℂ) ^ 2‖) ^ 2 * ‖tauPolyVal a n (t : ℂ)‖ := by
            gcongr; exact htau_lb t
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
    have hk := ha k
    have him : (a k).im ≤ ‖(t : ℂ) - star (a k)‖ := by
      have h1 : (a k).im ≤ ((t : ℂ) - star (a k)).im := by simp
      exact h1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hk him
  rw [norm_mul]
  calc ‖rationalTarget A B lam a n (t : ℂ)‖ * ‖star (takenakaMalmquistReal a k (t : ℂ))‖
      ≤ ((2 * (‖A‖ + ‖B‖) * K ^ 2 / tauB) * (1 + t ^ 2)⁻¹) *
          (Real.sqrt (a k).im / (a k).im) := by
        gcongr
    _ = M * (1 + t ^ 2)⁻¹ := by simp only [M]; ring

/-- Conjugate reflection of `auxMinus` belongs to $H_2(\mathbb{C}_+)$ for `0 < lam` and
`0 < z.im`. -/
theorem isInUpperHalfPlaneHardy_star_auxMinus {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    IsInUpperHalfPlaneHardy (fun w : ℂ ↦ star (auxMinus A B lam a n z (star w))) := by
  have hden_ne : ∀ w : ℂ, w.im ≤ 0 →
      (w - I * (lam : ℂ)) ^ 2 * nuPolyVal a n w * (w - z) ≠ 0 := by
    intro w hw
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero 2 fun h0 ↦ ?_)
      (nuPolyVal_ne_zero_of_im_nonpos ha n hw)) fun h0 ↦ ?_
    · have := congrArg Complex.im h0; simp at this; linarith
    · have := congrArg Complex.im h0; simp at this; linarith
  have hcont : ContinuousOn (fun w : ℂ ↦ star (auxMinus A B lam a n z (star w)))
      {w : ℂ | 0 ≤ w.im} := by
    refine continuous_star.comp_continuousOn ?_
    have hcont_aux : ContinuousOn (auxMinus A B lam a n z) {w : ℂ | w.im ≤ 0} := by
      refine (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.div ?_ hden_ne
      refine (((continuous_id.sub continuous_const).pow 2).continuousOn.mul ?_).mul
        (continuous_id.sub continuous_const).continuousOn
      exact continuousOn_prod_finset _ _ fun k _ ↦ (continuous_id.sub continuous_const).continuousOn
    refine hcont_aux.comp continuous_star.continuousOn fun w (hw : w ∈ {w : ℂ | 0 ≤ w.im}) ↦ ?_
    simp only [mem_ofPred_eq, Complex.star_def, Complex.conj_im, Left.neg_nonpos_iff]
    exact hw
  have hdiff_lower : DifferentiableOn ℂ (auxMinus A B lam a n z) {u : ℂ | u.im < 0} := by
    refine ((differentiableOn_const _).add
      ((differentiableOn_const _).mul differentiableOn_id)).div ?_ fun u (hu : u.im < 0) ↦
        hden_ne u (le_of_lt hu)
    refine (((differentiableOn_id.sub (differentiableOn_const _)).pow 2).mul ?_).mul
      (differentiableOn_id.sub (differentiableOn_const _))
    exact differentiableOn_prod_finset _ _ fun k _ ↦
      differentiableOn_id.sub (differentiableOn_const _)
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ star (auxMinus A B lam a n z (star w)))
      {w : ℂ | 0 < w.im} := by
    intro w (hw : w ∈ {w : ℂ | 0 < w.im})
    have hsw : (star w).im < 0 := by
      simp only [Complex.star_def, Complex.conj_im, Left.neg_neg_iff]
      exact hw
    have hd_aux : DifferentiableAt ℂ (auxMinus A B lam a n z) (star w) :=
      hdiff_lower.differentiableAt ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hsw)
    have h1 := hd_aux.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at h1
    have hcomp := (continuous_star.tendsto _).comp (h1.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (star : ℂ → ℂ)
        (continuous_star.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun u (hu : u ∈ ({w} : Set ℂ)ᶜ) h0 ↦
          hu (star_injective h0))))
    have hev : (fun u : ℂ ↦ star (slope (auxMinus A B lam a n z) (star w) (star u))) =ᶠ[𝓝[≠] w]
        slope (fun u : ℂ ↦ star (auxMinus A B lam a n z (star u))) w := by
      refine eventually_nhdsWithin_of_forall fun u _ ↦ ?_
      simp [slope, smul_eq_mul]
    have hd_star : HasDerivAt (fun u : ℂ ↦ star (auxMinus A B lam a n z (star u)))
        (star (deriv (auxMinus A B lam a n z) (star w))) w :=
      hasDerivAt_iff_tendsto_slope.mpr (hcomp.congr' hev)
    exact hd_star.differentiableAt.differentiableWithinAt
  have hnu_lb : ∀ w : ℂ, w.im ≤ 0 → (∏ k ∈ Finset.range n, (a k).im) ≤ ‖nuPolyVal a n w‖ := by
    intro w hw
    calc ∏ k ∈ Finset.range n, (a k).im
        ≤ ∏ k ∈ Finset.range n, ‖w - a k‖ := by
          refine prod_le_prod_of_nonneg (Finset.range n) _ _ (fun k _ ↦ (ha k).le) fun k _ ↦ ?_
          have him : (a k).im ≤ (a k - w).im := by simp; linarith
          calc (a k).im ≤ (a k - w).im := him
            _ ≤ ‖a k - w‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
            _ = ‖w - a k‖ := norm_sub_rev _ _
      _ = ‖nuPolyVal a n w‖ := by rw [nuPolyVal_def, norm_prod]
  let tauB : ℝ := ∏ k ∈ Finset.range n, (a k).im
  have htauB_pos : 0 < tauB := Finset.prod_pos fun k _ ↦ ha k
  let K : ℝ := 1 / lam + 2
  let M : ℝ := (‖A‖ + ‖B‖) * K ^ 2 / (tauB * z.im)
  refine isInUpperHalfPlaneHardy_of_norm_le_div hcont hdiff (C := M) fun w hw ↦ ?_
  have hK_pos : 0 < K := by positivity
  have hsw : (star w).im ≤ 0 := by simp [hw]
  have hlin : 1 + ‖star w‖ ≤ K * ‖star w - I * (lam : ℂ)‖ :=
    one_add_norm_le_mul_norm_sub_I_mul hlam hsw
  rw [norm_star] at hlin
  have hnorm_sub_pos : 0 < ‖star w - I * (lam : ℂ)‖ := by
    have : 0 < 1 + ‖w‖ := by positivity
    nlinarith
  have hzw_lb : z.im ≤ ‖star w - z‖ := by
    have him : z.im ≤ (z - star w).im := by simp [hw]
    have habs : (z - star w).im ≤ ‖z - star w‖ :=
      (le_abs_self _).trans (Complex.abs_im_le_norm _)
    calc z.im ≤ (z - star w).im := him
      _ ≤ ‖z - star w‖ := habs
      _ = ‖star w - z‖ := norm_sub_rev _ _
  have hnum : ‖A + B * star w‖ ≤ (‖A‖ + ‖B‖) * (1 + ‖w‖) := by
    calc ‖A + B * star w‖ ≤ ‖A‖ + ‖B * star w‖ := norm_add_le _ _
      _ = ‖A‖ + ‖B‖ * ‖w‖ := by rw [norm_mul, norm_star]
      _ ≤ (‖A‖ + ‖B‖) * (1 + ‖w‖) := by nlinarith [norm_nonneg A, norm_nonneg B, norm_nonneg w]
  have h1w_pos : 0 < 1 + ‖w‖ := by positivity
  rw [norm_star, auxMinus, norm_div, norm_mul, norm_mul, norm_pow]
  rw [div_le_div_iff₀
    (mul_pos (mul_pos (sq_pos_of_pos hnorm_sub_pos) (lt_of_lt_of_le htauB_pos (hnu_lb _ hsw)))
      (lt_of_lt_of_le hz hzw_lb))
    h1w_pos]
  have hden_lb : (1 + ‖w‖) ^ 2 * (tauB * z.im) ≤
      K ^ 2 * (‖star w - I * (lam : ℂ)‖ ^ 2 * ‖nuPolyVal a n (star w)‖ * ‖star w - z‖) := by
    calc (1 + ‖w‖) ^ 2 * (tauB * z.im)
        ≤ (K * ‖star w - I * (lam : ℂ)‖) ^ 2 * (‖nuPolyVal a n (star w)‖ * ‖star w - z‖) := by
          gcongr
          exact hnu_lb _ hsw
      _ = K ^ 2 * (‖star w - I * (lam : ℂ)‖ ^ 2 * ‖nuPolyVal a n (star w)‖ * ‖star w - z‖) := by
          ring
  calc ‖A + B * star w‖ * (1 + ‖w‖)
      ≤ ((‖A‖ + ‖B‖) * (1 + ‖w‖)) * (1 + ‖w‖) := by gcongr
    _ = (‖A‖ + ‖B‖) * (1 + ‖w‖) ^ 2 := by ring
    _ = M * ((1 + ‖w‖) ^ 2 * (tauB * z.im)) / K ^ 2 := by
        simp only [M]; field_simp [hK_pos.ne', htauB_pos.ne', hz.ne']
    _ ≤ M * (K ^ 2 * (‖star w - I * (lam : ℂ)‖ ^ 2 * ‖nuPolyVal a n (star w)‖ * ‖star w - z‖)) /
          K ^ 2 := by gcongr
    _ = M * (‖star w - I * (lam : ℂ)‖ ^ 2 * ‖nuPolyVal a n (star w)‖ * ‖star w - z‖) := by
        field_simp [hK_pos.ne']

/-- Derivative of `auxPlus` at $w = \mathrm{i}\lambda$:
$$f_+'(\mathrm{i}\lambda) =
-\frac{\mathrm{i}A}{4\lambda^3 \tau_n(\mathrm{i}\lambda)}
- \frac{A + \mathrm{i}\lambda B}{4\lambda^2 \tau_n(\mathrm{i}\lambda)} \Sigma_{n,\lambda}.$$ -/
private lemma deriv_auxPlus_I_mul {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    deriv (auxPlus A B lam a n) (I * (lam : ℂ)) =
      -(I * A / (4 * (lam : ℂ) ^ 3 * tauPolyVal a n (I * (lam : ℂ)))) -
        (A + I * (lam : ℂ) * B) / (4 * (lam : ℂ) ^ 2 * tauPolyVal a n (I * (lam : ℂ))) *
          sigmaSum a n lam := by
  set w₀ : ℂ := I * (lam : ℂ)
  have hw₀_im : 0 ≤ w₀.im := by simp [w₀, hlam.le]
  have htau : tauPolyVal a n w₀ ≠ 0 := tauPolyVal_ne_zero_of_im_nonneg ha n hw₀_im
  have h2lam : 2 * I * (lam : ℂ) ≠ 0 := by
    simp [Complex.ofReal_ne_zero.mpr hlam.ne']
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hd_num : HasDerivAt (fun w : ℂ ↦ A + B * w) B w₀ := by
    simpa using ((hasDerivAt_id w₀).const_mul B).const_add A
  have hd_sq : HasDerivAt (fun w : ℂ ↦ (w + I * (lam : ℂ)) ^ 2)
      (2 * (w₀ + I * (lam : ℂ)) ^ 1 * 1) w₀ :=
    ((hasDerivAt_id w₀).add_const _).pow 2
  have hd_tau := hasDerivAt_tauPolyVal a n fun k _ ↦
    sub_ne_zero.mp (sub_star_ne_zero_of_im_nonneg (ha k) hw₀_im)
  have hd_den := hd_sq.mul hd_tau
  have hden_ne : (w₀ + I * (lam : ℂ)) ^ 2 * tauPolyVal a n w₀ ≠ 0 := by
    have h1 : w₀ + I * (lam : ℂ) = 2 * I * (lam : ℂ) := by simp [w₀]; ring
    rw [h1]
    exact mul_ne_zero (pow_ne_zero 2 h2lam) htau
  have hd_all : HasDerivAt (auxPlus A B lam a n)
      ((B * ((w₀ + I * (lam : ℂ)) ^ 2 * tauPolyVal a n w₀) -
          (A + B * w₀) *
            ((2 * (w₀ + I * (lam : ℂ)) ^ 1 * 1) * tauPolyVal a n w₀ +
              (w₀ + I * (lam : ℂ)) ^ 2 *
                (tauPolyVal a n w₀ * ∑ k ∈ Finset.range n, (w₀ - star (a k))⁻¹))) /
        ((w₀ + I * (lam : ℂ)) ^ 2 * tauPolyVal a n w₀) ^ 2) w₀ :=
    hd_num.div hd_den hden_ne
  rw [hd_all.deriv, sum_inv_I_mul_sub_star_eq ha n hlam]
  have hw_add : w₀ + I * (lam : ℂ) = 2 * I * (lam : ℂ) := by simp [w₀]; ring
  have hw_mul : B * w₀ = I * (lam : ℂ) * B := by simp [w₀]; ring
  rw [hw_add, hw_mul]
  simp only [w₀]
  have hI2 : I ^ 2 = -1 := I_sq
  have hI3 : I ^ 3 = -I := by calc I ^ 3 = I ^ 2 * I := by ring
    _ = -I := by rw [hI2]; ring
  have hI4 : I ^ 4 = 1 := by calc I ^ 4 = (I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hI2]; ring
  field_simp [hlamC, htau, h2lam]
  ring_nf
  simp only [hI2, hI3, hI4]
  ring

/-- Derivative of `auxMinus` at $w = -\mathrm{i}\lambda$:
$$-g_-'(-\mathrm{i}\lambda) =
\frac{1}{4\lambda^2 \nu_n(-\mathrm{i}\lambda)}
\left[\frac{\mathrm{i}A}{\lambda(\mathrm{i}\lambda + z)} -
\frac{A - \mathrm{i}\lambda B}{(\mathrm{i}\lambda + z)^2} -
\frac{A - \mathrm{i}\lambda B}{\mathrm{i}\lambda + z}\overline{\Sigma_{n,\lambda}}\right].$$ -/
private lemma neg_deriv_auxMinus_neg_I_mul {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    -deriv (auxMinus A B lam a n z) (-(I * (lam : ℂ))) =
      (1 / (4 * (lam : ℂ) ^ 2 * nuPolyVal a n (-(I * (lam : ℂ))))) *
        ((I * A) / ((lam : ℂ) * (I * (lam : ℂ) + z)) -
          (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + z) ^ 2 -
          (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + z) * star (sigmaSum a n lam)) := by
  set w₀ : ℂ := -(I * (lam : ℂ))
  have hw₀_im : w₀.im ≤ 0 := by simp [w₀, hlam.le]
  have hnu : nuPolyVal a n w₀ ≠ 0 := nuPolyVal_ne_zero_of_im_nonpos ha n hw₀_im
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have h2lam : -2 * I * (lam : ℂ) ≠ 0 := by simp [hlamC]
  have hiz : I * (lam : ℂ) + z ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have hwz : w₀ - z ≠ 0 := by
    have : w₀ - z = -(I * (lam : ℂ) + z) := by simp [w₀]; ring
    rw [this]; exact neg_ne_zero.mpr hiz
  have hd_num : HasDerivAt (fun w : ℂ ↦ A + B * w) B w₀ := by
    simpa using ((hasDerivAt_id w₀).const_mul B).const_add A
  have hd_sq : HasDerivAt (fun w : ℂ ↦ (w - I * (lam : ℂ)) ^ 2)
      (2 * (w₀ - I * (lam : ℂ)) ^ 1 * 1) w₀ :=
    ((hasDerivAt_id w₀).sub_const _).pow 2
  have hd_nu := hasDerivAt_nuPolyVal a n fun k _ ↦
    sub_ne_zero.mp (sub_ne_zero_of_im_nonpos (ha k) hw₀_im)
  have hd_lin : HasDerivAt (fun w : ℂ ↦ w - z) 1 w₀ :=
    (hasDerivAt_id w₀).sub_const _
  have hd_den := (hd_sq.mul hd_nu).mul hd_lin
  have hden_ne : (w₀ - I * (lam : ℂ)) ^ 2 * nuPolyVal a n w₀ * (w₀ - z) ≠ 0 := by
    have h1 : w₀ - I * (lam : ℂ) = -2 * I * (lam : ℂ) := by simp [w₀]; ring
    rw [h1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2lam) hnu) hwz
  have hd_all : HasDerivAt (auxMinus A B lam a n z)
      ((B * ((w₀ - I * (lam : ℂ)) ^ 2 * nuPolyVal a n w₀ * (w₀ - z)) -
          (A + B * w₀) *
            ((2 * (w₀ - I * (lam : ℂ)) ^ 1 * 1 * nuPolyVal a n w₀ +
                  (w₀ - I * (lam : ℂ)) ^ 2 *
                    (nuPolyVal a n w₀ * ∑ k ∈ Finset.range n, (w₀ - a k)⁻¹)) *
                (w₀ - z) +
              (w₀ - I * (lam : ℂ)) ^ 2 * nuPolyVal a n w₀ * 1)) /
        ((w₀ - I * (lam : ℂ)) ^ 2 * nuPolyVal a n w₀ * (w₀ - z)) ^ 2) w₀ :=
    hd_num.div hd_den hden_ne
  rw [hd_all.deriv]
  have hsum : (∑ k ∈ Finset.range n, (w₀ - a k)⁻¹) = -star (sigmaSum a n lam) := by
    rw [← sum_inv_I_mul_add_eq ha n hlam, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd : w₀ - a k = -(I * (lam : ℂ) + a k) := by simp [w₀]; ring
    rw [hd, inv_neg]
  rw [hsum]
  have hw_sub : w₀ - I * (lam : ℂ) = -2 * I * (lam : ℂ) := by simp [w₀]; ring
  have hw_mul : B * w₀ = -(I * (lam : ℂ) * B) := by simp [w₀]; ring
  have hw_z : w₀ - z = -(I * (lam : ℂ) + z) := by simp [w₀]; ring
  rw [hw_sub, hw_mul, hw_z]
  simp only [w₀]
  have hI2 : I ^ 2 = -1 := I_sq
  have hI3 : I ^ 3 = -I := by calc I ^ 3 = I ^ 2 * I := by ring
    _ = -I := by rw [hI2]; ring
  have hI4 : I ^ 4 = 1 := by calc I ^ 4 = (I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hI2]; ring
  have hI5 : I ^ 5 = I := by calc I ^ 5 = I ^ 4 * I := by ring
    _ = I := by rw [hI4]; ring
  field_simp [hlamC, hnu, h2lam, hiz]
  ring_nf
  simp only [hI2, hI3, hI4, hI5]
  ring

/-- **Cauchy residue remainder formula for $R_n(z, \lambda) - S_n(z; R_n)$**: for any `A B : ℂ`,
`0 < lam`, `n : ℕ`, and `z ∈ ℂ_+` with `z ≠ I * lam`:
$$R_n(z, \lambda) - S_n(z; R_n) =
\frac{1}{4\lambda^2 \tau_n(\mathrm{i}\lambda)}
\left[\frac{\mathrm{i}A}{\lambda(\mathrm{i}\lambda - z)} -
\frac{A + \mathrm{i}\lambda B}{(\mathrm{i}\lambda - z)^2} +
\frac{A + \mathrm{i}\lambda B}{\mathrm{i}\lambda - z}\Sigma_{n,\lambda}\right] +
\frac{1}{4\lambda^2 \nu_n(-\mathrm{i}\lambda)}\frac{\nu_n(z)}{\tau_n(z)}
\left[\frac{\mathrm{i}A}{\lambda(\mathrm{i}\lambda + z)} -
\frac{A - \mathrm{i}\lambda B}{(\mathrm{i}\lambda + z)^2} -
\frac{A - \mathrm{i}\lambda B}{\mathrm{i}\lambda + z}\overline{\Sigma_{n,\lambda}}\right].$$ -/
theorem rationalTarget_sub_partialSum_eq {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {z : ℂ} (hz : 0 < z.im)
    (hz_lam : z ≠ I * (lam : ℂ)) :
    rationalTarget A B lam a n z -
      takenakaMalmquistPartialSum a (fun t : ℝ ↦ rationalTarget A B lam a n (t : ℂ)) n z =
    (1 / (4 * (lam : ℂ) ^ 2 * tauPolyVal a n (I * (lam : ℂ)))) *
      ((I * A) / ((lam : ℂ) * (I * (lam : ℂ) - z)) -
        (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - z) ^ 2 +
        (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - z) * sigmaSum a n lam) +
    (1 / (4 * (lam : ℂ) ^ 2 * nuPolyVal a n (-(I * (lam : ℂ))))) *
      (nuPolyVal a n z / tauPolyVal a n z) *
      ((I * A) / ((lam : ℂ) * (I * (lam : ℂ) + z)) -
        (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + z) ^ 2 -
        (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + z) * star (sigmaSum a n lam)) := by
  have h_ne : ∀ w : ℂ, 0 < w.im → w ≠ I * (lam : ℂ) →
      rationalTarget A B lam a n w -
        takenakaMalmquistPartialSum a (fun t : ℝ ↦ rationalTarget A B lam a n (t : ℂ)) n w =
      (1 / (4 * (lam : ℂ) ^ 2 * tauPolyVal a n (I * (lam : ℂ)))) *
        ((I * A) / ((lam : ℂ) * (I * (lam : ℂ) - w)) -
          (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - w) ^ 2 +
          (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - w) * sigmaSum a n lam) +
      (1 / (4 * (lam : ℂ) ^ 2 * nuPolyVal a n (-(I * (lam : ℂ))))) *
        (nuPolyVal a n w / tauPolyVal a n w) *
        ((I * A) / ((lam : ℂ) * (I * (lam : ℂ) + w)) -
          (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + w) ^ 2 -
          (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + w) * star (sigmaSum a n lam)) := by
    intro w hw hw_lam
    have hp_hardy := isInUpperHalfPlaneHardy_auxPlus ha A B hlam n
    have hm_hardy := isInUpperHalfPlaneHardy_star_auxMinus ha A B hlam n hw
    have hilam_pos : 0 < (I * (lam : ℂ)).im := by simp [hlam]
    have hnilam_neg : (-(I * (lam : ℂ))).im < 0 := by simp [hlam]
    obtain ⟨hint_cw, hc_w⟩ := cauchy_integral_upperHalfPlaneHardy hp_hardy hw
    obtain ⟨hint_cl, hc_l⟩ := cauchy_integral_upperHalfPlaneHardy hp_hardy hilam_pos
    obtain ⟨hint_dl, hd_l⟩ := cauchy_deriv_integral_upperHalfPlaneHardy hp_hardy hilam_pos
    obtain ⟨hint_m, hc_m⟩ := cauchy_deriv_integral_lowerHalfPlane hm_hardy hnilam_neg
    have hw_sub : w - I * (lam : ℂ) ≠ 0 := sub_ne_zero.mpr hw_lam
    have hJ :
        ((2 * (Real.pi : ℂ) * I)⁻¹) *
          ∫ t : ℝ, rationalTarget A B lam a n (t : ℂ) / ((t : ℂ) - w) =
        rationalTarget A B lam a n w -
          (1 / (4 * (lam : ℂ) ^ 2 * tauPolyVal a n (I * (lam : ℂ)))) *
            ((I * A) / ((lam : ℂ) * (I * (lam : ℂ) - w)) -
              (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - w) ^ 2 +
              (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - w) * sigmaSum a n lam) := by
      have hpf : ∀ t : ℝ,
          rationalTarget A B lam a n (t : ℂ) / ((t : ℂ) - w) =
            ((w - I * (lam : ℂ)) ^ 2)⁻¹ * (auxPlus A B lam a n (t : ℂ) / ((t : ℂ) - w)) -
            ((w - I * (lam : ℂ)) ^ 2)⁻¹ *
              (auxPlus A B lam a n (t : ℂ) / ((t : ℂ) - I * (lam : ℂ))) -
            (w - I * (lam : ℂ))⁻¹ *
              (auxPlus A B lam a n (t : ℂ) / ((t : ℂ) - I * (lam : ℂ)) ^ 2) := fun t ↦ by
        have ht1 : (t : ℂ) - w ≠ 0 := by
          intro h0; have := congrArg Complex.im h0; simp at this; linarith
        have ht2 : (t : ℂ) - I * (lam : ℂ) ≠ 0 := by
          intro h0; have := congrArg Complex.im h0; simp at this; linarith
        have hfac : ((t : ℂ) ^ 2 + (lam : ℂ) ^ 2) ^ 2 =
            ((t : ℂ) - I * (lam : ℂ)) ^ 2 * ((t : ℂ) + I * (lam : ℂ)) ^ 2 := by
          calc ((t : ℂ) ^ 2 + (lam : ℂ) ^ 2) ^ 2
              = (((t : ℂ) - I * (lam : ℂ)) * ((t : ℂ) + I * (lam : ℂ))) ^ 2 := by
                congr 1; ring_nf; simp [I_sq]
            _ = ((t : ℂ) - I * (lam : ℂ)) ^ 2 * ((t : ℂ) + I * (lam : ℂ)) ^ 2 := mul_pow _ _ 2
        rw [rationalTarget_def, auxPlus, hfac]
        field_simp [hw_sub, ht1, ht2]
        ring
      have h1 := integral_sub
        ((hint_cw.const_mul (((w - I * (lam : ℂ)) ^ 2)⁻¹)).sub
          (hint_cl.const_mul (((w - I * (lam : ℂ)) ^ 2)⁻¹)))
        (hint_dl.const_mul ((w - I * (lam : ℂ))⁻¹))
      have h2 := integral_sub
        (hint_cw.const_mul (((w - I * (lam : ℂ)) ^ 2)⁻¹))
        (hint_cl.const_mul (((w - I * (lam : ℂ)) ^ 2)⁻¹))
      simp only [Pi.sub_apply] at h1 h2
      rw [integral_congr_ae (ae_of_all _ hpf)]
      change ((2 * (Real.pi : ℂ) * I)⁻¹) *
        ∫ t : ℝ,
          (((w - I * (lam : ℂ)) ^ 2)⁻¹ * (auxPlus A B lam a n (t : ℂ) / ((t : ℂ) - w)) -
            ((w - I * (lam : ℂ)) ^ 2)⁻¹ *
              (auxPlus A B lam a n (t : ℂ) / ((t : ℂ) - I * (lam : ℂ)))) -
          (w - I * (lam : ℂ))⁻¹ *
            (auxPlus A B lam a n (t : ℂ) / ((t : ℂ) - I * (lam : ℂ)) ^ 2) = _
      rw [h1, h2, integral_const_mul, integral_const_mul, integral_const_mul]
      have hmul :
          ((2 * (Real.pi : ℂ) * I)⁻¹) *
            (((w - I * (lam : ℂ)) ^ 2)⁻¹ * (∫ t : ℝ, auxPlus A B lam a n (t : ℂ) / ((t : ℂ) - w)) -
              ((w - I * (lam : ℂ)) ^ 2)⁻¹ *
                (∫ t : ℝ, auxPlus A B lam a n (t : ℂ) / ((t : ℂ) - I * (lam : ℂ))) -
              (w - I * (lam : ℂ))⁻¹ *
                (∫ t : ℝ, auxPlus A B lam a n (t : ℂ) / ((t : ℂ) - I * (lam : ℂ)) ^ 2)) =
          ((w - I * (lam : ℂ)) ^ 2)⁻¹ * auxPlus A B lam a n w -
            ((w - I * (lam : ℂ)) ^ 2)⁻¹ * auxPlus A B lam a n (I * (lam : ℂ)) -
            (w - I * (lam : ℂ))⁻¹ * deriv (auxPlus A B lam a n) (I * (lam : ℂ)) := by
        calc _ = ((w - I * (lam : ℂ)) ^ 2)⁻¹ *
                  (((2 * (Real.pi : ℂ) * I)⁻¹) *
                    ∫ t : ℝ, auxPlus A B lam a n (t : ℂ) / ((t : ℂ) - w)) -
                ((w - I * (lam : ℂ)) ^ 2)⁻¹ *
                  (((2 * (Real.pi : ℂ) * I)⁻¹) *
                    ∫ t : ℝ, auxPlus A B lam a n (t : ℂ) / ((t : ℂ) - I * (lam : ℂ))) -
                (w - I * (lam : ℂ))⁻¹ *
                  (((2 * (Real.pi : ℂ) * I)⁻¹) *
                    ∫ t : ℝ, auxPlus A B lam a n (t : ℂ) / ((t : ℂ) - I * (lam : ℂ)) ^ 2) := by
              ring
          _ = _ := by rw [hc_w, hc_l, hd_l]
      rw [hmul, deriv_auxPlus_I_mul ha A B hlam n]
      have h_auxw : ((w - I * (lam : ℂ)) ^ 2)⁻¹ * auxPlus A B lam a n w =
          rationalTarget A B lam a n w := by
        have hfac : (w ^ 2 + (lam : ℂ) ^ 2) ^ 2 =
            (w - I * (lam : ℂ)) ^ 2 * (w + I * (lam : ℂ)) ^ 2 := by
          calc (w ^ 2 + (lam : ℂ) ^ 2) ^ 2
              = ((w - I * (lam : ℂ)) * (w + I * (lam : ℂ))) ^ 2 := by
                congr 1; ring_nf; simp [I_sq]
            _ = (w - I * (lam : ℂ)) ^ 2 * (w + I * (lam : ℂ)) ^ 2 := mul_pow _ _ 2
        rw [rationalTarget_def, auxPlus, hfac]
        field_simp [hw_sub]
      rw [h_auxw]
      have h_auxl : auxPlus A B lam a n (I * (lam : ℂ)) =
          -(A + I * (lam : ℂ) * B) / (4 * (lam : ℂ) ^ 2 * tauPolyVal a n (I * (lam : ℂ))) := by
        rw [auxPlus]
        have h1 : I * (lam : ℂ) + I * (lam : ℂ) = 2 * I * (lam : ℂ) := by ring
        rw [h1]
        have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
        have htau : tauPolyVal a n (I * (lam : ℂ)) ≠ 0 :=
          tauPolyVal_ne_zero_of_im_nonneg ha n (by simp [hlam.le])
        field_simp [hlamC, htau]
        ring_nf; simp [I_sq]
      rw [h_auxl]
      have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
      have htau : tauPolyVal a n (I * (lam : ℂ)) ≠ 0 :=
        tauPolyVal_ne_zero_of_im_nonneg ha n (by simp [hlam.le])
      have hiw : I * (lam : ℂ) - w = -(w - I * (lam : ℂ)) := by ring
      rw [hiw]
      field_simp [hlamC, htau, hw_sub]
      ring
    have hcongr_u : ∀ t : ℝ,
        rationalTarget A B lam a n (t : ℂ) * star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - w) =
          (∏ k ∈ Finset.range n, star (blaschkeChi a k)) *
            (auxMinus A B lam a n w (t : ℂ) / ((t : ℂ) - (-(I * (lam : ℂ)))) ^ 2) := fun t ↦ by
      rw [mul_comm (rationalTarget _ _ _ _ _ _),
        star_blaschkeProd_mul_rationalTarget_ofReal ha A B lam n t, auxMinus]
      have hfac : ((t : ℂ) ^ 2 + (lam : ℂ) ^ 2) ^ 2 =
          ((t : ℂ) - I * (lam : ℂ)) ^ 2 * ((t : ℂ) + I * (lam : ℂ)) ^ 2 := by
        calc ((t : ℂ) ^ 2 + (lam : ℂ) ^ 2) ^ 2
            = (((t : ℂ) - I * (lam : ℂ)) * ((t : ℂ) + I * (lam : ℂ))) ^ 2 := by
              congr 1; ring_nf; simp [I_sq]
          _ = ((t : ℂ) - I * (lam : ℂ)) ^ 2 * ((t : ℂ) + I * (lam : ℂ)) ^ 2 := mul_pow _ _ 2
      have hsub : (t : ℂ) - -(I * (lam : ℂ)) = (t : ℂ) + I * (lam : ℂ) := by ring
      rw [hfac, hsub]
      field_simp
    have hJ_dz :
        ((2 * (Real.pi : ℂ) * I)⁻¹) *
          ∫ t : ℝ, rationalTarget A B lam a n (t : ℂ) / ((t : ℂ) - w) =
        takenakaMalmquistPartialSum a (fun t : ℝ ↦ rationalTarget A B lam a n (t : ℂ)) n w +
          blaschkeProd a n w * ((2 * (Real.pi : ℂ) * I)⁻¹ *
            ∫ t : ℝ, rationalTarget A B lam a n (t : ℂ) *
              star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - w)) := by
      have hpoint : ∀ t : ℝ,
          ((2 * (Real.pi : ℂ) * I)⁻¹) * (rationalTarget A B lam a n (t : ℂ) / ((t : ℂ) - w)) =
            (∑ k ∈ Finset.range n,
              (((Real.pi : ℂ)⁻¹) * (rationalTarget A B lam a n (t : ℂ) *
                star (takenakaMalmquistReal a k (t : ℂ)))) * takenakaMalmquistReal a k w) +
            (blaschkeProd a n w * ((2 * (Real.pi : ℂ) * I)⁻¹)) *
              (rationalTarget A B lam a n (t : ℂ) *
                star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - w)) := fun t ↦ by
        have hwt : w ≠ star (t : ℂ) := by
          intro h0; have := congrArg Complex.im h0; simp at this; linarith
        have hdz := dzhrbashyan_identity_of_im_nonneg ha hw.le (by simp) hwt n
        have hstar_t : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
        rw [hstar_t] at hdz
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hI : (I : ℂ) ≠ 0 := I_ne_zero
        have hmul_dz := congrArg
          (fun u : ℂ ↦ ((Real.pi : ℂ)⁻¹) * rationalTarget A B lam a n (t : ℂ) * u) hdz
        rw [mul_add, Finset.mul_sum] at hmul_dz
        have hsum_eq :
            (∑ k ∈ Finset.range n,
              ((Real.pi : ℂ)⁻¹) * rationalTarget A B lam a n (t : ℂ) *
                (star (takenakaMalmquistReal a k (t : ℂ)) * takenakaMalmquistReal a k w)) =
            ∑ k ∈ Finset.range n,
              (((Real.pi : ℂ)⁻¹) * (rationalTarget A B lam a n (t : ℂ) *
                star (takenakaMalmquistReal a k (t : ℂ)))) * takenakaMalmquistReal a k w := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum_eq] at hmul_dz
        convert hmul_dz using 1 <;> field_simp [hpi, hI]
      have hint_sum : Integrable (fun t : ℝ ↦ ∑ k ∈ Finset.range n,
          (((Real.pi : ℂ)⁻¹) * (rationalTarget A B lam a n (t : ℂ) *
            star (takenakaMalmquistReal a k (t : ℂ)))) * takenakaMalmquistReal a k w) :=
        integrable_sum_finset _ _ fun k _ ↦
          ((integrable_rationalTarget_mul_star_takenakaMalmquistReal ha A B hlam n k).const_mul
            _).mul_const _
      have hint_rem : Integrable (fun t : ℝ ↦ (blaschkeProd a n w * ((2 * (Real.pi : ℂ) * I)⁻¹)) *
          (rationalTarget A B lam a n (t : ℂ) *
            star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - w))) := by
        have h1 : (fun t : ℝ ↦ (blaschkeProd a n w * ((2 * (Real.pi : ℂ) * I)⁻¹)) *
            (rationalTarget A B lam a n (t : ℂ) *
              star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - w))) =
            fun t : ℝ ↦ ((blaschkeProd a n w * ((2 * (Real.pi : ℂ) * I)⁻¹)) *
              (∏ k ∈ Finset.range n, star (blaschkeChi a k))) *
              (auxMinus A B lam a n w (t : ℂ) / ((t : ℂ) - (-(I * (lam : ℂ)))) ^ 2) := by
          ext t; rw [hcongr_u t]; ring
        rw [h1]
        exact hint_m.const_mul _
      rw [← integral_const_mul, integral_congr_ae (ae_of_all _ hpoint),
        integral_add hint_sum hint_rem,
        integral_sum_finset _ _ fun k _ ↦
          ((integrable_rationalTarget_mul_star_takenakaMalmquistReal ha A B hlam n k).const_mul
            _).mul_const _,
        integral_const_mul, takenakaMalmquistPartialSum_def]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_mul_const, integral_const_mul, takenakaMalmquistFourierCoeff_def]
      · ring
    have hU :
        blaschkeProd a n w * ((2 * (Real.pi : ℂ) * I)⁻¹ *
          ∫ t : ℝ, rationalTarget A B lam a n (t : ℂ) *
            star (blaschkeProd a n (t : ℂ)) / ((t : ℂ) - w)) =
        (1 / (4 * (lam : ℂ) ^ 2 * nuPolyVal a n (-(I * (lam : ℂ))))) *
          (nuPolyVal a n w / tauPolyVal a n w) *
          ((I * A) / ((lam : ℂ) * (I * (lam : ℂ) + w)) -
            (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + w) ^ 2 -
            (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + w) * star (sigmaSum a n lam)) := by
      rw [integral_congr_ae (ae_of_all _ hcongr_u), integral_const_mul]
      rw [blaschkeProd_eq_mul_nu_div_tau a n w]
      have hchi_prod :
          (∏ k ∈ Finset.range n, blaschkeChi a k) *
            (∏ k ∈ Finset.range n, star (blaschkeChi a k)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun k _ ↦ blaschkeChi_mul_star a k
      calc ((∏ k ∈ Finset.range n, blaschkeChi a k) * (nuPolyVal a n w / tauPolyVal a n w)) *
            ((2 * (Real.pi : ℂ) * I)⁻¹ * ((∏ k ∈ Finset.range n, star (blaschkeChi a k)) *
              ∫ t : ℝ, auxMinus A B lam a n w (t : ℂ) / ((t : ℂ) - -(I * (lam : ℂ))) ^ 2))
          = ((∏ k ∈ Finset.range n, blaschkeChi a k) *
              (∏ k ∈ Finset.range n, star (blaschkeChi a k))) *
            (nuPolyVal a n w / tauPolyVal a n w) *
            ((2 * (Real.pi : ℂ) * I)⁻¹ *
              ∫ t : ℝ, auxMinus A B lam a n w (t : ℂ) / ((t : ℂ) - -(I * (lam : ℂ))) ^ 2) := by
            ring
        _ = (nuPolyVal a n w / tauPolyVal a n w) *
              (-deriv (auxMinus A B lam a n w) (-(I * (lam : ℂ)))) := by
            rw [hchi_prod, one_mul, hc_m]
        _ = _ := by
            rw [neg_deriv_auxMinus_neg_I_mul ha A B hlam n hw]; ring
    have h_comb := hJ.symm.trans hJ_dz
    rw [hU] at h_comb
    linear_combination h_comb
  exact h_ne z hz hz_lam

end ResidueEvaluations

/-! ### 4. Lemma 2.2 (`lemma-r-T`) and Explicit Polynomial Representation -/

section Lemma22

/-- Partial fraction decomposition of $\frac{A + Bz}{(z^2 + \lambda^2)^2}$ (Eq. `(2.20)`):
$$\frac{A + Bz}{(z^2 + \lambda^2)^2} =
\frac{A\mathrm{i}}{4\lambda^3(\mathrm{i}\lambda - z)} +
\frac{A\mathrm{i}}{4\lambda^3(\mathrm{i}\lambda + z)} -
\frac{A + \mathrm{i}\lambda B}{4\lambda^2(\mathrm{i}\lambda - z)^2} -
\frac{A - \mathrm{i}\lambda B}{4\lambda^2(\mathrm{i}\lambda + z)^2}.$$ -/
theorem weightedKernel_partial_fractions (A B : ℂ) {lam : ℝ} (hlam : 0 < lam)
    {z : ℂ} (hz1 : I * (lam : ℂ) - z ≠ 0) (hz2 : I * (lam : ℂ) + z ≠ 0) :
    weightedKernel A B lam z =
      (A * I) / (4 * (lam : ℂ) ^ 3 * (I * (lam : ℂ) - z)) +
        (A * I) / (4 * (lam : ℂ) ^ 3 * (I * (lam : ℂ) + z)) -
        (A + I * (lam : ℂ) * B) / (4 * (lam : ℂ) ^ 2 * (I * (lam : ℂ) - z) ^ 2) -
        (A - I * (lam : ℂ) * B) / (4 * (lam : ℂ) ^ 2 * (I * (lam : ℂ) + z) ^ 2) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hfac : (z ^ 2 + (lam : ℂ) ^ 2) ^ 2 =
      (I * (lam : ℂ) - z) ^ 2 * (I * (lam : ℂ) + z) ^ 2 := by
    have h1 : z ^ 2 + (lam : ℂ) ^ 2 = -((I * (lam : ℂ) - z) * (I * (lam : ℂ) + z)) := by
      ring_nf; simp only [I_sq]; ring
    rw [h1, neg_sq, mul_pow]
  rw [weightedKernel_def, hfac]
  field_simp [hlamC, hz1, hz2]
  have hI2 : I ^ 2 = -1 := I_sq
  have hI4 : I ^ 4 = 1 := by calc I ^ 4 = (I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hI2]; ring
  ring_nf
  simp only [hI2, hI4]
  ring

/-- **Remainder identity for the extremal polynomial $T_{n-1}(z; \lambda)$**: for any `A B : ℂ`,
`0 < lam`, `n : ℕ`, and `z ∈ ℂ_+` with `z ≠ I * lam`:
$$\frac{A + Bz}{(z^2 + \lambda^2)^2} - T_{n-1}(z; \lambda) =
\frac{1}{4\lambda^2} \frac{\tau_n(z)}{\tau_n(\mathrm{i}\lambda)}
\left[\frac{A\mathrm{i}}{\lambda(\mathrm{i}\lambda - z)} -
\frac{A + \mathrm{i}\lambda B}{(\mathrm{i}\lambda - z)^2} +
\frac{A + \mathrm{i}\lambda B}{\mathrm{i}\lambda - z}\Sigma_{n,\lambda}\right] +
\frac{1}{4\lambda^2} \frac{\nu_n(z)}{\nu_n(-\mathrm{i}\lambda)}
\left[\frac{A\mathrm{i}}{\lambda(\mathrm{i}\lambda + z)} -
\frac{A - \mathrm{i}\lambda B}{(\mathrm{i}\lambda + z)^2} -
\frac{A - \mathrm{i}\lambda B}{\mathrm{i}\lambda + z}\overline{\Sigma_{n,\lambda}}\right].$$ -/
theorem weightedKernel_sub_extremalPolyVal_eq {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {z : ℂ} (hz : 0 < z.im)
    (hz_lam : z ≠ I * (lam : ℂ)) :
    weightedKernel A B lam z - extremalPolyVal A B lam a n z =
      (1 / (4 * (lam : ℂ) ^ 2)) * (tauPolyVal a n z / tauPolyVal a n (I * (lam : ℂ))) *
        ((A * I) / ((lam : ℂ) * (I * (lam : ℂ) - z)) -
          (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - z) ^ 2 +
          (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - z) * sigmaSum a n lam) +
      (1 / (4 * (lam : ℂ) ^ 2)) * (nuPolyVal a n z / nuPolyVal a n (-(I * (lam : ℂ)))) *
        ((A * I) / ((lam : ℂ) * (I * (lam : ℂ) + z)) -
          (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + z) ^ 2 -
          (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + z) * star (sigmaSum a n lam)) := by
  have htau_z : tauPolyVal a n z ≠ 0 := tauPolyVal_ne_zero_of_im_nonneg ha n hz.le
  have h1 := congrArg (fun w : ℂ ↦ tauPolyVal a n z * w)
    (rationalTarget_sub_partialSum_eq ha A B hlam n hz hz_lam)
  have hmul_lhs :
      tauPolyVal a n z *
          (rationalTarget A B lam a n z -
            takenakaMalmquistPartialSum a (fun t : ℝ ↦ rationalTarget A B lam a n (t : ℂ)) n z) =
        weightedKernel A B lam z - extremalPolyVal A B lam a n z := by
    rw [mul_sub, extremalPolyVal_def, weightedKernel_def, rationalTarget_def]
    congr 1
    field_simp [htau_z]
  rw [hmul_lhs] at h1
  rw [h1]
  have htau_l : tauPolyVal a n (I * (lam : ℂ)) ≠ 0 :=
    tauPolyVal_ne_zero_of_im_nonneg ha n (by simp [hlam.le])
  have hnu_l : nuPolyVal a n (-(I * (lam : ℂ))) ≠ 0 :=
    nuPolyVal_ne_zero_of_im_nonpos ha n (by simp [hlam.le])
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hz1 : I * (lam : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz_lam)
  have hz2 : I * (lam : ℂ) + z ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  field_simp [htau_z, htau_l, hnu_l, hlamC, hz1, hz2]

/-- **Explicit formula for $T_{n-1}(z; \lambda)$ in terms of $L_{n-1}$ and $M_{n-2}$**:
for any `A B : ℂ`, `0 < lam`, `n : ℕ`, and `z ∈ ℂ_+` with `z ≠ I * lam`:
$$T_{n-1}(z; \lambda) = \frac{1}{4\lambda^2} \Bigg[
  \frac{A\mathrm{i}}{\lambda} L_{n-1}(z, \mathrm{i}\lambda) +
  (A + \mathrm{i}\lambda B)\Sigma_{n,\lambda}\Big(L_{n-1}(z, \mathrm{i}\lambda) -
    (\mathrm{i}\lambda - z)^{-1}\Big) -
  \frac{A\mathrm{i}}{\lambda} L_{n-1}(z, -\mathrm{i}\lambda) +
  (A - \mathrm{i}\lambda B)\overline{\Sigma_{n,\lambda}}\Big(L_{n-1}(z, -\mathrm{i}\lambda) -
    (-\mathrm{i}\lambda - z)^{-1}\Big) -
  (A + \mathrm{i}\lambda B) M_{n-2}(z, \mathrm{i}\lambda) -
  (A - \mathrm{i}\lambda B) M_{n-2}(z, -\mathrm{i}\lambda)
\Bigg].$$ -/
theorem extremalPolyVal_eq_explicit {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {z : ℂ} (hz : 0 < z.im)
    (hz_lam : z ≠ I * (lam : ℂ)) :
    extremalPolyVal A B lam a n z =
      (1 / (4 * (lam : ℂ) ^ 2)) *
        ((A * I / (lam : ℂ)) * lagrangeKernelL a n z (I * (lam : ℂ)) +
          (A + I * (lam : ℂ) * B) * sigmaSum a n lam *
            (lagrangeKernelL a n z (I * (lam : ℂ)) - (I * (lam : ℂ) - z)⁻¹) -
          (A * I / (lam : ℂ)) * lagrangeKernelL a n z (-(I * (lam : ℂ))) +
          (A - I * (lam : ℂ) * B) * star (sigmaSum a n lam) *
            (lagrangeKernelL a n z (-(I * (lam : ℂ))) - (-(I * (lam : ℂ)) - z)⁻¹) -
          (A + I * (lam : ℂ) * B) * quadKernelM a n z (I * (lam : ℂ)) -
          (A - I * (lam : ℂ) * B) * quadKernelM a n z (-(I * (lam : ℂ)))) := by
  have hz1 : I * (lam : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz_lam)
  have hz2 : I * (lam : ℂ) + z ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have hsub := weightedKernel_sub_extremalPolyVal_eq ha A B hlam n hz hz_lam
  have hpf := weightedKernel_partial_fractions A B hlam hz1 hz2
  have hT : extremalPolyVal A B lam a n z =
      weightedKernel A B lam z - (weightedKernel A B lam z - extremalPolyVal A B lam a n z) := by
    ring
  rw [hT, hsub, hpf]
  have hLp : lagrangeKernelL a n z (I * (lam : ℂ)) =
      (tauPolyVal a n (I * (lam : ℂ)) - tauPolyVal a n z) /
        ((I * (lam : ℂ) - z) * tauPolyVal a n (I * (lam : ℂ))) := by
    rw [lagrangeKernelL_def]
    split_ifs with h
    · exact absurd h (by simp [hlam.le])
    · rfl
  have hLm : lagrangeKernelL a n z (-(I * (lam : ℂ))) =
      (nuPolyVal a n (-(I * (lam : ℂ))) - nuPolyVal a n z) /
        ((-(I * (lam : ℂ)) - z) * nuPolyVal a n (-(I * (lam : ℂ)))) := by
    rw [lagrangeKernelL_def]
    split_ifs with h
    · rfl
    · exact absurd (by simp [hlam]) h
  have hMp : quadKernelM a n z (I * (lam : ℂ)) =
      (tauPolyVal a n (I * (lam : ℂ)) - tauPolyVal a n z) /
        ((I * (lam : ℂ) - z) ^ 2 * tauPolyVal a n (I * (lam : ℂ))) := by
    rw [quadKernelM_def]
    split_ifs with h
    · exact absurd h (by simp [hlam.le])
    · rfl
  have hMm : quadKernelM a n z (-(I * (lam : ℂ))) =
      (nuPolyVal a n (-(I * (lam : ℂ))) - nuPolyVal a n z) /
        ((-(I * (lam : ℂ)) - z) ^ 2 * nuPolyVal a n (-(I * (lam : ℂ)))) := by
    rw [quadKernelM_def]
    split_ifs with h
    · rfl
    · exact absurd (by simp [hlam]) h
  rw [hLp, hLm, hMp, hMm]
  have htau_l : tauPolyVal a n (I * (lam : ℂ)) ≠ 0 :=
    tauPolyVal_ne_zero_of_im_nonneg ha n (by simp [hlam.le])
  have hnu_l : nuPolyVal a n (-(I * (lam : ℂ))) ≠ 0 :=
    nuPolyVal_ne_zero_of_im_nonpos ha n (by simp [hlam.le])
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hplus :
      (A * I / (lam : ℂ)) *
          ((tauPolyVal a n (I * (lam : ℂ)) - tauPolyVal a n z) /
            ((I * (lam : ℂ) - z) * tauPolyVal a n (I * (lam : ℂ)))) +
        (A + I * (lam : ℂ) * B) * sigmaSum a n lam *
          ((tauPolyVal a n (I * (lam : ℂ)) - tauPolyVal a n z) /
            ((I * (lam : ℂ) - z) * tauPolyVal a n (I * (lam : ℂ))) - (I * (lam : ℂ) - z)⁻¹) -
        (A + I * (lam : ℂ) * B) *
          ((tauPolyVal a n (I * (lam : ℂ)) - tauPolyVal a n z) /
            ((I * (lam : ℂ) - z) ^ 2 * tauPolyVal a n (I * (lam : ℂ)))) =
      (A * I) / ((lam : ℂ) * (I * (lam : ℂ) - z)) -
        (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - z) ^ 2 -
        (tauPolyVal a n z / tauPolyVal a n (I * (lam : ℂ))) *
          ((A * I) / ((lam : ℂ) * (I * (lam : ℂ) - z)) -
            (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - z) ^ 2 +
            (A + I * (lam : ℂ) * B) / (I * (lam : ℂ) - z) * sigmaSum a n lam) := by
    field_simp [htau_l, hlamC, hz1]
    ring
  have hminus :
      -(A * I / (lam : ℂ)) *
          ((nuPolyVal a n (-(I * (lam : ℂ))) - nuPolyVal a n z) /
            ((-(I * (lam : ℂ)) - z) * nuPolyVal a n (-(I * (lam : ℂ))))) +
        (A - I * (lam : ℂ) * B) * star (sigmaSum a n lam) *
          ((nuPolyVal a n (-(I * (lam : ℂ))) - nuPolyVal a n z) /
            ((-(I * (lam : ℂ)) - z) * nuPolyVal a n (-(I * (lam : ℂ)))) -
            (-(I * (lam : ℂ)) - z)⁻¹) -
        (A - I * (lam : ℂ) * B) *
          ((nuPolyVal a n (-(I * (lam : ℂ))) - nuPolyVal a n z) /
            ((-(I * (lam : ℂ)) - z) ^ 2 * nuPolyVal a n (-(I * (lam : ℂ))))) =
      (A * I) / ((lam : ℂ) * (I * (lam : ℂ) + z)) -
        (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + z) ^ 2 -
        (nuPolyVal a n z / nuPolyVal a n (-(I * (lam : ℂ)))) *
          ((A * I) / ((lam : ℂ) * (I * (lam : ℂ) + z)) -
            (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + z) ^ 2 -
            (A - I * (lam : ℂ) * B) / (I * (lam : ℂ) + z) * star (sigmaSum a n lam)) := by
    have hsq : (-(I * (lam : ℂ)) - z) ^ 2 = (I * (lam : ℂ) + z) ^ 2 := by ring
    have hlin : -(I * (lam : ℂ)) - z = -(I * (lam : ℂ) + z) := by ring
    rw [hsq, hlin]
    field_simp [hnu_l, hlamC, hz2]
    ring_nf
  have hrearr :
      (1 / (4 * (lam : ℂ) ^ 2)) *
        ((A * I / (lam : ℂ)) *
            ((tauPolyVal a n (I * (lam : ℂ)) - tauPolyVal a n z) /
              ((I * (lam : ℂ) - z) * tauPolyVal a n (I * (lam : ℂ)))) +
          (A + I * (lam : ℂ) * B) * sigmaSum a n lam *
            ((tauPolyVal a n (I * (lam : ℂ)) - tauPolyVal a n z) /
              ((I * (lam : ℂ) - z) * tauPolyVal a n (I * (lam : ℂ))) - (I * (lam : ℂ) - z)⁻¹) -
          (A * I / (lam : ℂ)) *
            ((nuPolyVal a n (-(I * (lam : ℂ))) - nuPolyVal a n z) /
              ((-(I * (lam : ℂ)) - z) * nuPolyVal a n (-(I * (lam : ℂ))))) +
          (A - I * (lam : ℂ) * B) * star (sigmaSum a n lam) *
            ((nuPolyVal a n (-(I * (lam : ℂ))) - nuPolyVal a n z) /
              ((-(I * (lam : ℂ)) - z) * nuPolyVal a n (-(I * (lam : ℂ)))) -
              (-(I * (lam : ℂ)) - z)⁻¹) -
          (A + I * (lam : ℂ) * B) *
            ((tauPolyVal a n (I * (lam : ℂ)) - tauPolyVal a n z) /
              ((I * (lam : ℂ) - z) ^ 2 * tauPolyVal a n (I * (lam : ℂ)))) -
          (A - I * (lam : ℂ) * B) *
            ((nuPolyVal a n (-(I * (lam : ℂ))) - nuPolyVal a n z) /
              ((-(I * (lam : ℂ)) - z) ^ 2 * nuPolyVal a n (-(I * (lam : ℂ)))))) =
      (1 / (4 * (lam : ℂ) ^ 2)) *
        (((A * I / (lam : ℂ)) *
            ((tauPolyVal a n (I * (lam : ℂ)) - tauPolyVal a n z) /
              ((I * (lam : ℂ) - z) * tauPolyVal a n (I * (lam : ℂ)))) +
          (A + I * (lam : ℂ) * B) * sigmaSum a n lam *
            ((tauPolyVal a n (I * (lam : ℂ)) - tauPolyVal a n z) /
              ((I * (lam : ℂ) - z) * tauPolyVal a n (I * (lam : ℂ))) - (I * (lam : ℂ) - z)⁻¹) -
          (A + I * (lam : ℂ) * B) *
            ((tauPolyVal a n (I * (lam : ℂ)) - tauPolyVal a n z) /
              ((I * (lam : ℂ) - z) ^ 2 * tauPolyVal a n (I * (lam : ℂ))))) +
        (-(A * I / (lam : ℂ)) *
            ((nuPolyVal a n (-(I * (lam : ℂ))) - nuPolyVal a n z) /
              ((-(I * (lam : ℂ)) - z) * nuPolyVal a n (-(I * (lam : ℂ))))) +
          (A - I * (lam : ℂ) * B) * star (sigmaSum a n lam) *
            ((nuPolyVal a n (-(I * (lam : ℂ))) - nuPolyVal a n z) /
              ((-(I * (lam : ℂ)) - z) * nuPolyVal a n (-(I * (lam : ℂ)))) -
              (-(I * (lam : ℂ)) - z)⁻¹) -
          (A - I * (lam : ℂ) * B) *
            ((nuPolyVal a n (-(I * (lam : ℂ))) - nuPolyVal a n z) /
              ((-(I * (lam : ℂ)) - z) ^ 2 * nuPolyVal a n (-(I * (lam : ℂ))))))) := by ring
  have hz2' : -(I * (lam : ℂ)) - z ≠ 0 := by
    have : -(I * (lam : ℂ)) - z = -(I * (lam : ℂ) + z) := by ring
    rw [this]; exact neg_ne_zero.mpr hz2
  rw [hrearr, hplus, hminus]
  field_simp [htau_l, hnu_l, hlamC, hz1, hz2, hz2']
  ring_nf

/-- The $k$-th basis polynomial $\tau_n(z) \Phi_k(z)$ for $k < n$. -/
noncomputable def basisPoly (a : ℕ → ℂ) (n k : ℕ) : ℂ[X] :=
  C ((Real.sqrt (a k).im : ℝ) : ℂ) *
    (∏ j ∈ Finset.range k, C (blaschkeChi a j) * (X - C (a j))) *
    (∏ j ∈ Finset.Ico (k + 1) n, (X - C (star (a j))))

/-- Definitional unfolding of `basisPoly`. -/
theorem basisPoly_def (a : ℕ → ℂ) (n k : ℕ) :
    basisPoly a n k =
      C ((Real.sqrt (a k).im : ℝ) : ℂ) *
        (∏ j ∈ Finset.range k, C (blaschkeChi a j) * (X - C (a j))) *
        (∏ j ∈ Finset.Ico (k + 1) n, (X - C (star (a j)))) :=
  rfl

/-- For every `k < n` and `z : ℂ` avoiding the poles `star (a j)` (`j ≤ k`),
`(basisPoly a n k).eval z = tauPolyVal a n z * takenakaMalmquistReal a k z`. -/
theorem eval_basisPoly {a : ℕ → ℂ} {n k : ℕ} (hkn : k < n) {z : ℂ}
    (hz : ∀ j ≤ k, z ≠ star (a j)) :
    (basisPoly a n k).eval z = tauPolyVal a n z * takenakaMalmquistReal a k z := by
  have hsplit : tauPolyVal a n z =
      (tauPolyVal a k z * (z - star (a k))) * ∏ j ∈ Finset.Ico (k + 1) n, (z - star (a j)) := by
    rw [tauPolyVal_def, ← Finset.prod_range_mul_prod_Ico _ (Nat.succ_le_of_lt hkn)]
    congr 1
    rw [tauPolyVal_def, Finset.prod_range_succ]
  have htau_k : tauPolyVal a k z ≠ 0 := by
    rw [tauPolyVal_def, Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hz j (Nat.le_of_lt (Finset.mem_range.mp hj)))
  have hzk : z - star (a k) ≠ 0 := sub_ne_zero.mpr (hz k le_rfl)
  simp only [basisPoly, eval_mul, eval_C, eval_prod, eval_sub, eval_X,
    takenakaMalmquistReal_def, blaschkeProd_eq_mul_nu_div_tau a k z, nuPolyVal_def,
    Finset.prod_mul_distrib]
  rw [hsplit]
  field_simp [htau_k, hzk]

/-- The extremal polynomial $T_{n-1}(z; \lambda)$ as an element of `ℂ[X]`. -/
noncomputable def extremalPolynomial (A B : ℂ) (lam : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range n,
    C (takenakaMalmquistFourierCoeff a (fun t : ℝ ↦ rationalTarget A B lam a n (t : ℂ)) k) *
      basisPoly a n k

/-- `extremalPolynomial A B lam a n` has degree strictly less than `n`. -/
theorem degree_extremalPolynomial_lt (A B : ℂ) (lam : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    (extremalPolynomial A B lam a n).degree < n := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hdeg_b : (basisPoly a n k).degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
    simp only [basisPoly]
    calc (C ((Real.sqrt (a k).im : ℝ) : ℂ) *
            (∏ j ∈ Finset.range k, C (blaschkeChi a j) * (X - C (a j))) *
            (∏ j ∈ Finset.Ico (k + 1) n, (X - C (star (a j))))).degree
        ≤ (C ((Real.sqrt (a k).im : ℝ) : ℂ) *
            (∏ j ∈ Finset.range k, C (blaschkeChi a j) * (X - C (a j)))).degree +
          (∏ j ∈ Finset.Ico (k + 1) n, (X - C (star (a j)))).degree :=
            Polynomial.degree_mul_le _ _
      _ ≤ ((C ((Real.sqrt (a k).im : ℝ) : ℂ)).degree +
            (∏ j ∈ Finset.range k, C (blaschkeChi a j) * (X - C (a j))).degree) +
          (∏ j ∈ Finset.Ico (k + 1) n, (X - C (star (a j)))).degree := by
          gcongr; exact Polynomial.degree_mul_le _ _
      _ ≤ (0 + ∑ _j ∈ Finset.range k, (1 : WithBot ℕ)) +
            ∑ _j ∈ Finset.Ico (k + 1) n, (1 : WithBot ℕ) := by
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
          · refine (Polynomial.degree_prod_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            exact (Polynomial.degree_X_sub_C _).le
      _ = ((n - 1 : ℕ) : WithBot ℕ) := by
          simp only [Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul, mul_one,
            zero_add]
          norm_cast
          omega
  calc (C (takenakaMalmquistFourierCoeff a (fun t : ℝ ↦ rationalTarget A B lam a n (t : ℂ)) k) *
          basisPoly a n k).degree
      ≤ (C (takenakaMalmquistFourierCoeff a
          (fun t : ℝ ↦ rationalTarget A B lam a n (t : ℂ)) k)).degree +
        (basisPoly a n k).degree := Polynomial.degree_mul_le _ _
    _ ≤ 0 + ((n - 1 : ℕ) : WithBot ℕ) := by gcongr; exact Polynomial.degree_C_le
    _ < (n : WithBot ℕ) := by
        rw [zero_add]
        exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (Nat.zero_lt_of_lt hkn) Nat.one_pos)

/-- For every `z : ℂ` with `0 ≤ z.im` (in particular, all `z ∈ ℝ` and all `z ∈ ℂ_+`),
`(extremalPolynomial A B lam a n).eval z = extremalPolyVal A B lam a n z`. -/
theorem eval_extremalPolynomial_of_im_nonneg {a : ℕ → ℂ} (ha : ∀ k, 0 < (a k).im)
    (A B : ℂ) (lam : ℝ) (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) :
    (extremalPolynomial A B lam a n).eval z = extremalPolyVal A B lam a n z := by
  have hev : (extremalPolynomial A B lam a n).eval z =
      (Polynomial.evalRingHom z) (extremalPolynomial A B lam a n) := rfl
  rw [hev, extremalPolynomial, map_sum, extremalPolyVal_def, takenakaMalmquistPartialSum_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [coe_evalRingHom, eval_mul, eval_C]
  rw [eval_basisPoly (Finset.mem_range.mp hk) fun j _ ↦
    sub_ne_zero.mp (sub_star_ne_zero_of_im_nonneg (ha j) hz)]
  ring

end Lemma22

end Papers.arxiv_2310_13531
