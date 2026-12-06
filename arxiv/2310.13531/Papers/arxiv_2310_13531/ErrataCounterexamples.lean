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

public import Papers.arxiv_2310_13531.ExtremalTheorem

/-!
# Counterexamples for Compiled Source Discrepancies (`arXiv:2310.13531v1`)

This module provides compiling Lean 4 counterexamples on genuine carriers for the three
discrepancies in the compiled text of V. V. Savchuk, S. O. Chaichenko, and A. L. Shidlich,
*"Extremal problems of weighted approximation on the real axis"* (`arXiv:2310.13531v1`),
documented in `README.md#formalization-notes`:

1. **Eq. `(1.1)`**: the upper product limit $\prod_{k=1}^{n-1}$ gives
   only $n - 1$ factors instead of $n$ factors (so $B_2^{\text{printed}}(z) = B_1^{\text{true}}(z)$,
   violating Dzhrbashyan's identity Eq. `(1.2)` at $n = 2$), and the phase factor
   $\chi_k := |1 + a_k^2| / (1 + a_k^2)$ has zero denominator at
   $a_k = \mathrm{i} \in \mathbb{C}_+$.
2. **Lemma 1.3, Eq. `(1.28)`**: omitting the boundary terms
   $-(\mathrm{i}\lambda - z)^{-1}$ and $-(\mathrm{i}\lambda + z)^{-1}$ from
   $L_{n-1}(z, \mathrm{i}\lambda)$ and $L_{n-1}(z, -\mathrm{i}\lambda)$ yields
   $\frac{7}{24}$ instead of $\frac{3}{8}$ at $z = 2\mathrm{i} \in \mathbb{C}_+$ for
   $n = 1, a_0 = \mathrm{i}, \lambda = 1, A = 1, B = 0$.
3. **Theorem 1.2, Eq. `(1.31)`**: omitting the normalizing factor
   $(16 \lambda^4 |\rho_0|^2)^{-1}$ yields $\frac{17\pi}{256}$ instead of
   $\frac{17\pi}{262144}$ for $n = 1, a_0 = 2\mathrm{i}, A = 1, B = 0, \lambda = 2, \rho_0 = 2$.
-/

open Complex Finset

public section

namespace Papers.arxiv_2310_13531

/-! ### 1. Erratum 1: Product Limit & Phase Factor at $a_k = \mathrm{i}$ in Eq. `(1.1)` -/

/-- Literal phase factor $\chi_k^{\text{printed}} := |1 + a_k^2| / (1 + a_k^2)$ in Eq. `(1.1)`. -/
@[expose] noncomputable def printedChi (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ((‖1 + a k ^ 2‖ : ℝ) : ℂ) / (1 + a k ^ 2)

/-- Definitional unfolding of `printedChi`. -/
theorem printedChi_def (a : ℕ → ℂ) (k : ℕ) :
    printedChi a k = ((‖1 + a k ^ 2‖ : ℝ) : ℂ) / (1 + a k ^ 2) :=
  rfl

/-- Literal Blaschke product $B_n^{\text{printed}}$ from Eq. `(1.1)`: in 0-based indexing
(`m = 0` for $n = 1$, `m ≥ 1` for $n = m + 1$), the upper limit $n - 1$ gives `m` factors
(`blaschkeProd a m z`) instead of `m + 1` factors (`blaschkeProd a (m + 1) z`). -/
@[expose] noncomputable def printedBlaschkeProd (a : ℕ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  if m = 0 then 1 else blaschkeProd a m z

/-- Definitional unfolding of `printedBlaschkeProd`. -/
theorem printedBlaschkeProd_def (a : ℕ → ℂ) (m : ℕ) (z : ℂ) :
    printedBlaschkeProd a m z = if m = 0 then 1 else blaschkeProd a m z :=
  rfl

/-- Takenaka–Malmquist function using the literal `printedBlaschkeProd`. -/
@[expose] noncomputable def printedTakenakaMalmquist (a : ℕ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  (((Real.sqrt (a m).im : ℝ) : ℂ) / (z - star (a m))) * printedBlaschkeProd a m z

/-- Definitional unfolding of `printedTakenakaMalmquist`. -/
theorem printedTakenakaMalmquist_def (a : ℕ → ℂ) (m : ℕ) (z : ℂ) :
    printedTakenakaMalmquist a m z =
      (((Real.sqrt (a m).im : ℝ) : ℂ) / (z - star (a m))) * printedBlaschkeProd a m z :=
  rfl

/-- At the genuine upper-half-plane point $a_0 = \mathrm{i} \in \mathbb{C}_+$, the denominator
$1 + a_0^2$ in $\chi_0 = |1 + a_0^2| / (1 + a_0^2)$ vanishes. -/
theorem erratum1_printedChi_zero_den :
    let a : ℕ → ℂ := fun _ ↦ I
    (∀ k, 0 < (a k).im) ∧ 1 + a 0 ^ 2 = 0 := by
  refine ⟨fun _ ↦ by simp, ?_⟩
  simp [I_sq]

/-- For the genuine upper-half-plane sequence $a_k = 2\mathrm{i} \in \mathbb{C}_+$ (where
$1 + a_k^2 = -3 \neq 0$) and $z = \zeta = 3\mathrm{i} \in \mathbb{C}_+$, the printed Blaschke
product $B_2^{\text{printed}}$ (`printedBlaschkeProd a 1 z`, indexed at $m = 1$ for $n = m + 1 = 2$)
violates Dzhrbashyan's identity (Lemma 1.1, Eq. `(1.2)`): the LHS is
$\frac{1}{12}$ while the RHS evaluates to $\frac{649}{7500}$. -/
theorem erratum1_printed_blaschkeProd_violates_dzhrbashyan :
    let a : ℕ → ℂ := fun _ ↦ (2 : ℂ) * I
    let z : ℂ := (3 : ℂ) * I
    (∀ k, 0 < (a k).im) ∧
    (∀ k, 1 + a k ^ 2 ≠ 0) ∧
    0 < z.im ∧
    z ≠ star z ∧
    (2 * I * (star z - z))⁻¹ ≠
      (∑ k ∈ range 2,
        star (printedTakenakaMalmquist a k z) * printedTakenakaMalmquist a k z) +
      star (printedBlaschkeProd a 1 z) * printedBlaschkeProd a 1 z / (2 * I * (star z - z)) := by
  intro a z
  refine ⟨fun _ ↦ by simp [a], fun _ ↦ ?_, by simp [z], ?_, ?_⟩
  · have h1 : 1 + ((2 : ℂ) * I) ^ 2 = -3 := by
      calc 1 + ((2 : ℂ) * I) ^ 2 = 1 + 4 * I ^ 2 := by ring
        _ = -3 := by rw [I_sq]; ring
    rw [h1]; norm_num
  · intro h0
    have := congrArg Complex.im h0
    simp [z] at this
    norm_num at this
  · have hchi0 : blaschkeChi a 0 = -1 := by
      rw [blaschkeChi_def]
      have h1 : 1 + a 0 ^ 2 = (-3 : ℂ) := by
        calc 1 + ((2 : ℂ) * I) ^ 2 = 1 + 4 * I ^ 2 := by ring
          _ = -3 := by rw [I_sq]; ring
      have hne : (-3 : ℂ) ≠ 0 := by norm_num
      have hnorm : (‖(-3 : ℂ)‖ : ℝ) = 3 := by
        rw [show (-3 : ℂ) = ((-3 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      rw [h1, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hnorm]
      push_cast
      norm_num
    have hbp1 : blaschkeProd a 1 z = -((1 : ℂ) / 5) := by
      rw [blaschkeProd_succ, blaschkeProd_zero, one_mul, hchi0]
      have hnum : z - a 0 = I := by simp [z, a]; ring
      have hden : z - star (a 0) = 5 * I := by simp [z, a]; ring
      rw [hnum, hden]
      field_simp [I_ne_zero]
    have hpbp1 : printedBlaschkeProd a 1 z = -((1 : ℂ) / 5) := by
      change (if (1 : ℕ) = 0 then 1 else blaschkeProd a 1 z) = _
      rw [ite_eq_right_iff.mpr (by decide)]
      exact hbp1
    have hsqrt2 : (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) = (2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hphi0 : printedTakenakaMalmquist a 0 z =
        ((Real.sqrt 2 : ℝ) : ℂ) / (5 * I) := by
      have hden : z - star (a 0) = 5 * I := by simp [z, a]; ring
      simp only [printedTakenakaMalmquist, printedBlaschkeProd, ↓reduceIte, mul_one, hden]
      simp [a]
    have hphi1 : printedTakenakaMalmquist a 1 z =
        (((Real.sqrt 2 : ℝ) : ℂ) / (5 * I)) * (-((1 : ℂ) / 5)) := by
      have hden : z - star (a 1) = 5 * I := by simp [z, a]; ring
      simp only [printedTakenakaMalmquist, hpbp1, hden]
      simp [a]
    have hlhs : (2 * I * (star z - z))⁻¹ = (1 : ℂ) / 12 := by
      have hsub : star z - z = -6 * I := by simp [z]; ring
      rw [hsub]
      rw [show (2 * I * (-6 * I)) = -12 * I ^ 2 by ring, I_sq]
      norm_num
    have hrhs :
        (∑ k ∈ range 2,
          star (printedTakenakaMalmquist a k z) * printedTakenakaMalmquist a k z) +
        star (printedBlaschkeProd a 1 z) * printedBlaschkeProd a 1 z / (2 * I * (star z - z)) =
          (649 : ℂ) / 7500 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, hphi0, hphi1, hpbp1]
      have hterm0 :
          star (((Real.sqrt 2 : ℝ) : ℂ) / (5 * I)) * (((Real.sqrt 2 : ℝ) : ℂ) / (5 * I)) =
            (2 : ℂ) / 25 := by
        have hconj : star (((Real.sqrt 2 : ℝ) : ℂ) / (5 * I)) =
            -((Real.sqrt 2 : ℝ) : ℂ) / (5 * I) := by
          simp only [star_div₀, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
            map_ofNat]
          ring
        rw [hconj, show (-((Real.sqrt 2 : ℝ) : ℂ) / (5 * I)) *
            (((Real.sqrt 2 : ℝ) : ℂ) / (5 * I)) =
          -(((Real.sqrt 2 : ℝ) : ℂ) ^ 2) / (25 * I ^ 2) by ring, hsqrt2, I_sq]
        norm_num
      have hconj_fifth : star (-((1 : ℂ) / 5)) = -((1 : ℂ) / 5) := by norm_num
      have hterm1 :
          star ((((Real.sqrt 2 : ℝ) : ℂ) / (5 * I)) * (-((1 : ℂ) / 5))) *
            ((((Real.sqrt 2 : ℝ) : ℂ) / (5 * I)) * (-((1 : ℂ) / 5))) =
              (2 : ℂ) / 625 := by
        rw [star_mul, hconj_fifth]
        calc (-(1 / 5 : ℂ)) * star (((Real.sqrt 2 : ℝ) : ℂ) / (5 * I)) *
              ((((Real.sqrt 2 : ℝ) : ℂ) / (5 * I)) * (-((1 : ℂ) / 5)))
            = (star (((Real.sqrt 2 : ℝ) : ℂ) / (5 * I)) * (((Real.sqrt 2 : ℝ) : ℂ) / (5 * I))) *
                ((1 : ℂ) / 25) := by ring
          _ = ((2 : ℂ) / 25) * ((1 : ℂ) / 25) := by rw [hterm0]
          _ = (2 : ℂ) / 625 := by norm_num
      have hrem :
          star (-((1 : ℂ) / 5)) * (-((1 : ℂ) / 5)) / (2 * I * (star z - z)) =
            (1 : ℂ) / 300 := by
        have hsub : star z - z = -6 * I := by simp [z]; ring
        rw [hsub, hconj_fifth, show (-((1 : ℂ) / 5)) * (-((1 : ℂ) / 5)) / (2 * I * (-6 * I)) =
          (1 : ℂ) / (-300 * I ^ 2) by ring, I_sq]
        norm_num
      rw [hterm0, hterm1, hrem]
      norm_num
    rw [hlhs, hrhs]
    norm_num

/-! ### 2. Erratum 2: Omitted Boundary Terms in Lemma 1.3, Eq. `(1.28)` -/

/-- Literal Eq. `(1.28)` without the boundary cancellation terms
$-(\mathrm{i}\lambda - z)^{-1}$ and $-(\mathrm{i}\lambda + z)^{-1}$ in the $L_{n-1}$ factors. -/
@[expose] noncomputable def printedExtremalPolyVal (A B : ℂ) (lam : ℝ) (a : ℕ → ℂ) (n : ℕ)
    (z : ℂ) : ℂ :=
  (1 / (4 * (lam : ℂ) ^ 2)) *
    ((A * I / (lam : ℂ) + (A + I * (lam : ℂ) * B) * sigmaSum a n lam) *
        lagrangeKernelL a n z (I * (lam : ℂ)) +
      (A * I / (lam : ℂ) - (A - I * (lam : ℂ) * B) * star (sigmaSum a n lam)) *
        lagrangeKernelL a n z (-(I * (lam : ℂ))) -
      (A + I * (lam : ℂ) * B) * quadKernelM a n z (I * (lam : ℂ)) -
      (A - I * (lam : ℂ) * B) * quadKernelM a n z (-(I * (lam : ℂ))))

/-- Definitional unfolding of `printedExtremalPolyVal`. -/
theorem printedExtremalPolyVal_def (A B : ℂ) (lam : ℝ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    printedExtremalPolyVal A B lam a n z =
      (1 / (4 * (lam : ℂ) ^ 2)) *
        ((A * I / (lam : ℂ) + (A + I * (lam : ℂ) * B) * sigmaSum a n lam) *
            lagrangeKernelL a n z (I * (lam : ℂ)) +
          (A * I / (lam : ℂ) - (A - I * (lam : ℂ) * B) * star (sigmaSum a n lam)) *
            lagrangeKernelL a n z (-(I * (lam : ℂ))) -
          (A + I * (lam : ℂ) * B) * quadKernelM a n z (I * (lam : ℂ)) -
          (A - I * (lam : ℂ) * B) * quadKernelM a n z (-(I * (lam : ℂ)))) :=
  rfl

/-- For $n = 1$, $a_0 = \mathrm{i} \in \mathbb{C}_+$, $\lambda = 1 > 0$, $A = 1$, $B = 0$, the true
extremal polynomial evaluates at $z = 2\mathrm{i} \in \mathbb{C}_+$ to $\frac{3}{8}$, whereas
`printedExtremalPolyVal` evaluates to $\frac{7}{24}$. -/
theorem erratum2_printed_T_formula_discrepancy :
    let a : ℕ → ℂ := fun _ ↦ I
    let z : ℂ := (2 : ℂ) * I
    (∀ k, 0 < (a k).im) ∧
    0 < z.im ∧
    extremalPolyVal 1 0 1 a 1 z = (3 : ℂ) / 8 ∧
    printedExtremalPolyVal 1 0 1 a 1 z = (7 : ℂ) / 24 ∧
    printedExtremalPolyVal 1 0 1 a 1 z ≠ extremalPolyVal 1 0 1 a 1 z := by
  intro a z
  have ha : ∀ k, 0 < (a k).im := fun _ ↦ by simp [a]
  have hz : 0 < z.im := by simp [z]
  have hz_lam : z ≠ I * ((1 : ℝ) : ℂ) := by
    intro h0
    have := congrArg Complex.im h0
    simp [z] at this
  have htau_i : tauPolyVal a 1 I = 2 * I := by
    simp [tauPolyVal_def, a]; ring
  have htau_z : tauPolyVal a 1 z = 3 * I := by
    simp [tauPolyVal_def, a, z]; ring
  have hnu_ni : nuPolyVal a 1 (-I) = -2 * I := by
    simp [nuPolyVal_def, a]; ring
  have hnu_z : nuPolyVal a 1 z = I := by
    simp [nuPolyVal_def, a, z]; ring
  have hsig : sigmaSum a 1 1 = I / 2 := by
    simp [sigmaSum_def, a]; ring
  have hsub1 : I - z = -I := by simp [z]; ring
  have hsub2 : -I - z = -3 * I := by simp [z]; ring
  have hadd2 : z - -I = 3 * I := by simp [z]; ring
  have hL_i : lagrangeKernelL a 1 z I = -I / 2 := by
    rw [lagrangeKernelL_def, ite_eq_right_iff.mpr (by simp), htau_i, htau_z, hsub1]
    rw [show (2 * I - 3 * I) / (-I * (2 * I)) = -I / (-2 * I ^ 2) by ring, I_sq]
    ring
  have hL_ni : lagrangeKernelL a 1 z (-I) = -I / 2 := by
    rw [lagrangeKernelL_def, ite_eq_left_iff.mpr (by simp), hnu_ni, hnu_z, hadd2]
    rw [show (-2 * I - I) / (3 * I * (-2 * I)) = (-3 * I) / (-6 * I ^ 2) by ring, I_sq]
    ring
  have hM_i : quadKernelM a 1 z I = (1 : ℂ) / 2 := by
    rw [quadKernelM_def, ite_eq_right_iff.mpr (by simp), htau_i, htau_z, hsub1]
    rw [show (-I) ^ 2 = I ^ 2 by ring, I_sq]
    field_simp [I_ne_zero]
    ring
  have hM_ni : quadKernelM a 1 z (-I) = -(1 : ℂ) / 6 := by
    rw [quadKernelM_def, ite_eq_left_iff.mpr (by simp), hnu_ni, hnu_z, hsub2]
    rw [show (-2 * I - I) / ((-3 * I) ^ 2 * (-2 * I)) = (-3 * I) / (-18 * I ^ 3) by ring,
      show I ^ 3 = I ^ 2 * I by ring, I_sq]
    field_simp [I_ne_zero]
    ring
  have hinv1 : (I - z)⁻¹ = I := by
    rw [hsub1, inv_neg, inv_I, neg_neg]
  have hinv2 : (I + z)⁻¹ = -I / 3 := by
    have hadd : I + z = 3 * I := by simp [z]; ring
    rw [hadd, mul_inv, inv_I]
    ring
  have hstar : star (I / 2) = -I / 2 := by
    simp [star_div₀, Complex.conj_I]
  have htrue : extremalPolyVal 1 0 1 a 1 z = (3 : ℂ) / 8 := by
    rw [extremalPolyVal_eq_explicit ha 1 0 (by norm_num : (0 : ℝ) < 1) 1 hz hz_lam]
    simp only [Complex.ofReal_one, mul_one, hsig, hL_i, hL_ni, hM_i, hM_ni, hinv1, hinv2, hstar]
    ring_nf
    simp [I_sq]
    norm_num
  have hprint : printedExtremalPolyVal 1 0 1 a 1 z = (7 : ℂ) / 24 := by
    simp only [printedExtremalPolyVal, Complex.ofReal_one, mul_one, hsig, hL_i, hL_ni, hM_i, hM_ni,
      hstar]
    ring_nf
    simp [I_sq]
    norm_num
  refine ⟨ha, hz, htrue, hprint, ?_⟩
  rw [htrue, hprint]
  norm_num

/-! ### 3. Erratum 3: Omitted $(16 \lambda^4 |\rho_0|^2)^{-1}$ Factor in Eq. `(1.31)` -/

/-- Literal RHS of Eq. `(1.31)`, missing the factor
$(16 \lambda^4 |\rho_0|^2)^{-1}$. -/
@[expose] noncomputable def printedInfimumValue (A B lam : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  (2 * Real.pi / (lam * muProd a n lam)) *
    ((A / lam + lam * B * sigmaRe a n lam) ^ 2 +
      (3 * A ^ 2 + lam ^ 2 * B ^ 2) / (2 * lam ^ 2) +
      ((3 * A ^ 2 + lam ^ 2 * B ^ 2) / lam) * sigmaIm a n lam +
      A ^ 2 * (sigmaRe a n lam) ^ 2 +
      (A ^ 2 + lam ^ 2 * B ^ 2) * (sigmaIm a n lam) ^ 2)

/-- Definitional unfolding of `printedInfimumValue`. -/
theorem printedInfimumValue_def (A B lam : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    printedInfimumValue A B lam a n =
      (2 * Real.pi / (lam * muProd a n lam)) *
        ((A / lam + lam * B * sigmaRe a n lam) ^ 2 +
          (3 * A ^ 2 + lam ^ 2 * B ^ 2) / (2 * lam ^ 2) +
          ((3 * A ^ 2 + lam ^ 2 * B ^ 2) / lam) * sigmaIm a n lam +
          A ^ 2 * (sigmaRe a n lam) ^ 2 +
          (A ^ 2 + lam ^ 2 * B ^ 2) * (sigmaIm a n lam) ^ 2) :=
  rfl

/-- For $n = 1$, $a_k = 2\mathrm{i} \in \mathbb{C}_+$ (with $1 + a_k^2 = -3 \neq 0$), $A = 1$,
$B = 0$, $\lambda = 2 > 0$, and $\rho_0 = 2 \neq 0$, the exact minimum of $\mathcal{F}_1(p, 2)$
over $P_0$ is $\frac{17\pi}{262144}$, whereas the printed Eq. `(1.31)` evaluates to
$\frac{17\pi}{256}$. -/
theorem erratum3_printed_infimum_discrepancy :
    let a : ℕ → ℂ := fun _ ↦ (2 : ℂ) * I
    (∀ k, 0 < (a k).im) ∧
    (∀ k, 1 + a k ^ 2 ≠ 0) ∧
    sInf {y : ℝ | ∃ p : Polynomial ℂ, p.degree < ((1 : ℕ) : WithBot ℕ) ∧
        y = weightedL2Functional 1 0 2 (2 : ℂ) a 1 p} = 17 * Real.pi / 262144 ∧
    printedInfimumValue 1 0 2 a 1 = 17 * Real.pi / 256 ∧
    printedInfimumValue 1 0 2 a 1 ≠
      sInf {y : ℝ | ∃ p : Polynomial ℂ, p.degree < ((1 : ℕ) : WithBot ℕ) ∧
        y = weightedL2Functional 1 0 2 (2 : ℂ) a 1 p} := by
  intro a
  have ha : ∀ k, 0 < (a k).im := fun _ ↦ by simp [a]
  have ha_ne : ∀ k, 1 + a k ^ 2 ≠ 0 := fun _ ↦ by
    have h1 : 1 + ((2 : ℂ) * I) ^ 2 = -3 := by
      calc 1 + ((2 : ℂ) * I) ^ 2 = 1 + 4 * I ^ 2 := by ring
        _ = -3 := by rw [I_sq]; ring
    simp only [a]
    rw [h1]
    norm_num
  have htrue :
      sInf {y : ℝ | ∃ p : Polynomial ℂ, p.degree < ((1 : ℕ) : WithBot ℕ) ∧
          y = weightedL2Functional 1 0 2 (2 : ℂ) a 1 p} = 17 * Real.pi / 262144 := by
    rw [sInf_weightedL2Functional_eq ha 1 0 2 (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℂ) ≠ 0) 1]
    simp [exactInfimumValue_def, muProd_def, sigmaRe_def, sigmaIm_def, a]
    ring
  have hprint : printedInfimumValue 1 0 2 a 1 = 17 * Real.pi / 256 := by
    simp [printedInfimumValue_def, muProd_def, sigmaRe_def, sigmaIm_def, a]
    ring
  refine ⟨ha, ha_ne, htrue, hprint, ?_⟩
  rw [htrue, hprint]
  linarith [Real.pi_pos]

end Papers.arxiv_2310_13531
