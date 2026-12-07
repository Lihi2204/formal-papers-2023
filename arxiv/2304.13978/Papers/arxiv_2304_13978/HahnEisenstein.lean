module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kobayashi, "Applications of
   Ramanujan's work on Eisenstein series", arXiv:2304.13978 (v2),
   https://arxiv.org/abs/2304.13978. Original paper copyright (c) 2023 Masato Kobayashi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_13978.DivisorSums
public import Papers.arxiv_2304_13978.EllipticEisenstein

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic

/-!
# Hahn's Eisenstein Series and Unsigned Triangular/Pentagonal Series

This module formalizes Section 2.2, Lemma `\label{l1}` from Section 2.4, and the base definitions
and differential recurrences of $\psi_n(q)$ and $\varepsilon_n(q)$ from Sections 2.3–2.4 of Masato
Kobayashi, *Applications of Ramanujan's work on Eisenstein series*
(`main.tex`, `arXiv:2304.13978v2`):

1. **Hahn's Eisenstein-type series $\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R}$**: defined
   directly by their normalized divisor-sum $q$-series on $\mathbb{C}$, bridged on
   $\lVert q \rVert < 1$ to Ramanujan's $P, Q, R$ at $q$ and $q^2$ and to the $\Gamma_0(2)$
   modular forms `hahnE2Form`, `hahnQForm`, `hahnRForm`.
2. **Multiplicative and algebraic relations (`\mathcal{R} = \mathcal{E}\mathcal{Q}` and Lemma
   `\label{l1}`)**: $\mathcal{R} = \mathcal{E}\mathcal{Q}$, $P = 3\mathcal{P} - 2\mathcal{E}$,
   $Q = 4\mathcal{E}^2 - 3\mathcal{Q}$, $R = -8\mathcal{E}^3 + 9\mathcal{R}$, and the level-$2$
   companions for $Q(q^2)$ and $R(q^2)$.
3. **Proposition `\label{p1}` and L1513 discrepancy counterexample**: elliptic-modulus formulas for
   $\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R}$ on `ModularForm.ellipticDomain` (with the
   corrected exponent $\mathcal{Q} = z^4(1 - x)^2$ from line 1527 and an explicit counterexample at
   $x = 1/2$ to the line 1513 misprint $z^4(1 - x)$), plus Hahn's differential system for
   $q\mathcal{P}', q\mathcal{E}', q\mathcal{Q}'$ and $8q\mathcal{R}'$ on $\lVert q \rVert < 1$.
4. **Unsigned triangular and pentagonal series $\psi_n(q)$ and $\varepsilon_n(q)$**: polymorphic
   definitions (`unsignedPsi`, `unsignedPentagonal`), absolute convergence, real-to-complex
   compatibility, complex analyticity on `Metric.ball (0 : ℂ) 1`, and the differential recurrences
   $8q\psi_n' = \psi_{n+2} - \psi_n$ and $24q\varepsilon_n' = \varepsilon_{n+2} - \varepsilon_n$.

## Main declarations

* `Papers.«arxiv-2304.13978».hahnP`, `Papers.«arxiv-2304.13978».hahnE`,
  `Papers.«arxiv-2304.13978».hahnQ`, `Papers.«arxiv-2304.13978».hahnR`.
* `Papers.«arxiv-2304.13978».hahnR_eq_hahnE_mul_hahnQ`,
  `Papers.«arxiv-2304.13978».ramanujanPQR_eq_hahn`.
* `Papers.«arxiv-2304.13978».hahnP_ellipticNome`, `Papers.«arxiv-2304.13978».hahnE_ellipticNome`,
  `Papers.«arxiv-2304.13978».hahnQ_ellipticNome`, `Papers.«arxiv-2304.13978».hahnR_ellipticNome`,
  `Papers.«arxiv-2304.13978».hahnQ_ellipticNome_ne_pow_four_mul_one_sub_counterexample`.
* `Papers.«arxiv-2304.13978».mul_deriv_hahnP`, `Papers.«arxiv-2304.13978».mul_deriv_hahnE`,
  `Papers.«arxiv-2304.13978».mul_deriv_hahnQ`,
  `Papers.«arxiv-2304.13978».eight_mul_q_mul_deriv_hahnR`.
* `Papers.«arxiv-2304.13978».unsignedPsi`, `Papers.«arxiv-2304.13978».unsignedPentagonal`,
  `Papers.«arxiv-2304.13978».eight_mul_q_mul_deriv_unsignedPsi`,
  `Papers.«arxiv-2304.13978».twentyfour_mul_q_mul_deriv_unsignedPentagonal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13978

open Filter Metric UpperHalfPlane ModularForm QSeries
open scoped Topology

/-! ### 1. Hahn's Eisenstein Series $\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R}$ -/

/-- Hahn's weight-$2$ quasimodular series
$\mathcal{P}(q) = \sum_{n=0}^{\infty} 8\widetilde{\sigma}(n) q^n$ with
$\widetilde{\sigma}(0) = 1/8$. -/
def hahnP (q : ℂ) : ℂ :=
  ∑' n : ℕ, 8 * (altSigmaNorm (1 / 8) 1 n : ℂ) * q ^ n

/-- Explicit defining formula for `hahnP`. -/
theorem hahnP_def (q : ℂ) :
    hahnP q = ∑' n : ℕ, 8 * (altSigmaNorm (1 / 8) 1 n : ℂ) * q ^ n := by rfl

/-- Hahn's weight-$2$ $\Gamma_0(2)$ Eisenstein series
$\mathcal{E}(q) = \sum_{n=0}^{\infty} 24\widehat{\sigma}(n) q^n$ with
$\widehat{\sigma}(0) = 1/24$. -/
def hahnE (q : ℂ) : ℂ :=
  ∑' n : ℕ, 24 * (oddSignSigmaNorm (1 / 24) 1 n : ℂ) * q ^ n

/-- Explicit defining formula for `hahnE`. -/
theorem hahnE_def (q : ℂ) :
    hahnE q = ∑' n : ℕ, 24 * (oddSignSigmaNorm (1 / 24) 1 n : ℂ) * q ^ n := by rfl

/-- Hahn's weight-$4$ $\Gamma_0(2)$ Eisenstein series
$\mathcal{Q}(q) = \sum_{n=0}^{\infty} (-16\widetilde{\sigma}_3(n)) q^n$ with
$\widetilde{\sigma}_3(0) = -1/16$. -/
def hahnQ (q : ℂ) : ℂ :=
  ∑' n : ℕ, -16 * (altSigmaNorm (-1 / 16) 3 n : ℂ) * q ^ n

/-- Explicit defining formula for `hahnQ`. -/
theorem hahnQ_def (q : ℂ) :
    hahnQ q = ∑' n : ℕ, -16 * (altSigmaNorm (-1 / 16) 3 n : ℂ) * q ^ n := by rfl

/-- Weight-$6$ $\Gamma_0(2)$ Eisenstein series
$\mathcal{R}(q) = \sum_{n=0}^{\infty} 8\widetilde{\sigma}_5(n) q^n$ with
$\widetilde{\sigma}_5(0) = 1/8$. -/
def hahnR (q : ℂ) : ℂ :=
  ∑' n : ℕ, 8 * (altSigmaNorm (1 / 8) 5 n : ℂ) * q ^ n

/-- Explicit defining formula for `hahnR`. -/
theorem hahnR_def (q : ℂ) :
    hahnR q = ∑' n : ℕ, 8 * (altSigmaNorm (1 / 8) 5 n : ℂ) * q ^ n := by rfl

@[simp, grind =]
theorem hahnP_zero : hahnP 0 = 1 := by
  rw [hahnP_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

@[simp, grind =]
theorem hahnE_zero : hahnE 0 = 1 := by
  rw [hahnE_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

@[simp, grind =]
theorem hahnQ_zero : hahnQ 0 = 1 := by
  rw [hahnQ_def, tsum_eq_single 0]
  · simp; norm_num
  · intro n hn; simp [zero_pow hn]

@[simp, grind =]
theorem hahnR_zero : hahnR 0 = 1 := by
  rw [hahnR_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

private lemma hasSum_even_of_hasSum_sq {c : ℕ → ℂ} {q S : ℂ}
    (h : HasSum (fun m : ℕ ↦ c m * (q ^ 2) ^ m) S) :
    HasSum (fun n : ℕ ↦ (if 2 ∣ n then c (n / 2) else 0) * q ^ n) S := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b (hab : 2 * a = 2 * b) ↦ by omega
  let g : ℕ → ℂ := fun n ↦ (if 2 ∣ n then c (n / 2) else 0) * q ^ n
  have hcomp : (fun m : ℕ ↦ g (2 * m)) = fun m : ℕ ↦ c m * (q ^ 2) ^ m := by
    ext m; simp [g, pow_mul]
  rw [← hcomp] at h
  exact (hinj.hasSum_iff fun n hn ↦ by
    have h2 : ¬ 2 ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [h2]).mp h

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

/-- Convergent $q$-series of `hahnP` on $\lVert q \rVert < 1$, with sum
$(4 P(q^2) - P(q)) / 3$. -/
theorem hasSum_hahnP_ramanujanP {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ 8 * (altSigmaNorm (1 / 8) 1 n : ℂ) * q ^ n)
      ((4 * ramanujanP (q ^ 2) - ramanujanP q) / 3) := by
  have h1 := hasSum_ramanujanP hq
  have h2 := hasSum_even_of_hasSum_sq (hasSum_ramanujanP (norm_sq_lt_one hq))
  refine (((h2.mul_left 4).sub h1).div_const 3).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp; norm_num
  · rw [ite_eq_right hn, altSigmaNorm_of_ne_zero _ _ hn]
    push_cast
    rw [altSigma_eq_sigma_sub 1 n]
    split_ifs with hdiv hn2
    · omega
    · push_cast; norm_num; ring
    · push_cast; norm_num; ring

/-- Level-$2$ relation $\mathcal{P}(q) = (4 P(q^2) - P(q)) / 3$ for $\lVert q \rVert < 1$. -/
theorem hahnP_eq_ramanujanP {q : ℂ} (hq : ‖q‖ < 1) :
    hahnP q = (4 * ramanujanP (q ^ 2) - ramanujanP q) / 3 := by
  rw [hahnP_def]; exact (hasSum_hahnP_ramanujanP hq).tsum_eq

/-- Convergent $q$-series of `hahnP` on $\lVert q \rVert < 1$. -/
theorem hasSum_hahnP {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ 8 * (altSigmaNorm (1 / 8) 1 n : ℂ) * q ^ n) (hahnP q) := by
  rw [hahnP_eq_ramanujanP hq]; exact hasSum_hahnP_ramanujanP hq

/-- Positive-index $q$-series expansion $\mathcal{P}(q) = 1 + 8 \sum_{n=1}^{\infty}
\widetilde{\sigma}(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem hahnP_eq_one_add_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    hahnP q = 1 + 8 * ∑' n : ℕ+, (altSigma 1 n : ℂ) * q ^ (n : ℕ) := by
  have hs := (hasSum_hahnP hq).summable
  rw [hahnP_def, hs.tsum_eq_zero_add]
  have hs' : Summable fun n : ℕ ↦ (altSigma 1 (n + 1) : ℂ) * q ^ (n + 1) := by
    refine ((summable_nat_add_iff 1).mpr hs).div_const 8 |>.congr fun n ↦ ?_
    rw [altSigmaNorm_of_ne_zero _ _ (Nat.succ_ne_zero n)]; push_cast; ring
  rw [altSigmaNorm_zero, tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (altSigma 1 n : ℂ) * q ^ n),
    ← hs'.tsum_mul_left]
  congr 1
  · push_cast; norm_num
  · refine tsum_congr fun n ↦ ?_
    rw [altSigmaNorm_of_ne_zero _ _ (Nat.succ_ne_zero n)]; push_cast; ring

/-- Convergent $q$-series of `hahnE` on $\lVert q \rVert < 1$, with sum $2 P(q^2) - P(q)$. -/
theorem hasSum_hahnE_ramanujanP {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ 24 * (oddSignSigmaNorm (1 / 24) 1 n : ℂ) * q ^ n)
      (2 * ramanujanP (q ^ 2) - ramanujanP q) := by
  have h1 := hasSum_ramanujanP hq
  have h2 := hasSum_even_of_hasSum_sq (hasSum_ramanujanP (norm_sq_lt_one hq))
  refine ((h2.mul_left 2).sub h1).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp; norm_num
  · rw [ite_eq_right hn, oddSignSigmaNorm_of_ne_zero _ _ hn]
    push_cast
    rw [oddSignSigma_eq_sigma_sub 1 n]
    split_ifs with hdiv hn2
    · omega
    · push_cast; norm_num; ring
    · push_cast; norm_num

/-- Level-$2$ relation $\mathcal{E}(q) = 2 P(q^2) - P(q)$ for $\lVert q \rVert < 1$. -/
theorem hahnE_eq_ramanujanP {q : ℂ} (hq : ‖q‖ < 1) :
    hahnE q = 2 * ramanujanP (q ^ 2) - ramanujanP q := by
  rw [hahnE_def]; exact (hasSum_hahnE_ramanujanP hq).tsum_eq

/-- Convergent $q$-series of `hahnE` on $\lVert q \rVert < 1$. -/
theorem hasSum_hahnE {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ 24 * (oddSignSigmaNorm (1 / 24) 1 n : ℂ) * q ^ n) (hahnE q) := by
  rw [hahnE_eq_ramanujanP hq]; exact hasSum_hahnE_ramanujanP hq

/-- Positive-index $q$-series expansion $\mathcal{E}(q) = 1 + 24 \sum_{n=1}^{\infty}
\widehat{\sigma}(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem hahnE_eq_one_add_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    hahnE q = 1 + 24 * ∑' n : ℕ+, (oddSignSigma 1 n : ℂ) * q ^ (n : ℕ) := by
  have hs := (hasSum_hahnE hq).summable
  rw [hahnE_def, hs.tsum_eq_zero_add]
  have hs' : Summable fun n : ℕ ↦ (oddSignSigma 1 (n + 1) : ℂ) * q ^ (n + 1) := by
    refine ((summable_nat_add_iff 1).mpr hs).div_const 24 |>.congr fun n ↦ ?_
    rw [oddSignSigmaNorm_of_ne_zero _ _ (Nat.succ_ne_zero n)]; push_cast; ring
  rw [oddSignSigmaNorm_zero,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (oddSignSigma 1 n : ℂ) * q ^ n),
    ← hs'.tsum_mul_left]
  congr 1
  · push_cast; norm_num
  · refine tsum_congr fun n ↦ ?_
    rw [oddSignSigmaNorm_of_ne_zero _ _ (Nat.succ_ne_zero n)]; push_cast; ring

/-- Convergent $q$-series of `hahnQ` on $\lVert q \rVert < 1$, with sum
$(16 Q(q^2) - Q(q)) / 15$. -/
theorem hasSum_hahnQ_ramanujanQ {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ -16 * (altSigmaNorm (-1 / 16) 3 n : ℂ) * q ^ n)
      ((16 * ramanujanQ (q ^ 2) - ramanujanQ q) / 15) := by
  have h1 := hasSum_ramanujanQ hq
  have h2 := hasSum_even_of_hasSum_sq (hasSum_ramanujanQ (norm_sq_lt_one hq))
  refine (((h2.mul_left 16).sub h1).div_const 15).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp; norm_num
  · rw [ite_eq_right hn, altSigmaNorm_of_ne_zero _ _ hn]
    push_cast
    rw [altSigma_eq_sigma_sub 3 n]
    split_ifs with hdiv hn2
    · omega
    · push_cast; norm_num; ring
    · push_cast; norm_num; ring

/-- Level-$2$ relation $\mathcal{Q}(q) = (16 Q(q^2) - Q(q)) / 15$ for $\lVert q \rVert < 1$. -/
theorem hahnQ_eq_ramanujanQ {q : ℂ} (hq : ‖q‖ < 1) :
    hahnQ q = (16 * ramanujanQ (q ^ 2) - ramanujanQ q) / 15 := by
  rw [hahnQ_def]; exact (hasSum_hahnQ_ramanujanQ hq).tsum_eq

/-- Convergent $q$-series of `hahnQ` on $\lVert q \rVert < 1$. -/
theorem hasSum_hahnQ {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ -16 * (altSigmaNorm (-1 / 16) 3 n : ℂ) * q ^ n) (hahnQ q) := by
  rw [hahnQ_eq_ramanujanQ hq]; exact hasSum_hahnQ_ramanujanQ hq

/-- Positive-index $q$-series expansion $\mathcal{Q}(q) = 1 - 16 \sum_{n=1}^{\infty}
\widetilde{\sigma}_3(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem hahnQ_eq_one_sub_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    hahnQ q = 1 - 16 * ∑' n : ℕ+, (altSigma 3 n : ℂ) * q ^ (n : ℕ) := by
  have hs := (hasSum_hahnQ hq).summable
  rw [hahnQ_def, hs.tsum_eq_zero_add]
  have hs' : Summable fun n : ℕ ↦ (altSigma 3 (n + 1) : ℂ) * q ^ (n + 1) := by
    refine ((summable_nat_add_iff 1).mpr hs).div_const (-16) |>.congr fun n ↦ ?_
    rw [altSigmaNorm_of_ne_zero _ _ (Nat.succ_ne_zero n)]; push_cast; ring
  rw [altSigmaNorm_zero, tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (altSigma 3 n : ℂ) * q ^ n),
    ← hs'.tsum_mul_left]
  have h0 : -16 * ((-1 / 16 : ℚ) : ℂ) * q ^ 0 = 1 := by push_cast; norm_num
  rw [h0, sub_eq_add_neg]
  congr 1
  rw [← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [altSigmaNorm_of_ne_zero _ _ (Nat.succ_ne_zero n)]; push_cast; ring

/-- Convergent $q$-series of `hahnR` on $\lVert q \rVert < 1$, with sum
$(64 R(q^2) - R(q)) / 63$. -/
theorem hasSum_hahnR_ramanujanR {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ 8 * (altSigmaNorm (1 / 8) 5 n : ℂ) * q ^ n)
      ((64 * ramanujanR (q ^ 2) - ramanujanR q) / 63) := by
  have h1 := hasSum_ramanujanR hq
  have h2 := hasSum_even_of_hasSum_sq (hasSum_ramanujanR (norm_sq_lt_one hq))
  refine (((h2.mul_left 64).sub h1).div_const 63).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp; norm_num
  · rw [ite_eq_right hn, altSigmaNorm_of_ne_zero _ _ hn]
    push_cast
    rw [altSigma_eq_sigma_sub 5 n]
    split_ifs with hdiv hn2
    · omega
    · push_cast; norm_num; ring
    · push_cast; norm_num; ring

/-- Level-$2$ relation $\mathcal{R}(q) = (64 R(q^2) - R(q)) / 63$ for $\lVert q \rVert < 1$. -/
theorem hahnR_eq_ramanujanR {q : ℂ} (hq : ‖q‖ < 1) :
    hahnR q = (64 * ramanujanR (q ^ 2) - ramanujanR q) / 63 := by
  rw [hahnR_def]; exact (hasSum_hahnR_ramanujanR hq).tsum_eq

/-- Convergent $q$-series of `hahnR` on $\lVert q \rVert < 1$. -/
theorem hasSum_hahnR {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ 8 * (altSigmaNorm (1 / 8) 5 n : ℂ) * q ^ n) (hahnR q) := by
  rw [hahnR_eq_ramanujanR hq]; exact hasSum_hahnR_ramanujanR hq

/-- Positive-index $q$-series expansion $\mathcal{R}(q) = 1 + 8 \sum_{n=1}^{\infty}
\widetilde{\sigma}_5(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem hahnR_eq_one_add_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    hahnR q = 1 + 8 * ∑' n : ℕ+, (altSigma 5 n : ℂ) * q ^ (n : ℕ) := by
  have hs := (hasSum_hahnR hq).summable
  rw [hahnR_def, hs.tsum_eq_zero_add]
  have hs' : Summable fun n : ℕ ↦ (altSigma 5 (n + 1) : ℂ) * q ^ (n + 1) := by
    refine ((summable_nat_add_iff 1).mpr hs).div_const 8 |>.congr fun n ↦ ?_
    rw [altSigmaNorm_of_ne_zero _ _ (Nat.succ_ne_zero n)]; push_cast; ring
  rw [altSigmaNorm_zero, tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (altSigma 5 n : ℂ) * q ^ n),
    ← hs'.tsum_mul_left]
  congr 1
  · push_cast; norm_num
  · refine tsum_congr fun n ↦ ?_
    rw [altSigmaNorm_of_ne_zero _ _ (Nat.succ_ne_zero n)]; push_cast; ring

/-! ### 2. Analyticity, Cusp-Function Bridges, $\mathcal{R} = \mathcal{E}\mathcal{Q}$, and
Lemma `\label{l1}` -/

private lemma differentiableAt_comp_sq {F : ℂ → ℂ} {q : ℂ}
    (hF : DifferentiableAt ℂ F (q ^ 2)) :
    DifferentiableAt ℂ (fun w : ℂ ↦ F (w ^ 2)) q :=
  (HasDerivAt.comp (h₂ := F) (h := fun w : ℂ ↦ w ^ 2) q hF.hasDerivAt
    (hasDerivAt_pow 2 q)).differentiableAt

/-- `hahnP` is complex analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_hahnP : AnalyticOnNhd ℂ hahnP (Metric.ball (0 : ℂ) 1) := by
  refine (DifferentiableOn.analyticOnNhd (fun q hq ↦ ?_) Metric.isOpen_ball)
  have hqn := mem_ball_zero_iff.mp hq
  have hev : hahnP =ᶠ[𝓝 q] fun w ↦ (4 * ramanujanP (w ^ 2) - ramanujanP w) / 3 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with w hw
    exact hahnP_eq_ramanujanP (mem_ball_zero_iff.mp hw)
  have hd : DifferentiableAt ℂ (fun w ↦ (4 * ramanujanP (w ^ 2) - ramanujanP w) / 3) q :=
    ((((differentiableAt_comp_sq (differentiableAt_ramanujanP (norm_sq_lt_one hqn))).const_mul
      4).fun_sub (differentiableAt_ramanujanP hqn)).div_const 3)
  exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

/-- `hahnE` is complex analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_hahnE : AnalyticOnNhd ℂ hahnE (Metric.ball (0 : ℂ) 1) := by
  refine (DifferentiableOn.analyticOnNhd (fun q hq ↦ ?_) Metric.isOpen_ball)
  have hqn := mem_ball_zero_iff.mp hq
  have hev : hahnE =ᶠ[𝓝 q] fun w ↦ 2 * ramanujanP (w ^ 2) - ramanujanP w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with w hw
    exact hahnE_eq_ramanujanP (mem_ball_zero_iff.mp hw)
  have hd : DifferentiableAt ℂ (fun w ↦ 2 * ramanujanP (w ^ 2) - ramanujanP w) q :=
    ((differentiableAt_comp_sq (differentiableAt_ramanujanP (norm_sq_lt_one hqn))).const_mul
      2).fun_sub (differentiableAt_ramanujanP hqn)
  exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

/-- `hahnQ` is complex analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_hahnQ : AnalyticOnNhd ℂ hahnQ (Metric.ball (0 : ℂ) 1) := by
  refine (DifferentiableOn.analyticOnNhd (fun q hq ↦ ?_) Metric.isOpen_ball)
  have hqn := mem_ball_zero_iff.mp hq
  have hev : hahnQ =ᶠ[𝓝 q] fun w ↦ (16 * ramanujanQ (w ^ 2) - ramanujanQ w) / 15 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with w hw
    exact hahnQ_eq_ramanujanQ (mem_ball_zero_iff.mp hw)
  have hd : DifferentiableAt ℂ (fun w ↦ (16 * ramanujanQ (w ^ 2) - ramanujanQ w) / 15) q :=
    ((((differentiableAt_comp_sq (differentiableAt_ramanujanQ (norm_sq_lt_one hqn))).const_mul
      16).fun_sub (differentiableAt_ramanujanQ hqn)).div_const 15)
  exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

/-- `hahnR` is complex analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_hahnR : AnalyticOnNhd ℂ hahnR (Metric.ball (0 : ℂ) 1) := by
  refine (DifferentiableOn.analyticOnNhd (fun q hq ↦ ?_) Metric.isOpen_ball)
  have hqn := mem_ball_zero_iff.mp hq
  have hev : hahnR =ᶠ[𝓝 q] fun w ↦ (64 * ramanujanR (w ^ 2) - ramanujanR w) / 63 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with w hw
    exact hahnR_eq_ramanujanR (mem_ball_zero_iff.mp hw)
  have hd : DifferentiableAt ℂ (fun w ↦ (64 * ramanujanR (w ^ 2) - ramanujanR w) / 63) q :=
    ((((differentiableAt_comp_sq (differentiableAt_ramanujanR (norm_sq_lt_one hqn))).const_mul
      64).fun_sub (differentiableAt_ramanujanR hqn)).div_const 63)
  exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

/-- `hahnP` is differentiable at every point with $\lVert q \rVert < 1$. -/
theorem differentiableAt_hahnP {q : ℂ} (hq : ‖q‖ < 1) : DifferentiableAt ℂ hahnP q :=
  (analyticOnNhd_hahnP q (mem_ball_zero_iff.mpr hq)).differentiableAt

/-- `hahnE` is differentiable at every point with $\lVert q \rVert < 1$. -/
theorem differentiableAt_hahnE {q : ℂ} (hq : ‖q‖ < 1) : DifferentiableAt ℂ hahnE q :=
  (analyticOnNhd_hahnE q (mem_ball_zero_iff.mpr hq)).differentiableAt

/-- `hahnQ` is differentiable at every point with $\lVert q \rVert < 1$. -/
theorem differentiableAt_hahnQ {q : ℂ} (hq : ‖q‖ < 1) : DifferentiableAt ℂ hahnQ q :=
  (analyticOnNhd_hahnQ q (mem_ball_zero_iff.mpr hq)).differentiableAt

/-- `hahnR` is differentiable at every point with $\lVert q \rVert < 1$. -/
theorem differentiableAt_hahnR {q : ℂ} (hq : ‖q‖ < 1) : DifferentiableAt ℂ hahnR q :=
  (analyticOnNhd_hahnR q (mem_ball_zero_iff.mpr hq)).differentiableAt

private lemma eq_zero_of_eq_on_punctured_ball {f g : ℂ → ℂ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (hfg : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → f w = g w) : f 0 = g 0 := by
  have hev : f =ᶠ[𝓝[≠] (0 : ℂ)] g := by
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (mem_ball_self one_pos)),
      self_mem_nhdsWithin] with w hw1 hw2
    exact hfg w (mem_ball_zero_iff.mp hw1) hw2
  exact tendsto_nhds_unique ((hf.mono_left nhdsWithin_le_nhds).congr' hev)
    (hg.mono_left nhdsWithin_le_nhds)

private lemma qParam_one_scaleGL_two (τ : ℍ) :
    Function.Periodic.qParam 1 ((TauCeti.scaleGL 2 • τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) ^ 2 := by
  rw [TauCeti.coe_scaleGL_smul]
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma exists_qParam_one_and_scaleGL_two {w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    ∃ τ : ℍ, Function.Periodic.qParam 1 (τ : ℂ) = w ∧
      Function.Periodic.qParam 1 ((TauCeti.scaleGL 2 • τ : ℍ) : ℂ) = w ^ 2 := by
  let τ : ℍ := ⟨Function.Periodic.invQParam 1 w,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hw hw0⟩
  have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = w :=
    Function.Periodic.qParam_right_inv one_ne_zero hw0
  exact ⟨τ, hqτ, by rw [qParam_one_scaleGL_two, hqτ]⟩

/-- Identification of `hahnE` with `UpperHalfPlane.cuspFunction 1 hahnE2Form` on
$\lVert q \rVert < 1$. -/
theorem hahnE_eq_cuspFunction {q : ℂ} (hq : ‖q‖ < 1) :
    hahnE q = UpperHalfPlane.cuspFunction 1 hahnE2Form q := by
  have hpunc : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 →
      hahnE w = UpperHalfPlane.cuspFunction 1 hahnE2Form w := fun w hw hw0 ↦ by
    obtain ⟨τ, hqτ, hq2τ⟩ := exists_qParam_one_and_scaleGL_two hw hw0
    rw [hahnE_eq_ramanujanP hw, ← hqτ,
      SlashInvariantFormClass.eq_cuspFunction hahnE2Form τ
        (TauCeti.one_mem_strictPeriods_Gamma0_map 2) one_ne_zero,
      hahnE2Form_apply, hqτ, ← hq2τ, ramanujanP_qParam, ← hqτ, ramanujanP_qParam]
  rcases eq_or_ne q 0 with rfl | hq0
  · exact eq_zero_of_eq_on_punctured_ball
      (analyticOnNhd_hahnE 0 (mem_ball_self one_pos)).continuousAt
      (analyticOnNhd_cuspFunction_hahnE2Form 0 (mem_ball_self one_pos)).continuousAt hpunc
  · exact hpunc q hq hq0

/-- Identification of `hahnQ` with `UpperHalfPlane.cuspFunction 1 hahnQForm` on
$\lVert q \rVert < 1$. -/
theorem hahnQ_eq_cuspFunction {q : ℂ} (hq : ‖q‖ < 1) :
    hahnQ q = UpperHalfPlane.cuspFunction 1 hahnQForm q := by
  have hpunc : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 →
      hahnQ w = UpperHalfPlane.cuspFunction 1 hahnQForm w := fun w hw hw0 ↦ by
    obtain ⟨τ, hqτ, hq2τ⟩ := exists_qParam_one_and_scaleGL_two hw hw0
    rw [hahnQ_eq_ramanujanQ hw, ← hqτ,
      SlashInvariantFormClass.eq_cuspFunction hahnQForm τ
        (TauCeti.one_mem_strictPeriods_Gamma0_map 2) one_ne_zero,
      hahnQForm_apply, hqτ, ← hq2τ, ramanujanQ_qParam, ← hqτ, ramanujanQ_qParam]
  rcases eq_or_ne q 0 with rfl | hq0
  · exact eq_zero_of_eq_on_punctured_ball
      (analyticOnNhd_hahnQ 0 (mem_ball_self one_pos)).continuousAt
      (analyticOnNhd_cuspFunction_hahnQForm 0 (mem_ball_self one_pos)).continuousAt hpunc
  · exact hpunc q hq hq0

/-- Identification of `hahnR` with `UpperHalfPlane.cuspFunction 1 hahnRForm` on
$\lVert q \rVert < 1$. -/
theorem hahnR_eq_cuspFunction {q : ℂ} (hq : ‖q‖ < 1) :
    hahnR q = UpperHalfPlane.cuspFunction 1 hahnRForm q := by
  have hpunc : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 →
      hahnR w = UpperHalfPlane.cuspFunction 1 hahnRForm w := fun w hw hw0 ↦ by
    obtain ⟨τ, hqτ, hq2τ⟩ := exists_qParam_one_and_scaleGL_two hw hw0
    rw [hahnR_eq_ramanujanR hw, ← hqτ,
      SlashInvariantFormClass.eq_cuspFunction hahnRForm τ
        (TauCeti.one_mem_strictPeriods_Gamma0_map 2) one_ne_zero,
      hahnRForm_apply, hqτ, ← hq2τ, ramanujanR_qParam, ← hqτ, ramanujanR_qParam]
  rcases eq_or_ne q 0 with rfl | hq0
  · exact eq_zero_of_eq_on_punctured_ball
      (analyticOnNhd_hahnR 0 (mem_ball_self one_pos)).continuousAt
      (analyticOnNhd_cuspFunction_hahnRForm 0 (mem_ball_self one_pos)).continuousAt hpunc
  · exact hpunc q hq hq0

@[simp, grind =]
theorem hahnE_qParam (τ : ℍ) : hahnE (Function.Periodic.qParam 1 (τ : ℂ)) = hahnE2Form τ := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 := by
    simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  rw [hahnE_eq_cuspFunction hq,
    SlashInvariantFormClass.eq_cuspFunction hahnE2Form τ
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2) one_ne_zero]

@[simp, grind =]
theorem hahnQ_qParam (τ : ℍ) : hahnQ (Function.Periodic.qParam 1 (τ : ℂ)) = hahnQForm τ := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 := by
    simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  rw [hahnQ_eq_cuspFunction hq,
    SlashInvariantFormClass.eq_cuspFunction hahnQForm τ
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2) one_ne_zero]

@[simp, grind =]
theorem hahnR_qParam (τ : ℍ) : hahnR (Function.Periodic.qParam 1 (τ : ℂ)) = hahnRForm τ := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 := by
    simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  rw [hahnR_eq_cuspFunction hq,
    SlashInvariantFormClass.eq_cuspFunction hahnRForm τ
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2) one_ne_zero]

/-- Multiplicative relation $\mathcal{R}(q) = \mathcal{E}(q)\mathcal{Q}(q)$ on
$\lVert q \rVert < 1$ (`main.tex` line 1526). -/
theorem hahnR_eq_hahnE_mul_hahnQ {q : ℂ} (hq : ‖q‖ < 1) :
    hahnR q = hahnE q * hahnQ q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · set τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    rw [← hqτ, hahnR_qParam, hahnE_qParam, hahnQ_qParam]
    exact hahnRForm_eq_hahnE2Form_mul_hahnQForm τ

/-- **Lemma `\label{l1}` (part 1)**: $P(q) = 3\mathcal{P}(q) - 2\mathcal{E}(q)$ on
$\lVert q \rVert < 1$. -/
theorem ramanujanP_eq_three_mul_hahnP_sub_two_mul_hahnE {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanP q = 3 * hahnP q - 2 * hahnE q := by
  rw [hahnP_eq_ramanujanP hq, hahnE_eq_ramanujanP hq]; ring

/-- Companion level-$2$ relation $P(q^2) = (3\mathcal{P}(q) - \mathcal{E}(q)) / 2$ on
$\lVert q \rVert < 1$. -/
theorem ramanujanP_sq_arg_eq {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanP (q ^ 2) = (3 * hahnP q - hahnE q) / 2 := by
  rw [hahnP_eq_ramanujanP hq, hahnE_eq_ramanujanP hq]; ring

/-- **Lemma `\label{l1}` (part 2)**: $Q(q) = 4\mathcal{E}(q)^2 - 3\mathcal{Q}(q)$ on
$\lVert q \rVert < 1$. -/
theorem ramanujanQ_eq_four_mul_hahnE_sq_sub_three_mul_hahnQ {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanQ q = 4 * hahnE q ^ 2 - 3 * hahnQ q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp; norm_num
  · set τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    rw [← hqτ, ramanujanQ_qParam, hahnE_qParam, hahnQ_qParam]
    exact E₄_eq_four_mul_hahnE2Form_sq_sub_three_mul_hahnQForm τ

/-- Companion level-$2$ relation $Q(q^2) = (\mathcal{E}(q)^2 + 3\mathcal{Q}(q)) / 4$ on
$\lVert q \rVert < 1$. -/
theorem ramanujanQ_sq_arg_eq {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanQ (q ^ 2) = (hahnE q ^ 2 + 3 * hahnQ q) / 4 := by
  have hQ := ramanujanQ_eq_four_mul_hahnE_sq_sub_three_mul_hahnQ hq
  have hQ2 := hahnQ_eq_ramanujanQ hq
  rw [hQ] at hQ2
  linear_combination -(15 / 16 : ℂ) * hQ2

/-- **Lemma `\label{l1}` (part 3)**: $R(q) = -8\mathcal{E}(q)^3 + 9\mathcal{R}(q)$ on
$\lVert q \rVert < 1$. -/
theorem ramanujanR_eq_neg_eight_mul_hahnE_cube_add_nine_mul_hahnR {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanR q = -8 * hahnE q ^ 3 + 9 * hahnR q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp; norm_num
  · set τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    rw [← hqτ, ramanujanR_qParam, hahnE_qParam, hahnR_qParam]
    exact E₆_eq_neg_eight_mul_hahnE2Form_cube_add_nine_mul_hahnRForm τ

/-- Companion level-$2$ relation $R(q^2) = (9\mathcal{R}(q) - \mathcal{E}(q)^3) / 8$ on
$\lVert q \rVert < 1$. -/
theorem ramanujanR_sq_arg_eq {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanR (q ^ 2) = (9 * hahnR q - hahnE q ^ 3) / 8 := by
  have hR := ramanujanR_eq_neg_eight_mul_hahnE_cube_add_nine_mul_hahnR hq
  have hR2 := hahnR_eq_ramanujanR hq
  rw [hR] at hR2
  linear_combination -(63 / 64 : ℂ) * hR2

/-- **Lemma `\label{l1}`**: polynomial expressions of Ramanujan's $P, Q, R$ in terms of Hahn's
$\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R}$ on $\lVert q \rVert < 1$. -/
theorem ramanujanPQR_eq_hahn {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanP q = 3 * hahnP q - 2 * hahnE q ∧
      ramanujanQ q = 4 * hahnE q ^ 2 - 3 * hahnQ q ∧
      ramanujanR q = -8 * hahnE q ^ 3 + 9 * hahnR q :=
  ⟨ramanujanP_eq_three_mul_hahnP_sub_two_mul_hahnE hq,
    ramanujanQ_eq_four_mul_hahnE_sq_sub_three_mul_hahnQ hq,
    ramanujanR_eq_neg_eight_mul_hahnE_cube_add_nine_mul_hahnR hq⟩

/-- Level-$2$ identity $4 Q(q^2) + Q(q) = 5\mathcal{E}(q)^2$ on $\lVert q \rVert < 1$ (`main.tex`
lines 2186–2191). -/
theorem four_mul_ramanujanQ_sq_add_ramanujanQ {q : ℂ} (hq : ‖q‖ < 1) :
    4 * ramanujanQ (q ^ 2) + ramanujanQ q = 5 * hahnE q ^ 2 := by
  rw [ramanujanQ_sq_arg_eq hq, ramanujanQ_eq_four_mul_hahnE_sq_sub_three_mul_hahnQ hq]; ring

/-- Level-$2$ identity $8 R(q^2) - R(q) = 7\mathcal{E}(q)^3$ on $\lVert q \rVert < 1$ (`main.tex`
lines 2203–2205). -/
theorem eight_mul_ramanujanR_sq_sub_ramanujanR {q : ℂ} (hq : ‖q‖ < 1) :
    8 * ramanujanR (q ^ 2) - ramanujanR q = 7 * hahnE q ^ 3 := by
  rw [ramanujanR_sq_arg_eq hq, ramanujanR_eq_neg_eight_mul_hahnE_cube_add_nine_mul_hahnR hq]; ring

/-! ### 3. Proposition `\label{p1}` (Elliptic Parametrization and Differential System) -/

/-- Elliptic-modulus evaluation of $\mathcal{E}$ on `ModularForm.ellipticDomain`:
$\mathcal{E}(q(x)) = z(x)^2 (1 + x)$. -/
theorem hahnE_ellipticNome {x : ℂ} (hx : x ∈ ellipticDomain) :
    hahnE (ellipticNome x) = ellipticScale x ^ 2 * (1 + x) := by
  rw [← qParam_one_ellipticTau hx, hahnE_qParam, hahnE2Form_ellipticTau hx]; ring

/-- Elliptic-modulus evaluation of $\mathcal{Q}$ on `ModularForm.ellipticDomain`:
$\mathcal{Q}(q(x)) = z(x)^4 (1 - x)^2$ (`main.tex` line 1527, repairing the missing exponent in
Proposition `\label{p1}` line 1513). -/
theorem hahnQ_ellipticNome {x : ℂ} (hx : x ∈ ellipticDomain) :
    hahnQ (ellipticNome x) = ellipticScale x ^ 4 * (1 - x) ^ 2 := by
  rw [← qParam_one_ellipticTau hx, hahnQ_qParam, hahnQForm_ellipticTau hx]; ring

/-- Compiling counterexample for Proposition `\label{p1}` (`main.tex` line 1513): at
$x = 1/2 \in \mathrm{ellipticDomain}$, $\mathcal{Q}(q(1/2)) \neq z(1/2)^4 (1 - 1/2)$. -/
theorem hahnQ_ellipticNome_ne_pow_four_mul_one_sub_counterexample :
    (1 / 2 : ℂ) ∈ ellipticDomain ∧
      hahnQ (ellipticNome (1 / 2 : ℂ)) ≠
        ellipticScale (1 / 2 : ℂ) ^ 4 * (1 - (1 / 2 : ℂ)) := by
  have hx := one_half_mem_ellipticDomain
  refine ⟨hx, ?_⟩
  rw [hahnQ_ellipticNome hx]
  have hz : ellipticScale (1 / 2 : ℂ) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (ellipticScale_ne_zero_of_mem hx)
  intro heq
  apply hz
  linear_combination -4 * heq

/-- Elliptic-modulus evaluation of $\mathcal{R}$ on `ModularForm.ellipticDomain`:
$\mathcal{R}(q(x)) = z(x)^6 (1 - x) (1 - x^2)$ (`main.tex` line 1529). -/
theorem hahnR_ellipticNome {x : ℂ} (hx : x ∈ ellipticDomain) :
    hahnR (ellipticNome x) = ellipticScale x ^ 6 * (1 - x) * (1 - x ^ 2) := by
  rw [← qParam_one_ellipticTau hx, hahnR_qParam, hahnRForm_ellipticTau hx]; ring

/-- Elliptic-modulus evaluation of $\mathcal{P}$ on `ModularForm.ellipticDomain`:
$\mathcal{P}(q(x)) = z(x)^2 (1 - x) + 4 x (1 - x) z(x) z'(x)$. -/
theorem hahnP_ellipticNome {x : ℂ} (hx : x ∈ ellipticDomain) :
    hahnP (ellipticNome x) =
      ellipticScale x ^ 2 * (1 - x) +
        4 * x * (1 - x) * ellipticScale x * deriv ellipticScale x := by
  have hP := ramanujanP_eq_three_mul_hahnP_sub_two_mul_hahnE (norm_ellipticNome_lt_one_of_mem hx)
  rw [ramanujanP_ellipticNome hx, hahnE_ellipticNome hx] at hP
  linear_combination -(1 / 3 : ℂ) * hP

private lemma mul_deriv_comp_sq {F : ℂ → ℂ} {q : ℂ} (hF : DifferentiableAt ℂ F (q ^ 2)) :
    q * deriv (fun w : ℂ ↦ F (w ^ 2)) q = 2 * (q ^ 2 * deriv F (q ^ 2)) := by
  have hd : HasDerivAt (F ∘ fun w : ℂ ↦ w ^ 2) (deriv F (q ^ 2) * (2 * q ^ (2 - 1))) q :=
    HasDerivAt.comp (h₂ := F) (h := fun w : ℂ ↦ w ^ 2) q hF.hasDerivAt (hasDerivAt_pow 2 q)
  have hdf : deriv (fun w : ℂ ↦ F (w ^ 2)) q = deriv F (q ^ 2) * (2 * q ^ (2 - 1)) := hd.deriv
  rw [hdf]; norm_num; ring

/-- **Hahn's first differential equation** on $\lVert q \rVert < 1$:
$q\mathcal{P}'(q) = (\mathcal{P}(q)^2 - \mathcal{Q}(q)) / 4$. -/
theorem mul_deriv_hahnP {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv hahnP q = (hahnP q ^ 2 - hahnQ q) / 4 := by
  have hq2 := norm_sq_lt_one hq
  have hev : hahnP =ᶠ[𝓝 q] fun w ↦ (4 * ramanujanP (w ^ 2) - ramanujanP w) / 3 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)] with w hw
    exact hahnP_eq_ramanujanP (mem_ball_zero_iff.mp hw)
  have hdP := differentiableAt_ramanujanP hq
  have hdP2 := differentiableAt_ramanujanP hq2
  have hdP_comp := differentiableAt_comp_sq hdP2
  rw [hev.deriv_eq, deriv_div_const, deriv_fun_sub (hdP_comp.const_mul 4) hdP,
    deriv_const_mul _ hdP_comp]
  have h1 := mul_deriv_comp_sq hdP2
  have h2 := mul_deriv_ramanujanP hq2
  have h3 := mul_deriv_ramanujanP hq
  have hP := ramanujanP_eq_three_mul_hahnP_sub_two_mul_hahnE hq
  have hP2 := ramanujanP_sq_arg_eq hq
  have hQ := ramanujanQ_eq_four_mul_hahnE_sq_sub_three_mul_hahnQ hq
  have hQ2 := ramanujanQ_sq_arg_eq hq
  rw [hP, hQ] at h3
  rw [hP2, hQ2] at h2
  linear_combination (4 / 3 : ℂ) * h1 + (8 / 3 : ℂ) * h2 - (1 / 3 : ℂ) * h3

/-- **Hahn's second differential equation** on $\lVert q \rVert < 1$:
$q\mathcal{E}'(q) = (\mathcal{E}(q)\mathcal{P}(q) - \mathcal{Q}(q)) / 2$. -/
theorem mul_deriv_hahnE {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv hahnE q = (hahnE q * hahnP q - hahnQ q) / 2 := by
  have hq2 := norm_sq_lt_one hq
  have hev : hahnE =ᶠ[𝓝 q] fun w ↦ 2 * ramanujanP (w ^ 2) - ramanujanP w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)] with w hw
    exact hahnE_eq_ramanujanP (mem_ball_zero_iff.mp hw)
  have hdP := differentiableAt_ramanujanP hq
  have hdP2 := differentiableAt_ramanujanP hq2
  have hdP_comp := differentiableAt_comp_sq hdP2
  rw [hev.deriv_eq, deriv_fun_sub (hdP_comp.const_mul 2) hdP, deriv_const_mul _ hdP_comp]
  have h1 := mul_deriv_comp_sq hdP2
  have h2 := mul_deriv_ramanujanP hq2
  have h3 := mul_deriv_ramanujanP hq
  have hP := ramanujanP_eq_three_mul_hahnP_sub_two_mul_hahnE hq
  have hP2 := ramanujanP_sq_arg_eq hq
  have hQ := ramanujanQ_eq_four_mul_hahnE_sq_sub_three_mul_hahnQ hq
  have hQ2 := ramanujanQ_sq_arg_eq hq
  rw [hP, hQ] at h3
  rw [hP2, hQ2] at h2
  linear_combination 2 * h1 + 4 * h2 - h3

/-- **Hahn's third differential equation** on $\lVert q \rVert < 1$:
$q\mathcal{Q}'(q) = \mathcal{P}(q)\mathcal{Q}(q) - \mathcal{E}(q)\mathcal{Q}(q)$. -/
theorem mul_deriv_hahnQ {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv hahnQ q = hahnP q * hahnQ q - hahnE q * hahnQ q := by
  have hq2 := norm_sq_lt_one hq
  have hev : hahnQ =ᶠ[𝓝 q] fun w ↦ (16 * ramanujanQ (w ^ 2) - ramanujanQ w) / 15 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)] with w hw
    exact hahnQ_eq_ramanujanQ (mem_ball_zero_iff.mp hw)
  have hdQ := differentiableAt_ramanujanQ hq
  have hdQ2 := differentiableAt_ramanujanQ hq2
  have hdQ_comp := differentiableAt_comp_sq hdQ2
  rw [hev.deriv_eq, deriv_div_const, deriv_fun_sub (hdQ_comp.const_mul 16) hdQ,
    deriv_const_mul _ hdQ_comp]
  have h1 := mul_deriv_comp_sq hdQ2
  have h2 := mul_deriv_ramanujanQ hq2
  have h3 := mul_deriv_ramanujanQ hq
  have hP := ramanujanP_eq_three_mul_hahnP_sub_two_mul_hahnE hq
  have hP2 := ramanujanP_sq_arg_eq hq
  have hQ := ramanujanQ_eq_four_mul_hahnE_sq_sub_three_mul_hahnQ hq
  have hQ2 := ramanujanQ_sq_arg_eq hq
  have hR := ramanujanR_eq_neg_eight_mul_hahnE_cube_add_nine_mul_hahnR hq
  have hR2 := ramanujanR_sq_arg_eq hq
  have hRQ := hahnR_eq_hahnE_mul_hahnQ hq
  rw [hRQ] at hR hR2
  rw [hP, hQ, hR] at h3
  rw [hP2, hQ2, hR2] at h2
  linear_combination (16 / 15 : ℂ) * h1 + (32 / 15 : ℂ) * h2 - (1 / 15 : ℂ) * h3

/-- Differential equation for $\mathcal{R}$ on $\lVert q \rVert < 1$ (`main.tex` lines 1648–1650):
$8 q \mathcal{R}'(q) = 12\mathcal{P}(q)\mathcal{R}(q) - 4\mathcal{Q}(q)^2 -
8\mathcal{E}(q)\mathcal{R}(q)$. -/
theorem eight_mul_q_mul_deriv_hahnR {q : ℂ} (hq : ‖q‖ < 1) :
    8 * q * deriv hahnR q =
      12 * hahnP q * hahnR q - 4 * hahnQ q ^ 2 - 8 * hahnE q * hahnR q := by
  have hev : hahnR =ᶠ[𝓝 q] fun w ↦ hahnE w * hahnQ w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)] with w hw
    exact hahnR_eq_hahnE_mul_hahnQ (mem_ball_zero_iff.mp hw)
  rw [hev.deriv_eq, deriv_fun_mul (differentiableAt_hahnE hq) (differentiableAt_hahnQ hq)]
  have hE := mul_deriv_hahnE hq
  have hQ := mul_deriv_hahnQ hq
  have hRQ := hahnR_eq_hahnE_mul_hahnQ hq
  linear_combination (8 * hahnQ q) * hE + (8 * hahnE q) * hQ +
    (-12 * hahnP q + 8 * hahnE q) * hRQ

/-! ### 4. Unsigned Triangular and Pentagonal Series $\psi_n(q)$ and $\varepsilon_n(q)$ -/

/-- Unsigned weighted series on triangular numbers (`main.tex` line 1538):
$\psi_n(q) = \sum_{k=0}^{\infty} (2k + 1)^n q^{k(k + 1)/2}$. -/
def unsignedPsi {𝕜 : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] (n : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' k : ℕ, (2 * (k : 𝕜) + 1) ^ n * q ^ (k * (k + 1) / 2)

/-- Explicit defining formula for `unsignedPsi`. -/
theorem unsignedPsi_def {𝕜 : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] (n : ℕ) (q : 𝕜) :
    unsignedPsi n q = ∑' k : ℕ, (2 * (k : 𝕜) + 1) ^ n * q ^ (k * (k + 1) / 2) := by rfl

/-- Unsigned weighted series on generalized pentagonal numbers (`main.tex` line 1674):
$\varepsilon_n(q) = \sum_{k \in \mathbb{Z}} (6k + 1)^n q^{k(3k + 1)/2}$. -/
def unsignedPentagonal {𝕜 : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] (n : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' k : ℤ, (6 * (k : 𝕜) + 1) ^ n * q ^ pentagonal (-k)

/-- Explicit defining formula for `unsignedPentagonal`. -/
theorem unsignedPentagonal_def {𝕜 : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] (n : ℕ) (q : 𝕜) :
    unsignedPentagonal n q = ∑' k : ℤ, (6 * (k : 𝕜) + 1) ^ n * q ^ pentagonal (-k) := by rfl

/-- Exact integer identity confirming `pentagonal (-k) = k * (3 * k + 1) / 2` for all
$k \in \mathbb{Z}$. -/
theorem natCast_pentagonal_neg (k : ℤ) : (pentagonal (-k) : ℤ) = k * (3 * k + 1) / 2 := by
  have h2 := two_mul_natCast_pentagonal_neg k
  have hev : (2 : ℤ) ∣ k * (3 * k + 1) := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩
  omega

private lemma nat_le_tri' (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  rcases k with _ | m
  · simp
  · rw [← Nat.mul_le_mul_left_iff two_pos, h2]; nlinarith

private lemma natAbs_le_pentagonal_neg (k : ℤ) : k.natAbs ≤ pentagonal (-k) := by
  have h2 := two_mul_natCast_pentagonal_neg k
  rcases eq_or_ne k 0 with rfl | hk
  · simp [pentagonal_def]
  · have hpos : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    have hsq : 2 * |k| ≤ k * (3 * k + 1) := by
      rcases le_or_gt 0 k with hk0 | hk0
      · rw [abs_of_nonneg hk0] at hpos ⊢; nlinarith
      · rw [abs_of_neg hk0] at hpos ⊢; nlinarith
    have hcast : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k
    omega

@[simp, grind =]
theorem unsignedPsi_zero_right {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) :
    unsignedPsi n (0 : 𝕜) = 1 := by
  rw [unsignedPsi_def, tsum_eq_single 0]
  · simp
  · intro k hk
    have hpos : 0 < k * (k + 1) / 2 := lt_of_lt_of_le (Nat.pos_of_ne_zero hk) (nat_le_tri' k)
    rw [zero_pow hpos.ne', mul_zero]

@[simp, grind =]
theorem unsignedPentagonal_zero_right {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) :
    unsignedPentagonal n (0 : 𝕜) = 1 := by
  rw [unsignedPentagonal_def, tsum_eq_single 0]
  · simp [pentagonal_def]
  · intro k hk
    have hpos : 0 < pentagonal (-k) :=
      lt_of_lt_of_le (Int.natAbs_pos.mpr hk) (natAbs_le_pentagonal_neg k)
    rw [zero_pow hpos.ne', mul_zero]

/-- Specialization $\psi_0(q) = \psi(q)$ (`QSeries.thetaPsi`) for $\lVert q \rVert < 1$ over any
complete normed field `𝕜`. -/
theorem unsignedPsi_zero_eq_thetaPsi {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) : unsignedPsi 0 q = thetaPsi q := by
  rw [unsignedPsi_def, thetaPsi_eq_tsum hq]
  exact tsum_congr fun k ↦ by simp

private lemma summable_succ_pow_mul_geom' (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m * r ^ k := by
  by_cases hr : r = 0
  · subst hr; refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk; simp [hk]
  · have hrn : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
    have hs := ((summable_norm_pow_mul_geometric_of_norm_lt_one m hrn).comp_injective
      Nat.succ_injective).congr fun k ↦ by
      rw [Function.comp_apply, Real.norm_of_nonneg (by positivity)]
    exact (hs.div_const r).congr fun k ↦ by
      rw [Nat.succ_eq_add_one, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr]

private lemma norm_natCast_le {𝕜 : Type*} [NormedField 𝕜] (k : ℕ) : ‖(k : 𝕜)‖ ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (k : 𝕜) 1).trans (by rw [norm_one]; linarith)

private lemma norm_intCast_le {𝕜 : Type*} [NormedField 𝕜] (k : ℤ) : ‖(k : 𝕜)‖ ≤ k.natAbs := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using norm_natCast_le (𝕜 := 𝕜) m
  · simpa using norm_natCast_le (𝕜 := 𝕜) m

private lemma norm_unsignedPsi_term_le {𝕜 : Type*} [NormedField 𝕜] (n k : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {w : 𝕜} (hw : ‖w‖ ≤ r) :
    ‖(2 * (k : 𝕜) + 1) ^ n * w ^ (k * (k + 1) / 2)‖ ≤
      (3 : ℝ) ^ n * (((k + 1 : ℕ) : ℝ) ^ n * r ^ k) := by
  have hb : ‖2 * (k : 𝕜) + 1‖ ≤ 3 * ((k + 1 : ℕ) : ℝ) := by
    refine (norm_add_le (2 * (k : 𝕜)) 1).trans ?_
    have h2 : ‖(2 : 𝕜)‖ ≤ 2 := by simpa using norm_natCast_le (𝕜 := 𝕜) 2
    have hk := norm_natCast_le (𝕜 := 𝕜) k
    rw [norm_mul, norm_one]
    have hmul : ‖(2 : 𝕜)‖ * ‖(k : 𝕜)‖ ≤ 2 * (k : ℝ) :=
      mul_le_mul h2 hk (norm_nonneg _) (by positivity)
    push_cast; linarith
  have hp : ‖w‖ ^ (k * (k + 1) / 2) ≤ r ^ k :=
    (pow_le_pow_left₀ (norm_nonneg w) hw _).trans
      (pow_le_pow_of_le_one hr0 hr1.le (nat_le_tri' k))
  rw [norm_mul, norm_pow, norm_pow]
  have hle := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb n) hp
    (pow_nonneg (norm_nonneg _) _) (by positivity)
  rw [mul_pow] at hle; linarith

/-- Absolute summability of `unsignedPsi n q` on $\lVert q \rVert < 1$ over any complete normed
field `𝕜`. -/
theorem summable_norm_unsignedPsi_term {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦ ‖(2 * (k : 𝕜) + 1) ^ n * q ^ (k * (k + 1) / 2)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_unsignedPsi_term_le n k (norm_nonneg q) hq le_rfl)
    ((summable_succ_pow_mul_geom' n (norm_nonneg q) hq).mul_left ((3 : ℝ) ^ n))

/-- Convergence of the series defining `unsignedPsi n q` on $\lVert q \rVert < 1$. -/
theorem hasSum_unsignedPsi {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (n : ℕ) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (2 * (k : 𝕜) + 1) ^ n * q ^ (k * (k + 1) / 2)) (unsignedPsi n q) := by
  rw [unsignedPsi_def]; exact (summable_norm_unsignedPsi_term n hq).of_norm.hasSum

/-- Real-to-complex compatibility for `unsignedPsi`. -/
theorem ofReal_unsignedPsi (n : ℕ) (x : ℝ) :
    ((unsignedPsi n x : ℝ) : ℂ) = unsignedPsi n (x : ℂ) := by
  rw [unsignedPsi_def, unsignedPsi_def, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ by push_cast; rfl

private lemma norm_unsignedPentagonal_term_le {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) (k : ℤ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {w : 𝕜} (hw : ‖w‖ ≤ r) :
    ‖(6 * (k : 𝕜) + 1) ^ n * w ^ pentagonal (-k)‖ ≤
      (7 : ℝ) ^ n * (((k.natAbs + 1 : ℕ) : ℝ) ^ n * r ^ k.natAbs) := by
  have hb : ‖6 * (k : 𝕜) + 1‖ ≤ 7 * ((k.natAbs + 1 : ℕ) : ℝ) := by
    refine (norm_add_le (6 * (k : 𝕜)) 1).trans ?_
    have h6 : ‖(6 : 𝕜)‖ ≤ 6 := by simpa using norm_natCast_le (𝕜 := 𝕜) 6
    have hk := norm_intCast_le (𝕜 := 𝕜) k
    rw [norm_mul, norm_one]
    have hmul : ‖(6 : 𝕜)‖ * ‖(k : 𝕜)‖ ≤ 6 * (k.natAbs : ℝ) :=
      mul_le_mul h6 hk (norm_nonneg _) (by positivity)
    push_cast; linarith
  have hp : ‖w‖ ^ pentagonal (-k) ≤ r ^ k.natAbs :=
    (pow_le_pow_left₀ (norm_nonneg w) hw _).trans
      (pow_le_pow_of_le_one hr0 hr1.le (natAbs_le_pentagonal_neg k))
  rw [norm_mul, norm_pow, norm_pow]
  have hle := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb n) hp
    (pow_nonneg (norm_nonneg _) _) (by positivity)
  rw [mul_pow] at hle; linarith

private lemma summable_int_pentagonal_majorant (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℤ ↦ (7 : ℝ) ^ n * (((k.natAbs + 1 : ℕ) : ℝ) ^ n * r ^ k.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hs := (summable_succ_pow_mul_geom' n hr0 hr1).mul_left ((7 : ℝ) ^ n)
  exact ⟨hs.congr fun k ↦ by simp, hs.congr fun k ↦ by simp⟩

/-- Absolute summability of `unsignedPentagonal n q` on $\lVert q \rVert < 1$ over any normed
field `𝕜`. -/
theorem summable_norm_unsignedPentagonal_term {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun k : ℤ ↦ ‖(6 * (k : 𝕜) + 1) ^ n * q ^ pentagonal (-k)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_unsignedPentagonal_term_le n k (norm_nonneg q) hq le_rfl)
    (summable_int_pentagonal_majorant n (norm_nonneg q) hq)

/-- Convergence of the bilateral series defining `unsignedPentagonal n q` on
$\lVert q \rVert < 1$. -/
theorem hasSum_unsignedPentagonal {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (n : ℕ) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    HasSum (fun k : ℤ ↦ (6 * (k : 𝕜) + 1) ^ n * q ^ pentagonal (-k)) (unsignedPentagonal n q) := by
  rw [unsignedPentagonal_def]; exact (summable_norm_unsignedPentagonal_term n hq).of_norm.hasSum

/-- Real-to-complex compatibility for `unsignedPentagonal`. -/
theorem ofReal_unsignedPentagonal (n : ℕ) (x : ℝ) :
    ((unsignedPentagonal n x : ℝ) : ℂ) = unsignedPentagonal n (x : ℂ) := by
  rw [unsignedPentagonal_def, unsignedPentagonal_def, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ by push_cast; rfl

/-- `unsignedPsi n` is differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_unsignedPsi (n : ℕ) :
    DifferentiableOn ℂ (unsignedPsi n : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) := by
  intro q hq
  have hqn : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hqr : q ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by dsimp [r]; linarith)
  let term : ℕ → ℂ → ℂ := fun k w ↦ (2 * (k : ℂ) + 1) ^ n * w ^ (k * (k + 1) / 2)
  have hdiff : DifferentiableOn ℂ (fun w ↦ ∑' k : ℕ, term k w) (Metric.ball (0 : ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((summable_succ_pow_mul_geom' n hr0.le hr1).mul_left ((3 : ℝ) ^ n))
      (fun k ↦ (by dsimp [term]; fun_prop : Differentiable ℂ (term k)).differentiableOn)
      Metric.isOpen_ball
      fun k w hw ↦ norm_unsignedPsi_term_le n k hr0.le hr1 (mem_ball_zero_iff.mp hw).le
  have hd_at : DifferentiableAt ℂ (unsignedPsi n : ℂ → ℂ) q := by
    rw [show (unsignedPsi n : ℂ → ℂ) = fun w ↦ ∑' k : ℕ, term k w from
      funext (unsignedPsi_def n)]
    exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hqr)
  exact hd_at.differentiableWithinAt

/-- `unsignedPsi n` is complex analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_unsignedPsi (n : ℕ) :
    AnalyticOnNhd ℂ (unsignedPsi n : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) :=
  (differentiableOn_unsignedPsi n).analyticOnNhd Metric.isOpen_ball

/-- `unsignedPsi n` is differentiable at every point with $\lVert q \rVert < 1$. -/
theorem differentiableAt_unsignedPsi (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (unsignedPsi n : ℂ → ℂ) q :=
  (analyticOnNhd_unsignedPsi n q (mem_ball_zero_iff.mpr hq)).differentiableAt

/-- Differential recurrence $8 q \psi_n'(q) = \psi_{n+2}(q) - \psi_n(q)$ on $\lVert q \rVert < 1$
(`main.tex` line 1545). -/
theorem eight_mul_q_mul_deriv_unsignedPsi (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    8 * q * deriv (unsignedPsi n : ℂ → ℂ) q =
      unsignedPsi (n + 2) q - unsignedPsi n q := by
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hqr : q ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by dsimp [r]; linarith)
  let term : ℕ → ℕ → ℂ → ℂ := fun m k w ↦ (2 * (k : ℂ) + 1) ^ m * w ^ (k * (k + 1) / 2)
  have hderiv_sum := Complex.hasSum_deriv_of_summable_norm
    ((summable_succ_pow_mul_geom' n hr0.le hr1).mul_left ((3 : ℝ) ^ n))
    (fun k ↦ (by dsimp [term]; fun_prop : Differentiable ℂ (term n k)).differentiableOn)
    Metric.isOpen_ball
    (fun k w hw ↦ norm_unsignedPsi_term_le n k hr0.le hr1 (mem_ball_zero_iff.mp hw).le) hqr
  have hderiv_eq : deriv (unsignedPsi n : ℂ → ℂ) q = deriv (fun w ↦ ∑' k : ℕ, term n k w) q := by
    rw [show (unsignedPsi n : ℂ → ℂ) = fun w ↦ ∑' k : ℕ, term n k w from
      funext (unsignedPsi_def n)]
  have hmul : HasSum (fun k : ℕ ↦ 8 * q * deriv (term n k) q)
      (8 * q * deriv (unsignedPsi n : ℂ → ℂ) q) := by
    rw [hderiv_eq]; exact hderiv_sum.mul_left (8 * q)
  have hdiff : HasSum (fun k : ℕ ↦ term (n + 2) k q - term n k q)
      (unsignedPsi (n + 2) q - unsignedPsi n q) :=
    (hasSum_unsignedPsi (n + 2) hq).sub (hasSum_unsignedPsi n hq)
  refine hmul.unique (hdiff.congr_fun fun k ↦ ?_)
  set e : ℕ := k * (k + 1) / 2
  have hdt : HasDerivAt (term n k) ((2 * (k : ℂ) + 1) ^ n * ((e : ℂ) * q ^ (e - 1))) q :=
    ((hasDerivAt_pow e q).const_mul _).congr_deriv (by ring)
  rw [hdt.deriv]
  have hqe : (e : ℂ) * (q * q ^ (e - 1)) = (e : ℂ) * q ^ e := by
    rcases k with _ | m
    · simp [e]
    · rw [← pow_succ', Nat.sub_add_cancel (lt_of_lt_of_le (Nat.succ_pos m) (nat_le_tri' (m + 1)))]
  have h8 : (8 : ℂ) * (e : ℂ) = (2 * (k : ℂ) + 1) ^ 2 - 1 := by
    have h2C : (2 : ℂ) * (e : ℂ) = (k : ℂ) * ((k : ℂ) + 1) := by
      exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    linear_combination 4 * h2C
  calc
    8 * q * ((2 * (k : ℂ) + 1) ^ n * ((e : ℂ) * q ^ (e - 1)))
        = (2 * (k : ℂ) + 1) ^ n * (8 * ((e : ℂ) * (q * q ^ (e - 1)))) := by ring
    _ = (2 * (k : ℂ) + 1) ^ n * ((8 : ℂ) * (e : ℂ)) * q ^ e := by rw [hqe]; ring
    _ = (2 * (k : ℂ) + 1) ^ n * ((2 * (k : ℂ) + 1) ^ 2 - 1) * q ^ e := by rw [h8]
    _ = term (n + 2) k q - term n k q := by dsimp [term, e]; rw [pow_add]; ring

/-- `unsignedPentagonal n` is differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_unsignedPentagonal (n : ℕ) :
    DifferentiableOn ℂ (unsignedPentagonal n : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) := by
  intro q hq
  have hqn : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hqr : q ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by dsimp [r]; linarith)
  let term : ℤ → ℂ → ℂ := fun k w ↦ (6 * (k : ℂ) + 1) ^ n * w ^ pentagonal (-k)
  have hdiff : DifferentiableOn ℂ (fun w ↦ ∑' k : ℤ, term k w) (Metric.ball (0 : ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      (summable_int_pentagonal_majorant n hr0.le hr1)
      (fun k ↦ (by dsimp [term]; fun_prop : Differentiable ℂ (term k)).differentiableOn)
      Metric.isOpen_ball
      fun k w hw ↦ norm_unsignedPentagonal_term_le n k hr0.le hr1 (mem_ball_zero_iff.mp hw).le
  have hd_at : DifferentiableAt ℂ (unsignedPentagonal n : ℂ → ℂ) q := by
    rw [show (unsignedPentagonal n : ℂ → ℂ) = fun w ↦ ∑' k : ℤ, term k w from
      funext (unsignedPentagonal_def n)]
    exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hqr)
  exact hd_at.differentiableWithinAt

/-- `unsignedPentagonal n` is complex analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_unsignedPentagonal (n : ℕ) :
    AnalyticOnNhd ℂ (unsignedPentagonal n : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) :=
  (differentiableOn_unsignedPentagonal n).analyticOnNhd Metric.isOpen_ball

/-- `unsignedPentagonal n` is differentiable at every point with $\lVert q \rVert < 1$. -/
theorem differentiableAt_unsignedPentagonal (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (unsignedPentagonal n : ℂ → ℂ) q :=
  (analyticOnNhd_unsignedPentagonal n q (mem_ball_zero_iff.mpr hq)).differentiableAt

/-- Differential recurrence $24 q \varepsilon_n'(q) = \varepsilon_{n+2}(q) - \varepsilon_n(q)$ on
$\lVert q \rVert < 1$ (`main.tex` line 1678). -/
theorem twentyfour_mul_q_mul_deriv_unsignedPentagonal (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    24 * q * deriv (unsignedPentagonal n : ℂ → ℂ) q =
      unsignedPentagonal (n + 2) q - unsignedPentagonal n q := by
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hqr : q ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by dsimp [r]; linarith)
  let term : ℕ → ℤ → ℂ → ℂ := fun m k w ↦ (6 * (k : ℂ) + 1) ^ m * w ^ pentagonal (-k)
  have hderiv_sum := Complex.hasSum_deriv_of_summable_norm
    (summable_int_pentagonal_majorant n hr0.le hr1)
    (fun k ↦ (by dsimp [term]; fun_prop : Differentiable ℂ (term n k)).differentiableOn)
    Metric.isOpen_ball
    (fun k w hw ↦ norm_unsignedPentagonal_term_le n k hr0.le hr1 (mem_ball_zero_iff.mp hw).le) hqr
  have hderiv_eq : deriv (unsignedPentagonal n : ℂ → ℂ) q =
      deriv (fun w ↦ ∑' k : ℤ, term n k w) q := by
    rw [show (unsignedPentagonal n : ℂ → ℂ) = fun w ↦ ∑' k : ℤ, term n k w from
      funext (unsignedPentagonal_def n)]
  have hmul : HasSum (fun k : ℤ ↦ 24 * q * deriv (term n k) q)
      (24 * q * deriv (unsignedPentagonal n : ℂ → ℂ) q) := by
    rw [hderiv_eq]; exact hderiv_sum.mul_left (24 * q)
  have hdiff : HasSum (fun k : ℤ ↦ term (n + 2) k q - term n k q)
      (unsignedPentagonal (n + 2) q - unsignedPentagonal n q) :=
    (hasSum_unsignedPentagonal (n + 2) hq).sub (hasSum_unsignedPentagonal n hq)
  refine hmul.unique (hdiff.congr_fun fun k ↦ ?_)
  set e : ℕ := pentagonal (-k)
  have hdt : HasDerivAt (term n k) ((6 * (k : ℂ) + 1) ^ n * ((e : ℂ) * q ^ (e - 1))) q :=
    ((hasDerivAt_pow e q).const_mul _).congr_deriv (by ring)
  rw [hdt.deriv]
  have hqe : (e : ℂ) * (q * q ^ (e - 1)) = (e : ℂ) * q ^ e := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [e, pentagonal_def]
    · have hpos : 0 < e := lt_of_lt_of_le (Int.natAbs_pos.mpr hk) (natAbs_le_pentagonal_neg k)
      rw [← pow_succ', Nat.sub_add_cancel hpos]
  have h24 : (24 : ℂ) * (e : ℂ) = (6 * (k : ℂ) + 1) ^ 2 - 1 := by
    have h2Z := two_mul_natCast_pentagonal_neg k
    have h2C : (2 : ℂ) * (e : ℂ) = (k : ℂ) * (3 * (k : ℂ) + 1) := by exact_mod_cast h2Z
    linear_combination 12 * h2C
  calc
    24 * q * ((6 * (k : ℂ) + 1) ^ n * ((e : ℂ) * q ^ (e - 1)))
        = (6 * (k : ℂ) + 1) ^ n * (24 * ((e : ℂ) * (q * q ^ (e - 1)))) := by ring
    _ = (6 * (k : ℂ) + 1) ^ n * ((24 : ℂ) * (e : ℂ)) * q ^ e := by rw [hqe]; ring
    _ = (6 * (k : ℂ) + 1) ^ n * ((6 * (k : ℂ) + 1) ^ 2 - 1) * q ^ e := by rw [h24]
    _ = term (n + 2) k q - term n k q := by dsimp [term, e]; rw [pow_add]; ring

end Papers.arxiv_2304_13978

end
