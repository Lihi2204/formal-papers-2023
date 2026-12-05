module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran and K Vishnu Namboothiri,
   "Some asymptotic formulae involving Cohen-Ramanujan expansions", arXiv:2303.09363 (v1),
   https://arxiv.org/abs/2303.09363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09363.MainTheorems

import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Shifted Correlation Corollaries for Divisor Sums and Jordan Totients (`arXiv:2303.09363v1`)

Repaired Section 3 corollaries of Arya Chandran and K Vishnu Namboothiri,
*Some asymptotic formulae involving Cohen-Ramanujan expansions*
(`main.tex`, `arXiv:2303.09363v1`), together with their $s = 1$
classical specializations:

1. **Divisor-power shifted correlation (repaired Corollary 3.1)**: for $1 \le s$, $a, b > 3/2$,
   $m \ge 1$, and $s$-power-free $k$ ($h = m^s k$), proves the double-sum convergence condition,
   evaluates the limiting Cohen–Ramanujan diagonal series, and establishes the mean-value limit and
   asymptotic equivalence
   $$\sum_{n=1}^N \tau_{s,-as}(n)\,\tau_{s,-bs}(n + m^s k) \sim
   N\,\frac{\zeta((a+1)s)\,\zeta((b+1)s)}{\zeta((a+b+2)s)}\,\sigma_{-(a+b+1)s}(m)$$
   for `powDivisorSigma`, together with the $s = 1$ specialization for classical $\sigma_a(n)/n^a$
   (`Papers.arxiv_2303_09363.isEquivalent_sum_Icc_realSigma_mul_shift_one`,
   `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_sigma_mul_shift_one`).
2. **Jordan-totient shifted correlation (repaired Corollary 3.2)**: for $1 \le s$,
   $a, b > 1 + s/2$, $m \ge 1$, and $s$-power-free $k$ ($h = m^s k$), proves the double-sum
   convergence condition, evaluates and splits the strictly positive prime Euler product, and
   establishes the mean-value limit and asymptotic equivalence for `powJordanFactor`
   (`Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powJordanFactor_mul_shift`), together with
   the $s = 1$ specialization for classical $J_a(n)/n^a$
   (`Papers.arxiv_2303_09363.isEquivalent_sum_Icc_realJordanTotient_mul_shift_one`,
   `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_jordanTotient_mul_shift_one`).

## Main declarations

- `Papers.arxiv_2303_09363.summable_shifted_cond_powDivisorSigma`,
  `Papers.arxiv_2303_09363.tsum_powDivisorSigma_coeff_mul_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.arithMeanValue_powDivisorSigma_mul_shift`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powDivisorSigma_mul_shift`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powDivisorSigma_mul_shift_real`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_realSigma_mul_shift_one`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_sigma_mul_shift_one`: repaired divisor-power
  shifted correlation asymptotic and its $s = 1$ specialization.
- `Papers.arxiv_2303_09363.summable_shifted_cond_powJordanFactor`,
  `Papers.arxiv_2303_09363.hasProd_powJordanFactor_eulerProduct`,
  `Papers.arxiv_2303_09363.powJordanFactor_eulerProduct_pos`,
  `Papers.arxiv_2303_09363.powJordanFactor_eulerProduct_split`,
  `Papers.arxiv_2303_09363.arithMeanValue_powJordanFactor_mul_shift`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powJordanFactor_mul_shift`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powJordanFactor_mul_shift_real`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_realJordanTotient_mul_shift_one`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_jordanTotient_mul_shift_one`: repaired
  Jordan-factor shifted correlation asymptotic and its $s = 1$ specialization.

## Source correspondence

- `main.tex`, Corollary 3.1 (lines 452–477, repaired):
  `Papers.arxiv_2303_09363.summable_shifted_cond_powDivisorSigma`,
  `Papers.arxiv_2303_09363.tsum_powDivisorSigma_coeff_mul_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.arithMeanValue_powDivisorSigma_mul_shift`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powDivisorSigma_mul_shift`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powDivisorSigma_mul_shift_real`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_realSigma_mul_shift_one`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_sigma_mul_shift_one`.
- `main.tex`, Corollary 3.2 (lines 497–529, repaired):
  `Papers.arxiv_2303_09363.summable_shifted_cond_powJordanFactor`,
  `Papers.arxiv_2303_09363.hasProd_powJordanFactor_eulerProduct`,
  `Papers.arxiv_2303_09363.powJordanFactor_eulerProduct_pos`,
  `Papers.arxiv_2303_09363.powJordanFactor_eulerProduct_split`,
  `Papers.arxiv_2303_09363.arithMeanValue_powJordanFactor_mul_shift`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powJordanFactor_mul_shift`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powJordanFactor_mul_shift_real`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_realJordanTotient_mul_shift_one`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_jordanTotient_mul_shift_one`.

## Formalization Notes

- For $s \ge 2$, the literal statements of Corollary 3.1 and Corollary 3.2 in
  `arXiv:2303.09363v1` fail on $\sigma_{as}(n)/n^{as}$ and $J_a(n)/n^a$ (witnessed in
  `Papers.arxiv_2303_09363.Errata` by `erratum_cor_sigma_counterexample` and
  `erratum_cor_jordan_counterexample`), and Corollary 3.1 also inherits the $\zeta(k + 1)$ vs.
  $\zeta((k + 1)s)$ prefactor discrepancy from line 450. Replacing $\sigma_{as}(n)/n^{as}$ and
  $J_a(n)/n^a$ with `powDivisorSigma s (-a * s) n` and `powJordanFactor s a n` (and
  $\zeta(a+1)\zeta(b+1)/\zeta(a+b+2)$ with $\zeta((a+1)s)\zeta((b+1)s)/\zeta((a+b+2)s)$) yields
  the sound theorems proved here, which recover the classical $\sigma_a$ and $J_a$ asymptotics at
  $s = 1$.
-/

public section

namespace Papers.arxiv_2303_09363

open Filter Finset PaperLib
open scoped ArithmeticFunction.Moebius Asymptotics Topology

/-! ### Private Real-Complex Bridges and Summability Helpers -/

section Helpers

private lemma isEquivalent_real_of_ofReal {u v : ℕ → ℝ}
    (h : (fun N : ℕ ↦ (u N : ℂ)) ~[atTop] (fun N : ℕ ↦ (v N : ℂ))) :
    u ~[atTop] v := by
  change (fun N ↦ u N - v N) =o[atTop] v
  change (fun N ↦ (u N : ℂ) - (v N : ℂ)) =o[atTop] (fun N ↦ (v N : ℂ)) at h
  rw [Asymptotics.isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [h hc] with N hN
  simpa only [← Complex.ofReal_sub, Complex.norm_real] using hN

private lemma ofReal_riemannZeta_re_of_one_lt {x : ℝ} (hx : 1 < x) :
    ((riemannZeta (x : ℂ)).re : ℂ) = riemannZeta (x : ℂ) :=
  Complex.ext rfl (riemannZeta_ofReal_im_eq_zero hx).symm

private lemma norm_riemannZeta_ofReal_eq_re {x : ℝ} (hx : 1 < x) :
    ‖riemannZeta (x : ℂ)‖ = (riemannZeta (x : ℂ)).re := by
  have hpos : 0 < (riemannZeta (x : ℂ)).re := riemannZeta_ofReal_re_pos hx
  conv_lhs => rw [← ofReal_riemannZeta_re_of_one_lt hx]
  rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]

private lemma norm_natCast_cpow_ofReal {r : ℕ} (hr : 1 ≤ r) (w : ℝ) :
    ‖(r : ℂ) ^ (w : ℂ)‖ = (r : ℝ) ^ w := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hr_pos.le, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hr_pos w).le]

private lemma sqrt_natCast_pow_eq_rpow {r s : ℕ} (hr : 1 ≤ r) :
    Real.sqrt ((r ^ s : ℕ) : ℝ) = (r : ℝ) ^ ((s : ℝ) / 2) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [Nat.cast_pow, ← Real.rpow_natCast (r : ℝ) s, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hr_pos.le]
  congr 1
  ring

private lemma prod_summable_of_factor_bounds {f g : ℕ → ℝ} (hf0 : ∀ r, 0 ≤ f r)
    (hg0 : ∀ k, 0 ≤ g k) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ℕ × ℕ ↦ f p.1 * g p.2) :=
  Summable.mul_of_nonneg hf hg hf0 hg0

end Helpers

/-! ### Repaired Corollary 3.1: Divisor-Power Sum Shifted Correlation -/

section CorollaryDivisorSigma

/-- Double-sum convergence hypothesis of Theorem 1.2 for the Cohen–Ramanujan coefficients of
`powDivisorSigma s (-a * s)` and `powDivisorSigma s (-b * s)` when `1 ≤ s` and `a, b > 3 / 2`. -/
theorem summable_shifted_cond_powDivisorSigma {s : ℕ} (hs : 1 ≤ s) {a b : ℝ}
    (ha : 1 + (1 : ℝ) / 2 < a) (hb : 1 + (1 : ℝ) / 2 < b) :
    let fHat : ℕ → ℂ := fun r ↦ if r = 0 then 0 else
      riemannZeta (((a + 1) * (s : ℝ) : ℝ) : ℂ) / ((r : ℂ) ^ (((a + 1) * (s : ℝ) : ℝ) : ℂ))
    let gHat : ℕ → ℂ := fun k ↦ if k = 0 then 0 else
      riemannZeta (((b + 1) * (s : ℝ) : ℝ) : ℂ) / ((k : ℂ) ^ (((b + 1) * (s : ℝ) : ℝ) : ℂ))
    Summable (fun p : ℕ × ℕ ↦
      ‖fHat p.1‖ * ‖gHat p.2‖ * Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) := by
  intro fHat gHat
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hfactor : ∀ {x : ℝ}, 1 + (1 : ℝ) / 2 < x →
      Summable (fun r : ℕ ↦
        ‖if r = 0 then (0 : ℂ) else riemannZeta (((x + 1) * (s : ℝ) : ℝ) : ℂ) /
          ((r : ℂ) ^ (((x + 1) * (s : ℝ) : ℝ) : ℂ))‖ *
          Real.sqrt ((r ^ s : ℕ) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ)) := by
    intro x hx
    have hx_sub : 1 < (x - 1 / 2) * (s : ℝ) := by nlinarith
    let C : ℝ := ‖riemannZeta (((x + 1) * (s : ℝ) : ℝ) : ℂ)‖
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
      ((summable_one_div_rpow_of_one_lt hx_sub).mul_left C)
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [Nat.zero_pow (by omega : 0 < s)]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hnorm : ‖riemannZeta (((x + 1) * (s : ℝ) : ℝ) : ℂ) /
          ((r : ℂ) ^ (((x + 1) * (s : ℝ) : ℝ) : ℂ))‖ =
          C * (r : ℝ) ^ (-((x + 1) * (s : ℝ))) := by
        rw [norm_div, norm_natCast_cpow_ofReal hr1, div_eq_mul_inv,
          ← Real.rpow_neg hr_pos.le]
      have hsqrt : Real.sqrt ((r ^ s : ℕ) : ℝ) = (r : ℝ) ^ ((s : ℝ) / 2) :=
        sqrt_natCast_pow_eq_rpow hr1
      have htau : (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ≤ (r : ℝ) ^ (s : ℝ) := by
        have hle := Nat.cast_le (α := ℝ).mpr (ArithmeticFunction.powDivisorCount_le s (r ^ s))
        simpa only [Nat.cast_pow, Real.rpow_natCast] using hle
      have hpow_comb : (r : ℝ) ^ (-((x + 1) * (s : ℝ))) * (r : ℝ) ^ ((s : ℝ) / 2) *
          (r : ℝ) ^ (s : ℝ) = (r : ℝ) ^ (-((x - 1 / 2) * (s : ℝ))) := by
        rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
        congr 1
        ring
      rw [ite_eq_right hr0, ite_eq_right hr0, hnorm, hsqrt]
      calc
        C * (r : ℝ) ^ (-((x + 1) * (s : ℝ))) * (r : ℝ) ^ ((s : ℝ) / 2) *
            (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ)
          ≤ C * (r : ℝ) ^ (-((x + 1) * (s : ℝ))) * (r : ℝ) ^ ((s : ℝ) / 2) *
              (r : ℝ) ^ (s : ℝ) :=
            mul_le_mul_of_nonneg_left htau (by positivity)
        _ = C * ((r : ℝ) ^ (-((x + 1) * (s : ℝ))) * (r : ℝ) ^ ((s : ℝ) / 2) *
              (r : ℝ) ^ (s : ℝ)) := by ring
        _ = C * (r : ℝ) ^ (-((x - 1 / 2) * (s : ℝ))) := by rw [hpow_comb]
  have hprod := prod_summable_of_factor_bounds
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (hfactor ha) (hfactor hb)
  refine hprod.congr fun p ↦ ?_
  have hsqrt_mul : Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) =
      Real.sqrt ((p.1 ^ s : ℕ) : ℝ) * Real.sqrt ((p.2 ^ s : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  dsimp only [fHat, gHat]
  rw [hsqrt_mul]
  ring

/-- Evaluation of the diagonal Cohen–Ramanujan series appearing in Corollary 3.1:
for `1 ≤ s`, `0 < a, b`, `1 ≤ m`, and `s`-power-free `k`,
`∑' r, fHat r * gHat r * c_r^s(m^s * k) = ζ((a+1)s) * ζ((b+1)s) / ζ((a+b+2)s) * σ_{-(a+b+1)s}(m)`.
-/
theorem tsum_powDivisorSigma_coeff_mul_cohenRamanujanSum {s : ℕ} (hs : 1 ≤ s) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {m k : ℕ} (hm : 1 ≤ m) (hk : Nat.IsPowerFree s k) :
    let fHat : ℕ → ℂ := fun r ↦ if r = 0 then 0 else
      riemannZeta (((a + 1) * (s : ℝ) : ℝ) : ℂ) / ((r : ℂ) ^ (((a + 1) * (s : ℝ) : ℝ) : ℂ))
    let gHat : ℕ → ℂ := fun r ↦ if r = 0 then 0 else
      riemannZeta (((b + 1) * (s : ℝ) : ℝ) : ℂ) / ((r : ℂ) ^ (((b + 1) * (s : ℝ) : ℝ) : ℂ))
    ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r ((m ^ s * k : ℕ) : ℤ) =
      riemannZeta (((a + 1) * (s : ℝ) : ℝ) : ℂ) * riemannZeta (((b + 1) * (s : ℝ) : ℝ) : ℂ) /
        riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ) *
          ((realSigma (-(a + b + 1) * (s : ℝ)) m : ℝ) : ℂ) := by
  intro fHat gHat
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hab : 0 < a + b + 1 := by linarith
  have hw : 1 < (a + b + 2) * (s : ℝ) := by nlinarith
  have hw_re : 1 < (((a + b + 2) * (s : ℝ) : ℝ) : ℂ).re := by simpa using hw
  have hzeta_ne : riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re hw_re
  have hzeta_eq : ((riemannZeta (((a + b + 1 + 1) * (s : ℝ) : ℝ) : ℂ)).re : ℂ) =
      riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ) := by
    rw [show a + b + 1 + 1 = a + b + 2 by ring]
    exact ofReal_riemannZeta_re_of_one_lt hw
  have hexp := realSigma_div_rpow_eq_tsum_cohenRamanujanSum hs hab hm
  dsimp only at hexp
  rw [hzeta_eq, show (a + b + 1 + 1) * (s : ℝ) = (a + b + 2) * (s : ℝ) by ring,
    ← realSigma_neg_eq_div _ hm, ← neg_mul] at hexp
  have hexp' : ((realSigma (-(a + b + 1) * (s : ℝ)) m : ℝ) : ℂ) =
      ∑' r : ℕ, (if r = 0 then (0 : ℂ) else
        riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ) /
          ((r : ℂ) ^ (((a + b + 2) * (s : ℝ) : ℝ) : ℂ))) *
          Complex.cohenRamanujanSum s r ((m ^ s : ℕ) : ℤ) := hexp
  let C : ℂ := riemannZeta (((a + 1) * (s : ℝ) : ℝ) : ℂ) *
    riemannZeta (((b + 1) * (s : ℝ) : ℝ) : ℂ) /
      riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ)
  have hterm : ∀ r : ℕ,
      fHat r * gHat r * Complex.cohenRamanujanSum s r ((m ^ s * k : ℕ) : ℤ) =
        C * ((if r = 0 then (0 : ℂ) else
          riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ) /
            ((r : ℂ) ^ (((a + b + 2) * (s : ℝ) : ℝ) : ℂ))) *
          Complex.cohenRamanujanSum s r ((m ^ s : ℕ) : ℤ)) := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [fHat, gHat]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hcr : Complex.cohenRamanujanSum s r ((m ^ s * k : ℕ) : ℤ) =
          Complex.cohenRamanujanSum s r ((m ^ s : ℕ) : ℤ) :=
        Complex.cohenRamanujanSum_mul_isPowerFree hs hk hm
      have hcpow : (r : ℂ) ^ (((a + 1) * (s : ℝ) : ℝ) : ℂ) *
          (r : ℂ) ^ (((b + 1) * (s : ℝ) : ℝ) : ℂ) =
          (r : ℂ) ^ (((a + b + 2) * (s : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hr_pos.le,
          ← Complex.ofReal_cpow hr_pos.le, ← Complex.ofReal_cpow hr_pos.le,
          ← Complex.ofReal_mul, ← Real.rpow_add hr_pos]
        congr 2
        ring
      dsimp only [fHat, gHat, C]
      rw [ite_eq_right hr0, ite_eq_right hr0, ite_eq_right hr0, hcr, ← hcpow,
        div_mul_div_comm, ← mul_assoc _ _ (Complex.cohenRamanujanSum _ _ _),
        div_mul_div_cancel₀ hzeta_ne]
  calc
    ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r ((m ^ s * k : ℕ) : ℤ)
      = ∑' r : ℕ, C * ((if r = 0 then (0 : ℂ) else
          riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ) /
            ((r : ℂ) ^ (((a + b + 2) * (s : ℝ) : ℝ) : ℂ))) *
          Complex.cohenRamanujanSum s r ((m ^ s : ℕ) : ℤ)) := tsum_congr hterm
    _ = C * ∑' r : ℕ, (if r = 0 then (0 : ℂ) else
          riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ) /
            ((r : ℂ) ^ (((a + b + 2) * (s : ℝ) : ℝ) : ℂ))) *
          Complex.cohenRamanujanSum s r ((m ^ s : ℕ) : ℤ) := tsum_mul_left
    _ = C * ((realSigma (-(a + b + 1) * (s : ℝ)) m : ℝ) : ℂ) := by rw [← hexp']

/-- **Repaired Corollary 3.1 (mean-value form)**: for `1 ≤ s`, `a, b > 1 + 1 / 2`, `1 ≤ m`, and
`s`-power-free `k` (`h = m^s * k`), the arithmetic mean value of
`powDivisorSigma s (-a * s) n * powDivisorSigma s (-b * s) (n + m^s * k)` equals
`ζ((a+1)s) * ζ((b+1)s) / ζ((a+b+2)s) * σ_{-(a+b+1)s}(m)`. -/
theorem arithMeanValue_powDivisorSigma_mul_shift {s : ℕ} (hs : 1 ≤ s) {a b : ℝ}
    (ha : 1 + (1 : ℝ) / 2 < a) (hb : 1 + (1 : ℝ) / 2 < b) {m k : ℕ} (hm : 1 ≤ m)
    (hk : Nat.IsPowerFree s k) :
    ArithMeanValue
      (fun n ↦ ((powDivisorSigma s (-a * (s : ℝ)) n *
        powDivisorSigma s (-b * (s : ℝ)) (n + m ^ s * k) : ℝ) : ℂ))
      (riemannZeta (((a + 1) * (s : ℝ) : ℝ) : ℂ) * riemannZeta (((b + 1) * (s : ℝ) : ℝ) : ℂ) /
        riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ) *
          ((realSigma (-(a + b + 1) * (s : ℝ)) m : ℝ) : ℂ)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hf := hasAbsConvCohenRamanujanExpansion_powDivisorSigma hs ha0
  have hg := hasAbsConvCohenRamanujanExpansion_powDivisorSigma hs hb0
  have hcond := summable_shifted_cond_powDivisorSigma hs ha hb
  have hmean := arithMeanValue_mul_shift_of_cohenRamanujanExpansion hs (m ^ s * k) hf hg hcond
  have hlim := tsum_powDivisorSigma_coeff_mul_cohenRamanujanSum hs ha0 hb0 hm hk
  dsimp only at hlim
  have hcast :
      (fun n ↦ ((powDivisorSigma s (-a * (s : ℝ)) n : ℝ) : ℂ) *
        ((powDivisorSigma s (-b * (s : ℝ)) (n + m ^ s * k) : ℝ) : ℂ)) =
      fun n ↦ ((powDivisorSigma s (-a * (s : ℝ)) n *
        powDivisorSigma s (-b * (s : ℝ)) (n + m ^ s * k) : ℝ) : ℂ) := by
    ext n
    rw [Complex.ofReal_mul]
  rw [hcast] at hmean
  exact hlim ▸ hmean

/-- **Repaired Corollary 3.1 (asymptotic equivalence, complex form)**: for `1 ≤ s`,
`a, b > 1 + 1 / 2`, `1 ≤ m`, and `s`-power-free `k`,
`∑_{n=1}^N powDivisorSigma s (-a*s) n * powDivisorSigma s (-b*s) (n + m^s * k) ~ N * L`. -/
theorem isEquivalent_sum_Icc_powDivisorSigma_mul_shift {s : ℕ} (hs : 1 ≤ s) {a b : ℝ}
    (ha : 1 + (1 : ℝ) / 2 < a) (hb : 1 + (1 : ℝ) / 2 < b) {m k : ℕ} (hm : 1 ≤ m)
    (hk : Nat.IsPowerFree s k) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        ((powDivisorSigma s (-a * (s : ℝ)) n *
          powDivisorSigma s (-b * (s : ℝ)) (n + m ^ s * k) : ℝ) : ℂ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℂ) *
        (riemannZeta (((a + 1) * (s : ℝ) : ℝ) : ℂ) * riemannZeta (((b + 1) * (s : ℝ) : ℝ) : ℂ) /
          riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ) *
            ((realSigma (-(a + b + 1) * (s : ℝ)) m : ℝ) : ℂ))) := by
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have ha1 : 1 < (a + 1) * (s : ℝ) := by nlinarith
  have hb1 : 1 < (b + 1) * (s : ℝ) := by nlinarith
  have hab1 : 1 < (a + b + 2) * (s : ℝ) := by nlinarith
  have hz_a : riemannZeta (((a + 1) * (s : ℝ) : ℝ) : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simpa using ha1)
  have hz_b : riemannZeta (((b + 1) * (s : ℝ) : ℝ) : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simpa using hb1)
  have hz_ab : riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simpa using hab1)
  have hsig_ne : ((realSigma (-(a + b + 1) * (s : ℝ)) m : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (realSigma_pos _ hm).ne'
  have hL_ne :
      riemannZeta (((a + 1) * (s : ℝ) : ℝ) : ℂ) * riemannZeta (((b + 1) * (s : ℝ) : ℝ) : ℂ) /
        riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ) *
          ((realSigma (-(a + b + 1) * (s : ℝ)) m : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hz_a hz_b) hz_ab) hsig_ne
  exact isEquivalent_of_arithMeanValue
    (arithMeanValue_powDivisorSigma_mul_shift hs ha hb hm hk) hL_ne

/-- **Repaired Corollary 3.1 (real asymptotic equivalence)**: for `1 ≤ s`, `a, b > 1 + 1 / 2`,
`1 ≤ m`, and `s`-power-free `k`,
`∑_{n=1}^N powDivisorSigma s (-a*s) n * powDivisorSigma s (-b*s) (n + m^s * k)` is asymptotic to
`N * ((ζ((a+1)s)).re * (ζ((b+1)s)).re / (ζ((a+b+2)s)).re * σ_{-(a+b+1)s}(m))`. -/
theorem isEquivalent_sum_Icc_powDivisorSigma_mul_shift_real {s : ℕ} (hs : 1 ≤ s) {a b : ℝ}
    (ha : 1 + (1 : ℝ) / 2 < a) (hb : 1 + (1 : ℝ) / 2 < b) {m k : ℕ} (hm : 1 ≤ m)
    (hk : Nat.IsPowerFree s k) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        powDivisorSigma s (-a * (s : ℝ)) n *
          powDivisorSigma s (-b * (s : ℝ)) (n + m ^ s * k)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) *
        ((riemannZeta (((a + 1) * (s : ℝ) : ℝ) : ℂ)).re *
          (riemannZeta (((b + 1) * (s : ℝ) : ℝ) : ℂ)).re /
          (riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ)).re *
            realSigma (-(a + b + 1) * (s : ℝ)) m)) := by
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have ha1 : 1 < (a + 1) * (s : ℝ) := by nlinarith
  have hb1 : 1 < (b + 1) * (s : ℝ) := by nlinarith
  have hab1 : 1 < (a + b + 2) * (s : ℝ) := by nlinarith
  have hC := isEquivalent_sum_Icc_powDivisorSigma_mul_shift hs ha hb hm hk
  refine isEquivalent_real_of_ofReal ?_
  have hcongr_rhs :
      (fun N : ℕ ↦ (N : ℂ) *
        (riemannZeta (((a + 1) * (s : ℝ) : ℝ) : ℂ) * riemannZeta (((b + 1) * (s : ℝ) : ℝ) : ℂ) /
          riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ) *
            ((realSigma (-(a + b + 1) * (s : ℝ)) m : ℝ) : ℂ))) =
      fun N : ℕ ↦ (((N : ℝ) *
        ((riemannZeta (((a + 1) * (s : ℝ) : ℝ) : ℂ)).re *
          (riemannZeta (((b + 1) * (s : ℝ) : ℝ) : ℂ)).re /
          (riemannZeta (((a + b + 2) * (s : ℝ) : ℝ) : ℂ)).re *
            realSigma (-(a + b + 1) * (s : ℝ)) m) : ℝ) : ℂ) := by
    ext N
    rw [← ofReal_riemannZeta_re_of_one_lt ha1, ← ofReal_riemannZeta_re_of_one_lt hb1,
      ← ofReal_riemannZeta_re_of_one_lt hab1]
    push_cast
    rfl
  rw [← hcongr_rhs]
  simpa only [Complex.ofReal_sum] using hC

/-- Classical `s = 1` specialization of Corollary 3.1 for real-exponent divisor sums:
for `a, b > 1 + 1 / 2` and `1 ≤ h`, `∑_{n=1}^N (σ_a(n)/n^a) * (σ_b(n+h)/(n+h)^b)` is
asymptotic to `N * (ζ(a+1) * ζ(b+1) / ζ(a+b+2)) * σ_{-(a+b+1)}(h)`. -/
theorem isEquivalent_sum_Icc_realSigma_mul_shift_one {a b : ℝ} (ha : 1 + (1 : ℝ) / 2 < a)
    (hb : 1 + (1 : ℝ) / 2 < b) {h : ℕ} (hh : 1 ≤ h) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (realSigma a n / (n : ℝ) ^ a) *
          (realSigma b (n + h) / ((n + h : ℕ) : ℝ) ^ b)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) *
        ((riemannZeta ((a + 1 : ℝ) : ℂ)).re * (riemannZeta ((b + 1 : ℝ) : ℂ)).re /
          (riemannZeta ((a + b + 2 : ℝ) : ℂ)).re * realSigma (-(a + b + 1)) h)) := by
  have hmain := isEquivalent_sum_Icc_powDivisorSigma_mul_shift_real (s := 1) le_rfl ha hb hh
    (Nat.isPowerFree_one_right le_rfl)
  have hlhs : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      powDivisorSigma 1 (-a * ((1 : ℕ) : ℝ)) n *
        powDivisorSigma 1 (-b * ((1 : ℕ) : ℝ)) (n + h ^ 1 * 1)) =
      fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (realSigma a n / (n : ℝ) ^ a) * (realSigma b (n + h) / ((n + h : ℕ) : ℝ) ^ b) := by
    ext N
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnh1 : 1 ≤ n + h := by omega
    rw [pow_one, mul_one, Nat.cast_one, mul_one, mul_one,
      powDivisorSigma_one_left, powDivisorSigma_one_left,
      realSigma_neg_eq_div a hn1, realSigma_neg_eq_div b hnh1]
  have hrhs : (fun N : ℕ ↦ (N : ℝ) *
      ((riemannZeta (((a + 1) * ((1 : ℕ) : ℝ) : ℝ) : ℂ)).re *
        (riemannZeta (((b + 1) * ((1 : ℕ) : ℝ) : ℝ) : ℂ)).re /
        (riemannZeta (((a + b + 2) * ((1 : ℕ) : ℝ) : ℝ) : ℂ)).re *
          realSigma (-(a + b + 1) * ((1 : ℕ) : ℝ)) h)) =
      fun N : ℕ ↦ (N : ℝ) *
        ((riemannZeta ((a + 1 : ℝ) : ℂ)).re * (riemannZeta ((b + 1 : ℝ) : ℂ)).re /
          (riemannZeta ((a + b + 2 : ℝ) : ℂ)).re * realSigma (-(a + b + 1)) h) := by
    simp only [Nat.cast_one, mul_one]
  rwa [hlhs, hrhs] at hmain

/-- Classical `s = 1` specialization of Corollary 3.1 for natural-number exponents `a, b ≥ 2`. -/
theorem isEquivalent_sum_Icc_sigma_mul_shift_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {h : ℕ} (hh : 1 ≤ h) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.sigma a n : ℝ) / (n ^ a : ℝ)) *
          ((ArithmeticFunction.sigma b (n + h) : ℝ) / ((n + h : ℕ) ^ b : ℝ))) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) *
        ((riemannZeta ((a + 1 : ℕ) : ℂ)).re * (riemannZeta ((b + 1 : ℕ) : ℂ)).re /
          (riemannZeta ((a + b + 2 : ℕ) : ℂ)).re * realSigma (-((a + b + 1 : ℕ) : ℝ)) h)) := by
  have haR : 1 + (1 : ℝ) / 2 < (a : ℝ) := by
    have ha2 : (2 : ℝ) ≤ a := Nat.cast_le.mpr ha
    linarith
  have hbR : 1 + (1 : ℝ) / 2 < (b : ℝ) := by
    have hb2 : (2 : ℝ) ≤ b := Nat.cast_le.mpr hb
    linarith
  have hmain := isEquivalent_sum_Icc_realSigma_mul_shift_one haR hbR hh
  have hlhs : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      (realSigma (a : ℝ) n / (n : ℝ) ^ (a : ℝ)) *
        (realSigma (b : ℝ) (n + h) / ((n + h : ℕ) : ℝ) ^ (b : ℝ))) =
      fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.sigma a n : ℝ) / (n ^ a : ℝ)) *
          ((ArithmeticFunction.sigma b (n + h) : ℝ) / ((n + h : ℕ) ^ b : ℝ)) := by
    ext N
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [realSigma_natCast, realSigma_natCast, Real.rpow_natCast, Real.rpow_natCast]
  rw [hlhs] at hmain
  have hcast : (((a : ℝ) + 1 : ℝ) : ℂ) = ((a + 1 : ℕ) : ℂ) := by push_cast; rfl
  have hcast2 : (((b : ℝ) + 1 : ℝ) : ℂ) = ((b + 1 : ℕ) : ℂ) := by push_cast; rfl
  have hcast3 : (((a : ℝ) + (b : ℝ) + 2 : ℝ) : ℂ) = ((a + b + 2 : ℕ) : ℂ) := by
    push_cast; rfl
  have hcast4 : -((a : ℝ) + (b : ℝ) + 1) = -((a + b + 1 : ℕ) : ℝ) := by push_cast; rfl
  simpa only [hcast, hcast2, hcast3, hcast4] using hmain

end CorollaryDivisorSigma

/-! ### Repaired Corollary 3.2: Jordan-Totient Factor Shifted Correlation -/

section CorollaryJordanFactor

/-- Double-sum convergence hypothesis of Theorem 1.2 for the Cohen–Ramanujan coefficients of
`powJordanFactor s a` and `powJordanFactor s b` when `1 ≤ s` and `a, b > 1 + s / 2`. -/
theorem summable_shifted_cond_powJordanFactor {s : ℕ} (hs : 1 ≤ s) {a b : ℝ}
    (ha : 1 + (s : ℝ) / 2 < a) (hb : 1 + (s : ℝ) / 2 < b) :
    let fHat : ℕ → ℂ := fun q ↦ if q = 0 then 0 else
      (μ q : ℂ) / (riemannZeta (((s : ℝ) + a : ℝ) : ℂ) *
        (realJordanTotient ((s : ℝ) + a) q : ℂ))
    let gHat : ℕ → ℂ := fun q ↦ if q = 0 then 0 else
      (μ q : ℂ) / (riemannZeta (((s : ℝ) + b : ℝ) : ℂ) *
        (realJordanTotient ((s : ℝ) + b) q : ℂ))
    Summable (fun p : ℕ × ℕ ↦
      ‖fHat p.1‖ * ‖gHat p.2‖ * Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) := by
  intro fHat gHat
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hfactor : ∀ {x : ℝ}, 1 + (s : ℝ) / 2 < x →
      Summable (fun r : ℕ ↦
        ‖if r = 0 then (0 : ℂ) else (μ r : ℂ) / (riemannZeta (((s : ℝ) + x : ℝ) : ℂ) *
          (realJordanTotient ((s : ℝ) + x) r : ℂ))‖ *
          Real.sqrt ((r ^ s : ℕ) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ)) := by
    intro x hx
    have hx_sub : 1 < x - (s : ℝ) / 2 := by linarith
    have hsx : 1 < (s : ℝ) + x := by linarith
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
      (summable_one_div_rpow_of_one_lt hx_sub)
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [Nat.zero_pow (by omega : 0 < s)]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hj_pos : 0 < realJordanTotient ((s : ℝ) + x) r :=
        realJordanTotient_pos (zero_lt_one.trans hsx) hr1
      have hmu_le : |(μ r : ℝ)| ≤ 1 := by
        have hsq : μ r ^ 2 ≤ 1 := by
          rw [ArithmeticFunction.moebius_sq]
          split_ifs <;> norm_num
        exact_mod_cast (abs_le.mpr ⟨by nlinarith, by nlinarith⟩ : |μ r| ≤ 1)
      have hz_re_pos : 0 < (riemannZeta (((s : ℝ) + x : ℝ) : ℂ)).re :=
        riemannZeta_ofReal_re_pos hsx
      have hcoeff_le : ‖(μ r : ℂ) / (riemannZeta (((s : ℝ) + x : ℝ) : ℂ) *
          (realJordanTotient ((s : ℝ) + x) r : ℂ))‖ ≤ (r : ℝ) ^ (-((s : ℝ) + x)) := by
        rw [norm_div, norm_mul, Complex.norm_intCast, Complex.norm_real,
          Real.norm_of_nonneg hj_pos.le, norm_riemannZeta_ofReal_eq_re hsx]
        have hj_le := inv_realJordanTotient_le hsx hr1
        have hdiv_le : |(μ r : ℝ)| / ((riemannZeta (((s : ℝ) + x : ℝ) : ℂ)).re *
            realJordanTotient ((s : ℝ) + x) r) ≤
            1 / ((riemannZeta (((s : ℝ) + x : ℝ) : ℂ)).re *
              realJordanTotient ((s : ℝ) + x) r) :=
          div_le_div_of_nonneg_right hmu_le (by positivity)
        have hinv_eq : 1 / ((riemannZeta (((s : ℝ) + x : ℝ) : ℂ)).re *
            realJordanTotient ((s : ℝ) + x) r) =
            ((riemannZeta (((s : ℝ) + x : ℝ) : ℂ)).re)⁻¹ *
              (1 / realJordanTotient ((s : ℝ) + x) r) := by
          rw [one_div, mul_inv, one_div]
        have hstep : ((riemannZeta (((s : ℝ) + x : ℝ) : ℂ)).re)⁻¹ *
            (1 / realJordanTotient ((s : ℝ) + x) r) ≤
            ((riemannZeta (((s : ℝ) + x : ℝ) : ℂ)).re)⁻¹ *
              ((riemannZeta (((s : ℝ) + x : ℝ) : ℂ)).re / (r : ℝ) ^ ((s : ℝ) + x)) :=
          mul_le_mul_of_nonneg_left hj_le (inv_nonneg.mpr hz_re_pos.le)
        have hcancel : ((riemannZeta (((s : ℝ) + x : ℝ) : ℂ)).re)⁻¹ *
            ((riemannZeta (((s : ℝ) + x : ℝ) : ℂ)).re / (r : ℝ) ^ ((s : ℝ) + x)) =
            (r : ℝ) ^ (-((s : ℝ) + x)) := by
          rw [Real.rpow_neg hr_pos.le]
          field_simp [hz_re_pos.ne']
        exact hdiv_le.trans (hinv_eq.symm ▸ (hstep.trans_eq hcancel))
      have hsqrt : Real.sqrt ((r ^ s : ℕ) : ℝ) = (r : ℝ) ^ ((s : ℝ) / 2) :=
        sqrt_natCast_pow_eq_rpow hr1
      have htau : (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ≤ (r : ℝ) ^ (s : ℝ) := by
        have hle := Nat.cast_le (α := ℝ).mpr (ArithmeticFunction.powDivisorCount_le s (r ^ s))
        simpa only [Nat.cast_pow, Real.rpow_natCast] using hle
      have hpow_comb : (r : ℝ) ^ (-((s : ℝ) + x)) * (r : ℝ) ^ ((s : ℝ) / 2) *
          (r : ℝ) ^ (s : ℝ) = (r : ℝ) ^ (-(x - (s : ℝ) / 2)) := by
        rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
        congr 1
        ring
      rw [ite_eq_right hr0, ite_eq_right hr0, hsqrt]
      calc
        ‖(μ r : ℂ) / (riemannZeta (((s : ℝ) + x : ℝ) : ℂ) *
            (realJordanTotient ((s : ℝ) + x) r : ℂ))‖ *
            (r : ℝ) ^ ((s : ℝ) / 2) * (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ)
          ≤ (r : ℝ) ^ (-((s : ℝ) + x)) * (r : ℝ) ^ ((s : ℝ) / 2) * (r : ℝ) ^ (s : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcoeff_le (by positivity))
              htau (by positivity) (by positivity)
        _ = (r : ℝ) ^ (-(x - (s : ℝ) / 2)) := hpow_comb
  have hprod := prod_summable_of_factor_bounds
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (hfactor ha) (hfactor hb)
  refine hprod.congr fun p ↦ ?_
  have hsqrt_mul : Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) =
      Real.sqrt ((p.1 ^ s : ℕ) : ℝ) * Real.sqrt ((p.2 ^ s : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  dsimp only [fHat, gHat]
  rw [hsqrt_mul]
  ring

private noncomputable def powJordanEulerFactor (s : ℕ) (a b : ℝ) (m : ℕ) (p : Nat.Primes) : ℝ :=
  (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
    (if (p : ℕ) ∣ m then (p : ℝ) ^ (s : ℝ) - 1 else -1) / (p : ℝ) ^ (a + b + 2 * (s : ℝ))

private lemma powJordanEulerFactor_eq_one_sub_of_not_dvd {s : ℕ} {a b : ℝ} {m : ℕ}
    {p : Nat.Primes} (hnd : ¬ (p : ℕ) ∣ m) :
    powJordanEulerFactor s a b m p =
      1 - (p : ℝ) ^ (-((s : ℝ) + a)) - (p : ℝ) ^ (-((s : ℝ) + b)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr p.2.pos
  have hmul : (p : ℝ) ^ (-((s : ℝ) + a)) * (p : ℝ) ^ (-((s : ℝ) + b)) =
      1 / (p : ℝ) ^ (a + b + 2 * (s : ℝ)) := by
    rw [← Real.rpow_add hp_pos, one_div, ← Real.rpow_neg hp_pos.le]
    congr 1
    ring
  dsimp only [powJordanEulerFactor]
  rw [ite_eq_right hnd, neg_div]
  calc
    (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
        -(1 / (p : ℝ) ^ (a + b + 2 * (s : ℝ)))
      = 1 - (p : ℝ) ^ (-((s : ℝ) + a)) - (p : ℝ) ^ (-((s : ℝ) + b)) +
          ((p : ℝ) ^ (-((s : ℝ) + a)) * (p : ℝ) ^ (-((s : ℝ) + b)) -
            1 / (p : ℝ) ^ (a + b + 2 * (s : ℝ))) := by ring
    _ = 1 - (p : ℝ) ^ (-((s : ℝ) + a)) - (p : ℝ) ^ (-((s : ℝ) + b)) := by
        rw [hmul, sub_self, add_zero]

private lemma powJordanEulerFactor_pos {s : ℕ} (hs : 1 ≤ s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (m : ℕ) (p : Nat.Primes) :
    0 < powJordanEulerFactor s a b m p := by
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr p.2.two_le
  have hp1 : (1 : ℝ) < p := by linarith
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hsa : 1 < (s : ℝ) + a := by linarith
  have hsb : 1 < (s : ℝ) + b := by linarith
  by_cases hdvd : (p : ℕ) ∣ m
  · have h1 : 0 < 1 - (p : ℝ) ^ (-((s : ℝ) + a)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
    have h2 : 0 < 1 - (p : ℝ) ^ (-((s : ℝ) + b)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
    have h3 : 0 < (p : ℝ) ^ (s : ℝ) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow hp1 (by linarith))
    have h4 : 0 < (p : ℝ) ^ (a + b + 2 * (s : ℝ)) := Real.rpow_pos_of_pos hp_pos _
    dsimp only [powJordanEulerFactor]
    rw [ite_eq_left hdvd]
    positivity
  · rw [powJordanEulerFactor_eq_one_sub_of_not_dvd hdvd]
    have htwo : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
    have hpa : (p : ℝ) ^ (-((s : ℝ) + a)) < 1 / 2 := by
      have h1 : (p : ℝ) ^ (-((s : ℝ) + a)) ≤ (2 : ℝ) ^ (-((s : ℝ) + a)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      have h2 : (2 : ℝ) ^ (-((s : ℝ) + a)) < (2 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      exact (h1.trans_lt h2).trans_eq htwo
    have hpb : (p : ℝ) ^ (-((s : ℝ) + b)) < 1 / 2 := by
      have h1 : (p : ℝ) ^ (-((s : ℝ) + b)) ≤ (2 : ℝ) ^ (-((s : ℝ) + b)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      have h2 : (2 : ℝ) ^ (-((s : ℝ) + b)) < (2 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      exact (h1.trans_lt h2).trans_eq htwo
    linarith

private lemma summable_powJordanEulerFactor_sub_one {s : ℕ} (hs : 1 ≤ s) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    Summable (fun p : Nat.Primes ↦ ‖powJordanEulerFactor s a b m p - 1‖) := by
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hsa : 1 < (s : ℝ) + a := by linarith
  have hsb : 1 < (s : ℝ) + b := by linarith
  have hs_min : 1 < min ((s : ℝ) + a) ((s : ℝ) + b) := lt_min hsa hsb
  have hnat_sum : Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-min ((s : ℝ) + a) ((s : ℝ) + b))) :=
    summable_one_div_rpow_of_one_lt hs_min
  have hp_sum : Summable (fun p : Nat.Primes ↦
      (p : ℝ) ^ (-min ((s : ℝ) + a) ((s : ℝ) + b))) := by
    refine (hnat_sum.comp_injective Subtype.coe_injective).congr fun p ↦ ?_
    dsimp [Function.comp_def]
    rw [ite_eq_right p.2.ne_zero]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) (hp_sum.mul_left 4)
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr p.2.one_lt.le
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans_le hp1
  let e : ℝ := min ((s : ℝ) + a) ((s : ℝ) + b)
  have hle_a : (p : ℝ) ^ (-((s : ℝ) + a)) ≤ (p : ℝ) ^ (-e) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (min_le_left _ _))
  have hle_b : (p : ℝ) ^ (-((s : ℝ) + b)) ≤ (p : ℝ) ^ (-e) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (min_le_right _ _))
  have hle_s : (p : ℝ) ^ (-(a + b + (s : ℝ))) ≤ (p : ℝ) ^ (-e) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by
      have := min_le_left ((s : ℝ) + a) ((s : ℝ) + b)
      linarith)
  rw [Real.norm_eq_abs]
  dsimp only [powJordanEulerFactor]
  by_cases hdvd : (p : ℕ) ∣ m
  · rw [ite_eq_left hdvd]
    have hpow_m : ((p : ℝ) ^ (s : ℝ) - 1) / (p : ℝ) ^ (a + b + 2 * (s : ℝ)) =
        (p : ℝ) ^ (-(a + b + (s : ℝ))) - (p : ℝ) ^ (-(a + b + 2 * (s : ℝ))) := by
      have hsplit : (p : ℝ) ^ (a + b + 2 * (s : ℝ)) =
          (p : ℝ) ^ (s : ℝ) * (p : ℝ) ^ (a + b + (s : ℝ)) := by
        rw [← Real.rpow_add hp_pos]
        congr 1
        ring
      have hps0 : (p : ℝ) ^ (s : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
      rw [Real.rpow_neg hp_pos.le, Real.rpow_neg hp_pos.le, sub_div, hsplit,
        div_mul_cancel_left₀ hps0, div_eq_mul_inv, one_mul, mul_inv]
    have hprod_id :
        (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
          ((p : ℝ) ^ (s : ℝ) - 1) / (p : ℝ) ^ (a + b + 2 * (s : ℝ)) - 1 =
          -((p : ℝ) ^ (-((s : ℝ) + a)) + (p : ℝ) ^ (-((s : ℝ) + b))) +
            (p : ℝ) ^ (-(a + b + (s : ℝ))) := by
      have hmul : (p : ℝ) ^ (-((s : ℝ) + a)) * (p : ℝ) ^ (-((s : ℝ) + b)) =
          (p : ℝ) ^ (-(a + b + 2 * (s : ℝ))) := by
        rw [← Real.rpow_add hp_pos]
        congr 1
        ring
      rw [hpow_m]
      calc
        (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
            ((p : ℝ) ^ (-(a + b + (s : ℝ))) - (p : ℝ) ^ (-(a + b + 2 * (s : ℝ)))) - 1
          = -((p : ℝ) ^ (-((s : ℝ) + a)) + (p : ℝ) ^ (-((s : ℝ) + b))) +
              (p : ℝ) ^ (-(a + b + (s : ℝ))) +
              ((p : ℝ) ^ (-((s : ℝ) + a)) * (p : ℝ) ^ (-((s : ℝ) + b)) -
                (p : ℝ) ^ (-(a + b + 2 * (s : ℝ)))) := by ring
        _ = -((p : ℝ) ^ (-((s : ℝ) + a)) + (p : ℝ) ^ (-((s : ℝ) + b))) +
              (p : ℝ) ^ (-(a + b + (s : ℝ))) := by rw [hmul, sub_self, add_zero]
    rw [hprod_id]
    calc
      |-((p : ℝ) ^ (-((s : ℝ) + a)) + (p : ℝ) ^ (-((s : ℝ) + b))) +
          (p : ℝ) ^ (-(a + b + (s : ℝ)))|
        ≤ |-((p : ℝ) ^ (-((s : ℝ) + a)) + (p : ℝ) ^ (-((s : ℝ) + b)))| +
            |(p : ℝ) ^ (-(a + b + (s : ℝ)))| := abs_add_le _ _
      _ = |(p : ℝ) ^ (-((s : ℝ) + a)) + (p : ℝ) ^ (-((s : ℝ) + b))| +
            |(p : ℝ) ^ (-(a + b + (s : ℝ)))| := by rw [abs_neg]
      _ = (p : ℝ) ^ (-((s : ℝ) + a)) + (p : ℝ) ^ (-((s : ℝ) + b)) +
            (p : ℝ) ^ (-(a + b + (s : ℝ))) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ 4 * (p : ℝ) ^ (-e) := by
          have hp_nn : 0 ≤ (p : ℝ) ^ (-e) := by positivity
          linarith
  · rw [ite_eq_right hdvd]
    have hmul : (p : ℝ) ^ (-((s : ℝ) + a)) * (p : ℝ) ^ (-((s : ℝ) + b)) =
        1 / (p : ℝ) ^ (a + b + 2 * (s : ℝ)) := by
      rw [← Real.rpow_add hp_pos, one_div, ← Real.rpow_neg hp_pos.le]
      congr 1
      ring
    have hprod_id :
        (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
          (-1) / (p : ℝ) ^ (a + b + 2 * (s : ℝ)) - 1 =
          -((p : ℝ) ^ (-((s : ℝ) + a)) + (p : ℝ) ^ (-((s : ℝ) + b))) := by
      rw [neg_div]
      calc
        (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
            -(1 / (p : ℝ) ^ (a + b + 2 * (s : ℝ))) - 1
          = -((p : ℝ) ^ (-((s : ℝ) + a)) + (p : ℝ) ^ (-((s : ℝ) + b))) +
              ((p : ℝ) ^ (-((s : ℝ) + a)) * (p : ℝ) ^ (-((s : ℝ) + b)) -
                1 / (p : ℝ) ^ (a + b + 2 * (s : ℝ))) := by ring
        _ = -((p : ℝ) ^ (-((s : ℝ) + a)) + (p : ℝ) ^ (-((s : ℝ) + b))) := by
            rw [hmul, sub_self, add_zero]
    rw [hprod_id, abs_neg, abs_of_nonneg (by positivity)]
    have hp_nn : 0 ≤ (p : ℝ) ^ (-e) := by positivity
    linarith

private lemma euler_factor_powJordan_pair {s : ℕ} (hs : 1 ≤ s) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (m : ℕ) (p : Nat.Primes) :
    (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) *
      (1 + (μ (p : ℕ) : ℝ) ^ 2 / (realJordanTotient ((s : ℝ) + a) p *
        realJordanTotient ((s : ℝ) + b) p) *
        (Int.cohenRamanujanSum s p ((m ^ s : ℕ) : ℤ) : ℝ)) =
      powJordanEulerFactor s a b m p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr p.2.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr p.2.one_lt
  have hsa : 0 < (s : ℝ) + a := by positivity
  have hsb : 0 < (s : ℝ) + b := by positivity
  have hden_a : (p : ℝ) ^ ((s : ℝ) + a) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_rpow hp1 hsa)).ne'
  have hden_b : (p : ℝ) ^ ((s : ℝ) + b) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_rpow hp1 hsb)).ne'
  have hpsa0 : (p : ℝ) ^ ((s : ℝ) + a) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
  have hpsb0 : (p : ℝ) ^ ((s : ℝ) + b) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
  have hja : realJordanTotient ((s : ℝ) + a) p = (p : ℝ) ^ ((s : ℝ) + a) - 1 :=
    realJordanTotient_prime _ p.2
  have hjb : realJordanTotient ((s : ℝ) + b) p = (p : ℝ) ^ ((s : ℝ) + b) - 1 :=
    realJordanTotient_prime _ p.2
  have hmu : (μ (p : ℕ) : ℝ) ^ 2 = 1 := by
    rw [ArithmeticFunction.moebius_apply_prime p.2]
    norm_num
  have hcr : (Int.cohenRamanujanSum s p ((m ^ s : ℕ) : ℤ) : ℝ) =
      if (p : ℕ) ∣ m then (p : ℝ) ^ (s : ℝ) - 1 else -1 := by
    rw [Int.cohenRamanujanSum_prime p.2 ((m ^ s : ℕ) : ℤ)]
    have hdvd_iff : (((p : ℕ) ^ s : ℕ) : ℤ) ∣ ((m ^ s : ℕ) : ℤ) ↔ (p : ℕ) ∣ m := by
      rw [Int.natCast_dvd_natCast, Nat.pow_dvd_pow_iff (by omega : s ≠ 0)]
    by_cases hdvd : (p : ℕ) ∣ m
    · rw [ite_eq_left (hdvd_iff.mpr hdvd), ite_eq_left hdvd]
      push_cast
      rw [Real.rpow_natCast]
    · rw [ite_eq_right (mt hdvd_iff.mp hdvd), ite_eq_right hdvd]
      push_cast
      rfl
  have h1a : 1 - (p : ℝ) ^ (-((s : ℝ) + a)) =
      ((p : ℝ) ^ ((s : ℝ) + a) - 1) / (p : ℝ) ^ ((s : ℝ) + a) := by
    rw [Real.rpow_neg hp_pos.le]
    field_simp [hpsa0]
  have h1b : 1 - (p : ℝ) ^ (-((s : ℝ) + b)) =
      ((p : ℝ) ^ ((s : ℝ) + b) - 1) / (p : ℝ) ^ ((s : ℝ) + b) := by
    rw [Real.rpow_neg hp_pos.le]
    field_simp [hpsb0]
  have hpow_ab : (p : ℝ) ^ ((s : ℝ) + a) * (p : ℝ) ^ ((s : ℝ) + b) =
      (p : ℝ) ^ (a + b + 2 * (s : ℝ)) := by
    rw [← Real.rpow_add hp_pos]
    congr 1
    ring
  rw [hja, hjb, hmu, hcr, one_div]
  dsimp only [powJordanEulerFactor]
  calc
    (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) *
        (1 + (((p : ℝ) ^ ((s : ℝ) + a) - 1) * ((p : ℝ) ^ ((s : ℝ) + b) - 1))⁻¹ *
          (if (p : ℕ) ∣ m then (p : ℝ) ^ (s : ℝ) - 1 else -1))
      = (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
          ((1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b)))) /
            (((p : ℝ) ^ ((s : ℝ) + a) - 1) * ((p : ℝ) ^ ((s : ℝ) + b) - 1)) *
            (if (p : ℕ) ∣ m then (p : ℝ) ^ (s : ℝ) - 1 else -1) := by ring
    _ = (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
          (if (p : ℕ) ∣ m then (p : ℝ) ^ (s : ℝ) - 1 else -1) /
            (p : ℝ) ^ (a + b + 2 * (s : ℝ)) := by
        congr 1
        rw [h1a, h1b, ← hpow_ab]
        field_simp [hden_a, hden_b, hpsa0, hpsb0]

/-- `HasProd` and `tprod` evaluation of the limiting diagonal series in Corollary 3.2:
for `1 ≤ s`, `0 < a, b`, `1 ≤ m`, and `s`-power-free `k`, the diagonal series
`∑' r, fHat r * gHat r * c_r^s(m^s * k)` equals the convergent prime Euler product
`∏' p, ((1 - p^{-(s+a)})(1 - p^{-(s+b)}) + (if p ∣ m then p^s - 1 else -1) / p^{a+b+2s})`. -/
theorem hasProd_powJordanFactor_eulerProduct {s : ℕ} (hs : 1 ≤ s) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {m k : ℕ} (hm : 1 ≤ m) (hk : Nat.IsPowerFree s k) :
    let fHat : ℕ → ℂ := fun q ↦ if q = 0 then 0 else
      (μ q : ℂ) / (riemannZeta (((s : ℝ) + a : ℝ) : ℂ) *
        (realJordanTotient ((s : ℝ) + a) q : ℂ))
    let gHat : ℕ → ℂ := fun q ↦ if q = 0 then 0 else
      (μ q : ℂ) / (riemannZeta (((s : ℝ) + b : ℝ) : ℂ) *
        (realJordanTotient ((s : ℝ) + b) q : ℂ))
    HasProd (fun p : Nat.Primes ↦
        (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
          (if (p : ℕ) ∣ m then (p : ℝ) ^ (s : ℝ) - 1 else -1) /
            (p : ℝ) ^ (a + b + 2 * (s : ℝ)))
        ((∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r ((m ^ s * k : ℕ) : ℤ)).re) ∧
      ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r ((m ^ s * k : ℕ) : ℤ) =
        ((∏' p : Nat.Primes,
          ((1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
            (if (p : ℕ) ∣ m then (p : ℝ) ^ (s : ℝ) - 1 else -1) /
              (p : ℝ) ^ (a + b + 2 * (s : ℝ))) : ℝ) : ℂ) := by
  intro fHat gHat
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hsa : 1 < (s : ℝ) + a := by linarith
  have hsb : 1 < (s : ℝ) + b := by linarith
  have hz_a_pos : 0 < (riemannZeta (((s : ℝ) + a : ℝ) : ℂ)).re :=
    riemannZeta_ofReal_re_pos hsa
  have hz_b_pos : 0 < (riemannZeta (((s : ℝ) + b : ℝ) : ℂ)).re :=
    riemannZeta_ofReal_re_pos hsb
  let F : ℕ → ℝ := fun r ↦ if r = 0 then 0 else
    (μ r : ℝ) ^ 2 / (realJordanTotient ((s : ℝ) + a) r *
      realJordanTotient ((s : ℝ) + b) r) * (Int.cohenRamanujanSum s r ((m ^ s : ℕ) : ℤ) : ℝ)
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 1 := by
    simp [F, Int.cohenRamanujanSum_one_middle hs]
  have hFmul : ∀ {r₁ r₂ : ℕ}, Nat.Coprime r₁ r₂ → F (r₁ * r₂) = F r₁ * F r₂ := by
    intro r₁ r₂ hr
    rcases eq_or_ne r₁ 0 with rfl | hr1
    · simp [F]
    rcases eq_or_ne r₂ 0 with rfl | hr2
    · simp [F]
    dsimp only [F]
    rw [ite_eq_right (mul_ne_zero hr1 hr2), ite_eq_right hr1, ite_eq_right hr2,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hr,
      realJordanTotient_mul_of_coprime _ hr, realJordanTotient_mul_of_coprime _ hr,
      Int.cohenRamanujanSum_mul_of_coprime hr]
    push_cast
    ring
  let C : ℝ := (riemannZeta (((s : ℝ) + a : ℝ) : ℂ)).re *
    (riemannZeta (((s : ℝ) + b : ℝ) : ℂ)).re
  have hF_sum_norm : Summable (fun r : ℕ ↦ ‖F r‖) := by
    have hab1 : 1 < (s : ℝ) + a + b := by linarith
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      ((summable_one_div_rpow_of_one_lt hab1).mul_left C)
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [F]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hja_pos : 0 < realJordanTotient ((s : ℝ) + a) r :=
        realJordanTotient_pos (zero_lt_one.trans hsa) hr1
      have hjb_pos : 0 < realJordanTotient ((s : ℝ) + b) r :=
        realJordanTotient_pos (zero_lt_one.trans hsb) hr1
      have hmu_sq : |(μ r : ℝ) ^ 2| ≤ 1 := by
        rw [abs_sq, sq_le_one_iff_abs_le_one]
        have hsq : μ r ^ 2 ≤ 1 := by
          rw [ArithmeticFunction.moebius_sq]
          split_ifs <;> norm_num
        exact_mod_cast (abs_le.mpr ⟨by nlinarith, by nlinarith⟩ : |μ r| ≤ 1)
      have hcr_le : |(Int.cohenRamanujanSum s r ((m ^ s : ℕ) : ℤ) : ℝ)| ≤ (r : ℝ) ^ (s : ℝ) := by
        have hle := Int.abs_cohenRamanujanSum_le s r ((m ^ s : ℕ) : ℤ)
        have hleR : |(Int.cohenRamanujanSum s r ((m ^ s : ℕ) : ℤ) : ℝ)| ≤ ((r ^ s : ℕ) : ℝ) := by
          exact_mod_cast hle
        simpa only [Nat.cast_pow, Real.rpow_natCast] using hleR
      have hja_le : 1 / realJordanTotient ((s : ℝ) + a) r ≤
          (riemannZeta (((s : ℝ) + a : ℝ) : ℂ)).re / (r : ℝ) ^ ((s : ℝ) + a) :=
        inv_realJordanTotient_le hsa hr1
      have hjb_le : 1 / realJordanTotient ((s : ℝ) + b) r ≤
          (riemannZeta (((s : ℝ) + b : ℝ) : ℂ)).re / (r : ℝ) ^ ((s : ℝ) + b) :=
        inv_realJordanTotient_le hsb hr1
      have hja_rhs : 0 ≤ (riemannZeta (((s : ℝ) + a : ℝ) : ℂ)).re / (r : ℝ) ^ ((s : ℝ) + a) :=
        div_nonneg hz_a_pos.le (by positivity)
      have hpow_comb : ((r : ℝ) ^ ((s : ℝ) + a))⁻¹ * ((r : ℝ) ^ ((s : ℝ) + b))⁻¹ *
          (r : ℝ) ^ (s : ℝ) = (r : ℝ) ^ (-((s : ℝ) + a + b)) := by
        rw [← Real.rpow_neg hr_pos.le, ← Real.rpow_neg hr_pos.le,
          ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
        congr 1
        ring
      dsimp only [F]
      rw [ite_eq_right hr0, ite_eq_right hr0, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (mul_pos hja_pos hjb_pos)]
      calc
        |(μ r : ℝ) ^ 2| / (realJordanTotient ((s : ℝ) + a) r *
            realJordanTotient ((s : ℝ) + b) r) *
            |(Int.cohenRamanujanSum s r ((m ^ s : ℕ) : ℤ) : ℝ)|
          ≤ 1 * ((1 / realJordanTotient ((s : ℝ) + a) r) *
              (1 / realJordanTotient ((s : ℝ) + b) r)) * (r : ℝ) ^ (s : ℝ) := by
            have heq : |(μ r : ℝ) ^ 2| / (realJordanTotient ((s : ℝ) + a) r *
                realJordanTotient ((s : ℝ) + b) r) =
                |(μ r : ℝ) ^ 2| * ((1 / realJordanTotient ((s : ℝ) + a) r) *
                  (1 / realJordanTotient ((s : ℝ) + b) r)) := by ring
            rw [heq]
            refine mul_le_mul (mul_le_mul_of_nonneg_right hmu_sq (by positivity))
              hcr_le (by positivity) (by positivity)
        _ ≤ 1 * (((riemannZeta (((s : ℝ) + a : ℝ) : ℂ)).re / (r : ℝ) ^ ((s : ℝ) + a)) *
              ((riemannZeta (((s : ℝ) + b : ℝ) : ℂ)).re / (r : ℝ) ^ ((s : ℝ) + b))) *
              (r : ℝ) ^ (s : ℝ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul hja_le hjb_le (by positivity) hja_rhs) zero_le_one)
              (by positivity)
        _ = C * (((r : ℝ) ^ ((s : ℝ) + a))⁻¹ * ((r : ℝ) ^ ((s : ℝ) + b))⁻¹ *
              (r : ℝ) ^ (s : ℝ)) := by
            dsimp [C]; ring
        _ = C * (r : ℝ) ^ (-((s : ℝ) + a + b)) := by rw [hpow_comb]
  have hep := EulerProduct.eulerProduct_hasProd hF1 hFmul hF_sum_norm hF0
  have hp_tsum : ∀ p : Nat.Primes, (∑' e : ℕ, F ((p : ℕ) ^ e)) =
      1 + (μ (p : ℕ) : ℝ) ^ 2 / (realJordanTotient ((s : ℝ) + a) p *
        realJordanTotient ((s : ℝ) + b) p) *
        (Int.cohenRamanujanSum s p ((m ^ s : ℕ) : ℤ) : ℝ) := by
    intro p
    have hzero : ∀ e : ℕ, e ∉ ({0, 1} : Finset ℕ) → F ((p : ℕ) ^ e) = 0 := by
      intro e he
      have he0 : e ≠ 0 := fun h ↦ he (by simp [h])
      have he1 : e ≠ 1 := fun h ↦ he (by simp [h])
      dsimp only [F]
      rw [ite_eq_right (pow_ne_zero e p.2.ne_zero),
        ArithmeticFunction.moebius_apply_prime_pow p.2 he0, ite_eq_right he1]
      simp
    rw [tsum_eq_sum hzero, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hF1]
    dsimp only [F]
    rw [ite_eq_right p.2.ne_zero]
  have hhep : HasProd (fun p : Nat.Primes ↦
      1 + (μ (p : ℕ) : ℝ) ^ 2 / (realJordanTotient ((s : ℝ) + a) p *
        realJordanTotient ((s : ℝ) + b) p) *
        (Int.cohenRamanujanSum s p ((m ^ s : ℕ) : ℤ) : ℝ))
      (∑' r : ℕ, F r) :=
    hep.congr_fun fun p ↦ (hp_tsum p).symm
  have hza_inv := (hasProd_riemannZeta_eulerProduct hsa).inv₀ hz_a_pos.ne'
  have hzb_inv := (hasProd_riemannZeta_eulerProduct hsb).inv₀ hz_b_pos.ne'
  have hprod_mul := ((hza_inv.mul hzb_inv).mul hhep).congr_fun fun p ↦ by
    simp only [inv_inv]
    exact (euler_factor_powJordan_pair hs ha hb m p).symm
  have hterm_C : ∀ r : ℕ,
      fHat r * gHat r * Complex.cohenRamanujanSum s r ((m ^ s * k : ℕ) : ℤ) =
        (((C⁻¹ * F r : ℝ) : ℂ)) := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [fHat, gHat, F]
    · have hcr_pf : Complex.cohenRamanujanSum s r ((m ^ s * k : ℕ) : ℤ) =
          Complex.cohenRamanujanSum s r ((m ^ s : ℕ) : ℤ) :=
        Complex.cohenRamanujanSum_mul_isPowerFree hs hk hm
      have hcr_int : Complex.cohenRamanujanSum s r ((m ^ s : ℕ) : ℤ) =
          ((Int.cohenRamanujanSum s r ((m ^ s : ℕ) : ℤ) : ℝ) : ℂ) := by
        rw [Complex.cohenRamanujanSum_eq_int, ← Complex.ofReal_intCast]
      have hza_c : riemannZeta (((s : ℝ) + a : ℝ) : ℂ) =
          ((riemannZeta (((s : ℝ) + a : ℝ) : ℂ)).re : ℂ) :=
        (ofReal_riemannZeta_re_of_one_lt hsa).symm
      have hzb_c : riemannZeta (((s : ℝ) + b : ℝ) : ℂ) =
          ((riemannZeta (((s : ℝ) + b : ℝ) : ℂ)).re : ℂ) :=
        (ofReal_riemannZeta_re_of_one_lt hsb).symm
      dsimp only [fHat, gHat, F]
      rw [ite_eq_right hr0, ite_eq_right hr0, ite_eq_right hr0, hcr_pf, hcr_int, hza_c, hzb_c]
      dsimp only [C]
      push_cast
      ring
  have hF_hasSum : HasSum F (∑' r : ℕ, F r) := hF_sum_norm.of_norm.hasSum
  have hC_hasSum : HasSum (fun r : ℕ ↦ fHat r * gHat r *
      Complex.cohenRamanujanSum s r ((m ^ s * k : ℕ) : ℤ)) ((C⁻¹ * ∑' r : ℕ, F r : ℝ) : ℂ) := by
    have hR : HasSum (fun r : ℕ ↦ C⁻¹ * F r) (C⁻¹ * ∑' r : ℕ, F r) := hF_hasSum.mul_left C⁻¹
    have hC' : HasSum (fun r : ℕ ↦ ((C⁻¹ * F r : ℝ) : ℂ)) ((C⁻¹ * ∑' r : ℕ, F r : ℝ) : ℂ) :=
      Complex.hasSum_ofReal.mpr hR
    exact hC'.congr_fun fun r ↦ hterm_C r
  have htsum_eq : ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r ((m ^ s * k : ℕ) : ℤ) =
      ((C⁻¹ * ∑' r : ℕ, F r : ℝ) : ℂ) :=
    hC_hasSum.tsum_eq
  have hre_eq : (∑' r : ℕ, fHat r * gHat r *
      Complex.cohenRamanujanSum s r ((m ^ s * k : ℕ) : ℤ)).re =
      (riemannZeta (((s : ℝ) + a : ℝ) : ℂ)).re⁻¹ *
        (riemannZeta (((s : ℝ) + b : ℝ) : ℂ)).re⁻¹ * ∑' r : ℕ, F r := by
    rw [htsum_eq, Complex.ofReal_re]
    dsimp [C]
    rw [mul_inv]
  have hprod_res : HasProd (fun p : Nat.Primes ↦ powJordanEulerFactor s a b m p)
      ((∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r ((m ^ s * k : ℕ) : ℤ)).re) :=
    hre_eq ▸ hprod_mul
  refine ⟨hprod_res, ?_⟩
  have hreal_eq : C⁻¹ * ∑' r : ℕ, F r =
      ∏' p : Nat.Primes, powJordanEulerFactor s a b m p := by
    have htprod : ∏' p : Nat.Primes, powJordanEulerFactor s a b m p =
        (∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r ((m ^ s * k : ℕ) : ℤ)).re :=
      hprod_res.tprod_eq
    rw [htprod, hre_eq]
    dsimp only [C]
    rw [mul_inv]
  dsimp only [powJordanEulerFactor] at hreal_eq
  rw [htsum_eq, hreal_eq]

/-- Strict positivity of the limiting Euler product in Corollary 3.2 for `1 ≤ s` and `0 < a, b`.
-/
theorem powJordanFactor_eulerProduct_pos {s : ℕ} (hs : 1 ≤ s) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (m : ℕ) :
    0 < ∏' p : Nat.Primes,
      ((1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
        (if (p : ℕ) ∣ m then (p : ℝ) ^ (s : ℝ) - 1 else -1) /
          (p : ℝ) ^ (a + b + 2 * (s : ℝ))) := by
  have hpos : ∀ p : Nat.Primes, 0 < powJordanEulerFactor s a b m p :=
    powJordanEulerFactor_pos hs ha hb m
  have hne : ∀ p : Nat.Primes, 1 + (powJordanEulerFactor s a b m p - 1) ≠ 0 := fun p ↦ by
    rw [add_sub_cancel]
    exact (hpos p).ne'
  have hsum := summable_powJordanEulerFactor_sub_one hs ha hb m
  have hne0 : ∏' p : Nat.Primes, powJordanEulerFactor s a b m p ≠ 0 := by
    simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hne hsum
  have hmult : Multipliable (fun p : Nat.Primes ↦ powJordanEulerFactor s a b m p) := by
    simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable (hsum.of_norm)
  have hnonneg : 0 ≤ ∏' p : Nat.Primes, powJordanEulerFactor s a b m p :=
    ge_of_tendsto hmult.hasProd (Filter.Eventually.of_forall fun S ↦
      Finset.prod_nonneg fun p _ ↦ (hpos p).le)
  exact lt_of_le_of_ne hnonneg hne0.symm

/-- Splits the Euler product in Corollary 3.2 into the finite product over primes dividing `m`
and the infinite product over primes not dividing `m`. -/
theorem powJordanFactor_eulerProduct_split {s : ℕ} (hs : 1 ≤ s) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {m : ℕ} (hm : 1 ≤ m) :
    ∏' p : Nat.Primes,
        ((1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
          (if (p : ℕ) ∣ m then (p : ℝ) ^ (s : ℝ) - 1 else -1) /
            (p : ℝ) ^ (a + b + 2 * (s : ℝ))) =
      (∏ p ∈ m.primeFactors,
        ((1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
          ((p : ℝ) ^ (s : ℝ) - 1) / (p : ℝ) ^ (a + b + 2 * (s : ℝ)))) *
      ∏' p : Nat.Primes,
        (if (p : ℕ) ∣ m then (1 : ℝ) else
          (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) -
            1 / (p : ℝ) ^ (a + b + 2 * (s : ℝ))) := by
  have hm0 : m ≠ 0 := by omega
  let f : Nat.Primes → ℝ := fun p ↦ powJordanEulerFactor s a b m p
  let g : Nat.Primes → ℝ := fun p ↦ if (p : ℕ) ∣ m then 1 else f p
  let h : Nat.Primes → ℝ := fun p ↦ if (p : ℕ) ∣ m then f p else 1
  let Sm : Finset Nat.Primes :=
    m.primeFactors.preimage (Subtype.val : Nat.Primes → ℕ) Subtype.coe_injective.injOn
  have hmem_Sm : ∀ p : Nat.Primes, p ∈ Sm ↔ (p : ℕ) ∣ m := fun p ↦
    ⟨fun hp ↦ (Nat.mem_primeFactors.mp (Finset.mem_preimage.mp hp)).2.1,
     fun hd ↦ Finset.mem_preimage.mpr (Nat.mem_primeFactors.mpr ⟨p.2, hd, hm0⟩)⟩
  have hf_mult : Multipliable f := by
    simpa only [f, add_sub_cancel] using Real.multipliable_one_add_of_summable
      (summable_powJordanEulerFactor_sub_one hs ha hb m).of_norm
  have hg_mult : Multipliable g := by
    refine hf_mult.congr_cofinite₀ (fun p ↦ (powJordanEulerFactor_pos hs ha hb m p).ne') ?_
    filter_upwards [Finset.eventually_cofinite_notMem Sm] with p hp
    dsimp [g, f]
    rw [ite_eq_right (mt (hmem_Sm p).mpr hp)]
  have hh_supp : ∀ p : Nat.Primes, p ∉ Sm → h p = 1 := fun p hp ↦ by
    dsimp [h]
    rw [ite_eq_right (mt (hmem_Sm p).mpr hp)]
  have hh_prod : HasProd h (∏ p ∈ Sm, f p) := by
    have heq : ∏ p ∈ Sm, h p = ∏ p ∈ Sm, f p :=
      Finset.prod_congr rfl fun p hp ↦ by dsimp [h]; rw [ite_eq_left ((hmem_Sm p).mp hp)]
    rw [← heq]
    exact hasProd_prod_of_ne_finset_one hh_supp
  have hfg : ∀ p : Nat.Primes, f p = h p * g p := fun p ↦ by
    dsimp [h, g]
    split_ifs <;> ring
  have hmul : HasProd f ((∏ p ∈ Sm, f p) * ∏' p : Nat.Primes, g p) :=
    (hh_prod.mul hg_mult.hasProd).congr_fun hfg
  have hfin : ∏ p ∈ Sm, f p = ∏ p ∈ m.primeFactors,
      ((1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
        ((p : ℝ) ^ (s : ℝ) - 1) / (p : ℝ) ^ (a + b + 2 * (s : ℝ))) := by
    refine Finset.prod_bij (fun p _ ↦ (p : ℕ)) (fun _ hp ↦ Finset.mem_preimage.mp hp)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · exact ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, Finset.mem_preimage.mpr hp, rfl⟩
    · dsimp [f, powJordanEulerFactor]
      rw [ite_eq_left ((hmem_Sm p).mp hp)]
  have hg_eq : ∏' p : Nat.Primes, g p = ∏' p : Nat.Primes,
      (if (p : ℕ) ∣ m then (1 : ℝ) else
        (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) -
          1 / (p : ℝ) ^ (a + b + 2 * (s : ℝ))) := by
    refine tprod_congr fun p ↦ ?_
    dsimp [g, f, powJordanEulerFactor]
    split_ifs with hdvd
    · rfl
    · ring
  exact hmul.tprod_eq.trans (by rw [hfin, hg_eq])

/-- **Repaired Corollary 3.2 (mean-value form)**: for `1 ≤ s`, `a, b > 1 + s / 2`, `1 ≤ m`, and
`s`-power-free `k` (`h = m^s * k`), the arithmetic mean value of
`powJordanFactor s a n * powJordanFactor s b (n + m^s * k)` equals the split prime Euler product.
-/
theorem arithMeanValue_powJordanFactor_mul_shift {s : ℕ} (hs : 1 ≤ s) {a b : ℝ}
    (ha : 1 + (s : ℝ) / 2 < a) (hb : 1 + (s : ℝ) / 2 < b) {m k : ℕ} (hm : 1 ≤ m)
    (hk : Nat.IsPowerFree s k) :
    ArithMeanValue
      (fun n ↦ ((powJordanFactor s a n * powJordanFactor s b (n + m ^ s * k) : ℝ) : ℂ))
      (((∏ p ∈ m.primeFactors,
          ((1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
            ((p : ℝ) ^ (s : ℝ) - 1) / (p : ℝ) ^ (a + b + 2 * (s : ℝ)))) *
        ∏' p : Nat.Primes,
          (if (p : ℕ) ∣ m then (1 : ℝ) else
            (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) -
              1 / (p : ℝ) ^ (a + b + 2 * (s : ℝ))) : ℝ) : ℂ) := by
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hf := hasAbsConvCohenRamanujanExpansion_powJordanFactor hs ha0
  have hg := hasAbsConvCohenRamanujanExpansion_powJordanFactor hs hb0
  have hcond := summable_shifted_cond_powJordanFactor hs ha hb
  have hmean := arithMeanValue_mul_shift_of_cohenRamanujanExpansion hs (m ^ s * k) hf hg hcond
  have hlim := (hasProd_powJordanFactor_eulerProduct hs ha0 hb0 hm hk).2
  dsimp only at hlim
  rw [powJordanFactor_eulerProduct_split hs ha0 hb0 hm] at hlim
  have hcast :
      (fun n ↦ ((powJordanFactor s a n : ℝ) : ℂ) *
        ((powJordanFactor s b (n + m ^ s * k) : ℝ) : ℂ)) =
      fun n ↦ ((powJordanFactor s a n * powJordanFactor s b (n + m ^ s * k) : ℝ) : ℂ) := by
    ext n
    rw [Complex.ofReal_mul]
  rw [hcast] at hmean
  exact hlim ▸ hmean

/-- **Repaired Corollary 3.2 (asymptotic equivalence, complex form)**: for `1 ≤ s`,
`a, b > 1 + s / 2`, `1 ≤ m`, and `s`-power-free `k`,
`∑_{n=1}^N powJordanFactor s a n * powJordanFactor s b (n + m^s * k)` is asymptotic to
`N` times the split prime Euler product. -/
theorem isEquivalent_sum_Icc_powJordanFactor_mul_shift {s : ℕ} (hs : 1 ≤ s) {a b : ℝ}
    (ha : 1 + (s : ℝ) / 2 < a) (hb : 1 + (s : ℝ) / 2 < b) {m k : ℕ} (hm : 1 ≤ m)
    (hk : Nat.IsPowerFree s k) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        ((powJordanFactor s a n * powJordanFactor s b (n + m ^ s * k) : ℝ) : ℂ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℂ) *
        (((∏ p ∈ m.primeFactors,
            ((1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
              ((p : ℝ) ^ (s : ℝ) - 1) / (p : ℝ) ^ (a + b + 2 * (s : ℝ)))) *
          ∏' p : Nat.Primes,
            (if (p : ℕ) ∣ m then (1 : ℝ) else
              (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) -
                1 / (p : ℝ) ^ (a + b + 2 * (s : ℝ))) : ℝ) : ℂ)) := by
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hpos := powJordanFactor_eulerProduct_pos hs ha0 hb0 m
  rw [powJordanFactor_eulerProduct_split hs ha0 hb0 hm] at hpos
  exact isEquivalent_of_arithMeanValue
    (arithMeanValue_powJordanFactor_mul_shift hs ha hb hm hk)
    (Complex.ofReal_ne_zero.mpr hpos.ne')

/-- **Repaired Corollary 3.2 (real asymptotic equivalence)**: for `1 ≤ s`, `a, b > 1 + s / 2`,
`1 ≤ m`, and `s`-power-free `k`,
`∑_{n=1}^N powJordanFactor s a n * powJordanFactor s b (n + m^s * k)` is asymptotic to
`N` times the split prime Euler product over `ℝ`. -/
theorem isEquivalent_sum_Icc_powJordanFactor_mul_shift_real {s : ℕ} (hs : 1 ≤ s) {a b : ℝ}
    (ha : 1 + (s : ℝ) / 2 < a) (hb : 1 + (s : ℝ) / 2 < b) {m k : ℕ} (hm : 1 ≤ m)
    (hk : Nat.IsPowerFree s k) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        powJordanFactor s a n * powJordanFactor s b (n + m ^ s * k)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) *
        ((∏ p ∈ m.primeFactors,
            ((1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) +
              ((p : ℝ) ^ (s : ℝ) - 1) / (p : ℝ) ^ (a + b + 2 * (s : ℝ)))) *
          ∏' p : Nat.Primes,
            (if (p : ℕ) ∣ m then (1 : ℝ) else
              (1 - (p : ℝ) ^ (-((s : ℝ) + a))) * (1 - (p : ℝ) ^ (-((s : ℝ) + b))) -
                1 / (p : ℝ) ^ (a + b + 2 * (s : ℝ))))) := by
  refine isEquivalent_real_of_ofReal ?_
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using
    isEquivalent_sum_Icc_powJordanFactor_mul_shift hs ha hb hm hk

/-- Classical `s = 1` specialization of Corollary 3.2 for real-exponent Jordan totients:
for `a, b > 1 + 1 / 2` and `1 ≤ h`,
`∑_{n=1}^N (J_a(n) / n^a) * (J_b(n + h) / (n + h)^b)` is asymptotic to `N` times the split
Euler product. -/
theorem isEquivalent_sum_Icc_realJordanTotient_mul_shift_one {a b : ℝ}
    (ha : 1 + (1 : ℝ) / 2 < a) (hb : 1 + (1 : ℝ) / 2 < b) {h : ℕ} (hh : 1 ≤ h) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (realJordanTotient a n / (n : ℝ) ^ a) *
          (realJordanTotient b (n + h) / ((n + h : ℕ) : ℝ) ^ b)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) *
        ((∏ p ∈ h.primeFactors,
            ((1 - (p : ℝ) ^ (-(1 + a))) * (1 - (p : ℝ) ^ (-(1 + b))) +
              ((p : ℝ) - 1) / (p : ℝ) ^ (a + b + 2))) *
          ∏' p : Nat.Primes,
            (if (p : ℕ) ∣ h then (1 : ℝ) else
              (1 - (p : ℝ) ^ (-(1 + a))) * (1 - (p : ℝ) ^ (-(1 + b))) -
                1 / (p : ℝ) ^ (a + b + 2)))) := by
  have ha1 : 1 + ((1 : ℕ) : ℝ) / 2 < a := by simpa using ha
  have hb1 : 1 + ((1 : ℕ) : ℝ) / 2 < b := by simpa using hb
  have hmain := isEquivalent_sum_Icc_powJordanFactor_mul_shift_real (s := 1) le_rfl ha1 hb1 hh
    (Nat.isPowerFree_one_right le_rfl)
  have hlhs : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      powJordanFactor 1 a n * powJordanFactor 1 b (n + h ^ 1 * 1)) =
      fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (realJordanTotient a n / (n : ℝ) ^ a) *
          (realJordanTotient b (n + h) / ((n + h : ℕ) : ℝ) ^ b) := by
    ext N
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [pow_one, mul_one, powJordanFactor_one_left, powJordanFactor_one_left]
  have hrhs : (fun N : ℕ ↦ (N : ℝ) *
      ((∏ p ∈ h.primeFactors,
          ((1 - (p : ℝ) ^ (-(((1 : ℕ) : ℝ) + a))) * (1 - (p : ℝ) ^ (-(((1 : ℕ) : ℝ) + b))) +
            ((p : ℝ) ^ ((1 : ℕ) : ℝ) - 1) / (p : ℝ) ^ (a + b + 2 * ((1 : ℕ) : ℝ)))) *
        ∏' p : Nat.Primes,
          (if (p : ℕ) ∣ h then (1 : ℝ) else
            (1 - (p : ℝ) ^ (-(((1 : ℕ) : ℝ) + a))) * (1 - (p : ℝ) ^ (-(((1 : ℕ) : ℝ) + b))) -
              1 / (p : ℝ) ^ (a + b + 2 * ((1 : ℕ) : ℝ))))) =
      fun N : ℕ ↦ (N : ℝ) *
        ((∏ p ∈ h.primeFactors,
            ((1 - (p : ℝ) ^ (-(1 + a))) * (1 - (p : ℝ) ^ (-(1 + b))) +
              ((p : ℝ) - 1) / (p : ℝ) ^ (a + b + 2))) *
          ∏' p : Nat.Primes,
            (if (p : ℕ) ∣ h then (1 : ℝ) else
              (1 - (p : ℝ) ^ (-(1 + a))) * (1 - (p : ℝ) ^ (-(1 + b))) -
                1 / (p : ℝ) ^ (a + b + 2))) := by
    simp only [Nat.cast_one, Real.rpow_one, mul_one]
  rwa [hlhs, hrhs] at hmain

/-- Classical `s = 1` specialization of Corollary 3.2 for natural-number exponents `a, b ≥ 2`. -/
theorem isEquivalent_sum_Icc_jordanTotient_mul_shift_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {h : ℕ} (hh : 1 ≤ h) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.jordanTotient a n : ℝ) / (n ^ a : ℝ)) *
          ((ArithmeticFunction.jordanTotient b (n + h) : ℝ) / ((n + h : ℕ) ^ b : ℝ))) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) *
        ((∏ p ∈ h.primeFactors,
            ((1 - (p : ℝ) ^ (-((1 + a : ℕ) : ℝ))) * (1 - (p : ℝ) ^ (-((1 + b : ℕ) : ℝ))) +
              ((p : ℝ) - 1) / ((p ^ (a + b + 2) : ℕ) : ℝ))) *
          ∏' p : Nat.Primes,
            (if (p : ℕ) ∣ h then (1 : ℝ) else
              (1 - (p : ℝ) ^ (-((1 + a : ℕ) : ℝ))) * (1 - (p : ℝ) ^ (-((1 + b : ℕ) : ℝ))) -
                1 / ((p ^ (a + b + 2) : ℕ) : ℝ)))) := by
  have haR : 1 + (1 : ℝ) / 2 < (a : ℝ) := by
    have ha2 : (2 : ℝ) ≤ a := Nat.cast_le.mpr ha
    linarith
  have hbR : 1 + (1 : ℝ) / 2 < (b : ℝ) := by
    have hb2 : (2 : ℝ) ≤ b := Nat.cast_le.mpr hb
    linarith
  have hmain := isEquivalent_sum_Icc_realJordanTotient_mul_shift_one haR hbR hh
  have hlhs : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      (realJordanTotient (a : ℝ) n / (n : ℝ) ^ (a : ℝ)) *
        (realJordanTotient (b : ℝ) (n + h) / ((n + h : ℕ) : ℝ) ^ (b : ℝ))) =
      fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.jordanTotient a n : ℝ) / (n ^ a : ℝ)) *
          ((ArithmeticFunction.jordanTotient b (n + h) : ℝ) / ((n + h : ℕ) ^ b : ℝ)) := by
    ext N
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [realJordanTotient_natCast, realJordanTotient_natCast,
      Real.rpow_natCast, Real.rpow_natCast]
  rw [hlhs] at hmain
  have hcast_a : (1 + (a : ℝ)) = ((1 + a : ℕ) : ℝ) := by push_cast; rfl
  have hcast_b : (1 + (b : ℝ)) = ((1 + b : ℕ) : ℝ) := by push_cast; rfl
  have hcast_ab : ∀ p : ℕ, (p : ℝ) ^ ((a : ℝ) + (b : ℝ) + 2) = ((p ^ (a + b + 2) : ℕ) : ℝ) :=
    fun p ↦ by
      rw [show (a : ℝ) + (b : ℝ) + 2 = ((a + b + 2 : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast, Nat.cast_pow]
  simpa only [hcast_a, hcast_b, hcast_ab] using hmain

end CorollaryJordanFactor

end Papers.arxiv_2303_09363
