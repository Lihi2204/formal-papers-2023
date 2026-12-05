module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Garra, Francesco Maltese, "A note
   on nonlinear diffusive equations on Poincar\'e half plane", arXiv:2309.13400,
   https://arxiv.org/abs/2309.13400. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2309_13400.RadialHyperbolic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2309_13400.FirstCase
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Laguerre Time-Operator, Bessel–Clifford $C_0$, Sign Disproof, and Sharp Repair

Formalizes the Laguerre-derivative specialization (Subsection 2.1, Eq. (2.8), `main.tex:192-206`)
of Garra and Maltese (`arXiv:2309.13400`, Subsection 2.1):

1. **Laguerre operator and Bessel–Clifford function**: defines `laguerreDeriv`
   ($D_L f(t) = \frac{\mathrm{d}}{\mathrm{d}t}(t f'(t))$) and `besselCliffordZero`
   ($C_0(t) = \sum_{k=0}^\infty t^k / (k!)^2 = {}_0F_1(; 1; t)$), proves power-series and
   positivity properties, and bridges $C_0$ to `Real.besselI` ($C_0(t) = I_0(2\sqrt{t})$ for
   $t \ge 0$) and `Real.besselJ` ($C_0(-t) = J_0(2\sqrt{t})$ for $t \ge 0$).
2. **Laguerre eigenfunction identity and sign disproof**: proves
   $D_L C_0(t) = +C_0(t)$ (`laguerreDeriv_besselCliffordZero`) and disproves the literal sign in
   Eq. (2.8) (`eq_c0_literal_disproof`, `eq_c0_literal_counterexample`), together with
   joint non-vacuity of the standing hypotheses (`eq_c0_hypotheses_nonvacuous`).
3. **Sharp repairs**: proves that replacing $C_0(t)$ by $C_0(-t)$ solves
   $D_L u = \Delta_H u^n - u$ for real $n > 1$ on $t \in [0, 1]$
   (`laguerre_besselClifford_neg_solution`) and for natural $n > 1$ on all $t \in \mathbb{R}$
   (`laguerre_besselClifford_neg_solution_nat`), and that the unflipped $C_0(t)$ solves
   $D_L u = \Delta_H u^n + u$ for all $t \ge 0$ (`laguerre_besselClifford_plus_sign_solution`).

## Source correspondence

- `main.tex` (`arXiv:2309.13400`, Subsection 2.1):
  - Eqs. (2.8)–(2.10) (`main.tex:192-206`): `laguerreDeriv`, `besselCliffordZero`,
    `eq_c0_literal_disproof`, `eq_c0_literal_counterexample`, `eq_c0_hypotheses_nonvacuous`,
    `laguerre_besselClifford_neg_solution`, `laguerre_besselClifford_neg_solution_nat`,
    `laguerre_besselClifford_plus_sign_solution`.

## Mathematical Note

In `main.tex:195-205` (Eq. (2.8)), the paper writes $u(\eta, t) = C_0(t)\sqrt[n]{\cdots}$
with $C_0(t) = \sum_{k=0}^\infty t^k / (k!)^2$ as a solution of
$\partial_t(t\,\partial_t u) = \Delta_H(u^n) - u$; because
$\frac{\mathrm{d}}{\mathrm{d}t}(t\,\frac{\mathrm{d}}{\mathrm{d}t} C_0(t)) = +C_0(t)$, the
literal sign is disproved in `eq_c0_literal_disproof` and repaired with $C_0(-t)$ in
`laguerre_besselClifford_neg_solution` (and with $+u$ in
`laguerre_besselClifford_plus_sign_solution`).
-/

public section

open Filter Set
open scoped Real

namespace Papers.arxiv_2309_13400

/-! ### Laguerre Derivative and Bessel–Clifford $C_0$ Function -/

/-- Laguerre differential operator
$D_L f(t) = \frac{\mathrm{d}}{\mathrm{d}t}\bigl(t f'(t)\bigr)$. -/
noncomputable def laguerreDeriv (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ s * deriv f s) t

/-- Definitional unfolding of `laguerreDeriv`. -/
lemma laguerreDeriv_def (f : ℝ → ℝ) (t : ℝ) :
    laguerreDeriv f t = deriv (fun s ↦ s * deriv f s) t := by rfl

/-- `laguerreDeriv` commutes with real scalar multiplication unconditionally. -/
@[simp]
theorem laguerreDeriv_const_mul (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    laguerreDeriv (fun s ↦ a * f s) t = a * laguerreDeriv f t := by
  rw [laguerreDeriv_def, laguerreDeriv_def]
  have hfun : (fun s ↦ s * deriv (fun r ↦ a * f r) s) = fun s ↦ a * (s * deriv f s) := by
    ext s
    rw [deriv_const_mul_field (𝕜 := ℝ) a]
    ring
  rw [hfun, deriv_const_mul_field (𝕜 := ℝ) a]

/-- Zero-order Bessel–Clifford (Tricomi) function
$$C_0(t) = \sum_{k=0}^\infty \frac{t^k}{(k!)^2} = {}_0F_1(; 1; t).$$ -/
noncomputable def besselCliffordZero (t : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {(1 : ℂ)} t).re

/-- Definitional unfolding of `besselCliffordZero`. -/
lemma besselCliffordZero_def (t : ℝ) :
    besselCliffordZero t = (Complex.regularizedHGFun 0 {(1 : ℂ)} t).re := by rfl

/-- Power-series identity $C_0(t) = \sum_{k=0}^\infty \frac{t^k}{(k!)^2}$
matching `main.tex:204`. -/
theorem hasSum_besselCliffordZero (t : ℝ) :
    HasSum (fun k : ℕ ↦ t ^ k / ((k.factorial : ℝ) ^ 2)) (besselCliffordZero t) := by
  rw [besselCliffordZero_def]
  have h := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 1 t
  refine h.congr_fun fun k ↦ ?_
  have hgam : Real.Gamma (1 + (k : ℝ)) = (k.factorial : ℝ) := by
    rw [add_comm, Real.Gamma_nat_eq_factorial]
  rw [hgam, sq]

/-- Series equality for `besselCliffordZero`. -/
theorem besselCliffordZero_eq_tsum (t : ℝ) :
    besselCliffordZero t = ∑' k : ℕ, t ^ k / ((k.factorial : ℝ) ^ 2) :=
  (hasSum_besselCliffordZero t).tsum_eq.symm

/-- Value at zero: $C_0(0) = 1$. -/
@[simp]
theorem besselCliffordZero_zero : besselCliffordZero 0 = 1 := by
  rw [besselCliffordZero_def, Complex.ofReal_zero]
  simp

/-- Bridge to TauCeti's modified Bessel function: $C_0(t) = I_0(2\sqrt{t})$ for $t \ge 0$. -/
theorem besselCliffordZero_eq_besselI {t : ℝ} (ht : 0 ≤ t) :
    besselCliffordZero t = Real.besselI 0 (2 * Real.sqrt t) := by
  have hb := Real.hasSum_besselI_natCast 0 (2 * Real.sqrt t)
  rw [Nat.cast_zero] at hb
  refine (hasSum_besselCliffordZero t).unique ?_
  refine hb.congr_fun fun k ↦ ?_
  have hdiv : (2 * Real.sqrt t / 2) ^ (2 * k + 0) = t ^ k := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, add_zero, pow_mul, Real.sq_sqrt ht]
  rw [hdiv, add_zero, sq]

/-- Bridge to Bessel function of the first kind: $C_0(-t) = J_0(2\sqrt{t})$ for $t \ge 0$. -/
theorem besselCliffordZero_neg_eq_besselJ {t : ℝ} (ht : 0 ≤ t) :
    besselCliffordZero (-t) = Real.besselJ 0 (2 * Real.sqrt t) := by
  have hre : Real.besselJ 0 (2 * Real.sqrt t) =
      (Complex.besselJ 0 ((2 * Real.sqrt t : ℝ) : ℂ)).re :=
    Real.besselJ_eq_re 0 (2 * Real.sqrt t)
  have hsum : HasSum (fun k : ℕ ↦ (-t) ^ k / ((k.factorial : ℝ) ^ 2))
      (Real.besselJ 0 (2 * Real.sqrt t)) := by
    have hcsum := Complex.hasSum_besselJ_natCast 0 ((2 * Real.sqrt t : ℝ) : ℂ)
    have hre_sum := Complex.reCLM.hasSum hcsum
    rw [Nat.cast_zero] at hre_sum
    change HasSum _ (Complex.besselJ 0 ((2 * Real.sqrt t : ℝ) : ℂ)).re at hre_sum
    rw [← hre] at hre_sum
    refine hre_sum.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    have hdiv : (((2 * Real.sqrt t : ℝ) : ℂ) / 2) ^ (2 * k + 0) = ((t ^ k : ℝ) : ℂ) := by
      have h1 : (((2 * Real.sqrt t : ℝ) : ℂ) / 2) = (Real.sqrt t : ℂ) := by
        push_cast
        ring
      rw [h1, add_zero, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt ht, Complex.ofReal_pow]
    have hnum : (-1 : ℂ) ^ k * (((2 * Real.sqrt t : ℝ) : ℂ) / 2) ^ (2 * k + 0) /
        ((k.factorial : ℂ) * ((k + 0).factorial : ℂ)) =
        (((-t) ^ k / ((k.factorial : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [hdiv, add_zero]
      push_cast
      rw [neg_eq_neg_one_mul (t : ℂ), mul_pow, sq]
    rw [hnum, Complex.ofReal_re]
  exact (hasSum_besselCliffordZero (-t)).unique hsum

/-- Strict positivity $C_0(t) > 0$ for all $t \ge 0$. -/
theorem besselCliffordZero_pos_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 < besselCliffordZero t := by
  rw [besselCliffordZero_eq_besselI ht]
  exact Real.besselI_zero_left_pos (2 * Real.sqrt t)

private lemma besselCliffordZero_pair_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    0 ≤ (-t) ^ (2 * m) / (((2 * m).factorial : ℝ) ^ 2) +
      (-t) ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) ^ 2) := by
  have heven : (-t) ^ (2 * m) = t ^ (2 * m) := by
    rw [neg_eq_neg_one_mul t, mul_pow, pow_mul, neg_one_sq, one_pow, one_mul]
  have hodd : (-t) ^ (2 * m + 1) = -(t ^ (2 * m + 1)) := by
    rw [pow_succ, heven]
    ring
  rw [heven, hodd]
  have hfac : ((2 * m + 1).factorial : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hden1 : 0 < ((2 * m).factorial : ℝ) ^ 2 := by positivity
  have h1 : t ^ (2 * m + 1) ≤ t ^ (2 * m) := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg ht0 _) ht1
  have h2 : (((2 * m).factorial : ℝ) ^ 2) ≤ (((2 * m + 1).factorial : ℝ) ^ 2) := by
    rw [hfac, mul_pow]
    have hge1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
      nlinarith
    exact le_mul_of_one_le_left (sq_nonneg _) hge1
  rw [neg_div, ← sub_eq_add_neg, sub_nonneg]
  exact div_le_div₀ (pow_nonneg ht0 _) h1 hden1 h2

/-- Strict positivity $C_0(-t) > 0$ on $t \in [0, 1]$ (in fact $C_0(-t) \ge 2/9$). -/
theorem besselCliffordZero_neg_pos_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < besselCliffordZero (-t) := by
  have hs := hasSum_besselCliffordZero (-t)
  let g : ℕ → ℝ := fun n ↦ (-t) ^ (n + 4) / (((n + 4).factorial : ℝ) ^ 2)
  have hsub : Summable g := hs.summable.comp_injective (add_left_injective 4)
  have hsplit : besselCliffordZero (-t) =
      (∑ k ∈ Finset.range 4, (-t) ^ k / ((k.factorial : ℝ) ^ 2)) + ∑' n : ℕ, g n := by
    rw [besselCliffordZero_eq_tsum, ← hs.summable.sum_add_tsum_nat_add 4]
  have htail_nonneg : 0 ≤ ∑' n : ℕ, g n := by
    have hev : Summable fun m : ℕ ↦ g (2 * m) :=
      hsub.comp_injective (fun _ _ h ↦ by omega)
    have hodd : Summable fun m : ℕ ↦ g (2 * m + 1) :=
      hsub.comp_injective (fun _ _ h ↦ by omega)
    rw [← tsum_even_add_odd hev hodd, ← hev.tsum_add hodd]
    refine tsum_nonneg fun m ↦ ?_
    have hm := besselCliffordZero_pair_nonneg ht.1 ht.2 (m + 2)
    simpa [g, show 2 * (m + 2) = 2 * m + 4 by omega,
      show 2 * (m + 2) + 1 = 2 * m + 1 + 4 by omega] using hm
  have hhead : 0 < ∑ k ∈ Finset.range 4, (-t) ^ k / ((k.factorial : ℝ) ^ 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial]
    norm_num
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    nlinarith [sq_nonneg (t - 1)]
  linarith

/-! ### Laguerre Eigenfunction Identities, Sign Disproof, and Sharp Repairs -/

/-- **Laguerre eigenfunction identity**: $\frac{\mathrm{d}}{\mathrm{d}t}(t C_0'(t)) = +C_0(t)$
for all $t \in \mathbb{R}$. -/
theorem laguerreDeriv_besselCliffordZero (t : ℝ) :
    laguerreDeriv besselCliffordZero t = besselCliffordZero t := by
  have hbc : besselCliffordZero = fun s : ℝ ↦ (Complex.regularizedHGFun 0 {(1 : ℂ)} s).re :=
    funext besselCliffordZero_def
  have hd1 : deriv besselCliffordZero =
      fun s : ℝ ↦ (Complex.regularizedHGFun 0 {(2 : ℂ)} s).re := by
    ext s
    rw [hbc]
    have h := Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 1 s
    simpa [one_add_one_eq_two] using h.deriv
  have hd2 : HasDerivAt (fun s : ℝ ↦ (Complex.regularizedHGFun 0 {(2 : ℂ)} s).re)
      (Complex.regularizedHGFun 0 {(3 : ℂ)} t).re t := by
    have h := Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 2 t
    simpa [show (2 : ℂ) + 1 = 3 by norm_num] using h
  have hprod : HasDerivAt (fun s ↦ s * deriv besselCliffordZero s)
      ((Complex.regularizedHGFun 0 {(2 : ℂ)} t).re +
        t * (Complex.regularizedHGFun 0 {(3 : ℂ)} t).re) t := by
    rw [hd1]
    have h := (hasDerivAt_id t).fun_mul hd2
    simpa using h
  rw [laguerreDeriv_def, hprod.deriv, besselCliffordZero_def]
  have hcontig := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul 1 (t : ℂ)
  have hre := congrArg Complex.re hcontig
  have hadd2 : (1 : ℂ) + 1 = 2 := by norm_num
  have hadd3 : (1 : ℂ) + 2 = 3 := by norm_num
  rw [hadd2, hadd3, Complex.add_re, one_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  exact hre.symm

/-- **Flipped Laguerre eigenfunction identity**:
$\frac{\mathrm{d}}{\mathrm{d}t}(t \frac{\mathrm{d}}{\mathrm{d}t} C_0(-t)) = -C_0(-t)$
for all $t \in \mathbb{R}$. -/
theorem laguerreDeriv_besselCliffordZero_neg (t : ℝ) :
    laguerreDeriv (fun s ↦ besselCliffordZero (-s)) t = -besselCliffordZero (-t) := by
  have hbc : besselCliffordZero = fun s : ℝ ↦ (Complex.regularizedHGFun 0 {(1 : ℂ)} s).re :=
    funext besselCliffordZero_def
  have hd1 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ besselCliffordZero (-r))
      (-(Complex.regularizedHGFun 0 {(2 : ℂ)} (-s)).re) s := fun s ↦ by
    rw [hbc]
    have h := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 1 (-s)).comp s
      (hasDerivAt_neg s)
    simpa [Function.comp_def, one_add_one_eq_two] using h
  have hfun : (fun s : ℝ ↦ s * deriv (fun r ↦ besselCliffordZero (-r)) s) =
      fun s : ℝ ↦ (-s) * (Complex.regularizedHGFun 0 {(2 : ℂ)} (-s)).re := by
    ext s
    rw [(hd1 s).deriv]
    ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ (Complex.regularizedHGFun 0 {(2 : ℂ)} (-s)).re)
      (-(Complex.regularizedHGFun 0 {(3 : ℂ)} (-t)).re) t := by
    have h := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 2 (-t)).comp t
      (hasDerivAt_neg t)
    simpa [Function.comp_def, show (2 : ℂ) + 1 = 3 by norm_num] using h
  have hprod : HasDerivAt
      (fun s : ℝ ↦ (-s) * (Complex.regularizedHGFun 0 {(2 : ℂ)} (-s)).re)
      (-((Complex.regularizedHGFun 0 {(2 : ℂ)} (-t)).re +
        (-t) * (Complex.regularizedHGFun 0 {(3 : ℂ)} (-t)).re)) t := by
    have h := (hasDerivAt_neg t).fun_mul hd2
    refine h.congr_deriv ?_
    ring
  rw [laguerreDeriv_def, hfun, hprod.deriv, besselCliffordZero_def, Complex.ofReal_neg]
  have hcontig := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul 1 (-(t : ℂ))
  have hre := congrArg Complex.re hcontig
  have hadd2 : (1 : ℂ) + 1 = 2 := by norm_num
  have hadd3 : (1 : ℂ) + 2 = 3 := by norm_num
  rw [hadd2, hadd3, Complex.add_re, one_mul, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero] at hre
  rw [← hre]

/-- **Sign-discrepancy disproof for Eq. (2.8) (`main.tex:195-205`)**:
For every $n > 1$, $c_1, c_2 \in \mathbb{R}$, $\eta > 0$ with
$c_1 \ln(\tanh(\eta / 2)) + c_2 > 0$, and every $t \ge 0$, the literal function
$u(\eta, t) = C_0(t)\bigl(c_1 \ln(\tanh(\eta / 2)) + c_2\bigr)^{1 / n}$ fails
$\partial_t(t\,\partial_t u) = \Delta_H(u^n) - u$ because the left-hand side equals $+u$ while
the right-hand side equals $-u$ and $u > 0$. -/
theorem eq_c0_literal_disproof
    (n c₁ c₂ t : ℝ) (hn : 1 < n) (ht : 0 ≤ t)
    {η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      besselCliffordZero s * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n)
    laguerreDeriv (u η) t ≠ radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η - u η t := by
  intro u
  have hn0 : n ≠ 0 := by linarith
  have hc0_pos : 0 < besselCliffordZero t := besselCliffordZero_pos_of_nonneg ht
  have hu_pos : 0 < u η t := mul_pos hc0_pos (Real.rpow_pos_of_pos hpos _)
  have hu_eq : u η = fun s ↦
      ((c₁ * Real.log (Real.tanh (η / 2)) + c₂) ^ (1 / n)) * besselCliffordZero s := by
    ext s
    simp only [u, mul_comm]
  have hlhs : laguerreDeriv (u η) t = u η t := by
    rw [hu_eq, laguerreDeriv_const_mul, laguerreDeriv_besselCliffordZero]
  have hlap : radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η = 0 :=
    radialHyperbolicLaplacian_rpow_kernel_zero hc0_pos.le hn0 hη hpos
  rw [hlhs, hlap, zero_sub]
  linarith

/-- Concrete counterexample witness for the sign discrepancy in Eq. (2.8) (`main.tex:195-205`):
at $n = 2$, $c_1 = 0$, $c_2 = 1$, $\eta = 1$, $t = 0$, the literal PDE residual is $1 \neq -1$. -/
theorem eq_c0_literal_counterexample :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      besselCliffordZero s * ((0 : ℝ) * Real.log (Real.tanh (ξ / 2)) + 1) ^ (1 / (2 : ℝ))
    laguerreDeriv (u 1) 0 = 1 ∧
      radialHyperbolicLaplacian (fun ξ ↦ u ξ 0 ^ (2 : ℝ)) 1 - u 1 0 = -1 ∧
      laguerreDeriv (u 1) 0 ≠ radialHyperbolicLaplacian (fun ξ ↦ u ξ 0 ^ (2 : ℝ)) 1 - u 1 0 := by
  intro u
  have hval : u 1 0 = 1 := by simp [u]
  have hfun : u 1 = besselCliffordZero := by
    ext s
    simp [u]
  have hlhs : laguerreDeriv (u 1) 0 = 1 := by
    rw [hfun, laguerreDeriv_besselCliffordZero, besselCliffordZero_zero]
  have hev : (fun ξ ↦ u ξ 0 ^ (2 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext ξ
    simp [u]
  have hlap : radialHyperbolicLaplacian (fun ξ ↦ u ξ 0 ^ (2 : ℝ)) 1 = 0 := by
    rw [hev, radialHyperbolicLaplacian_const]
  rw [hlhs, hlap, hval, zero_sub]
  exact ⟨rfl, rfl, by norm_num⟩

/-- Non-vacuity of the standing hypotheses of Eq. (2.8): $n = 2$, $c_1 = 0$, $c_2 = 1$,
$\eta = 1$, $t = 0$ satisfy all hypotheses cleanly. -/
theorem eq_c0_hypotheses_nonvacuous :
    ∃ (n c₁ c₂ t η : ℝ), 1 < n ∧ 0 ≤ t ∧ 0 < η ∧
      0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂ :=
  ⟨2, 0, 1, 0, 1, by norm_num, le_rfl, zero_lt_one, by norm_num⟩

/-- **Sharp repair of Eq. (2.8) (`main.tex:195-205`, real $n > 1$, $t \in [0, 1]$)**:
Replacing $C_0(t)$ with $C_0(-t) = \sum_{k=0}^\infty \frac{(-t)^k}{(k!)^2} = J_0(2\sqrt{t})$
gives an exact positive solution on $t \in [0, 1]$ (more generally whenever $C_0(-t) \ge 0$). -/
theorem laguerre_besselClifford_neg_solution
    (n c₁ c₂ t : ℝ) (hn : 1 < n) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      besselCliffordZero (-s) * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n)
    laguerreDeriv (u η) t = radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η - u η t :=
  theorem_one_separable_solution laguerreDeriv (fun s ↦ besselCliffordZero (-s)) n c₁ c₂ t hn
    (besselCliffordZero_neg_pos_of_mem_Icc ht).le
    (fun a ↦ laguerreDeriv_const_mul a _ t)
    (laguerreDeriv_besselCliffordZero_neg t) hη hpos

/-- **Sharp repair of Eq. (2.8) (natural-number exponent $n > 1$, all $t \in \mathbb{R}$)**:
With natural exponent $n > 1$,
$u(\eta, t) = C_0(-t)\bigl(c_1 \ln(\tanh(\eta / 2)) + c_2\bigr)^{1/n}$
solves $\partial_t(t\,\partial_t u) = \Delta_H(u^n) - u$ for all $t \in \mathbb{R}$. -/
theorem laguerre_besselClifford_neg_solution_nat
    (n : ℕ) (c₁ c₂ t : ℝ) (hn : 1 < n)
    {η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      besselCliffordZero (-s) * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / (n : ℝ))
    laguerreDeriv (u η) t = radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η - u η t :=
  theorem_one_separable_solution_nat laguerreDeriv (fun s ↦ besselCliffordZero (-s)) n c₁ c₂ t
    hn (fun a ↦ laguerreDeriv_const_mul a _ t)
    (laguerreDeriv_besselCliffordZero_neg t) hη hpos

/-- **Alternative sign repair for Eq. (2.8)**: the unflipped $C_0(t)$ solves the $+u$
Laguerre equation $\partial_t(t\,\partial_t u) = \Delta_H(u^n) + u$ for all $t \ge 0$ and
$n > 1$. -/
theorem laguerre_besselClifford_plus_sign_solution
    (n c₁ c₂ t : ℝ) (hn : 1 < n) (ht : 0 ≤ t)
    {η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      besselCliffordZero s * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n)
    laguerreDeriv (u η) t = radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η + u η t := by
  intro u
  have hn0 : n ≠ 0 := by linarith
  have hc0_pos : 0 < besselCliffordZero t := besselCliffordZero_pos_of_nonneg ht
  have hu_eq : u η = fun s ↦
      ((c₁ * Real.log (Real.tanh (η / 2)) + c₂) ^ (1 / n)) * besselCliffordZero s := by
    ext s
    simp only [u, mul_comm]
  have hlhs : laguerreDeriv (u η) t = u η t := by
    rw [hu_eq, laguerreDeriv_const_mul, laguerreDeriv_besselCliffordZero]
  have hlap : radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η = 0 :=
    radialHyperbolicLaplacian_rpow_kernel_zero hc0_pos.le hn0 hη hpos
  rw [hlhs, hlap, zero_add]

end Papers.arxiv_2309_13400
