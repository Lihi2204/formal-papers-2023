module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Ahbli, "New results on the
   associated Meixner, Charlier, Laguerre, and Krawtchouk polynomials", arXiv:2306.05371 (v1),
   https://arxiv.org/abs/2306.05371. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05371.AssocMeixnerConv
public import Papers.arxiv_2306_05371.AssociatedKrawtchoukGenFun

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# First and Second Generating Functions of Associated Meixner Polynomials

This module formalizes under standard Lean axioms the two generating functions for the associated
Meixner polynomials $\mathscr{M}_n(x; \beta, c, \gamma)$ from Section 2 (with Section 7 proofs) of
Khalid Ahbli, *New results on the associated Meixner, Charlier, Laguerre, and Krawtchouk
polynomials* (`arXiv:2306.05371v1`), together with concrete real counterexamples documenting the
convergence-domain, Euler-integral $\gamma > 0$, and normalization refinements for `(1.3)` and
Theorem 2.1.

## Main declarations

* `Papers.«arxiv-2306.05371».hasSum_assocMeixnerPoly_genFun_appellF1`,
  `Papers.«arxiv-2306.05371».tsum_assocMeixnerPoly_genFun_appellF1`: first generating function in
  terms of Appell's $F_1$ (`(2.14)`).
* `Papers.«arxiv-2306.05371».hasSum_assocMeixnerPoly_genFun_integral`,
  `Papers.«arxiv-2306.05371».tsum_assocMeixnerPoly_genFun_integral`,
  `Papers.«arxiv-2306.05371».tendsto_assocMeixnerPoly_genFun_integral_zero`: Ismail–Letessier–Valent
  Euler integral representation of the first generating function (`(1.3)`) for
  $0 < \gamma$ and its $\gamma \to 0^+$ limit.
* `Papers.«arxiv-2306.05371».hasSum_assocMeixnerPoly_second_genFun_appellF1`,
  `Papers.«arxiv-2306.05371».tsum_assocMeixnerPoly_second_genFun_appellF1`,
  `Papers.«arxiv-2306.05371».hasSum_assocMeixnerPoly_second_genFun_appellF1_of_nonneg`,
  `Papers.«arxiv-2306.05371».tsum_assocMeixnerPoly_second_genFun_appellF1_of_nonneg`: second
  generating function in terms of Appell's $F_1$ (Theorem 2.1, `(2.19)`) on the maximal
  convergence region $|t| < 1$, $|c t| < 1$, $|t(1 - c)/(1 - c t)| < 1$.
* `Papers.«arxiv-2306.05371».hasSum_meixnerPoly_second_genFun`,
  `Papers.«arxiv-2306.05371».tsum_meixnerPoly_second_genFun`,
  `Papers.«arxiv-2306.05371».hasSum_meixnerPoly_second_genFun_of_nonneg`,
  `Papers.«arxiv-2306.05371».tsum_meixnerPoly_second_genFun_of_nonneg`: classical Meixner
  $\gamma = 0$ specialization (`(2.20)`) with the $(\beta)_n$ normalization on the
  maximal convergence region $|t| < 1$, $|t / c| < 1$, $|t(1 - c)/(c(1 - t))| < 1$.
* `Papers.«arxiv-2306.05371».assocMeixner_genFun_integral_zero_gamma_counterexample`,
  `Papers.«arxiv-2306.05371».assocMeixner_second_genFun_diverges_counterexample`,
  `Papers.«arxiv-2306.05371».meixner_second_genFun_missing_pochhammer_counterexample`: concrete
  counterexamples for the $\gamma = 0$ Euler integral divergence, the omitted Appell argument bound,
  and the missing $(\beta)_n$ denominator.

## Source correspondence

Source file: `main.tex` (`arXiv:2306.05371v1`), Sections 1, 2, and 7:
* `(1.3)` and `(2.14)` (lines 86–89, 303–330):
  `hasSum_assocMeixnerPoly_genFun_appellF1`, `tsum_assocMeixnerPoly_genFun_appellF1`,
  `hasSum_assocMeixnerPoly_genFun_integral`, `tsum_assocMeixnerPoly_genFun_integral`,
  `tendsto_assocMeixnerPoly_genFun_integral_zero`.
* Theorem 2.1, `(2.19)` and `(2.20)` (lines 352–366, 667–757):
  `hasSum_assocMeixnerPoly_second_genFun_appellF1`,
  `tsum_assocMeixnerPoly_second_genFun_appellF1`, `hasSum_meixnerPoly_second_genFun`,
  `tsum_meixnerPoly_second_genFun`.

## Formalization notes

* **Euler integral representation (`(1.3)`, lines 86–89,
  `arXiv:2306.05371v1`)**: The source states `γ ≥ 0` together with `β > 0`, `c ≠ 1`. At `γ = 0`,
  the Euler integral $\int_0^1 u^{-1} (1 - c t u)^{x + \beta - 1} (1 - t u)^{-x - 1}\,du$ diverges
  (`¬ IntervalIntegrable` on `0..1`, `assocMeixner_genFun_integral_zero_gamma_counterexample`). The
  integral formula requires `0 < γ`, while `γ = 0` is covered directly by
  `hasSum_assocMeixnerPoly_genFun_appellF1` and as the `γ → 0⁺` limit
  (`tendsto_assocMeixnerPoly_genFun_integral_zero`).
* **Theorem 2.1 (`(2.19)`, lines 354–356, `arXiv:2306.05371v1`)**: The stated domain
  $|t| < \min\{1, c^{-1}\}$ does not ensure $|t(1 - c)/(1 - ct)| < 1$ when $c > 1$; at $c = 3$,
  $t = 1/4$, $\beta = 1$, $\gamma = 1$, $x = -1$, $|t(1 - c)/(1 - ct)| = 2 > 1$ and the Appell
  $F_1$ double series diverges (`assocMeixner_second_genFun_diverges_counterexample`).
* **Theorem 2.1 (`(2.20)`, lines 358–365, `arXiv:2306.05371v1`)**: Setting
  $\gamma = 0$ in `(2.19)` retains $(\beta)_n$ in the denominator on the left-hand side;
  omitting $1 / (\beta)_n$ produces a factorially divergent series at $\beta = 2$, $c = 1/2$,
  $x = 0$, $t = 1/4$ (`meixner_second_genFun_missing_pochhammer_counterexample`).
-/

public section

namespace Papers.arxiv_2306_05371

open Filter Finset MeasureTheory Polynomial
open scoped Interval Nat Topology

/-! ### Subsection 2.3: First Generating Function of AMPs via Appell's `F₁` and Integral Form -/

section FirstGeneratingFunction

/-- First generating function (`HasSum` form) of the associated Meixner polynomials in terms of
Appell's `F₁` (`(2.14)`), valid for `c ≠ 0`, `|t| < 1`, `|c * t| < 1`, and
`∀ k : ℕ, γ + 1 + k ≠ 0`. -/
theorem hasSum_assocMeixnerPoly_genFun_appellF1 (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (ht : |t| < 1) (hct : |c * t| < 1) (hγ1 : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) :
    HasSum (fun n : ℕ ↦
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + 1) * (assocMeixnerPoly ℝ β c γ n).eval x)
      ((1 - c * t) ^ (-β - x) * (1 - t) ^ x *
        appellF1 γ (1 - β - x) (1 + x) (γ + 1) (c * t) t) := by
  rcases eq_or_ne γ 0 with rfl | hγ0
  · rw [appellF1_zero_first, mul_one]
    refine (hasSum_meixnerPoly_genFun β x hc ht hct).congr_fun fun n ↦ ?_
    rw [zero_add, ascPochhammer_eval_one ℝ n, meixnerPoly_def]
  · have hγ_all : ∀ n : ℕ, (n : ℝ) + γ ≠ 0 := fun n ↦ by
      cases n with
      | zero => simpa using hγ0
      | succ m =>
        simpa [show γ + 1 + (m : ℝ) = ((m + 1 : ℕ) : ℝ) + γ by push_cast; ring] using hγ1 m
    have h1 := hasSum_meixnerPoly_genFun β x hc ht hct
    have hn1 := summable_norm_meixnerPoly_genFun β x hc ht hct
    have h2 := hasSum_meixnerPoly_weighted_genFun (2 - β) (-x - 1) (γ := γ) hc ht hct hγ_all
    rw [show -x - 1 + (2 - β) = 1 - β - x by ring, show -(-x - 1) = 1 + x by ring] at h2
    have hn2 : Summable (fun k : ℕ ↦
        ‖γ * (c * t) ^ k / (((k : ℝ) + γ) * (k ! : ℝ)) *
          (meixnerPoly ℝ (2 - β) c k).eval (-x - 1)‖) := by
      let N : ℕ := ⌈|γ|⌉₊ + 1
      let C₀ : ℝ := ∑ j ∈ range N, |γ / ((j : ℝ) + γ)|
      let C : ℝ := C₀ + |γ| + 1
      have hC0 : 0 ≤ C₀ := sum_nonneg fun _ _ ↦ abs_nonneg _
      refine ((summable_norm_meixnerPoly_genFun (2 - β) (-x - 1) hc ht hct).mul_left
        C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hCk : |γ / ((k : ℝ) + γ)| ≤ C := by
        by_cases hk : k < N
        · exact (Finset.single_le_sum (s := range N) (f := fun j : ℕ ↦ |γ / ((j : ℝ) + γ)|)
            (fun _ _ ↦ abs_nonneg _) (mem_range.mpr hk)).trans
            (by dsimp [C]; linarith [abs_nonneg γ])
        · have hge1 : 1 ≤ (k : ℝ) + γ := by
            have hN : (N : ℝ) ≤ k := by exact_mod_cast not_lt.mp hk
            have hceil : |γ| ≤ ⌈|γ|⌉₊ := Nat.le_ceil |γ|
            have hneg : -|γ| ≤ γ := neg_abs_le γ
            dsimp [N] at hN; push_cast at hN; linarith
          have hpos : 0 < (k : ℝ) + γ := by linarith
          have hle : |γ / ((k : ℝ) + γ)| ≤ |γ| := by
            rw [abs_div, abs_of_pos hpos]
            exact div_le_self (abs_nonneg γ) hge1
          dsimp [C]; linarith
      have hnf_k : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hkγ_0 : (k : ℝ) + γ ≠ 0 := hγ_all k
      rw [show γ * (c * t) ^ k / (((k : ℝ) + γ) * (k ! : ℝ)) *
            (meixnerPoly ℝ (2 - β) c k).eval (-x - 1) =
          (γ / ((k : ℝ) + γ)) * ((c * t) ^ k / (k ! : ℝ) *
            (meixnerPoly ℝ (2 - β) c k).eval (-x - 1)) by field_simp [hnf_k, hkγ_0],
        norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hCk (norm_nonneg _)
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hn1 hn2
    rw [h1.tsum_eq, h2.tsum_eq] at hcauchy
    refine hcauchy.congr_fun fun n ↦ ?_
    have hconv := eval_assocMeixnerPoly_convolution ℝ β x (c := c) (γ := γ) (n := n) hc
      fun k _ ↦ hγ_all k
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hrefl : ∑ k ∈ range (n + 1),
          ((c * t) ^ (n - k) / ((n - k)! : ℝ) * (meixnerPoly ℝ β c (n - k)).eval x) *
            (γ * (c * t) ^ k / (((k : ℝ) + γ) * (k ! : ℝ)) *
              (meixnerPoly ℝ (2 - β) c k).eval (-x - 1)) =
        ∑ j ∈ range (n + 1),
          ((c * t) ^ j / (j ! : ℝ) * (meixnerPoly ℝ β c j).eval x) *
            (γ * (c * t) ^ (n - j) / ((((n - j : ℕ) : ℝ) + γ) * ((n - j)! : ℝ)) *
              (meixnerPoly ℝ (2 - β) c (n - j)).eval (-x - 1)) := by
      rw [← sum_range_reflect (fun k ↦
        ((c * t) ^ (n - k) / ((n - k)! : ℝ) * (meixnerPoly ℝ β c (n - k)).eval x) *
          (γ * (c * t) ^ k / (((k : ℝ) + γ) * (k ! : ℝ)) *
            (meixnerPoly ℝ (2 - β) c k).eval (-x - 1))) (n + 1)]
      simp only [Nat.add_succ_sub_one, add_zero]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hj))]
    rw [← hrefl]
    have hterm : ∀ k ∈ range (n + 1),
        ((c * t) ^ (n - k) / ((n - k)! : ℝ) * (meixnerPoly ℝ β c (n - k)).eval x) *
          (γ * (c * t) ^ k / (((k : ℝ) + γ) * (k ! : ℝ)) *
            (meixnerPoly ℝ (2 - β) c k).eval (-x - 1)) =
        ((c * t) ^ n / (n ! : ℝ)) *
          ((n.choose k : ℝ) * (γ / ((k : ℝ) + γ)) *
            (meixnerPoly ℝ β c (n - k)).eval x *
            (meixnerPoly ℝ (2 - β) c k).eval (-x - 1)) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hch : (n.choose k : ℝ) * (k ! : ℝ) * (((n - k)! : ℝ)) = (n ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hnkf : (((n - k)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
      have hkγ : (k : ℝ) + γ ≠ 0 := hγ_all k
      have hchn : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
      calc ((c * t) ^ (n - k) / ((n - k)! : ℝ) * (meixnerPoly ℝ β c (n - k)).eval x) *
            (γ * (c * t) ^ k / (((k : ℝ) + γ) * (k ! : ℝ)) *
              (meixnerPoly ℝ (2 - β) c k).eval (-x - 1))
          = ((c * t) ^ (n - k) * (c * t) ^ k) *
              (1 / ((k ! : ℝ) * ((n - k)! : ℝ))) * (γ / ((k : ℝ) + γ)) *
              (meixnerPoly ℝ β c (n - k)).eval x *
              (meixnerPoly ℝ (2 - β) c k).eval (-x - 1) := by field_simp [hkf, hnkf, hkγ]
        _ = _ := by
          rw [← pow_add, Nat.sub_add_cancel hkn, ← hch]
          field_simp [hkf, hnkf, hnf, hchn]
    rw [sum_congr rfl hterm, ← mul_sum, ← hconv]; field_simp [hnf]

/-- `tsum` form of the Appell `F₁` generating function for AMPs (`(2.14)`). -/
theorem tsum_assocMeixnerPoly_genFun_appellF1 (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (ht : |t| < 1) (hct : |c * t| < 1) (hγ1 : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) :
    (∑' n : ℕ,
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + 1) * (assocMeixnerPoly ℝ β c γ n).eval x) =
      (1 - c * t) ^ (-β - x) * (1 - t) ^ x *
        appellF1 γ (1 - β - x) (1 + x) (γ + 1) (c * t) t :=
  (hasSum_assocMeixnerPoly_genFun_appellF1 β x hc ht hct hγ1).tsum_eq

/-- Ismail–Letessier–Valent integral representation (`HasSum` form) of the AMP generating function
(`(1.3)`), valid for `0 < γ`, `c ≠ 0`, `|t| < 1`, and `|c * t| < 1`. -/
theorem hasSum_assocMeixnerPoly_genFun_integral (β x : ℝ) {γ c t : ℝ} (hγ : 0 < γ) (hc : c ≠ 0)
    (ht : |t| < 1) (hct : |c * t| < 1) :
    HasSum (fun n : ℕ ↦
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + 1) * (assocMeixnerPoly ℝ β c γ n).eval x)
      (γ * (1 - c * t) ^ (-β - x) * (1 - t) ^ x *
        ∫ u in (0 : ℝ)..1,
          u ^ (γ - 1) * (1 - c * t * u) ^ (x + β - 1) * (1 - t * u) ^ (-x - 1)) := by
  have hF1 := hasSum_assocMeixnerPoly_genFun_appellF1 β x hc ht hct fun k ↦ by positivity
  rw [appellF1_add_one_eq_integral (1 - β - x) (1 + x) hγ hct ht,
    show -(1 - β - x) = x + β - 1 by ring, show -(1 + x) = -x - 1 by ring] at hF1
  convert hF1 using 1; ring

/-- `tsum` form of the Ismail–Letessier–Valent integral generating function
(`(1.3)`). -/
theorem tsum_assocMeixnerPoly_genFun_integral (β x : ℝ) {γ c t : ℝ} (hγ : 0 < γ) (hc : c ≠ 0)
    (ht : |t| < 1) (hct : |c * t| < 1) :
    (∑' n : ℕ,
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + 1) * (assocMeixnerPoly ℝ β c γ n).eval x) =
      γ * (1 - c * t) ^ (-β - x) * (1 - t) ^ x *
        ∫ u in (0 : ℝ)..1,
          u ^ (γ - 1) * (1 - c * t * u) ^ (x + β - 1) * (1 - t * u) ^ (-x - 1) :=
  (hasSum_assocMeixnerPoly_genFun_integral β x hγ hc ht hct).tsum_eq

/-- As `γ → 0⁺`, the Euler integral representation `(1.3)` converges to the
classical Meixner generating function `(1 - c * t) ^ (-β - x) * (1 - t) ^ x`, matching the
`γ = 0` specialization of `hasSum_assocMeixnerPoly_genFun_appellF1`. -/
theorem tendsto_assocMeixnerPoly_genFun_integral_zero (β x : ℝ) {c t : ℝ} (hc : c ≠ 0)
    (ht : |t| < 1) (hct : |c * t| < 1) :
    Tendsto (fun γ : ℝ ↦
        γ * (1 - c * t) ^ (-β - x) * (1 - t) ^ x *
          ∫ u in (0 : ℝ)..1,
            u ^ (γ - 1) * (1 - c * t * u) ^ (x + β - 1) * (1 - t * u) ^ (-x - 1))
      (𝓝[>] 0) (𝓝 ((1 - c * t) ^ (-β - x) * (1 - t) ^ x)) := by
  have h_eq : ∀ γ ∈ Set.Ioi (0 : ℝ),
      γ * (1 - c * t) ^ (-β - x) * (1 - t) ^ x *
          (∫ u in (0 : ℝ)..1,
            u ^ (γ - 1) * (1 - c * t * u) ^ (x + β - 1) * (1 - t * u) ^ (-x - 1)) =
        (1 - c * t) ^ (-β - x) * (1 - t) ^ x *
          appellF1 γ (1 - β - x) (1 + x) (γ + 1) (c * t) t := by
    intro γ hγ
    rw [Set.mem_Ioi] at hγ
    have hi := tsum_assocMeixnerPoly_genFun_integral β x hγ hc ht hct
    have ha := tsum_assocMeixnerPoly_genFun_appellF1 β x (γ := γ) hc ht hct (fun k ↦ by positivity)
    exact hi.symm.trans ha
  have hF1_lim : Tendsto (fun γ : ℝ ↦ appellF1 γ (1 - β - x) (1 + x) (γ + 1) (c * t) t)
      (𝓝[>] 0) (𝓝 1) := by
    let bound : ℕ × ℕ → ℝ := fun p ↦
      ‖appellF1Coeff 1 (1 - β - x) (1 + x) 1 (c * t) t p.1 p.2‖
    have hbound : Summable bound := summable_norm_appellF1Coeff 1 (1 - β - x) (1 + x) 1 hct ht
    have hlim : (∑' p : ℕ × ℕ, if p = (0, 0) then (1 : ℝ) else 0) = 1 := tsum_ite_eq (0, 0) 1
    simp_rw [appellF1_def]
    conv_rhs => rw [← hlim]
    refine tendsto_tsum_of_dominated_convergence hbound ?_ ?_
    · intro p
      rcases p with ⟨m, n⟩
      by_cases hmn : m + n = 0
      · have hm0 : m = 0 := by omega
        have hn0 : n = 0 := by omega
        subst hm0 hn0
        simp only [↓reduceIte, appellF1Coeff_zero_zero]
        exact tendsto_const_nhds
      · have hpne : (m, n) ≠ (0, 0) := by
          intro h; apply hmn; cases h; rfl
        simp only [hpne, ↓reduceIte]
        have h_coeff : ∀ᶠ γ : ℝ in 𝓝[>] 0,
            appellF1Coeff γ (1 - β - x) (1 + x) (γ + 1) (c * t) t m n =
              (γ / (γ + (m + n : ℕ))) *
                appellF1Coeff 1 (1 - β - x) (1 + x) 1 (c * t) t m n := by
          refine eventually_mem_nhdsWithin.mono fun γ (hγ : 0 < γ) ↦ ?_
          have hrat : (ascPochhammer ℝ (m + n)).eval γ /
              (ascPochhammer ℝ (m + n)).eval (γ + 1) = γ / (γ + (m + n : ℕ)) := by
            have hne1 : (ascPochhammer ℝ (m + n)).eval (γ + 1) ≠ 0 := by
              rw [Ne, ascPochhammer_eval_eq_zero_iff]
              rintro ⟨k, _, hk⟩; linarith
            have hne2 : γ + ((m + n : ℕ) : ℝ) ≠ 0 := by positivity
            have hcomm := ascPochhammer_mul_shift_comm γ 1 (m + n)
            simp only [ascPochhammer_one, Polynomial.eval_X, Nat.cast_one] at hcomm
            rw [div_eq_div_iff hne1 hne2]
            exact hcomm.symm
          simp only [appellF1Coeff_def, ascPochhammer_eval_one]
          have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
          have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
          have hmnf : ((m + n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + n).factorial_ne_zero
          have hpoch1 : (ascPochhammer ℝ (m + n)).eval (γ + 1) ≠ 0 := by
            rw [Ne, ascPochhammer_eval_eq_zero_iff]
            rintro ⟨k, _, hk⟩; linarith
          calc ((ascPochhammer ℝ (m + n)).eval γ * (ascPochhammer ℝ m).eval (1 - β - x) *
                  (ascPochhammer ℝ n).eval (1 + x)) /
                ((ascPochhammer ℝ (m + n)).eval (γ + 1) * (m ! : ℝ) * (n ! : ℝ)) *
                  (c * t) ^ m * t ^ n
              = ((ascPochhammer ℝ (m + n)).eval γ /
                  (ascPochhammer ℝ (m + n)).eval (γ + 1)) *
                (((ascPochhammer ℝ m).eval (1 - β - x) * (ascPochhammer ℝ n).eval (1 + x)) /
                  ((m ! : ℝ) * (n ! : ℝ)) * (c * t) ^ m * t ^ n) := by
                field_simp [hpoch1, hmf, hnf]
            _ = (γ / (γ + (m + n : ℕ))) *
                ((((m + n)! : ℝ) * (ascPochhammer ℝ m).eval (1 - β - x) *
                    (ascPochhammer ℝ n).eval (1 + x)) /
                  (((m + n)! : ℝ) * (m ! : ℝ) * (n ! : ℝ)) * (c * t) ^ m * t ^ n) := by
                rw [hrat]; congr 1; field_simp [hmf, hnf, hmnf]
        refine Tendsto.congr' (h_coeff.mono fun _ h ↦ h.symm) ?_
        have hpos_mn : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by positivity
        have h0 : Tendsto (fun γ : ℝ ↦ γ / (γ + (m + n : ℕ))) (𝓝 0)
            (𝓝 (0 / (0 + ((m + n : ℕ) : ℝ)))) :=
          tendsto_id.div (tendsto_id.add tendsto_const_nhds) (by linarith)
        rw [zero_div] at h0
        simpa using (h0.mono_left nhdsWithin_le_nhds).mul_const
          (appellF1Coeff 1 (1 - β - x) (1 + x) 1 (c * t) t m n)
    · refine eventually_mem_nhdsWithin.mono fun γ (hγ : 0 < γ) ⟨m, n⟩ ↦ ?_
      dsimp only [bound]
      by_cases hmn : m + n = 0
      · have hm0 : m = 0 := by omega
        have hn0 : n = 0 := by omega
        subst hm0 hn0
        simp [appellF1Coeff_zero_zero]
      · have hrat : (ascPochhammer ℝ (m + n)).eval γ /
            (ascPochhammer ℝ (m + n)).eval (γ + 1) = γ / (γ + (m + n : ℕ)) := by
          have hne1 : (ascPochhammer ℝ (m + n)).eval (γ + 1) ≠ 0 := by
            rw [Ne, ascPochhammer_eval_eq_zero_iff]
            rintro ⟨k, _, hk⟩; linarith
          have hne2 : γ + ((m + n : ℕ) : ℝ) ≠ 0 := by positivity
          have hcomm := ascPochhammer_mul_shift_comm γ 1 (m + n)
          simp only [ascPochhammer_one, Polynomial.eval_X, Nat.cast_one] at hcomm
          rw [div_eq_div_iff hne1 hne2]
          exact hcomm.symm
        have hle1 : |γ / (γ + (m + n : ℕ))| ≤ 1 := by
          rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) (m + n)]
        have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        have hmnf : ((m + n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + n).factorial_ne_zero
        have hpoch1 : (ascPochhammer ℝ (m + n)).eval (γ + 1) ≠ 0 := by
          rw [Ne, ascPochhammer_eval_eq_zero_iff]
          rintro ⟨k, _, hk⟩; linarith
        have hmul_eq : appellF1Coeff γ (1 - β - x) (1 + x) (γ + 1) (c * t) t m n =
            (γ / (γ + (m + n : ℕ))) *
              appellF1Coeff 1 (1 - β - x) (1 + x) 1 (c * t) t m n := by
          simp only [appellF1Coeff_def, ascPochhammer_eval_one]
          calc ((ascPochhammer ℝ (m + n)).eval γ * (ascPochhammer ℝ m).eval (1 - β - x) *
                  (ascPochhammer ℝ n).eval (1 + x)) /
                ((ascPochhammer ℝ (m + n)).eval (γ + 1) * (m ! : ℝ) * (n ! : ℝ)) *
                  (c * t) ^ m * t ^ n
              = ((ascPochhammer ℝ (m + n)).eval γ /
                  (ascPochhammer ℝ (m + n)).eval (γ + 1)) *
                (((ascPochhammer ℝ m).eval (1 - β - x) * (ascPochhammer ℝ n).eval (1 + x)) /
                  ((m ! : ℝ) * (n ! : ℝ)) * (c * t) ^ m * t ^ n) := by
                field_simp [hpoch1, hmf, hnf]
            _ = _ := by rw [hrat]; congr 1; field_simp [hmf, hnf, hmnf]
        rw [hmul_eq, norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hle1
  refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun γ hγ ↦ (h_eq γ hγ).symm) ?_
  simpa only [mul_one] using
    (tendsto_const_nhds (x := (1 - c * t) ^ (-β - x) * (1 - t) ^ x)).mul hF1_lim

end FirstGeneratingFunction

/-! ### Subsection 2.4: Second Generating Function of AMPs and Classical Specialization -/

section SecondGeneratingFunction

private noncomputable def unitCPartialSum (γ β : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ range (n + 1), (ascPochhammer ℝ m).eval γ / (ascPochhammer ℝ m).eval (γ + β)

private lemma ascPochhammer_ne_zero_of_add_nat_ne_zero {σ : ℝ}
    (hσ : ∀ k : ℕ, σ + (k : ℝ) ≠ 0) (m : ℕ) : (ascPochhammer ℝ m).eval σ ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩; exact hσ k (by linear_combination hkc)

private lemma eval_assocMeixnerPoly_one_eq (β x γ : ℝ) (hγβ : ∀ k : ℕ, γ + β + (k : ℝ) ≠ 0)
    (n : ℕ) :
    (assocMeixnerPoly ℝ β 1 γ n).eval x =
      (ascPochhammer ℝ n).eval (γ + β) * unitCPartialSum γ β n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [unitCPartialSum]
  | one =>
    have hrec0 := mul_eval_assocMeixnerPoly_succ ℝ β (c := (1 : ℝ)) γ x 0 one_ne_zero
    simp only [Nat.cast_zero, sub_self, zero_mul, zero_add, mul_one, assocMeixnerPoly_zero,
      Polynomial.eval_one, ↓reduceIte] at hrec0
    have hγβ0 : γ + β ≠ 0 := by simpa using hγβ 0
    have h1 : (ascPochhammer ℝ 1).eval (γ + β) * unitCPartialSum γ β 1 = 2 * γ + β := by
      dsimp [unitCPartialSum]
      rw [sum_range_succ, sum_range_one, ascPochhammer_zero, ascPochhammer_one]
      simp only [Polynomial.eval_one, Polynomial.eval_X, div_one]
      field_simp [hγβ0]; ring
    linarith [hrec0, h1]
  | more m ih0 ih1 =>
    have hrec := mul_eval_assocMeixnerPoly_succ ℝ β (c := (1 : ℝ)) γ x (m + 1) one_ne_zero
    simp only [sub_self, zero_mul, zero_add, one_mul, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel] at hrec
    have hm1_ne : (ascPochhammer ℝ (m + 1)).eval (γ + β) ≠ 0 :=
      ascPochhammer_ne_zero_of_add_nat_ne_zero hγβ (m + 1)
    have hm2_ne : (ascPochhammer ℝ (m + 2)).eval (γ + β) ≠ 0 :=
      ascPochhammer_ne_zero_of_add_nat_ne_zero hγβ (m + 2)
    have hS1 : unitCPartialSum γ β (m + 1) =
        unitCPartialSum γ β m +
          (ascPochhammer ℝ (m + 1)).eval γ / (ascPochhammer ℝ (m + 1)).eval (γ + β) := by
      dsimp [unitCPartialSum]; rw [sum_range_succ]
    have hS2 : unitCPartialSum γ β (m + 2) =
        unitCPartialSum γ β (m + 1) +
          (ascPochhammer ℝ (m + 2)).eval γ / (ascPochhammer ℝ (m + 2)).eval (γ + β) := by
      dsimp [unitCPartialSum]; rw [sum_range_succ]
    have hp1 : (ascPochhammer ℝ (m + 1)).eval (γ + β) =
        (ascPochhammer ℝ m).eval (γ + β) * (γ + β + (m : ℝ)) := ascPochhammer_succ_eval m (γ + β)
    have hp2 : (ascPochhammer ℝ (m + 2)).eval (γ + β) =
        (ascPochhammer ℝ (m + 1)).eval (γ + β) * (γ + β + ((m + 1 : ℕ) : ℝ)) :=
      ascPochhammer_succ_eval (m + 1) (γ + β)
    have hγ2 : (ascPochhammer ℝ (m + 2)).eval γ =
        (ascPochhammer ℝ (m + 1)).eval γ * (γ + ((m + 1 : ℕ) : ℝ)) :=
      ascPochhammer_succ_eval (m + 1) γ
    rw [hrec, ih1, ih0, hS2, mul_add ((ascPochhammer ℝ (m + 2)).eval (γ + β)),
      mul_div_cancel₀ _ hm2_ne, hp2, hγ2]
    have hterm_m : (((m + 1 : ℕ) : ℝ) + γ) * (((m + 1 : ℕ) : ℝ) + γ + β - 1) *
        ((ascPochhammer ℝ m).eval (γ + β) * unitCPartialSum γ β m) =
        (((m + 1 : ℕ) : ℝ) + γ) * ((ascPochhammer ℝ (m + 1)).eval (γ + β) *
          unitCPartialSum γ β m) := by
      rw [hp1, show ((m + 1 : ℕ) : ℝ) + γ + β - 1 = γ + β + (m : ℝ) by push_cast; ring]; ring
    rw [hterm_m, hS1]
    field_simp [hm1_ne]
    push_cast; ring

private lemma hasSum_assocMeixnerPoly_second_genFun_unit_c (β x : ℝ) {γ t : ℝ}
    (hγβ : ∀ k : ℕ, γ + β + (k : ℝ) ≠ 0) (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        ((1 : ℝ) * t) ^ n / (ascPochhammer ℝ n).eval (γ + β) *
          (assocMeixnerPoly ℝ β 1 γ n).eval x)
      ((1 - 1 * t)⁻¹ * appellF1 1 γ (-x) (γ + β) t (t * (1 - 1) / (1 - 1 * t))) := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_eq_abs]
  have hf := hasSum_ordinaryHypergeometric 1 γ (γ + β) hnorm
  have hfn : Summable (fun m : ℕ ↦ ‖ordinaryHypergeometricCoefficient 1 γ (γ + β) m * t ^ m‖) := by
    have hF1 := (summable_norm_appellF1Coeff 1 γ 0 (γ + β) (x := t) (y := 0)
      ht (by norm_num)).comp_injective (Prod.mk_left_injective 0)
    refine hF1.congr fun m ↦ congrArg norm ?_
    simp only [appellF1Coeff_def, add_zero, ascPochhammer_zero, Polynomial.eval_one, mul_one,
      Nat.factorial_zero, Nat.cast_one, pow_zero, ordinaryHypergeometricCoefficient]; ring
  have hg := hasSum_geometric_of_abs_lt_one ht
  have hgn : Summable (fun k : ℕ ↦ ‖t ^ k‖) :=
    (summable_geometric_of_abs_lt_one (r := |t|) (by rwa [abs_abs])).congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_pow]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hfn hgn
  rw [hf.tsum_eq, hg.tsum_eq] at hcauchy
  have hrhs : (1 - (1 : ℝ) * t)⁻¹ *
        appellF1 1 γ (-x) (γ + β) t (t * (1 - 1) / (1 - 1 * t)) =
      ordinaryHypergeometric 1 γ (γ + β) t * (1 - t)⁻¹ := by
    rw [sub_self, mul_zero, zero_div, one_mul, mul_comm, appellF1_def,
      ordinaryHypergeometric_eq_tsum]
    have hsupp : Function.support (fun p : ℕ × ℕ ↦ appellF1Coeff 1 γ (-x) (γ + β) t 0 p.1 p.2) ⊆
        Set.range (fun m : ℕ ↦ (m, (0 : ℕ))) := by
      rintro ⟨m, n⟩ hp; rw [Function.mem_support] at hp
      rcases eq_or_ne n 0 with rfl | hn
      · exact ⟨m, rfl⟩
      · exact (hp (appellF1Coeff_zero_y 1 γ (-x) (γ + β) t m hn)).elim
    rw [← (Prod.mk_left_injective 0).tsum_eq hsupp]
    congr 1
    exact tsum_congr fun m ↦ by
      simp only [appellF1Coeff_def, add_zero, ascPochhammer_zero, Polynomial.eval_one, mul_one,
        Nat.factorial_zero, Nat.cast_one, pow_zero, smul_eq_mul, div_eq_mul_inv, mul_inv]; ring
  rw [hrhs]
  refine hcauchy.congr_fun fun n ↦ ?_
  have hpoch_ne : (ascPochhammer ℝ n).eval (γ + β) ≠ 0 :=
    ascPochhammer_ne_zero_of_add_nat_ne_zero hγβ n
  rw [one_mul, eval_assocMeixnerPoly_one_eq β x γ hγβ n,
    show t ^ n / (ascPochhammer ℝ n).eval (γ + β) *
      ((ascPochhammer ℝ n).eval (γ + β) * unitCPartialSum γ β n) =
      unitCPartialSum γ β n * t ^ n by (field_simp [hpoch_ne]),
    unitCPartialSum, sum_mul]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hpow : t ^ m * t ^ (n - m) = t ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
  dsimp only [ordinaryHypergeometricCoefficient]
  rw [ascPochhammer_eval_one ℝ m, inv_mul_cancel₀ hmf, one_mul, ← div_eq_mul_inv,
    mul_assoc _ (t ^ m), hpow]

private lemma hasSum_assocMeixnerPoly_second_genFun_appellF1_small (β x : ℝ) {γ c t : ℝ}
    (hc : c ≠ 0) (hγβ : ∀ k : ℕ, γ + β + (k : ℝ) ≠ 0) (ht : |t| < 1) (hct : |c * t| < 1)
    (ht_arg : |t * (1 - c)| / (1 - |c * t|) < 1) :
    HasSum (fun n : ℕ ↦
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + β) * (assocMeixnerPoly ℝ β c γ n).eval x)
      ((1 - c * t)⁻¹ * appellF1 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t))) := by
  rcases eq_or_ne c 1 with rfl | hc1
  · exact hasSum_assocMeixnerPoly_second_genFun_unit_c β x hγβ ht
  · have hc_sub : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
    have h1c_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
    let p : ℝ := c / (c - 1)
    have hp0 : p ≠ 0 := div_ne_zero hc hc_sub
    have hp1 : p ≠ 1 := fun h ↦ hc1 (by
      have hmul := (div_eq_one_iff_eq hc_sub).mp h
      linarith)
    have hN : ∀ k : ℕ, γ - (-β) + (k : ℝ) ≠ 0 := fun k ↦ by
      simpa [sub_neg_eq_add] using hγβ k
    have hu_eq : (c * t) * (p - 1) / p = t := by
      dsimp only [p]; field_simp [hc, hc_sub]; ring
    have hu : |(c * t) * (p - 1) / p| < 1 := by rwa [hu_eq]
    have htp_eq : |c * t| / (|p| * (1 - |c * t|)) = |t * (1 - c)| / (1 - |c * t|) := by
      dsimp only [p]
      rw [abs_mul, abs_div, abs_sub_comm c 1, abs_mul t (1 - c)]
      have hc_abs : |c| ≠ 0 := abs_ne_zero.mpr hc
      have h1c_abs : |1 - c| ≠ 0 := abs_ne_zero.mpr h1c_ne
      field_simp [hc_abs, h1c_abs]
    have htp : |c * t| / (|p| * (1 - |c * t|)) < 1 := by rwa [htp_eq]
    have hK := hasSum_assocKrawtchoukPoly_genFun_of_abs_lt (p := p) (N := -β) (γ := γ) (t := c * t)
      x hp0 hp1 hN hct hu htp
    have hv_eq : (c * t) / (p * (c * t - 1)) = t * (1 - c) / (1 - c * t) := by
      have h1ct : 1 - c * t ≠ 0 := by linarith [(abs_lt.mp hct).2]
      have hct1 : c * t - 1 ≠ 0 := by linarith [(abs_lt.mp hct).2]
      dsimp only [p]; field_simp [hc, hc_sub, h1ct, hct1]; ring
    rw [sub_neg_eq_add, hu_eq, hv_eq] at hK
    refine hK.congr_fun fun n ↦ ?_
    have hpoch_ne : (ascPochhammer ℝ n).eval (-(-β) + γ) ≠ 0 := by
      rw [neg_neg, add_comm]; exact ascPochhammer_ne_zero_of_add_nat_ne_zero hγβ n
    have hp_inv : p / (p - 1) = c := by dsimp only [p]; field_simp [hc_sub]; ring
    rw [eval_assocKrawtchoukPoly_eq_assocMeixnerPoly ℝ x hp0 hp1 hpoch_ne,
      neg_neg, hp_inv, add_comm β γ]
    ring

private lemma exists_assocMeixnerPoly_div_bound (β x γ c : ℝ) (hc : c ≠ 0)
    (hγβ : ∀ k : ℕ, γ + β + (k : ℝ) ≠ 0) {R : ℝ} (hR1 : 1 < R) (hRc : |c|⁻¹ < R) :
    ∃ C ≥ 0, ∀ n : ℕ,
      |(assocMeixnerPoly ℝ β c γ n).eval x / (ascPochhammer ℝ n).eval (γ + β)| ≤ C * R ^ n := by
  let q : ℕ → ℝ := fun n ↦
    (assocMeixnerPoly ℝ β c γ n).eval x / (ascPochhammer ℝ n).eval (γ + β)
  let d : ℕ → ℝ := fun n ↦ q (n + 1) - q n
  have hR0 : 0 < R := by linarith
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hR_inv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
  have hcR_gt1 : 1 < |c| * R := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc_pos).mp (by rwa [one_div])
  have hcR_inv : (|c| * R)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcR_gt1
  let η : ℝ := (1 - R⁻¹) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hη_le : R⁻¹ + η ≤ 1 := by dsimp [η]; linarith
  have hdiff_rec : ∀ m : ℕ,
      c * d (m + 1) = d m +
        ((c - 1) * x - β) / (γ + β + ((m + 1 : ℕ) : ℝ)) * q (m + 1) +
        β / (γ + β + ((m + 1 : ℕ) : ℝ)) * q m := fun m ↦ by
    have hrec := mul_eval_assocMeixnerPoly_succ ℝ β (c := c) γ x (m + 1) hc
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hrec
    have hp_m : (ascPochhammer ℝ m).eval (γ + β) ≠ 0 :=
      ascPochhammer_ne_zero_of_add_nat_ne_zero hγβ m
    have hp_m1 : (ascPochhammer ℝ (m + 1)).eval (γ + β) ≠ 0 :=
      ascPochhammer_ne_zero_of_add_nat_ne_zero hγβ (m + 1)
    have hm_ne : γ + β + (m : ℝ) ≠ 0 := hγβ m
    have hs : γ + β + ((m + 1 : ℕ) : ℝ) ≠ 0 := hγβ (m + 1)
    have hsucc1 : (ascPochhammer ℝ (m + 1)).eval (γ + β) =
        (ascPochhammer ℝ m).eval (γ + β) * (γ + β + (m : ℝ)) :=
      ascPochhammer_succ_eval m (γ + β)
    have hsucc2 : (ascPochhammer ℝ (m + 2)).eval (γ + β) =
        (ascPochhammer ℝ (m + 1)).eval (γ + β) * (γ + β + ((m + 1 : ℕ) : ℝ)) :=
      ascPochhammer_succ_eval (m + 1) (γ + β)
    have h_q : c * q (m + 2) =
        ((c - 1) * x + (c + 1) * (((m + 1 : ℕ) : ℝ) + γ) + β * c) /
          (γ + β + ((m + 1 : ℕ) : ℝ)) * q (m + 1) -
        (((m + 1 : ℕ) : ℝ) + γ) / (γ + β + ((m + 1 : ℕ) : ℝ)) * q m := by
      dsimp only [q]
      have h_mul : c * (assocMeixnerPoly ℝ β c γ (m + 2)).eval x =
          ((c - 1) * x + (c + 1) * (((m + 1 : ℕ) : ℝ) + γ) + β * c) *
            ((assocMeixnerPoly ℝ β c γ (m + 1)).eval x) -
          (((m + 1 : ℕ) : ℝ) + γ) * (γ + β + (m : ℝ)) *
            ((assocMeixnerPoly ℝ β c γ m).eval x) := by
        rw [hrec]; push_cast; ring
      rw [hsucc2]
      calc c * ((assocMeixnerPoly ℝ β c γ (m + 2)).eval x /
            ((ascPochhammer ℝ (m + 1)).eval (γ + β) * (γ + β + ((m + 1 : ℕ) : ℝ))))
          = (c * (assocMeixnerPoly ℝ β c γ (m + 2)).eval x) /
              ((ascPochhammer ℝ (m + 1)).eval (γ + β) * (γ + β + ((m + 1 : ℕ) : ℝ))) := by ring
        _ = _ := by
          rw [h_mul, hsucc1]
          field_simp [hp_m, hp_m1, hm_ne, hs]
    have h_diff_eq : c * d (m + 1) =
        (c * q (m + 2) - (c + 1) * q (m + 1) + q m) + d m := by
      dsimp only [d]; ring
    rw [h_diff_eq, h_q]
    field_simp [hs]
    push_cast
    ring
  let A : ℝ := |(c - 1) * x - β|
  let B : ℝ := |β|
  let eps : ℝ := (1 - (|c| * R)⁻¹) * η
  have heps_pos : 0 < eps := mul_pos (sub_pos.mpr hcR_inv) hη_pos
  let M₀ : ℝ := (A / (|c| * R) + B / (|c| * R ^ 2)) / eps
  let N : ℕ := ⌈|γ + β| + M₀⌉₊ + 1
  have h_small_tail : ∀ m : ℕ, N ≤ m →
      A / (|c| * R * |γ + β + ((m + 1 : ℕ) : ℝ)|) +
        B / (|c| * R ^ 2 * |γ + β + ((m + 1 : ℕ) : ℝ)|) ≤ eps := by
    intro m hm
    have hceil : |γ + β| + M₀ ≤ ⌈|γ + β| + M₀⌉₊ := Nat.le_ceil _
    have hmN : (N : ℝ) ≤ m := by exact_mod_cast hm
    have hM₀_nonneg : 0 ≤ M₀ := by dsimp [M₀]; positivity
    have hs_ge : M₀ + 1 ≤ |γ + β + ((m + 1 : ℕ) : ℝ)| := by
      have htri : (m + 1 : ℝ) - |γ + β| ≤ |γ + β + ((m + 1 : ℕ) : ℝ)| := by
        have h1 := abs_sub_abs_le_abs_sub ((m + 1 : ℕ) : ℝ) (-(γ + β))
        rw [abs_neg, sub_neg_eq_add, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)),
          add_comm ((m + 1 : ℕ) : ℝ) (γ + β)] at h1
        push_cast at h1 ⊢
        exact h1
      dsimp [N] at hmN; push_cast at hmN
      linarith
    have hs_pos : 0 < |γ + β + ((m + 1 : ℕ) : ℝ)| := by linarith
    have h_comb : A / (|c| * R * |γ + β + ((m + 1 : ℕ) : ℝ)|) +
        B / (|c| * R ^ 2 * |γ + β + ((m + 1 : ℕ) : ℝ)|) =
        (A / (|c| * R) + B / (|c| * R ^ 2)) / |γ + β + ((m + 1 : ℕ) : ℝ)| := by
      field_simp [hc_pos.ne', hR0.ne', hs_pos.ne']
    rw [h_comb, div_le_iff₀ hs_pos]
    have hM₀_le : A / (|c| * R) + B / (|c| * R ^ 2) ≤ eps * M₀ := by
      dsimp [M₀]; rw [mul_div_cancel₀ _ heps_pos.ne']
    nlinarith
  let C : ℝ := (∑ k ∈ range (N + 2), (|q k| / R ^ k + |d k| / (η * R ^ (k + 1)))) + 1
  have hC0 : 0 ≤ C := by
    dsimp [C]
    have hsum_nn : 0 ≤ ∑ k ∈ range (N + 2), (|q k| / R ^ k + |d k| / (η * R ^ (k + 1))) :=
      sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hC_init : ∀ k ≤ N + 1, |q k| ≤ C * R ^ k ∧ |d k| ≤ C * η * R ^ (k + 1) := by
    intro k hk
    have hmem : k ∈ range (N + 2) := mem_range.mpr (by omega)
    have hle_sum : |q k| / R ^ k + |d k| / (η * R ^ (k + 1)) ≤ C :=
      (Finset.single_le_sum (f := fun j ↦ |q j| / R ^ j + |d j| / (η * R ^ (j + 1)))
        (fun _ _ ↦ by positivity) hmem).trans (by dsimp [C]; linarith)
    refine ⟨?_, ?_⟩
    · rw [← div_le_iff₀ (pow_pos hR0 k)]
      exact (le_add_of_nonneg_right (by positivity)).trans hle_sum
    · rw [mul_assoc, ← div_le_iff₀ (mul_pos hη_pos (pow_pos hR0 (k + 1)))]
      exact (le_add_of_nonneg_left (by positivity)).trans hle_sum
  have hind : ∀ n : ℕ, |q n| ≤ C * R ^ n ∧ |q (n + 1)| ≤ C * R ^ (n + 1) ∧
      |d n| ≤ C * η * R ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨hq0, hd0⟩ := hC_init 0 (Nat.zero_le _)
      obtain ⟨hq1, _⟩ := hC_init 1 (by omega)
      exact ⟨hq0, hq1, hd0⟩
    | succ m ih =>
      by_cases hmN : m + 1 ≤ N
      · obtain ⟨hq1, hd1⟩ := hC_init (m + 1) (by omega)
        obtain ⟨hq2, _⟩ := hC_init (m + 2) (by omega)
        exact ⟨hq1, hq2, hd1⟩
      · have hm_ge : N ≤ m := by omega
        obtain ⟨hqm, hqm1, hdm⟩ := ih
        have hd_next : |d (m + 1)| ≤ C * η * R ^ (m + 2) := by
          have hdeq : d (m + 1) = c⁻¹ * (d m +
              ((c - 1) * x - β) / (γ + β + ((m + 1 : ℕ) : ℝ)) * q (m + 1) +
              β / (γ + β + ((m + 1 : ℕ) : ℝ)) * q m) := by
            rw [← hdiff_rec m, inv_mul_cancel_left₀ hc]
          rw [hdeq, abs_mul, abs_inv]
          have htri :
              |d m + ((c - 1) * x - β) / (γ + β + ((m + 1 : ℕ) : ℝ)) * q (m + 1) +
                β / (γ + β + ((m + 1 : ℕ) : ℝ)) * q m| ≤
              |d m| + |((c - 1) * x - β) / (γ + β + ((m + 1 : ℕ) : ℝ)) * q (m + 1)| +
                |β / (γ + β + ((m + 1 : ℕ) : ℝ)) * q m| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          have hs_pos : 0 < |γ + β + ((m + 1 : ℕ) : ℝ)| := abs_pos.mpr (hγβ (m + 1))
          have h_term1 : |d m| ≤ C * η * R ^ (m + 1) := hdm
          have h_term2 : |((c - 1) * x - β) / (γ + β + ((m + 1 : ℕ) : ℝ)) * q (m + 1)| ≤
              A / |γ + β + ((m + 1 : ℕ) : ℝ)| * (C * R ^ (m + 1)) := by
            rw [abs_mul, abs_div]
            exact mul_le_mul_of_nonneg_left hqm1 (div_nonneg (abs_nonneg _) hs_pos.le)
          have h_term3 : |β / (γ + β + ((m + 1 : ℕ) : ℝ)) * q m| ≤
              B / |γ + β + ((m + 1 : ℕ) : ℝ)| * (C * R ^ m) := by
            rw [abs_mul, abs_div]
            exact mul_le_mul_of_nonneg_left hqm (div_nonneg (abs_nonneg _) hs_pos.le)
          have hsum_le : |d m + ((c - 1) * x - β) / (γ + β + ((m + 1 : ℕ) : ℝ)) * q (m + 1) +
              β / (γ + β + ((m + 1 : ℕ) : ℝ)) * q m| ≤
              C * η * R ^ (m + 1) +
                A / |γ + β + ((m + 1 : ℕ) : ℝ)| * (C * R ^ (m + 1)) +
                B / |γ + β + ((m + 1 : ℕ) : ℝ)| * (C * R ^ m) :=
            htri.trans (add_le_add (add_le_add h_term1 h_term2) h_term3)
          have h_fac : |c|⁻¹ * (C * η * R ^ (m + 1) +
                A / |γ + β + ((m + 1 : ℕ) : ℝ)| * (C * R ^ (m + 1)) +
                B / |γ + β + ((m + 1 : ℕ) : ℝ)| * (C * R ^ m)) =
              C * R ^ (m + 2) * ((|c| * R)⁻¹ * η +
                (A / (|c| * R * |γ + β + ((m + 1 : ℕ) : ℝ)|) +
                  B / (|c| * R ^ 2 * |γ + β + ((m + 1 : ℕ) : ℝ)|))) := by
            have hpows : R ^ (m + 2) = R ^ m * R ^ 2 := by rw [pow_add]
            have hpow1 : R ^ (m + 1) = R ^ m * R := by rw [pow_succ]
            rw [hpows, hpow1]
            field_simp [hc_pos.ne', hR0.ne', hs_pos.ne']
            ring
          refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
          rw [h_fac]
          have htail := h_small_tail m hm_ge
          have h_coeff : (|c| * R)⁻¹ * η +
              (A / (|c| * R * |γ + β + ((m + 1 : ℕ) : ℝ)|) +
                B / (|c| * R ^ 2 * |γ + β + ((m + 1 : ℕ) : ℝ)|)) ≤ η := by
            dsimp [eps] at htail; linarith
          calc C * R ^ (m + 2) * ((|c| * R)⁻¹ * η +
                (A / (|c| * R * |γ + β + ((m + 1 : ℕ) : ℝ)|) +
                  B / (|c| * R ^ 2 * |γ + β + ((m + 1 : ℕ) : ℝ)|)))
              ≤ C * R ^ (m + 2) * η :=
                mul_le_mul_of_nonneg_left h_coeff (mul_nonneg hC0 (pow_nonneg hR0.le _))
            _ = C * η * R ^ (m + 2) := by ring
        have hq_next : |q (m + 2)| ≤ C * R ^ (m + 2) := by
          have hq_eq : q (m + 2) = q (m + 1) + d (m + 1) := by dsimp [d]; ring
          rw [hq_eq]
          refine (abs_add_le _ _).trans ?_
          calc |q (m + 1)| + |d (m + 1)|
              ≤ C * R ^ (m + 1) + C * η * R ^ (m + 2) := add_le_add hqm1 hd_next
            _ = C * R ^ (m + 2) * (R⁻¹ + η) := by
                rw [pow_succ _ (m + 1)]; field_simp [hR0.ne']
            _ ≤ C * R ^ (m + 2) * 1 :=
                mul_le_mul_of_nonneg_left hη_le (mul_nonneg hC0 (pow_nonneg hR0.le _))
            _ = C * R ^ (m + 2) := mul_one _
        exact ⟨hqm1, hq_next, hd_next⟩
  exact ⟨C, hC0, fun n ↦ (hind n).1⟩

private lemma summable_assocMeixnerPoly_second_genFun_term (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (hγβ : ∀ k : ℕ, γ + β + (k : ℝ) ≠ 0) (ht : |t| < 1) (hct : |c * t| < 1) :
    Summable (fun n : ℕ ↦
      (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + β) * (assocMeixnerPoly ℝ β c γ n).eval x) := by
  by_cases ht0 : t = 0
  · subst ht0
    refine (hasSum_single 0 fun n hn ↦ by simp [hn]).summable
  · have hct_pos : 0 < |c * t| := abs_pos.mpr (mul_ne_zero hc ht0)
    have hmax_lt : |c * t| * max 1 |c|⁻¹ < 1 := by
      rcases le_total 1 |c|⁻¹ with h | h
      · rw [max_eq_right h, abs_mul, mul_right_comm |c| |t| |c|⁻¹,
          mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]
        exact ht
      · rw [max_eq_left h, mul_one]; exact hct
    have hmax_lt_inv : max 1 |c|⁻¹ < |c * t|⁻¹ := by
      rw [← one_div |c * t|]
      exact (lt_div_iff₀' hct_pos).mpr hmax_lt
    let R : ℝ := (max 1 |c|⁻¹ + |c * t|⁻¹) / 2
    have hR1 : 1 < R := (le_max_left 1 |c|⁻¹).trans_lt (by dsimp [R]; linarith)
    have hRc : |c|⁻¹ < R := (le_max_right 1 |c|⁻¹).trans_lt (by dsimp [R]; linarith)
    have hctR : |c * t| * R < 1 := by
      have hR_lt : R < 1 / |c * t| := by rw [one_div]; dsimp [R]; linarith
      exact (lt_div_iff₀' hct_pos).mp hR_lt
    obtain ⟨C, hC0, hq⟩ := exists_assocMeixnerPoly_div_bound β x γ c hc hγβ hR1 hRc
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ C * (|c * t| * R) ^ n) ?_ ?_
    · exact (summable_geometric_of_lt_one (by positivity) hctR).mul_left C
    · intro n
      have h_eq : (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + β) *
            (assocMeixnerPoly ℝ β c γ n).eval x =
          (c * t) ^ n * ((assocMeixnerPoly ℝ β c γ n).eval x /
            (ascPochhammer ℝ n).eval (γ + β)) := by ring
      rw [h_eq, norm_mul, Real.norm_eq_abs, abs_pow, mul_pow, mul_comm C]
      calc |c * t| ^ n * |(assocMeixnerPoly ℝ β c γ n).eval x /
            (ascPochhammer ℝ n).eval (γ + β)|
          ≤ |c * t| ^ n * (C * R ^ n) := mul_le_mul_of_nonneg_left (hq n) (by positivity)
        _ = |c * t| ^ n * R ^ n * C := by ring

private lemma analyticAt_appellF1 (α β₁ β₂ σ : ℝ) {x₀ y₀ : ℝ}
    (hx₀ : |x₀| < 1) (hy₀ : |y₀| < 1) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ appellF1 α β₁ β₂ σ p.1 p.2) (x₀, y₀) := by
  let coordMonomial (k m : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ :=
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ)).compContinuousLinearMap
      (fun i : Fin k ↦ if (i : ℕ) < m then
        ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hcoord_apply : ∀ k m : ℕ, m ≤ k → ∀ p : ℝ × ℝ,
      coordMonomial k m (fun _ ↦ p) = p.1 ^ m * p.2 ^ (k - m) := by
    intro k m hmk p
    dsimp only [coordMonomial]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]
    have hfun : (fun i : Fin k ↦
        (if (i : ℕ) < m then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ) p) =
        fun i : Fin k ↦ if (i : ℕ) < m then p.1 else p.2 := by
      ext i; split_ifs <;> rfl
    rw [hfun]
    have hsplit : (∏ i : Fin k, if (i : ℕ) < m then p.1 else p.2) =
        (∏ _ ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < m), p.1) *
          (∏ _ ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ ((i : ℕ) < m)), p.2) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin k)))
        (p := fun i : Fin k ↦ (i : ℕ) < m)
        (f := fun i : Fin k ↦ if (i : ℕ) < m then p.1 else p.2)]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi' : (i : ℕ) < m := (Finset.mem_filter.mp hi).2
        split_ifs
        rfl
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi' : ¬ ((i : ℕ) < m) := (Finset.mem_filter.mp hi).2
        split_ifs
        rfl
    rw [hsplit, Finset.prod_const, Finset.prod_const]
    have hc1 : (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < m)).card = m := by
      calc (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < m)).card
          = ((Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < m)).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ = (Finset.range m).card := by
            congr 1
            ext j
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hj; exact ⟨⟨j, hj.trans_le hmk⟩, hj, rfl⟩
        _ = m := Finset.card_range m
    have hc2 : (Finset.univ.filter (fun i : Fin k ↦ ¬ ((i : ℕ) < m))).card = k - m := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (p := fun i : Fin k ↦ (i : ℕ) < m)
      rw [Finset.card_univ, Fintype.card_fin, hc1] at hsum
      omega
    rw [hc1, hc2]
  have hcoord_norm : ∀ k m : ℕ, ‖coordMonomial k m‖ ≤ 1 := by
    intro k m
    refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun v ↦ ?_
    dsimp only [coordMonomial]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one, Real.norm_eq_abs,
      Finset.abs_prod]
    rw [one_mul]
    gcongr with i _
    split_ifs
    · simp [Real.norm_eq_abs, Prod.norm_def]
    · simp [Real.norm_eq_abs, Prod.norm_def]
  let P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ := fun k ↦
    ∑ m ∈ range (k + 1), appellF1Coeff α β₁ β₂ σ 1 1 m (k - m) • coordMonomial k m
  have hP_apply : ∀ k : ℕ, ∀ p : ℝ × ℝ,
      P k (fun _ ↦ p) = ∑ m ∈ range (k + 1), appellF1Coeff α β₁ β₂ σ p.1 p.2 m (k - m) := by
    intro k p
    dsimp only [P]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [hcoord_apply k m (Nat.lt_succ_iff.mp (mem_range.mp hm)) p, appellF1Coeff_def,
      appellF1Coeff_def]
    simp only [one_pow, mul_one]; ring
  have hP_norm : ∀ k : ℕ,
      ‖P k‖ ≤ ∑ m ∈ range (k + 1), ‖appellF1Coeff α β₁ β₂ σ 1 1 m (k - m)‖ := by
    intro k
    dsimp only [P]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hcoord_norm k m)
  let r : ℝ := (max |x₀| |y₀| + 1) / 2
  have hr_pos : 0 < r := by
    have : 0 ≤ max |x₀| |y₀| := le_max_of_le_left (abs_nonneg x₀)
    dsimp [r]; linarith
  have hr_lt1 : r < 1 := by
    have : max |x₀| |y₀| < 1 := max_lt hx₀ hy₀
    dsimp [r]; linarith
  have hxy_lt_r : max |x₀| |y₀| < r := by
    have : max |x₀| |y₀| < 1 := max_lt hx₀ hy₀
    dsimp [r]; linarith
  let antiEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.1, s.1 - s.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      left_inv := fun ⟨k, ⟨m, hm⟩⟩ ↦ by
        have h : m + (k - m) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hm)
        exact Sigma.ext h ((Fin.heq_ext_iff (congrArg Nat.succ h)).mpr rfl)
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  have hsum_r : Summable (fun k : ℕ ↦ ‖P k‖ * r ^ k) := by
    have hF : Summable (fun p : ℕ × ℕ ↦ ‖appellF1Coeff α β₁ β₂ σ r r p.1 p.2‖) :=
      summable_norm_appellF1Coeff α β₁ β₂ σ
        (by rw [abs_of_pos hr_pos]; exact hr_lt1) (by rw [abs_of_pos hr_pos]; exact hr_lt1)
    have hsig : Summable (fun s : Σ k : ℕ, Fin (k + 1) ↦
        ‖appellF1Coeff α β₁ β₂ σ r r s.2.1 (s.1 - s.2.1)‖) :=
      (Equiv.summable_iff antiEquiv).mpr hF
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)] at hsig
    have hmaj : Summable (fun k : ℕ ↦
        ∑ m ∈ range (k + 1), ‖appellF1Coeff α β₁ β₂ σ 1 1 m (k - m)‖ * r ^ k) := by
      refine hsig.2.congr fun k ↦ ?_
      rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun m ↦ ‖appellF1Coeff α β₁ β₂ σ r r m (k - m)‖)
        (k + 1)]
      refine sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
      rw [appellF1Coeff_def, appellF1Coeff_def, one_pow, one_pow, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
        abs_of_pos hr_pos, mul_assoc _ (r ^ m) (r ^ (k - m)), ← pow_add, Nat.add_sub_cancel' hmk]
    refine hmaj.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hP_norm k) (by positivity)
  let rNN : NNReal := ⟨r, hr_pos.le⟩
  have hr_nn : (rNN : ENNReal) ≤ P.radius := by
    refine P.le_radius_of_tendsto (l := 0) ?_
    have h0 := hsum_r.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at h0
    exact h0
  have hball : HasFPowerSeriesOnBall (fun p : ℝ × ℝ ↦ appellF1 α β₁ β₂ σ p.1 p.2) P 0
      (rNN : ENNReal) :=
    { r_le := hr_nn
      r_pos := ENNReal.coe_pos.mpr hr_pos
      hasSum := fun {p} hp ↦ by
        rw [zero_add]
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Prod.norm_def] at hp
        have hp_lt : max ‖p.1‖ ‖p.2‖ < r :=
          (ENNReal.ofReal_lt_coe_iff (by positivity : 0 ≤ max ‖p.1‖ ‖p.2‖)).mp hp
        have hp1 : |p.1| < 1 := ((le_max_left _ _).trans_lt hp_lt).trans hr_lt1
        have hp2 : |p.2| < 1 := ((le_max_right _ _).trans_lt hp_lt).trans hr_lt1
        have hF := summable_norm_appellF1Coeff α β₁ β₂ σ hp1 hp2
        have hsig : Summable (fun s : Σ k : ℕ, Fin (k + 1) ↦
            ‖appellF1Coeff α β₁ β₂ σ p.1 p.2 s.2.1 (s.1 - s.2.1)‖) :=
          (Equiv.summable_iff antiEquiv).mpr hF
        rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)] at hsig
        have hsum_maj : Summable (fun k : ℕ ↦
            ∑ m ∈ range (k + 1), ‖appellF1Coeff α β₁ β₂ σ p.1 p.2 m (k - m)‖) := by
          refine hsig.2.congr fun k ↦ ?_
          rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun m ↦
            ‖appellF1Coeff α β₁ β₂ σ p.1 p.2 m (k - m)‖) (k + 1)]
        have hsum_k : Summable (fun k : ℕ ↦ P k (fun _ ↦ p)) :=
          hsum_maj.of_norm_bounded fun k ↦ by
            rw [hP_apply]; exact norm_sum_le _ _
        have hsig_val : HasSum (fun s : Σ k : ℕ, Fin (k + 1) ↦
            appellF1Coeff α β₁ β₂ σ p.1 p.2 s.2.1 (s.1 - s.2.1))
            (∑' q : ℕ × ℕ, appellF1Coeff α β₁ β₂ σ p.1 p.2 q.1 q.2) :=
          (Equiv.hasSum_iff antiEquiv).mpr hF.of_norm.hasSum
        rw [hsum_k.hasSum_iff, appellF1_def, ← hsig_val.tsum_eq,
          hsig_val.summable.tsum_sigma' (fun _ ↦ Summable.of_finite)]
        refine tsum_congr fun k ↦ ?_
        rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun m ↦
          appellF1Coeff α β₁ β₂ σ p.1 p.2 m (k - m)) (k + 1), hP_apply k p] }
  have hmem : (x₀, y₀) ∈ Metric.eball (0 : ℝ × ℝ) (rNN : ENNReal) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Prod.norm_def,
      ENNReal.ofReal_lt_coe_iff (by positivity)]
    simp only [Real.norm_eq_abs]
    exact hxy_lt_r
  exact hball.analyticAt_of_mem hmem

/-- Second generating function (`HasSum` form) of the associated Meixner polynomials in terms of
Appell's `F₁` (Theorem 2.1, `(2.19)`), valid on the maximal convergence region
`c ≠ 0`, `∀ k, γ + β + k ≠ 0`, `|t| < 1`, `|c * t| < 1`, and `|t * (1 - c) / (1 - c * t)| < 1`. -/
theorem hasSum_assocMeixnerPoly_second_genFun_appellF1 (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (hγβ : ∀ k : ℕ, γ + β + (k : ℝ) ≠ 0) (ht : |t| < 1) (hct : |c * t| < 1)
    (ht_arg : |t * (1 - c) / (1 - c * t)| < 1) :
    HasSum (fun n : ℕ ↦
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + β) * (assocMeixnerPoly ℝ β c γ n).eval x)
      ((1 - c * t)⁻¹ * appellF1 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t))) := by
  let a : ℕ → ℝ := fun n ↦
    c ^ n / (ascPochhammer ℝ n).eval (γ + β) * (assocMeixnerPoly ℝ β c γ n).eval x
  let f : ℝ → ℝ := fun z ↦ ∑' n : ℕ, a n * z ^ n
  let g : ℝ → ℝ := fun z ↦ (1 - c * z)⁻¹ * appellF1 1 γ (-x) (γ + β) z (z * (1 - c) / (1 - c * z))
  let S : Set ℝ := {z : ℝ | |z| < 1 ∧ |c * z| < 1 ∧ |z * (1 - c) / (1 - c * z)| < 1}
  have hS_conv : Convex ℝ S := by
    have hS_eq : S =
        Set.Ioo (-1 : ℝ) 1 ∩ {z : ℝ | -1 < c * z ∧ c * z < 1} ∩
          {z : ℝ | (2 * c - 1) * z < 1} := by
      ext z
      dsimp only [S]
      simp only [Set.mem_inter_iff, Set.mem_Ioo]
      change (|z| < 1 ∧ |c * z| < 1 ∧ |z * (1 - c) / (1 - c * z)| < 1) ↔
        ((-1 < z ∧ z < 1) ∧ (-1 < c * z ∧ c * z < 1)) ∧ (2 * c - 1) * z < 1
      constructor
      · rintro ⟨hz, hcz, harg⟩
        rw [abs_lt] at hz hcz
        have hpos : 0 < 1 - c * z := by linarith [hcz.2]
        rw [abs_div, abs_of_pos hpos, div_lt_one hpos, abs_lt] at harg
        refine ⟨⟨hz, hcz⟩, by linarith [harg.1]⟩
      · rintro ⟨⟨hz, hcz⟩, h2c⟩
        have hpos : 0 < 1 - c * z := by linarith [hcz.2]
        refine ⟨abs_lt.mpr hz, abs_lt.mpr hcz, ?_⟩
        rw [abs_div, abs_of_pos hpos, div_lt_one hpos, abs_lt]
        exact ⟨by linarith [h2c], by linarith [hz.2, hcz.2]⟩
    rw [hS_eq]
    refine ((convex_Ioo (-1 : ℝ) 1).inter ?_).inter ?_
    · intro u hu v hv a b ha hb hab
      change -1 < c * (a • u + b • v) ∧ c * (a • u + b • v) < 1
      simp only [smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      · constructor
        · have h1 := mul_lt_mul_of_pos_left hu.1 ha_pos
          have h2 := mul_le_mul_of_nonneg_left hv.1.le hb
          nlinarith
        · have h1 := mul_lt_mul_of_pos_left hu.2 ha_pos
          have h2 := mul_le_mul_of_nonneg_left hv.2.le hb
          nlinarith
    · intro u hu v hv a b ha hb hab
      change (2 * c - 1) * (a • u + b • v) < 1
      simp only [smul_eq_mul]
      have hu' : (2 * c - 1) * u < 1 := hu
      have hv' : (2 * c - 1) * v < 1 := hv
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have h1 := mul_lt_mul_of_pos_left hu' ha_pos
        have h2 := mul_le_mul_of_nonneg_left hv'.le hb
        nlinarith
  have hf_sum : ∀ z : ℝ, |z| < 1 → |c * z| < 1 →
      HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) := fun z hz hcz ↦ by
    have hs := summable_assocMeixnerPoly_second_genFun_term β x hc hγβ hz hcz
    have hs' : Summable (fun n : ℕ ↦ a n * z ^ n) := hs.congr fun n ↦ by dsimp [a]; ring
    exact hs'.hasSum
  have hf_anal : AnalyticOnNhd ℝ f S := by
    intro z₀ hz₀
    obtain ⟨hz₀1, hcz₀1, _⟩ := hz₀
    let r₀ : ℝ := min 1 |c|⁻¹
    have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (inv_pos.mpr (abs_pos.mpr hc))
    have hz₀_lt : |z₀| < r₀ := by
      refine lt_min hz₀1 ?_
      rw [← one_div]
      exact (lt_div_iff₀' (abs_pos.mpr hc)).mpr (by rwa [← abs_mul])
    let r : ℝ := (|z₀| + r₀) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith [abs_nonneg z₀]
    have hr_lt : r < r₀ := by dsimp [r]; linarith
    have hz₀_lt_r : |z₀| < r := by dsimp [r]; linarith
    let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
    let rNN : NNReal := ⟨r, hr_pos.le⟩
    have hr_le : (rNN : ENNReal) ≤ p.radius := by
      refine p.le_radius_of_tendsto (l := 0) ?_
      have hr_lt_inv : r < 1 / |c| := by
        rw [one_div]; exact hr_lt.trans_le (min_le_right _ _)
      have hsr := (hf_sum r (by rw [abs_of_pos hr_pos]; exact hr_lt.trans_le (min_le_left _ _))
        (by
          rw [abs_mul, abs_of_pos hr_pos]
          exact (lt_div_iff₀' (abs_pos.mpr hc)).mp hr_lt_inv)).summable
      refine (show Tendsto (fun n : ℕ ↦ ‖a n * r ^ n‖) atTop (𝓝 0) by
        simpa [Nat.cofinite_eq_atTop] using hsr.tendsto_cofinite_zero.norm).congr fun n ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hr_pos.le, FormalMultilinearSeries.ofScalars_norm]
      rfl
    have hball : HasFPowerSeriesOnBall f p 0 (rNN : ENNReal) :=
      { r_le := hr_le
        r_pos := ENNReal.coe_pos.mpr hr_pos
        hasSum := fun {w} hw ↦ by
          rw [zero_add]
          rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs] at hw
          have hw_lt : |w| < r := (ENNReal.ofReal_lt_coe_iff (abs_nonneg w)).mp hw
          have hw1 : |w| < 1 := hw_lt.trans (hr_lt.trans_le (min_le_left _ _))
          have hcw1 : |c * w| < 1 := by
            have hw_lt_inv : |w| < 1 / |c| := by
              rw [one_div]; exact hw_lt.trans (hr_lt.trans_le (min_le_right _ _))
            rw [abs_mul]
            exact (lt_div_iff₀' (abs_pos.mpr hc)).mp hw_lt_inv
          refine (hf_sum w hw1 hcw1).congr_fun fun n ↦ ?_
          simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
    have hmem : z₀ ∈ Metric.eball (0 : ℝ) (rNN : ENNReal) := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs,
        ENNReal.ofReal_lt_coe_iff (abs_nonneg z₀)]
      exact hz₀_lt_r
    exact hball.analyticAt_of_mem hmem
  have hg_anal : AnalyticOnNhd ℝ g S := by
    intro z₀ hz₀
    obtain ⟨hz₀1, hcz₀1, harg₀⟩ := hz₀
    have hden_ne : 1 - c * z₀ ≠ 0 := by linarith [(abs_lt.mp hcz₀1).2]
    have hden_anal : AnalyticAt ℝ (fun z : ℝ ↦ 1 - c * z) z₀ :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hinv_anal : AnalyticAt ℝ (fun z : ℝ ↦ (1 - c * z)⁻¹) z₀ := hden_anal.inv hden_ne
    have hv_anal : AnalyticAt ℝ (fun z : ℝ ↦ z * (1 - c) / (1 - c * z)) z₀ :=
      (analyticAt_id.mul analyticAt_const).div hden_anal hden_ne
    have hpair_anal : AnalyticAt ℝ (fun z : ℝ ↦ (z, z * (1 - c) / (1 - c * z))) z₀ :=
      analyticAt_id.prod hv_anal
    have hF1_anal : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ appellF1 1 γ (-x) (γ + β) p.1 p.2)
        (z₀, z₀ * (1 - c) / (1 - c * z₀)) :=
      analyticAt_appellF1 1 γ (-x) (γ + β) hz₀1 harg₀
    exact hinv_anal.mul
      (AnalyticAt.comp (f := fun z : ℝ ↦ (z, z * (1 - c) / (1 - c * z)))
        hF1_anal hpair_anal)
  have h0_mem : (0 : ℝ) ∈ S := by simp [S]
  have hev : f =ᶠ[𝓝 (0 : ℝ)] g := by
    let δ : ℝ := min (1 / 2) (min ((2 * (|c| + 1))⁻¹) ((2 * (|1 - c| + 1))⁻¹))
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with z hz
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
    have hz1 : |z| < 1 := hz.trans_le ((min_le_left _ _).trans (by norm_num))
    have hcz_half : |c * z| < 1 / 2 := by
      have hz_c : |z| < (2 * (|c| + 1))⁻¹ :=
        hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      rw [abs_mul]
      calc |c| * |z| < |c| * (2 * (|c| + 1))⁻¹ :=
            mul_lt_mul_of_pos_left hz_c (abs_pos.mpr hc)
        _ ≤ (|c| + 1) * (2 * (|c| + 1))⁻¹ := by
            gcongr; linarith
        _ = 1 / 2 := by
            have hne : |c| + 1 ≠ 0 := by positivity
            field_simp [hne]
    have hcz1 : |c * z| < 1 := by linarith
    have hz_arg : |z * (1 - c)| / (1 - |c * z|) < 1 := by
      have hz_1c : |z| < (2 * (|1 - c| + 1))⁻¹ :=
        hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hnum : |z * (1 - c)| < 1 / 2 := by
        rw [abs_mul]
        calc |z| * |1 - c| ≤ |z| * (|1 - c| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg z)
          _ < (2 * (|1 - c| + 1))⁻¹ * (|1 - c| + 1) :=
              mul_lt_mul_of_pos_right hz_1c (by positivity)
          _ = 1 / 2 := by
              have hne : |1 - c| + 1 ≠ 0 := by positivity
              field_simp [hne]
      rw [div_lt_one (by linarith)]
      linarith
    have hsmall := hasSum_assocMeixnerPoly_second_genFun_appellF1_small β x hc hγβ hz1 hcz1 hz_arg
    have hfz := hf_sum z hz1 hcz1
    exact hfz.unique (hsmall.congr_fun fun n ↦ by dsimp [a]; ring)
  have heq_t := hf_anal.eqOn_of_preconnected_of_eventuallyEq hg_anal hS_conv.isPreconnected
    h0_mem hev ⟨ht, hct, ht_arg⟩
  dsimp only [g] at heq_t
  rw [← heq_t]
  exact (hf_sum t ht hct).congr_fun fun n ↦ by dsimp [a]; ring

/-- `tsum` form of the second generating function of AMPs (Theorem 2.1, `(2.19)`). -/
theorem tsum_assocMeixnerPoly_second_genFun_appellF1 (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (hγβ : ∀ k : ℕ, γ + β + (k : ℝ) ≠ 0) (ht : |t| < 1) (hct : |c * t| < 1)
    (ht_arg : |t * (1 - c) / (1 - c * t)| < 1) :
    (∑' n : ℕ,
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + β) * (assocMeixnerPoly ℝ β c γ n).eval x) =
      (1 - c * t)⁻¹ * appellF1 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t)) :=
  (hasSum_assocMeixnerPoly_second_genFun_appellF1 β x hc hγβ ht hct ht_arg).tsum_eq

/-- Second generating function (`HasSum` form) of AMPs when `0 ≤ c * t < 1`. -/
theorem hasSum_assocMeixnerPoly_second_genFun_appellF1_of_nonneg (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (hγβ : ∀ k : ℕ, γ + β + (k : ℝ) ≠ 0) (ht : |t| < 1) (hct0 : 0 ≤ c * t) (hct1 : c * t < 1)
    (ht_arg : |t * (1 - c) / (1 - c * t)| < 1) :
    HasSum (fun n : ℕ ↦
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + β) * (assocMeixnerPoly ℝ β c γ n).eval x)
      ((1 - c * t)⁻¹ * appellF1 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t))) :=
  hasSum_assocMeixnerPoly_second_genFun_appellF1 β x hc hγβ ht (by rwa [abs_of_nonneg hct0]) ht_arg

/-- `tsum` form of `hasSum_assocMeixnerPoly_second_genFun_appellF1_of_nonneg`. -/
theorem tsum_assocMeixnerPoly_second_genFun_appellF1_of_nonneg (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (hγβ : ∀ k : ℕ, γ + β + (k : ℝ) ≠ 0) (ht : |t| < 1) (hct0 : 0 ≤ c * t) (hct1 : c * t < 1)
    (ht_arg : |t * (1 - c) / (1 - c * t)| < 1) :
    (∑' n : ℕ,
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + β) * (assocMeixnerPoly ℝ β c γ n).eval x) =
      (1 - c * t)⁻¹ * appellF1 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t)) :=
  (hasSum_assocMeixnerPoly_second_genFun_appellF1_of_nonneg β x hc hγβ ht hct0 hct1 ht_arg).tsum_eq

/-- Repaired classical Meixner generating function (`HasSum` form, Theorem 2.1,
`(2.20)`) with the required $(\beta)_n$ denominator on the maximal convergence region
`|t| < 1`, `|t / c| < 1`, `|t * (1 - c) / (c * (1 - t))| < 1`, obtained by specializing
`hasSum_assocMeixnerPoly_second_genFun_appellF1` at $\gamma = 0$ and $t \mapsto t / c$. -/
theorem hasSum_meixnerPoly_second_genFun (β x : ℝ) {c t : ℝ} (hc : c ≠ 0)
    (hβ : ∀ k : ℕ, β + (k : ℝ) ≠ 0) (ht : |t| < 1) (htc : |t / c| < 1)
    (ht_arg : |t * (1 - c) / (c * (1 - t))| < 1) :
    HasSum (fun n : ℕ ↦ (meixnerPoly ℝ β c n).eval x / (ascPochhammer ℝ n).eval β * t ^ n)
      ((1 - t)⁻¹ * ordinaryHypergeometric 1 (-x) β (t * (1 - c) / (c * (1 - t)))) := by
  have h0β : ∀ k : ℕ, (0 : ℝ) + β + (k : ℝ) ≠ 0 := fun k ↦ by simpa using hβ k
  have hct : |c * (t / c)| < 1 := by rwa [mul_div_cancel₀ _ hc]
  have h1t : 1 - t ≠ 0 := by linarith [(abs_lt.mp ht).2]
  have hrhs_arg : (t / c) * (1 - c) / (1 - c * (t / c)) = t * (1 - c) / (c * (1 - t)) := by
    rw [mul_div_cancel₀ _ hc]; field_simp [hc, h1t]
  have harg : |(t / c) * (1 - c) / (1 - c * (t / c))| < 1 := by rwa [hrhs_arg]
  have h := hasSum_assocMeixnerPoly_second_genFun_appellF1 β x (γ := 0) (t := t / c)
    hc h0β htc hct harg
  rw [mul_div_cancel₀ _ hc, zero_add,
    show (t / c) * (1 - c) / (1 - t) = t * (1 - c) / (c * (1 - t)) by field_simp [hc, h1t],
    appellF1_zero_beta1] at h
  refine h.congr_fun fun n ↦ ?_
  rw [meixnerPoly_def]; ring

/-- `tsum` form of the repaired classical Meixner generating function (`(2.20)`). -/
theorem tsum_meixnerPoly_second_genFun (β x : ℝ) {c t : ℝ} (hc : c ≠ 0)
    (hβ : ∀ k : ℕ, β + (k : ℝ) ≠ 0) (ht : |t| < 1) (htc : |t / c| < 1)
    (ht_arg : |t * (1 - c) / (c * (1 - t))| < 1) :
    (∑' n : ℕ, (meixnerPoly ℝ β c n).eval x / (ascPochhammer ℝ n).eval β * t ^ n) =
      (1 - t)⁻¹ * ordinaryHypergeometric 1 (-x) β (t * (1 - c) / (c * (1 - t))) :=
  (hasSum_meixnerPoly_second_genFun β x hc hβ ht htc ht_arg).tsum_eq

/-- Repaired classical Meixner generating function (`HasSum` form) for `0 ≤ t < 1`. -/
theorem hasSum_meixnerPoly_second_genFun_of_nonneg (β x : ℝ) {c t : ℝ} (hc : c ≠ 0)
    (hβ : ∀ k : ℕ, β + (k : ℝ) ≠ 0) (ht0 : 0 ≤ t) (ht1 : t < 1) (htc : |t / c| < 1)
    (ht_arg : |t * (1 - c) / (c * (1 - t))| < 1) :
    HasSum (fun n : ℕ ↦ (meixnerPoly ℝ β c n).eval x / (ascPochhammer ℝ n).eval β * t ^ n)
      ((1 - t)⁻¹ * ordinaryHypergeometric 1 (-x) β (t * (1 - c) / (c * (1 - t)))) :=
  hasSum_meixnerPoly_second_genFun β x hc hβ (by rwa [abs_of_nonneg ht0]) htc ht_arg

/-- `tsum` form of `hasSum_meixnerPoly_second_genFun_of_nonneg`. -/
theorem tsum_meixnerPoly_second_genFun_of_nonneg (β x : ℝ) {c t : ℝ} (hc : c ≠ 0)
    (hβ : ∀ k : ℕ, β + (k : ℝ) ≠ 0) (ht0 : 0 ≤ t) (ht1 : t < 1) (htc : |t / c| < 1)
    (ht_arg : |t * (1 - c) / (c * (1 - t))| < 1) :
    (∑' n : ℕ, (meixnerPoly ℝ β c n).eval x / (ascPochhammer ℝ n).eval β * t ^ n) =
      (1 - t)⁻¹ * ordinaryHypergeometric 1 (-x) β (t * (1 - c) / (c * (1 - t))) :=
  (hasSum_meixnerPoly_second_genFun_of_nonneg β x hc hβ ht0 ht1 htc ht_arg).tsum_eq

end SecondGeneratingFunction

/-! ### Subsection 2.5: Counterexamples for `(1.3)` and Theorem 2.1 -/

section SecondGeneratingFunctionCounterexamples

/-- Counterexample showing that the `γ ≥ 0` hypothesis stated for `(1.3)`
cannot include `γ = 0` literally without passing to the `γ → 0⁺` limit or using the Appell `F₁`
series `(2.14)`: at `γ = 0`, `β = 1`, `c = 1 / 2`, `x = 0`, `t = 1 / 2`, all stated
conditions `0 < β`, `0 ≤ γ`, `c ≠ 1`, `|t| < 1`, and `|c * t| < 1` hold, yet the Euler integrand
`u ↦ u ^ (-1 : ℝ) * (1 - 1 / 4 * u) ^ 0 * (1 - 1 / 2 * u) ^ (-1 : ℝ)` is not
`IntervalIntegrable` on `0..1`, so the totalized RHS vanishes while the generating series has sum
`4 / 3 ≠ 0`. -/
theorem assocMeixner_genFun_integral_zero_gamma_counterexample :
    let β : ℝ := 1
    let c : ℝ := 1 / 2
    let γ : ℝ := 0
    let x : ℝ := 0
    let t : ℝ := 1 / 2
    0 < β ∧ 0 ≤ γ ∧ c ≠ 1 ∧ c ≠ 0 ∧ |t| < 1 ∧ |c * t| < 1 ∧
      ¬ IntervalIntegrable (fun u : ℝ ↦
          u ^ (γ - 1) * (1 - c * t * u) ^ (x + β - 1) * (1 - t * u) ^ (-x - 1)) volume 0 1 ∧
      γ * (1 - c * t) ^ (-β - x) * (1 - t) ^ x *
          (∫ u in (0 : ℝ)..1,
            u ^ (γ - 1) * (1 - c * t * u) ^ (x + β - 1) * (1 - t * u) ^ (-x - 1)) = 0 ∧
      HasSum (fun n : ℕ ↦
          (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + 1) * (assocMeixnerPoly ℝ β c γ n).eval x)
        (4 / 3) := by
  dsimp only
  refine ⟨by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by simp, ?_⟩
  · intro hint
    have hnot : ¬ IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 1 := by
      rw [intervalIntegrable_inv_iff]; norm_num
    apply hnot
    refine hint.mono_fun (ContinuousOn.aestronglyMeasurable (continuousOn_inv₀.mono fun u hu ↦ ?_)
        measurableSet_uIoc) ?_
    · rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.mem_Ioc] at hu
      exact ne_of_gt hu.1
    · rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      change ∀ᵐ u ∂volume.restrict (Set.Ioc 0 1), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun u hu ↦ ?_
      rw [Set.mem_Ioc] at hu
      have hu_pos : 0 < u := hu.1
      have hu_le : u ≤ 1 := hu.2
      have h1 : (1 - (1 / 2 : ℝ) * u) ^ (-(0 : ℝ) - 1) = (1 - (1 / 2 : ℝ) * u)⁻¹ := by
        rw [show -(0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one]
      have h2 : (1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) * u) ^ ((0 : ℝ) + 1 - 1) = 1 := by
        rw [show (0 : ℝ) + 1 - 1 = 0 by ring, Real.rpow_zero]
      have h3 : u ^ ((0 : ℝ) - 1) = u⁻¹ := by
        rw [show (0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one]
      have hden_pos : 0 < 1 - (1 / 2 : ℝ) * u := by linarith
      have hden_le : 1 - (1 / 2 : ℝ) * u ≤ 1 := by linarith
      have hinv_ge : 1 ≤ (1 - (1 / 2 : ℝ) * u)⁻¹ := one_le_inv_iff₀.mpr ⟨hden_pos, hden_le⟩
      dsimp only
      rw [h3, h2, h1, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hu_pos.le),
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hu_pos.le) (inv_nonneg.mpr hden_pos.le))]
      exact le_mul_of_one_le_right (inv_nonneg.mpr hu_pos.le) hinv_ge
  · have h := hasSum_assocMeixnerPoly_genFun_appellF1 1 0 (γ := 0) (c := 1 / 2) (t := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (fun k ↦ by positivity)
    rw [appellF1_zero_first] at h
    norm_num at h
    refine h.congr_fun fun n ↦ ?_
    norm_num

private lemma ascPochhammer_eval_two_eq (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1)! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]
    push_cast; ring

/-- Counterexample showing that the stated domain condition `|t| < min 1 c⁻¹` in Theorem 2.1
(`(2.19)`) does not imply `|t * (1 - c) / (1 - c * t)| < 1` when `c > 1`: at `c = 3`,
`t = 1 / 4`, `β = 1`, `γ = 1`, `x = -1`, all stated conditions hold while
`|t * (1 - c) / (1 - c * t)| = 2 > 1` and the Appell `F₁` double series diverges. -/
theorem assocMeixner_second_genFun_diverges_counterexample :
    let c : ℝ := 3
    let t : ℝ := 1 / 4
    let β : ℝ := 1
    let γ : ℝ := 1
    let x : ℝ := -1
    0 < c ∧ c ≠ 1 ∧ 0 < γ ∧ 0 < γ + β ∧ |t| < min 1 c⁻¹ ∧
      1 < |t * (1 - c) / (1 - c * t)| ∧
      ¬ Summable (fun p : ℕ × ℕ ↦
        appellF1Coeff 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t)) p.1 p.2) := by
  dsimp only
  have h2pow_ge : ∀ n : ℕ, (n : ℝ) + 1 ≤ 2 ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ m ih =>
      have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      rw [pow_succ]; push_cast; linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun hF1 ↦ ?_⟩
  have hrow : Summable (fun n : ℕ ↦
      appellF1Coeff 1 1 (-(-1 : ℝ)) (1 + 1) (1 / 4)
        ((1 / 4 : ℝ) * (1 - 3) / (1 - 3 * (1 / 4))) 0 n) :=
    hF1.comp_injective (Prod.mk_right_injective 0)
  have hge1 : ∀ n : ℕ,
      1 ≤ ‖appellF1Coeff 1 1 (-(-1 : ℝ)) (1 + 1) (1 / 4)
        ((1 / 4 : ℝ) * (1 - 3) / (1 - 3 * (1 / 4))) 0 n‖ := by
    intro n
    have hval : appellF1Coeff 1 1 (-(-1 : ℝ)) (1 + 1) (1 / 4)
          ((1 / 4 : ℝ) * (1 - 3) / (1 - 3 * (1 / 4))) 0 n =
        (-2 : ℝ) ^ n / ((n : ℝ) + 1) := by
      rw [appellF1Coeff_def, zero_add, neg_neg, show (1 : ℝ) + 1 = 2 by norm_num,
        show (1 / 4 : ℝ) * (1 - 3) / (1 - 3 * (1 / 4)) = -2 by norm_num,
        ascPochhammer_zero, Polynomial.eval_one, mul_one, Nat.factorial_zero, Nat.cast_one,
        pow_zero, mul_one, ascPochhammer_eval_one ℝ n, ascPochhammer_eval_two_eq n,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hnf, hn1]
    rw [hval, Real.norm_eq_abs, abs_div, abs_pow, show |(-2 : ℝ)| = 2 by norm_num,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), one_le_div (by positivity)]
    exact h2pow_ge n
  have ht0 := hrow.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at ht0
  obtain ⟨N, hN⟩ := ht0 (1 / 2) (by norm_num)
  have hlt := hN N le_rfl
  rw [dist_zero_right] at hlt
  linarith [hge1 N]

/-- Counterexample showing that omitting the `1 / (β)_n` denominator in `(2.20)`
(Theorem 2.1) yields a factorially divergent series: at `β = 2`, `c = 1 / 2`, `x = 0`, `t = 1 / 4`,
all domain conditions hold and the corrected series with `1 / (β)_n` has sum `4 / 3`, whereas
`M_n(0; 2, 1/2) = (n + 1)!` and `∑' n, M_n(0; 2, 1/2) * (1 / 4)^n` is not `Summable`. -/
theorem meixner_second_genFun_missing_pochhammer_counterexample :
    let β : ℝ := 2
    let c : ℝ := 1 / 2
    let x : ℝ := 0
    let t : ℝ := 1 / 4
    c ≠ 0 ∧ 0 < β ∧ |t| < 1 ∧ |t / c| < 1 ∧ |t * (1 - c) / (c * (1 - t))| < 1 ∧
      HasSum (fun n : ℕ ↦ (meixnerPoly ℝ β c n).eval x / (ascPochhammer ℝ n).eval β * t ^ n)
        (4 / 3) ∧
      ¬ Summable (fun n : ℕ ↦ (meixnerPoly ℝ β c n).eval x * t ^ n) := by
  dsimp only
  have heval : ∀ n : ℕ,
      (meixnerPoly ℝ 2 (1 / 2) n).eval 0 = (ascPochhammer ℝ n).eval 2 := fun n ↦ by
    rw [eval_meixnerPoly_eq_sum_choose_inv ℝ 2 0 n (by norm_num), sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [ascPochhammer_ne_zero_eval_zero ℝ hk]
    · intro hnot
      exact (hnot (mem_range.mpr (Nat.succ_pos n))).elim
  have hfact_ge : ∀ m : ℕ, 4 ^ (m + 6) ≤ ((m + 7)! : ℝ) := fun m ↦ by
    induction m with
    | zero => norm_num [Nat.factorial]
    | succ k ih =>
      have hk : (4 : ℝ) ≤ ((k + 8 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [show k + 1 + 6 = (k + 6) + 1 by omega, pow_succ,
        show k + 1 + 7 = (k + 7) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        mul_comm ((k + 7 + 1 : ℕ) : ℝ)]
      exact mul_le_mul ih hk (by norm_num) (by positivity)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, fun hsum ↦ ?_⟩
  · have hgeom : HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) (4 / 3) := by
      have hg := hasSum_geometric_of_abs_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      rwa [show (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num] at hg
    refine hgeom.congr_fun fun n ↦ ?_
    have hne : (ascPochhammer ℝ n).eval (2 : ℝ) ≠ 0 := by
      rw [ascPochhammer_eval_two_eq]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [heval, div_self hne, one_mul]
  · have hge1 : ∀ m : ℕ,
        1 ≤ ‖(meixnerPoly ℝ 2 (1 / 2) (m + 6)).eval 0 * (1 / 4 : ℝ) ^ (m + 6)‖ := fun m ↦ by
      rw [heval, ascPochhammer_eval_two_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hpow : (1 / 4 : ℝ) ^ (m + 6) = (4 ^ (m + 6))⁻¹ := by
        rw [one_div, inv_pow]
      rw [hpow, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact hfact_ge m
    have ht0 := (hsum.comp_injective (add_left_injective 6)).tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht0
    obtain ⟨N, hN⟩ := ht0 (1 / 2) (by norm_num)
    have hlt := hN N le_rfl
    rw [dist_zero_right] at hlt
    dsimp only [Function.comp_apply] at hlt
    linarith [hge1 N]

end SecondGeneratingFunctionCounterexamples

end Papers.arxiv_2306_05371
