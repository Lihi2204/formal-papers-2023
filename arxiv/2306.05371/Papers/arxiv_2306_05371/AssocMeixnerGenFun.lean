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

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# First and Second Generating Functions of Associated Meixner Polynomials

This module formalizes under standard Lean axioms the two generating functions for the associated
Meixner polynomials $\mathscr{M}_n(x; \beta, c, \gamma)$ from Section 2 (with Section 7 proofs) of
Khalid Ahbli, *New results on the associated Meixner, Charlier, Laguerre, and Krawtchouk
polynomials* (`arXiv:2306.05371v1`), together with concrete real counterexamples documenting the
convergence-domain and normalization refinements for Theorem 2.1.

## Main declarations

* `Papers.«arxiv-2306.05371».hasSum_assocMeixnerPoly_genFun_appellF1`,
  `Papers.«arxiv-2306.05371».tsum_assocMeixnerPoly_genFun_appellF1`: first generating function in
  terms of Appell's $F_1$ (`\eqref{gen_AMP}`).
* `Papers.«arxiv-2306.05371».hasSum_assocMeixnerPoly_genFun_integral`,
  `Papers.«arxiv-2306.05371».tsum_assocMeixnerPoly_genFun_integral`: Ismail–Letessier–Valent
  Euler integral representation of the first generating function (`\eqref{int_repr_gener_AMP}`).
* `Papers.«arxiv-2306.05371».hasSum_assocMeixnerPoly_second_genFun_appellF1`,
  `Papers.«arxiv-2306.05371».tsum_assocMeixnerPoly_second_genFun_appellF1`,
  `Papers.«arxiv-2306.05371».hasSum_assocMeixnerPoly_second_genFun_appellF1_of_nonneg`,
  `Papers.«arxiv-2306.05371».tsum_assocMeixnerPoly_second_genFun_appellF1_of_nonneg`: second
  generating function in terms of Appell's $F_1$ (Theorem 2.1, `\eqref{gen2_AMP}`).
* `Papers.«arxiv-2306.05371».hasSum_meixnerPoly_second_genFun`,
  `Papers.«arxiv-2306.05371».tsum_meixnerPoly_second_genFun`,
  `Papers.«arxiv-2306.05371».hasSum_meixnerPoly_second_genFun_of_nonneg`,
  `Papers.«arxiv-2306.05371».tsum_meixnerPoly_second_genFun_of_nonneg`: classical Meixner
  $\gamma = 0$ specialization (`\eqref{gener2_MPP}`) with the $(\beta)_n$ normalization.
* `Papers.«arxiv-2306.05371».assocMeixner_second_genFun_diverges_counterexample`,
  `Papers.«arxiv-2306.05371».meixner_second_genFun_missing_pochhammer_counterexample`: concrete
  counterexamples for the omitted Appell argument bound and the missing $(\beta)_n$ denominator.

## Source correspondence

Source file: `main.tex` (`arXiv:2306.05371v1`), Sections 2 and 7:
* `\eqref{int_repr_gener_AMP}` and `\eqref{gen_AMP}` (lines 303–330):
  `hasSum_assocMeixnerPoly_genFun_appellF1`, `tsum_assocMeixnerPoly_genFun_appellF1`,
  `hasSum_assocMeixnerPoly_genFun_integral`, `tsum_assocMeixnerPoly_genFun_integral`.
* Theorem 2.1, `\eqref{gen2_AMP}` and `\eqref{gener2_MPP}` (lines 352–366, 667–757):
  `hasSum_assocMeixnerPoly_second_genFun_appellF1`,
  `tsum_assocMeixnerPoly_second_genFun_appellF1`, `hasSum_meixnerPoly_second_genFun`,
  `tsum_meixnerPoly_second_genFun`.

## Formalization notes

* **Theorem 2.1 (`\eqref{gen2_AMP}`, lines 354–356, `arXiv:2306.05371v1`)**: The stated domain
  $|t| < \min\{1, c^{-1}\}$ does not ensure $|t(1 - c)/(1 - ct)| < 1$ when $c > 1$; at $c = 3$,
  $t = 1/4$, $\beta = 1$, $\gamma = 1$, $x = -1$, $|t(1 - c)/(1 - ct)| = 2 > 1$ and the Appell
  $F_1$ double series diverges (`assocMeixner_second_genFun_diverges_counterexample`).
* **Theorem 2.1 (`\eqref{gener2_MPP}`, lines 358–365, `arXiv:2306.05371v1`)**: Setting
  $\gamma = 0$ in `\eqref{gen2_AMP}` retains $(\beta)_n$ in the denominator on the left-hand side;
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
Appell's `F₁` (`\eqref{gen_AMP}`), valid for `c ≠ 0`, `|t| < 1`, `|c * t| < 1`, and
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

/-- `tsum` form of the Appell `F₁` generating function for AMPs (`\eqref{gen_AMP}`). -/
theorem tsum_assocMeixnerPoly_genFun_appellF1 (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (ht : |t| < 1) (hct : |c * t| < 1) (hγ1 : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) :
    (∑' n : ℕ,
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + 1) * (assocMeixnerPoly ℝ β c γ n).eval x) =
      (1 - c * t) ^ (-β - x) * (1 - t) ^ x *
        appellF1 γ (1 - β - x) (1 + x) (γ + 1) (c * t) t :=
  (hasSum_assocMeixnerPoly_genFun_appellF1 β x hc ht hct hγ1).tsum_eq

/-- Ismail–Letessier–Valent integral representation (`HasSum` form) of the AMP generating function
(`\eqref{int_repr_gener_AMP}`), valid for `0 < γ`, `c ≠ 0`, `|t| < 1`, and `|c * t| < 1`. -/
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
(`\eqref{int_repr_gener_AMP}`). -/
theorem tsum_assocMeixnerPoly_genFun_integral (β x : ℝ) {γ c t : ℝ} (hγ : 0 < γ) (hc : c ≠ 0)
    (ht : |t| < 1) (hct : |c * t| < 1) :
    (∑' n : ℕ,
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + 1) * (assocMeixnerPoly ℝ β c γ n).eval x) =
      γ * (1 - c * t) ^ (-β - x) * (1 - t) ^ x *
        ∫ u in (0 : ℝ)..1,
          u ^ (γ - 1) * (1 - c * t * u) ^ (x + β - 1) * (1 - t * u) ^ (-x - 1) :=
  (hasSum_assocMeixnerPoly_genFun_integral β x hγ hc ht hct).tsum_eq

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

/-- Second generating function (`HasSum` form) of the associated Meixner polynomials in terms of
Appell's `F₁` (Theorem 2.1, `\eqref{gen2_AMP}`), valid for `c ≠ 0`, `∀ k, γ + β + k ≠ 0`,
`|t| < 1`, `|c * t| < 1`, and `|t * (1 - c)| / (1 - |c * t|) < 1`. -/
theorem hasSum_assocMeixnerPoly_second_genFun_appellF1 (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (hγβ : ∀ k : ℕ, γ + β + (k : ℝ) ≠ 0) (ht : |t| < 1) (hct : |c * t| < 1)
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

/-- `tsum` form of the second generating function of AMPs (Theorem 2.1, `\eqref{gen2_AMP}`). -/
theorem tsum_assocMeixnerPoly_second_genFun_appellF1 (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (hγβ : ∀ k : ℕ, γ + β + (k : ℝ) ≠ 0) (ht : |t| < 1) (hct : |c * t| < 1)
    (ht_arg : |t * (1 - c)| / (1 - |c * t|) < 1) :
    (∑' n : ℕ,
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + β) * (assocMeixnerPoly ℝ β c γ n).eval x) =
      (1 - c * t)⁻¹ * appellF1 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t)) :=
  (hasSum_assocMeixnerPoly_second_genFun_appellF1 β x hc hγβ ht hct ht_arg).tsum_eq

/-- Second generating function (`HasSum` form) of AMPs when `0 ≤ c * t < 1`, replacing the
modulus denominator by `|t * (1 - c) / (1 - c * t)| < 1`. -/
theorem hasSum_assocMeixnerPoly_second_genFun_appellF1_of_nonneg (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (hγβ : ∀ k : ℕ, γ + β + (k : ℝ) ≠ 0) (ht : |t| < 1) (hct0 : 0 ≤ c * t) (hct1 : c * t < 1)
    (ht_arg : |t * (1 - c) / (1 - c * t)| < 1) :
    HasSum (fun n : ℕ ↦
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + β) * (assocMeixnerPoly ℝ β c γ n).eval x)
      ((1 - c * t)⁻¹ * appellF1 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t))) := by
  have hct : |c * t| < 1 := by rwa [abs_of_nonneg hct0]
  have heq : |t * (1 - c)| / (1 - |c * t|) = |t * (1 - c) / (1 - c * t)| := by
    rw [abs_of_nonneg hct0, abs_div, abs_of_pos (by linarith : 0 < 1 - c * t)]
  exact hasSum_assocMeixnerPoly_second_genFun_appellF1 β x hc hγβ ht hct (heq.symm ▸ ht_arg)

/-- `tsum` form of `hasSum_assocMeixnerPoly_second_genFun_appellF1_of_nonneg`. -/
theorem tsum_assocMeixnerPoly_second_genFun_appellF1_of_nonneg (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (hγβ : ∀ k : ℕ, γ + β + (k : ℝ) ≠ 0) (ht : |t| < 1) (hct0 : 0 ≤ c * t) (hct1 : c * t < 1)
    (ht_arg : |t * (1 - c) / (1 - c * t)| < 1) :
    (∑' n : ℕ,
        (c * t) ^ n / (ascPochhammer ℝ n).eval (γ + β) * (assocMeixnerPoly ℝ β c γ n).eval x) =
      (1 - c * t)⁻¹ * appellF1 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t)) :=
  (hasSum_assocMeixnerPoly_second_genFun_appellF1_of_nonneg β x hc hγβ ht hct0 hct1 ht_arg).tsum_eq

/-- Repaired classical Meixner generating function (`HasSum` form, Theorem 2.1,
`\eqref{gener2_MPP}`) with the required $(\beta)_n$ denominator, obtained by specializing
`hasSum_assocMeixnerPoly_second_genFun_appellF1` at $\gamma = 0$ and $t \mapsto t / c$. -/
theorem hasSum_meixnerPoly_second_genFun (β x : ℝ) {c t : ℝ} (hc : c ≠ 0)
    (hβ : ∀ k : ℕ, β + (k : ℝ) ≠ 0) (ht : |t| < 1) (htc : |t / c| < 1)
    (ht_arg : |t * (1 - c)| / (|c| * (1 - |t|)) < 1) :
    HasSum (fun n : ℕ ↦ (meixnerPoly ℝ β c n).eval x / (ascPochhammer ℝ n).eval β * t ^ n)
      ((1 - t)⁻¹ * ordinaryHypergeometric 1 (-x) β (t * (1 - c) / (c * (1 - t)))) := by
  have h0β : ∀ k : ℕ, (0 : ℝ) + β + (k : ℝ) ≠ 0 := fun k ↦ by simpa using hβ k
  have hct : |c * (t / c)| < 1 := by rwa [mul_div_cancel₀ _ hc]
  have harg : |(t / c) * (1 - c)| / (1 - |c * (t / c)|) < 1 := by
    have hc_abs : |c| ≠ 0 := abs_ne_zero.mpr hc
    have heq : |(t / c) * (1 - c)| / (1 - |c * (t / c)|) =
        |t * (1 - c)| / (|c| * (1 - |t|)) := by
      rw [mul_div_cancel₀ _ hc, div_mul_eq_mul_div, abs_div, div_div]
    rwa [heq]
  have h := hasSum_assocMeixnerPoly_second_genFun_appellF1 β x (γ := 0) (t := t / c)
    hc h0β htc hct harg
  have hrhs_arg : (t / c) * (1 - c) / (1 - t) = t * (1 - c) / (c * (1 - t)) := by
    have h1t : 1 - t ≠ 0 := by linarith [(abs_lt.mp ht).2]
    field_simp [hc, h1t]
  rw [mul_div_cancel₀ _ hc, zero_add, hrhs_arg, appellF1_zero_beta1] at h
  refine h.congr_fun fun n ↦ ?_
  rw [meixnerPoly_def]; ring

/-- `tsum` form of the repaired classical Meixner generating function (`\eqref{gener2_MPP}`). -/
theorem tsum_meixnerPoly_second_genFun (β x : ℝ) {c t : ℝ} (hc : c ≠ 0)
    (hβ : ∀ k : ℕ, β + (k : ℝ) ≠ 0) (ht : |t| < 1) (htc : |t / c| < 1)
    (ht_arg : |t * (1 - c)| / (|c| * (1 - |t|)) < 1) :
    (∑' n : ℕ, (meixnerPoly ℝ β c n).eval x / (ascPochhammer ℝ n).eval β * t ^ n) =
      (1 - t)⁻¹ * ordinaryHypergeometric 1 (-x) β (t * (1 - c) / (c * (1 - t))) :=
  (hasSum_meixnerPoly_second_genFun β x hc hβ ht htc ht_arg).tsum_eq

/-- Repaired classical Meixner generating function (`HasSum` form) for `0 ≤ t < 1`. -/
theorem hasSum_meixnerPoly_second_genFun_of_nonneg (β x : ℝ) {c t : ℝ} (hc : c ≠ 0)
    (hβ : ∀ k : ℕ, β + (k : ℝ) ≠ 0) (ht0 : 0 ≤ t) (ht1 : t < 1) (htc : |t / c| < 1)
    (ht_arg : |t * (1 - c) / (c * (1 - t))| < 1) :
    HasSum (fun n : ℕ ↦ (meixnerPoly ℝ β c n).eval x / (ascPochhammer ℝ n).eval β * t ^ n)
      ((1 - t)⁻¹ * ordinaryHypergeometric 1 (-x) β (t * (1 - c) / (c * (1 - t)))) := by
  have ht : |t| < 1 := by rwa [abs_of_nonneg ht0]
  have heq : |t * (1 - c)| / (|c| * (1 - |t|)) = |t * (1 - c) / (c * (1 - t))| := by
    rw [abs_div (t * (1 - c)), abs_mul t, abs_mul c, abs_of_pos (by linarith : 0 < 1 - t),
      abs_of_nonneg ht0]
  exact hasSum_meixnerPoly_second_genFun β x hc hβ ht htc (heq.symm ▸ ht_arg)

/-- `tsum` form of `hasSum_meixnerPoly_second_genFun_of_nonneg`. -/
theorem tsum_meixnerPoly_second_genFun_of_nonneg (β x : ℝ) {c t : ℝ} (hc : c ≠ 0)
    (hβ : ∀ k : ℕ, β + (k : ℝ) ≠ 0) (ht0 : 0 ≤ t) (ht1 : t < 1) (htc : |t / c| < 1)
    (ht_arg : |t * (1 - c) / (c * (1 - t))| < 1) :
    (∑' n : ℕ, (meixnerPoly ℝ β c n).eval x / (ascPochhammer ℝ n).eval β * t ^ n) =
      (1 - t)⁻¹ * ordinaryHypergeometric 1 (-x) β (t * (1 - c) / (c * (1 - t))) :=
  (hasSum_meixnerPoly_second_genFun_of_nonneg β x hc hβ ht0 ht1 htc ht_arg).tsum_eq

end SecondGeneratingFunction

/-! ### Subsection 2.5: Erratum #3 Counterexamples for Theorem 2.1 -/

section SecondGeneratingFunctionCounterexamples

private lemma ascPochhammer_eval_two_eq (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1)! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]
    push_cast; ring

/-- Counterexample showing that the stated domain condition `|t| < min 1 c⁻¹` in Theorem 2.1
(`\eqref{gen2_AMP}`) does not imply `|t * (1 - c) / (1 - c * t)| < 1` when `c > 1`: at `c = 3`,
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

/-- Counterexample showing that omitting the `1 / (β)_n` denominator in `\eqref{gener2_MPP}`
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
