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

public import Papers.arxiv_2306_05371.BivariateHypergeom
public import Papers.arxiv_2306_05371.RecurrencePolys

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss

/-!
# Associated Charlier Polynomials: Scaling Limit and Explicit `${}_3F_2(1)` Representations

This module formalizes under standard Lean axioms the scaling limit and explicit hypergeometric
representations of the associated Charlier polynomials $\mathscr{C}_n(x; a, \gamma)$ from
Khalid Ahbli, *New results on the associated Meixner, Charlier, Laguerre, and Krawtchouk
polynomials* (`arXiv:2306.05371v1`):

1. **Scaling limit from associated Meixner polynomials**:
   $\lim_{\beta \to +\infty} (\gamma + \beta)_n^{-1} \mathscr{M}_n(x; \beta, a / (a + \beta),
   \gamma) = \mathscr{C}_n(x; a, \gamma)$.
2. **Explicit bivariate and terminating `${}_3F_2(1)` formulas**:
   pole-free bivariate hypergeometric expansion and both explicit terminating ${}_3F_2(1)$
   representations of $\mathscr{C}_n(x; a, \gamma)$.

## Main declarations

* `Papers.«arxiv-2306.05371».tendsto_assocMeixnerPoly_assocCharlierPoly`: limit relation
  $\lim_{\beta \to +\infty} (\gamma + \beta)_n^{-1} \mathscr{M}_n(x; \beta, a / (a + \beta),
  \gamma) = \mathscr{C}_n(x; a, \gamma)$.
* `Papers.«arxiv-2306.05371».acpTerm`, `Papers.«arxiv-2306.05371».acpTerm_def`,
  `Papers.«arxiv-2306.05371».acpTerm_of_le`, `Papers.«arxiv-2306.05371».acpTerm_of_gt`,
  `Papers.«arxiv-2306.05371».acpTerm_zero`: pole-free triangular summand for
  $\mathscr{C}_n(x; a, \gamma)$.
* `Papers.«arxiv-2306.05371».eval_assocCharlierPoly_eq_doubleSum`,
  `Papers.«arxiv-2306.05371».eval_assocCharlierPoly_eq_sum_terminatingGeneralized`,
  `Papers.«arxiv-2306.05371».eval_assocCharlierPoly_eq_sum_generalized`,
  `Papers.«arxiv-2306.05371».eval_assocCharlierPoly_real_eq_sum_terminatingGeneralized`,
  `Papers.«arxiv-2306.05371».eval_assocCharlierPoly_eq_sum_terminatingGeneralized_second`,
  `Papers.«arxiv-2306.05371».eval_assocCharlierPoly_eq_sum_generalized_second`: bivariate expansion
  and both explicit ${}_3F_2(1)$ representations of $\mathscr{C}_n(x; a, \gamma)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2306.05371v1`):
* Section 3 (`\eqref{LR_CM}`, `\eqref{ACP_exp}`, `\eqref{ACP_exp2}`, lines 369–410).

-/

public section

namespace Papers.arxiv_2306_05371

open Filter Finset Polynomial
open scoped Nat Topology

/-! ### Algebraic and Asymptotic Helpers -/

section RepHelpers

private lemma ascPochhammer_eval_eq_prod {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R n).eval a = ∏ j ∈ range n, (a + (j : R)) := by
  induction n with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma sum_choose_three_two_poly {R : Type*} [CommRing R] (m : ℕ) (a b c d : R) :
    ∑ k ∈ range (m + 1), (m.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval a * (ascPochhammer R k).eval b *
        (ascPochhammer R (m - k)).eval (c + k) * (ascPochhammer R (m - k)).eval (d + k) =
      ∑ j ∈ range (m + 1), (m.choose j : R) *
        (ascPochhammer R j).eval a * (ascPochhammer R j).eval (d - b) *
        (ascPochhammer R (m - j)).eval (c - a) * (ascPochhammer R (m - j)).eval (d + j) := by
  have hexpand : ∀ k ∈ range (m + 1),
      (m.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval a * (ascPochhammer R k).eval b *
        (ascPochhammer R (m - k)).eval (c + k) * (ascPochhammer R (m - k)).eval (d + k) =
      ∑ j ∈ range (k + 1), (m.choose j : R) * ((m - j).choose (k - j) : R) *
        (-1 : R) ^ (k - j) * (ascPochhammer R j).eval a *
        (ascPochhammer R (k - j)).eval (a + j) * (ascPochhammer R j).eval (d - b) *
        (ascPochhammer R (m - k)).eval (c + k) * (ascPochhammer R (m - j)).eval (d + j) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← sum_choose_neg_one_pow_ascPochhammer b d k, mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hcomb : (m.choose k : R) * (k.choose j : R) =
        (m.choose j : R) * ((m - j).choose (k - j) : R) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n := m) (k := k) (s := j) hjk)
    have ha_split : (ascPochhammer R k).eval a =
        (ascPochhammer R j).eval a * (ascPochhammer R (k - j)).eval (a + j) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjk, ascPochhammer_add_eq]
    have hd_split : (ascPochhammer R (k - j)).eval (d + j) *
        (ascPochhammer R (m - k)).eval (d + k) =
        (ascPochhammer R (m - j)).eval (d + j) := by
      have hd1 := ascPochhammer_add_eq (d + (j : R)) (k - j) (m - k)
      rw [show (k - j) + (m - k) = m - j by omega,
        show d + (j : R) + ((k - j : ℕ) : R) = d + (k : R) by rw [Nat.cast_sub hjk]; ring] at hd1
      exact hd1.symm
    have hsign : (-1 : R) ^ k * (-1 : R) ^ j = (-1 : R) ^ (k - j) := by
      rw [← pow_add, show k + j = (k - j) + 2 * j by omega, pow_add, pow_mul]; norm_num
    calc (m.choose k : R) * (-1 : R) ^ k * (ascPochhammer R k).eval a *
            ((k.choose j : R) * (-1 : R) ^ j * (ascPochhammer R j).eval (d - b) *
              (ascPochhammer R (k - j)).eval (d + j)) *
            (ascPochhammer R (m - k)).eval (c + k) * (ascPochhammer R (m - k)).eval (d + k)
        = ((m.choose k : R) * (k.choose j : R)) * ((-1 : R) ^ k * (-1 : R) ^ j) *
            (ascPochhammer R k).eval a * (ascPochhammer R j).eval (d - b) *
            (ascPochhammer R (m - k)).eval (c + k) *
            ((ascPochhammer R (k - j)).eval (d + j) *
              (ascPochhammer R (m - k)).eval (d + k)) := by ring
      _ = _ := by rw [hcomb, hsign, ha_split, hd_split]; ring
  rw [sum_congr rfl hexpand]; simp_rw [range_eq_Ico]; rw [← sum_Ico_Ico_comm]
  simp_rw [← range_eq_Ico]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [sum_Ico_eq_sum_range, show m + 1 - j = (m - j) + 1 by omega]
  have hinner : ∑ r ∈ range (m - j + 1),
      (m.choose j : R) * ((m - j).choose (j + r - j) : R) * (-1 : R) ^ (j + r - j) *
        (ascPochhammer R j).eval a * (ascPochhammer R (j + r - j)).eval (a + j) *
        (ascPochhammer R j).eval (d - b) * (ascPochhammer R (m - (j + r))).eval (c + ↑(j + r)) *
        (ascPochhammer R (m - j)).eval (d + j) =
      (m.choose j : R) * (ascPochhammer R j).eval a * (ascPochhammer R j).eval (d - b) *
        (ascPochhammer R (m - j)).eval (d + j) *
        ∑ r ∈ range (m - j + 1), ((m - j).choose r : R) * (-1 : R) ^ r *
          (ascPochhammer R r).eval ((c + j) - (c - a)) *
          (ascPochhammer R (m - j - r)).eval ((c + j) + r) := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Nat.add_sub_cancel_left, show m - (j + r) = m - j - r by omega,
      show (c + (j : R)) - (c - a) = a + j by ring, Nat.cast_add,
      show c + ((j : R) + r) = (c + j) + r by ring]; ring
  rw [hinner, sum_choose_neg_one_pow_ascPochhammer (c - a) (c + j) (m - j)]; ring

private lemma tendsto_linear_div_atTop (p q r : ℝ) :
    Tendsto (fun β : ℝ ↦ (p * β + q) / (β + r)) atTop (𝓝 p) := by
  have hnum : Tendsto (fun β : ℝ ↦ p + q * β⁻¹) atTop (𝓝 p) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul q)
  have hden : Tendsto (fun β : ℝ ↦ 1 + r * β⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul r)
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have hβ0 : β ≠ 0 := hβ.ne'
  have h1 : β * (p + q * β⁻¹) = p * β + q := by field_simp [hβ0]
  have h2 : β * (1 + r * β⁻¹) = β + r := by field_simp [hβ0]
  change (p + q * β⁻¹) / (1 + r * β⁻¹) = (p * β + q) / (β + r)
  rw [← mul_div_mul_left _ _ hβ0, h1, h2]

end RepHelpers

/-! ### Section 3.1: Scaling Limit from Meixner to Associated Charlier (`\eqref{LR_CM}`) -/

/-- Scaling limit from the associated Meixner polynomials to the associated Charlier polynomials:
for $a \ne 0$ and arbitrary $\gamma, x \in \mathbb{R}$,
$\lim_{\beta \to +\infty} (\gamma + \beta)_n^{-1} \mathscr{M}_n(x; \beta, a / (a + \beta), \gamma)
= \mathscr{C}_n(x; a, \gamma)$. -/
theorem tendsto_assocMeixnerPoly_assocCharlierPoly {a : ℝ} (ha : a ≠ 0) (γ x : ℝ) (n : ℕ) :
    Tendsto (fun β : ℝ ↦
      ((ascPochhammer ℝ n).eval (γ + β))⁻¹ *
        (assocMeixnerPoly ℝ β (a / (a + β)) γ n).eval x)
      atTop (𝓝 ((assocCharlierPoly ℝ a γ n).eval x)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hc1 := mul_eval_assocCharlierPoly_succ ℝ γ x 0 ha
    simp only [Nat.cast_zero, zero_add, assocCharlierPoly_zero, eval_one, mul_one, ↓reduceIte,
      mul_zero, sub_zero] at hc1
    have hval1 : (assocCharlierPoly ℝ a γ 1).eval x = a⁻¹ * (-x + (γ + a)) :=
      (eq_inv_mul_iff_mul_eq₀ ha).mpr hc1
    rw [hval1]
    have hlim := (tendsto_linear_div_atTop (-x + (γ + a)) (2 * a * γ) γ).const_mul a⁻¹
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (|a| + |γ| + 1)] with β hβ
    have haβ : a + β ≠ 0 := by linarith [neg_abs_le a, abs_nonneg γ]
    have hγβ : β + γ ≠ 0 := by linarith [neg_abs_le γ, abs_nonneg a]
    have hc_ne : a / (a + β) ≠ 0 := div_ne_zero ha haβ
    have hm1 := mul_eval_assocMeixnerPoly_succ ℝ β (c := a / (a + β)) γ x 0 hc_ne
    simp only [Nat.cast_zero, zero_add, assocMeixnerPoly_zero, eval_one, mul_one, ↓reduceIte,
      mul_zero, sub_zero] at hm1
    have hm1' : (assocMeixnerPoly ℝ β (a / (a + β)) γ 1).eval x =
        a⁻¹ * ((a + β) * ((a / (a + β) - 1) * x + (a / (a + β) + 1) * γ +
          β * (a / (a + β)))) := by
      apply mul_left_cancel₀ ha
      have hmul := congrArg ((a + β) * ·) hm1
      field_simp [ha, haβ] at hmul ⊢
      linarith
    rw [ascPochhammer_one, eval_X, show γ + β = β + γ by ring, hm1']
    field_simp [ha, haβ, hγβ]
    ring
  | more m ih0 ih1 =>
    have hcm := mul_eval_assocCharlierPoly_succ ℝ γ x (m + 1) ha
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hcm
    have hval : (assocCharlierPoly ℝ a γ (m + 2)).eval x =
        a⁻¹ * ((-x + (((m + 1 : ℕ) : ℝ) + γ + a)) * (assocCharlierPoly ℝ a γ (m + 1)).eval x -
          (((m + 1 : ℕ) : ℝ) + γ) * (assocCharlierPoly ℝ a γ m).eval x) :=
      (eq_inv_mul_iff_mul_eq₀ ha).mpr hcm
    rw [hval]
    have hcoef1 := tendsto_linear_div_atTop (-x + (((m + 1 : ℕ) : ℝ) + γ + a))
      (2 * a * (((m + 1 : ℕ) : ℝ) + γ)) (γ + ((m + 1 : ℕ) : ℝ))
    have hcoef0 := (tendsto_linear_div_atTop 1 a (γ + ((m + 1 : ℕ) : ℝ))).const_mul
      (((m + 1 : ℕ) : ℝ) + γ)
    rw [mul_one] at hcoef0
    have hcomb := ((hcoef1.mul ih1).sub (hcoef0.mul ih0)).const_mul a⁻¹
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (|a| + |γ| + (m : ℝ) + 2)] with β hβ
    have haβ : a + β ≠ 0 := by linarith [neg_abs_le a, abs_nonneg γ, Nat.cast_nonneg (α := ℝ) m]
    have hc_ne : a / (a + β) ≠ 0 := div_ne_zero ha haβ
    have hpm : (ascPochhammer ℝ m).eval (γ + β) ≠ 0 := by
      rw [ascPochhammer_eval_eq_prod]
      refine prod_ne_zero_iff.mpr fun j _ ↦ ?_
      linarith [neg_abs_le γ, abs_nonneg a, Nat.cast_nonneg (α := ℝ) j,
        Nat.cast_nonneg (α := ℝ) m]
    have hstep0 : γ + β + (m : ℝ) ≠ 0 := by linarith [neg_abs_le γ, abs_nonneg a]
    have hstep1 : β + (γ + ((m + 1 : ℕ) : ℝ)) ≠ 0 := by
      push_cast; linarith [neg_abs_le γ, abs_nonneg a]
    have hmm := mul_eval_assocMeixnerPoly_succ ℝ β (c := a / (a + β)) γ x (m + 1) hc_ne
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hmm
    have hp1 : (ascPochhammer ℝ (m + 1)).eval (γ + β) =
        (ascPochhammer ℝ m).eval (γ + β) * (γ + β + (m : ℝ)) := ascPochhammer_succ_eval m (γ + β)
    have hp2 : (ascPochhammer ℝ (m + 2)).eval (γ + β) =
        (ascPochhammer ℝ m).eval (γ + β) * (γ + β + (m : ℝ)) *
          (β + (γ + ((m + 1 : ℕ) : ℝ))) := by
      rw [show m + 2 = (m + 1) + 1 from rfl, ascPochhammer_succ_eval, hp1]
      congr 1; ring
    have hmm' : (assocMeixnerPoly ℝ β (a / (a + β)) γ (m + 2)).eval x =
        a⁻¹ * (a + β) * (((a / (a + β) - 1) * x + (a / (a + β) + 1) * (((m + 1 : ℕ) : ℝ) + γ) +
            β * (a / (a + β))) * (assocMeixnerPoly ℝ β (a / (a + β)) γ (m + 1)).eval x -
          (((m + 1 : ℕ) : ℝ) + γ) * (((m + 1 : ℕ) : ℝ) + γ + β - 1) *
            (assocMeixnerPoly ℝ β (a / (a + β)) γ m).eval x) := by
      apply mul_left_cancel₀ ha
      have hmul := congrArg ((a + β) * ·) hmm
      field_simp [ha, haβ] at hmul ⊢
      linarith
    rw [hp2, hp1, hmm']
    generalize (assocMeixnerPoly ℝ β (a / (a + β)) γ (m + 1)).eval x = M1
    generalize (assocMeixnerPoly ℝ β (a / (a + β)) γ m).eval x = M0
    have hcancel : ((m + 1 : ℕ) : ℝ) + γ + β - 1 = γ + β + (m : ℝ) := by push_cast; ring
    rw [hcancel]
    field_simp [ha, haβ, hpm, hstep0, hstep1]
    ring

/-! ### Section 3.2: Explicit `${}_3F_2(1)` Formulas (`\eqref{ACP_exp}` & `\eqref{ACP_exp2}`) -/

/-- Pole-free bivariate hypergeometric summand for the associated Charlier polynomial
$\mathscr{C}_n(x; a, \gamma)$, supported on $k + j \le n$. -/
noncomputable def acpTerm (K : Type*) [Field K] (x γ : K) (n k j : ℕ) : K :=
  if k + j ≤ n then
    (-1 : K) ^ j / (((n - k - j)! : K) * (j ! : K)) *
      (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) *
      (ascPochhammer K k).eval (γ - x + (j : K)) *
      (ascPochhammer K j).eval γ
  else 0

/-- Definitional unfolding of `acpTerm`. -/
theorem acpTerm_def (K : Type*) [Field K] (x γ : K) (n k j : ℕ) :
    acpTerm K x γ n k j = if k + j ≤ n then
      (-1 : K) ^ j / (((n - k - j)! : K) * (j ! : K)) *
        (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) *
        (ascPochhammer K k).eval (γ - x + (j : K)) *
        (ascPochhammer K j).eval γ
      else 0 := by rfl

/-- Evaluation of `acpTerm` inside the triangular support $k + j \le n$. -/
theorem acpTerm_of_le (K : Type*) [Field K] (x γ : K) {n k j : ℕ} (hkj : k + j ≤ n) :
    acpTerm K x γ n k j = (-1 : K) ^ j / (((n - k - j)! : K) * (j ! : K)) *
      (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) *
      (ascPochhammer K k).eval (γ - x + (j : K)) *
      (ascPochhammer K j).eval γ := by
  rw [acpTerm_def, ite_eq_left hkj]

/-- Vanishing of `acpTerm` outside the triangular support $k + j \le n$. -/
@[simp, grind =]
theorem acpTerm_of_gt (K : Type*) [Field K] (x γ : K) {n k j : ℕ} (hkj : n < k + j) :
    acpTerm K x γ n k j = 0 := by rw [acpTerm_def, ite_eq_right (not_le.mpr hkj)]

/-- Initial value `acpTerm K x γ 0 0 0 = 1`. -/
@[simp, grind =]
theorem acpTerm_zero (K : Type*) [Field K] (x γ : K) : acpTerm K x γ 0 0 0 = 1 := by
  simp [acpTerm_def]

private lemma sum_acpTerm_zero_col {K : Type*} [Field K] [CharZero K] (x γ : K) (m : ℕ) :
    ∑ j ∈ range (m + 1), acpTerm K x γ m 0 j = 1 := by
  have h1p : ∀ s : ℕ, (ascPochhammer K s).eval 1 = (s ! : K) := fun s ↦ by
    induction s with
    | zero => simp
    | succ r ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring
  have hmf : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  apply mul_left_cancel₀ hmf
  rw [mul_one, mul_sum]
  have hterm : ∀ j ∈ range (m + 1), (m ! : K) * acpTerm K x γ m 0 j =
      (m.choose j : K) * (-1 : K) ^ j * (ascPochhammer K j).eval ((γ + 1) - 1) *
        (ascPochhammer K (m - j)).eval ((γ + 1) + (j : K)) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hch : (m.choose j : K) * (j ! : K) * (((m - j)! : K)) = (m ! : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hsf : (((m - j)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
    rw [acpTerm_of_le K x γ (by omega), ascPochhammer_zero, eval_one, Nat.sub_zero, Nat.cast_zero,
      add_zero, add_sub_cancel_right, ← hch]
    field_simp [hjf, hsf]
  rw [sum_congr rfl hterm, sum_choose_neg_one_pow_ascPochhammer 1 (γ + 1) m, h1p m]

private lemma acpTerm_recurrence_pos {K : Type*} [Field K] [CharZero K] (x γ : K) (m k j : ℕ) :
    acpTerm K x γ (m + 1) (k + 1) j - acpTerm K x γ m (k + 1) j =
      (-x + ((m : K) + γ)) * acpTerm K x γ m k j -
        ((m : K) + γ) * (if m = 0 then 0 else acpTerm K x γ (m - 1) k j) := by
  by_cases hlt : m < k + j
  · rw [acpTerm_of_gt K x γ (by omega), acpTerm_of_gt K x γ (by omega), acpTerm_of_gt K x γ hlt]
    cases m with
    | zero => simp
    | succ r => rw [acpTerm_of_gt K x γ (by omega)]; simp
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · have hprev : (if k + j = 0 then (0 : K) else acpTerm K x γ (k + j - 1) k j) = 0 := by
        split_ifs with hz; · rfl
        · exact acpTerm_of_gt K x γ (by omega)
      rw [acpTerm_of_le K x γ (by omega), acpTerm_of_gt K x γ (by omega),
        acpTerm_of_le K x γ le_rfl, hprev, mul_zero, show (k + j) + 1 - (k + 1) - j = 0 by omega,
        show (k + j) - k - j = 0 by omega, ascPochhammer_succ_eval k (γ - x + (j : K))]
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, ascPochhammer_zero, eval_one, mul_one,
        sub_zero]; push_cast; ring
    · obtain ⟨r, rfl⟩ : ∃ r, m = (k + j + 1) + r := ⟨m - (k + j + 1), by omega⟩
      rw [ite_eq_right (by omega), acpTerm_of_le K x γ (by omega),
        acpTerm_of_le K x γ (by omega), acpTerm_of_le K x γ (by omega),
        acpTerm_of_le K x γ (by omega),
        show ((k + j + 1) + r) + 1 - (k + 1) - j = r + 1 by omega,
        show ((k + j + 1) + r) - (k + 1) - j = r by omega,
        show ((k + j + 1) + r) - k - j = r + 1 by omega,
        show (((k + j + 1) + r) - 1) - k - j = r by omega]
      rcases r with _ | s
      · rw [ascPochhammer_succ_eval k (γ - x + (j : K))]
        simp only [Nat.zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul,
          ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, mul_one]
        push_cast; ring
      · have hfac2 : (((s + 2)! : ℕ) : K) = ((s : K) + 2) * (((s + 1)! : ℕ) : K) := by
          rw [show s + 2 = (s + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
        have hfac1 : (((s + 1)! : ℕ) : K) = ((s : K) + 1) * (s ! : K) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hs2_ne : (s : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (s + 1)
        have hs1_ne : (s : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
        have hsf_ne : (s ! : K) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
        have hjf_ne : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
        rw [show (-1 : K) ^ j / ((((s + 1)! : ℕ) : K) * (j ! : K)) =
              ((-1 : K) ^ j / ((((s + 2)! : ℕ) : K) * (j ! : K))) * ((s : K) + 2) by
                rw [hfac2]; field_simp [hs2_ne, hs1_ne, hsf_ne, hjf_ne],
          ascPochhammer_succ_eval (s + 1) (γ + 1 + ((k + 1 : ℕ) : K) + (j : K)),
          ascPochhammer_succ_eval s (γ + 1 + ((k + 1 : ℕ) : K) + (j : K)),
          Hypergeometric.ascPochhammer_eval_succ_left (s + 1) (γ + 1 + (k : K) + (j : K)),
          Hypergeometric.ascPochhammer_eval_succ_left s (γ + 1 + (k : K) + (j : K)),
          ascPochhammer_succ_eval s (γ + 1 + (k : K) + (j : K) + 1),
          ascPochhammer_succ_eval k (γ - x + (j : K)),
          show γ + 1 + (k : K) + (j : K) + 1 = γ + 1 + ((k + 1 : ℕ) : K) + (j : K) by
            push_cast; ring]
        push_cast; ring

/-- Pole-free bivariate hypergeometric expansion of $\mathscr{C}_n(x; a, \gamma)$ over any
characteristic-zero field `K` with $a \ne 0$. -/
theorem eval_assocCharlierPoly_eq_doubleSum (K : Type*) [Field K] [CharZero K] {a : K}
    (γ x : K) (n : ℕ) (ha : a ≠ 0) :
    (assocCharlierPoly K a γ n).eval x =
      ∑ k ∈ range (n + 1), a⁻¹ ^ k * ∑ j ∈ range (n - k + 1), acpTerm K x γ n k j := by
  let D : ℕ → ℕ → ℕ → K := fun m M k ↦ ∑ j ∈ range (M + 1), acpTerm K x γ m k j
  have hD_eq : ∀ m M k : ℕ, m ≤ M →
      (∑ j ∈ range (m - k + 1), acpTerm K x γ m k j) = D m M k := fun m M k hmM ↦
    sum_subset (range_mono (by omega)) fun j _ hnot ↦ acpTerm_of_gt K x γ
      (by have : ¬ j < m - k + 1 := fun h ↦ hnot (mem_range.mpr h); omega)
  have hD_gt : ∀ m M k : ℕ, m < k → D m M k = 0 := fun m M k hmk ↦
    sum_eq_zero fun j _ ↦ acpTerm_of_gt K x γ (by omega)
  let q : ℕ → K := fun m ↦
    ∑ k ∈ range (m + 1), a⁻¹ ^ k * ∑ j ∈ range (m - k + 1), acpTerm K x γ m k j
  have hq_ext : ∀ m M : ℕ, m ≤ M → q m = ∑ k ∈ range (M + 1), a⁻¹ ^ k * D m M k := by
    intro m M hmM
    refine (sum_congr rfl fun k _ ↦ by rw [hD_eq m M k hmM]).trans
      (sum_subset (range_mono (Nat.succ_le_succ hmM)) fun k _ hnot ↦ ?_)
    rw [hD_gt m M k (by have : ¬ k < m + 1 := fun h ↦ hnot (mem_range.mpr h); omega), mul_zero]
  change (assocCharlierPoly K a γ n).eval x = q n
  rw [assocCharlierPoly_def]; symm
  refine eq_eval_threeTermPoly_of_recurrence (q := q) (by simp [q]) (fun _ _ ↦ ha) fun m _ ↦ ?_
  have hdiff : a * (q (m + 1) - q m) =
      (-x + ((m : K) + γ)) * q m - ((m : K) + γ) * (if m = 0 then 0 else q (m - 1)) := by
    have hq_succ := hq_ext (m + 1) (m + 1) le_rfl
    have hq_curr := hq_ext m (m + 1) (Nat.le_succ m)
    have hD0_succ : D (m + 1) (m + 1) 0 = 1 := by
      rw [← hD_eq (m + 1) (m + 1) 0 le_rfl, Nat.sub_zero, sum_acpTerm_zero_col]
    have hD0_curr : D m (m + 1) 0 = 1 := by
      rw [← hD_eq m (m + 1) 0 (Nat.le_succ m), Nat.sub_zero, sum_acpTerm_zero_col]
    have hlhs : a * (q (m + 1) - q m) =
        ∑ k ∈ range (m + 1), a⁻¹ ^ k * (D (m + 1) (m + 1) (k + 1) - D m (m + 1) (k + 1)) := by
      rw [hq_succ, hq_curr, ← sum_sub_distrib, sum_range_succ' _ (m + 1), pow_zero, one_mul,
        one_mul, hD0_succ, hD0_curr, sub_self, add_zero, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', ← mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    have hq_curr_m : q m = ∑ k ∈ range (m + 1), a⁻¹ ^ k * D m (m + 1) k := by
      dsimp only [q]; exact sum_congr rfl fun k _ ↦ by rw [hD_eq m (m + 1) k (Nat.le_succ m)]
    have hq_prev_m : (if m = 0 then 0 else q (m - 1)) =
        ∑ k ∈ range (m + 1), a⁻¹ ^ k * (if m = 0 then 0 else D (m - 1) (m + 1) k) := by
      split_ifs with hm0; · simp
      · refine (hq_ext (m - 1) m (by omega)).trans (sum_congr rfl fun k _ ↦ ?_)
        rw [← hD_eq (m - 1) m k (by omega), ← hD_eq (m - 1) (m + 1) k (by omega)]
    rw [hlhs, hq_curr_m, hq_prev_m, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have hstep : D (m + 1) (m + 1) (k + 1) - D m (m + 1) (k + 1) =
        (-x + ((m : K) + γ)) * D m (m + 1) k -
          ((m : K) + γ) * (if m = 0 then 0 else D (m - 1) (m + 1) k) := by
      cases m with
      | zero =>
        simp only [↓reduceIte, mul_zero, sub_zero]; dsimp only [D]
        rw [← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun j _ ↦ by simpa using acpTerm_recurrence_pos x γ 0 k j
      | succ r =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        dsimp only [D]; rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ ↦ by simpa using acpTerm_recurrence_pos x γ (r + 1) k j
    linear_combination a⁻¹ ^ k * hstep
  linear_combination hdiff

/-- First explicit terminating `${}_3F_2(1)` representation of $\mathscr{C}_n(x; a, \gamma)$ via
`Hypergeometric.terminatingGeneralized`. -/
theorem eval_assocCharlierPoly_eq_sum_terminatingGeneralized (K : Type*) [Field K] [CharZero K]
    {a : K} (γ x : K) {n : ℕ} (ha : a ≠ 0)
    (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0)
    (hγx : (ascPochhammer K n).eval (γ - x) ≠ 0) :
    (assocCharlierPoly K a γ n).eval x =
      (ascPochhammer K n).eval (γ + 1) / (n ! : K) *
        ∑ k ∈ range (n + 1), (-a)⁻¹ ^ k *
          ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (γ - x) /
            (ascPochhammer K k).eval (γ + 1)) *
          Hypergeometric.terminatingGeneralized (n - k)
            ![-((n - k : ℕ) : K), γ - x + (k : K), γ]
            ![γ - x, γ + (k : K) + 1] 1 := by
  rw [eval_assocCharlierPoly_eq_doubleSum K γ x n ha, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Hypergeometric.terminatingGeneralized_def]
  simp_rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [acpTerm_of_le K x γ (by omega), Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  have hp_γ1 : (ascPochhammer K n).eval (γ + 1) =
      (ascPochhammer K k).eval (γ + 1) * (ascPochhammer K j).eval (γ + (k : K) + 1) *
        (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) := by
    conv_lhs => rw [show n = k + j + (n - k - j) by omega]
    rw [ascPochhammer_add_eq (γ + 1) (k + j) (n - k - j), ascPochhammer_add_eq (γ + 1) k j,
      show γ + 1 + ((k + j : ℕ) : K) = γ + 1 + (k : K) + (j : K) by push_cast; ring]
    congr 2; rw [show γ + 1 + (k : K) = γ + (k : K) + 1 by ring]
  have hp_γx : (ascPochhammer K k).eval (γ - x) * (ascPochhammer K j).eval (γ - x + (k : K)) =
      (ascPochhammer K j).eval (γ - x) * (ascPochhammer K k).eval (γ - x + (j : K)) :=
    ascPochhammer_mul_shift_comm (γ - x) k j
  have hγ1_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hγ1
  have hγ1_j := left_ne_zero_of_mul
    (right_ne_zero_of_mul (by rw [mul_assoc] at hp_γ1; exact hp_γ1 ▸ hγ1))
  have hγx_j := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (m := j) (by omega) hγx
  have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnkf : (((n - k)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hnkjf : (((n - k - j)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (n - k - j).factorial_ne_zero
  have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have ha_eq : (-a)⁻¹ ^ k = a⁻¹ ^ k * (-1 : K) ^ k := by rw [← mul_pow]; congr 1; ring
  have hk2 : ((-1 : K) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [ha_eq]; generalize a⁻¹ ^ k = wa
  rw [ascPochhammer_neg_natCast_eq hkn, ascPochhammer_neg_natCast_eq hj_le, hp_γ1]
  field_simp [hγ1_k, hγ1_j, hγx_j, hnf, hnkf, hnkjf, hjf]
  rw [hk2]
  linear_combination -wa * (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) *
    (ascPochhammer K j).eval γ * hp_γx

/-- Topological-field `Hypergeometric.generalized` form of the first `${}_3F_2(1)` representation
of $\mathscr{C}_n(x; a, \gamma)$. -/
theorem eval_assocCharlierPoly_eq_sum_generalized (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] {a : K} (γ x : K) {n : ℕ} (ha : a ≠ 0)
    (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0)
    (hγx : (ascPochhammer K n).eval (γ - x) ≠ 0) :
    (assocCharlierPoly K a γ n).eval x =
      (ascPochhammer K n).eval (γ + 1) / (n ! : K) *
        ∑ k ∈ range (n + 1), (-a)⁻¹ ^ k *
          ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (γ - x) /
            (ascPochhammer K k).eval (γ + 1)) *
          Hypergeometric.generalized
            ![(k : K) - (n : K), γ - x + (k : K), γ]
            ![γ - x, γ + (k : K) + 1] 1 := by
  rw [eval_assocCharlierPoly_eq_sum_terminatingGeneralized K γ x ha hγ1 hγx]
  congr 1; refine sum_congr rfl fun k hk ↦ ?_
  rw [Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (i₀ := 0) rfl,
    show -((n - k : ℕ) : K) = (k : K) - (n : K) by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring]

/-- Real positivity-regime specialization of `eval_assocCharlierPoly_eq_sum_terminatingGeneralized`
for $a > 0$, $\gamma \ge 0$, and $\gamma - x + j \ne 0$ ($j < n$). -/
theorem eval_assocCharlierPoly_real_eq_sum_terminatingGeneralized {a γ x : ℝ} {n : ℕ}
    (ha : 0 < a) (hγ : 0 ≤ γ) (hx : ∀ j < n, γ - x + (j : ℝ) ≠ 0) :
    (assocCharlierPoly ℝ a γ n).eval x =
      (ascPochhammer ℝ n).eval (γ + 1) / (n ! : ℝ) *
        ∑ k ∈ range (n + 1), (-a)⁻¹ ^ k *
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (γ - x) /
            (ascPochhammer ℝ k).eval (γ + 1)) *
          Hypergeometric.terminatingGeneralized (n - k)
            ![-((n - k : ℕ) : ℝ), γ - x + (k : ℝ), γ]
            ![γ - x, γ + (k : ℝ) + 1] 1 := by
  refine eval_assocCharlierPoly_eq_sum_terminatingGeneralized ℝ γ x ha.ne' ?_ ?_
  · rw [ascPochhammer_eval_eq_prod]
    exact prod_ne_zero_iff.mpr fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  · rw [ascPochhammer_eval_eq_prod]
    exact prod_ne_zero_iff.mpr fun j hj ↦ hx j (mem_range.mp hj)

/-- Second explicit terminating `${}_3F_2(1)` representation of $\mathscr{C}_n(x; a, \gamma)$ via
`Hypergeometric.terminatingGeneralized` (requiring no condition on $(\gamma + 1)_n$). -/
theorem eval_assocCharlierPoly_eq_sum_terminatingGeneralized_second (K : Type*) [Field K]
    [CharZero K] {a : K} (γ x : K) {n : ℕ} (ha : a ≠ 0)
    (hγx : (ascPochhammer K n).eval (γ - x) ≠ 0) :
    (assocCharlierPoly K a γ n).eval x =
      ∑ k ∈ range (n + 1), (-a)⁻¹ ^ k *
        ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (γ - x) / (k ! : K)) *
        Hypergeometric.terminatingGeneralized k
          ![-(k : K), γ, (k : K) - (n : K)]
          ![-(n : K), γ - x] 1 := by
  rw [eval_assocCharlierPoly_eq_doubleSum K γ x n ha]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  let m : ℕ := n - k
  have hmf : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hγx_m : (ascPochhammer K m).eval (γ - x) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_le (Nat.sub_le n k) hγx
  have htrunc : Hypergeometric.terminatingGeneralized k
      ![-(k : K), γ, (k : K) - (n : K)] ![-(n : K), γ - x] 1 =
      Hypergeometric.terminatingGeneralized (min k m)
        ![-(k : K), γ, (k : K) - (n : K)] ![-(n : K), γ - x] 1 := by
    rw [Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def]
    symm
    refine sum_subset (range_mono (Nat.succ_le_succ (min_le_left k m))) fun i hi hnot ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have him : m < i := by
      have : ¬ i ≤ min k m := fun hle ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le hle))
      omega
    exact Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt _ 1 (i₀ := 2)
      (m := m) (by simp [m, Nat.cast_sub hkn]) him
  rw [htrunc]
  apply mul_right_cancel₀ (mul_ne_zero hmf hγx_m)
  have hlhs : (a⁻¹ ^ k * ∑ j ∈ range (m + 1), acpTerm K x γ n k j) *
      ((m ! : K) * (ascPochhammer K m).eval (γ - x)) =
      a⁻¹ ^ k * (ascPochhammer K k).eval (γ - x) *
        ∑ j ∈ range (m + 1), (m.choose j : K) * (-1 : K) ^ j *
          (ascPochhammer K j).eval γ * (ascPochhammer K j).eval (γ - x + (k : K)) *
          (ascPochhammer K (m - j)).eval ((γ + (k : K) + 1) + (j : K)) *
          (ascPochhammer K (m - j)).eval ((γ - x) + (j : K)) := by
    rw [mul_assoc, mul_assoc]; congr 1
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hch : (m.choose j : K) * (j ! : K) * (((m - j)! : K)) = (m ! : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hsf : (((m - j)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
    have hγx_split : (ascPochhammer K m).eval (γ - x) =
        (ascPochhammer K j).eval (γ - x) * (ascPochhammer K (m - j)).eval ((γ - x) + (j : K)) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjm, ascPochhammer_add_eq]
    have hp_γx := ascPochhammer_mul_shift_comm (γ - x) k j
    rw [acpTerm_of_le K x γ (show k + j ≤ n by omega), show n - k - j = m - j by omega,
      show γ + 1 + (k : K) + (j : K) = (γ + (k : K) + 1) + (j : K) by ring, hγx_split, ← hch]
    field_simp [hjf, hsf]
    linear_combination ((m.choose j : K) * (ascPochhammer K j).eval γ *
      (ascPochhammer K (m - j)).eval ((γ + (k : K) + 1) + (j : K)) *
      (ascPochhammer K (m - j)).eval ((γ - x) + (j : K))) * (-hp_γx)
  rw [hlhs, sum_choose_three_two_poly m γ (γ - x + (k : K)) (γ + (k : K) + 1) (γ - x)]
  have hsub_m : (∑ i ∈ range (min k m + 1), (m.choose i : K) *
      (ascPochhammer K i).eval γ * (ascPochhammer K i).eval ((γ - x) - (γ - x + (k : K))) *
      (ascPochhammer K (m - i)).eval ((γ + (k : K) + 1) - γ) *
      (ascPochhammer K (m - i)).eval ((γ - x) + (i : K))) =
      ∑ i ∈ range (m + 1), (m.choose i : K) *
        (ascPochhammer K i).eval γ * (ascPochhammer K i).eval ((γ - x) - (γ - x + (k : K))) *
        (ascPochhammer K (m - i)).eval ((γ + (k : K) + 1) - γ) *
        (ascPochhammer K (m - i)).eval ((γ - x) + (i : K)) := by
    refine sum_subset (range_mono (Nat.succ_le_succ (min_le_right k m))) fun i hi hnot ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hik : k < i := by
      have : ¬ i ≤ min k m := fun hle ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le hle))
      omega
    rw [show (γ - x) - (γ - x + (k : K)) = -(k : K) by ring,
      ascPochhammer_eval_neg_natCast_of_lt hik]
    ring
  rw [← hsub_m, mul_sum, Hypergeometric.terminatingGeneralized_def, mul_sum, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have hmin : i ≤ min k m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hik : i ≤ k := hmin.trans (min_le_left k m)
  have him : i ≤ m := hmin.trans (min_le_right k m)
  have hin : i ≤ n := him.trans (Nat.sub_le n k)
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  have h1k_split : (ascPochhammer K (m - i)).eval ((k : K) + 1) =
      (((n - i)! : K)) / (k ! : K) := by
    have h1p : ∀ s : ℕ, (ascPochhammer K s).eval 1 = (s ! : K) := fun s ↦ by
      induction s with
      | zero => simp
      | succ r ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring
    have hsp := ascPochhammer_add_eq (1 : K) k (m - i)
    rw [show k + (m - i) = n - i by omega, h1p (n - i), h1p k, add_comm (1 : K)] at hsp
    exact (eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).mpr (by linear_combination -hsp)
  have hγx_split : (ascPochhammer K m).eval (γ - x) =
      (ascPochhammer K i).eval (γ - x) * (ascPochhammer K (m - i)).eval ((γ - x) + (i : K)) := by
    conv_lhs => rw [← Nat.add_sub_of_le him, ascPochhammer_add_eq]
  have hch : (m.choose i : K) * (i ! : K) * (((m - i)! : K)) = (m ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hif : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hmif : (((m - i)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (m - i).factorial_ne_zero
  have hnif : (((n - i)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (n - i).factorial_ne_zero
  have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hγx_i := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hin hγx
  have hneg_ni_ne : (-1 : K) ^ i * (n ! : K) / (((n - i)! : K)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero i (by norm_num)) hnf) hnif
  have ha_eq : (-a)⁻¹ ^ k = a⁻¹ ^ k * (-1 : K) ^ k := by rw [← mul_pow]; congr 1; ring
  have hk2 : ((-1 : K) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [ha_eq]; generalize a⁻¹ ^ k = wa
  rw [show (γ - x) - (γ - x + (k : K)) = -(k : K) by ring,
    show (γ + (k : K) + 1) - γ = (k : K) + 1 by ring,
    show (k : K) - (n : K) = -((m : ℕ) : K) by dsimp only [m]; rw [Nat.cast_sub hkn]; ring,
    h1k_split, ascPochhammer_neg_natCast_eq hkn, ascPochhammer_neg_natCast_eq him,
    ascPochhammer_neg_natCast_eq hin, hγx_split, show n - k = m from rfl, ← hch]
  field_simp [hkf, hif, hmif, hnif, hnf, hγx_i, hneg_ni_ne]
  rw [hk2]; ring

/-- Topological-field `Hypergeometric.generalized` form of the second `${}_3F_2(1)` representation
of $\mathscr{C}_n(x; a, \gamma)$. -/
theorem eval_assocCharlierPoly_eq_sum_generalized_second (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] {a : K} (γ x : K) {n : ℕ} (ha : a ≠ 0)
    (hγx : (ascPochhammer K n).eval (γ - x) ≠ 0) :
    (assocCharlierPoly K a γ n).eval x =
      ∑ k ∈ range (n + 1), (-a)⁻¹ ^ k *
        ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (γ - x) / (k ! : K)) *
        Hypergeometric.generalized
          ![-(k : K), γ, (k : K) - (n : K)]
          ![-(n : K), γ - x] 1 := by
  rw [eval_assocCharlierPoly_eq_sum_terminatingGeneralized_second K γ x ha hγx]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (i₀ := 0) rfl]

end Papers.arxiv_2306_05371
