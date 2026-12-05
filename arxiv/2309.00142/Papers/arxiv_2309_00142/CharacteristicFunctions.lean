module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Lukas Spiegelhofer,
   "Block occurrences in the binary expansion", arXiv:2309.00142,
   https://arxiv.org/abs/2309.00142. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00142.DensityBounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic Functions, Fourier Inversion, and Matrix Recurrences

This module proves unit mass and polynomial moment summability of the distributions $a_t, b_t, c_t$,
defines the characteristic functions $\alpha_t(\vartheta), \beta_t(\vartheta), \gamma_t(\vartheta)$
using $\mathrm{e}(x) = \exp(i x)$, establishes the Fourier inversion identity
$c_t(k) = \frac{1}{2\pi} \int_{-\pi}^{\pi} \gamma_t(\vartheta)\,\mathrm{e}(-k\vartheta)
\,d\vartheta$,
and proves the matrix recurrences $S_{2t}(\vartheta) = D_0(\vartheta) S_t(\vartheta)$ and
$S_{2t+1}(\vartheta) = D_1(\vartheta) S_t(\vartheta)$ with initial vector $S_0(\vartheta)$ and the
stabilization identities $\alpha_{8t} = \alpha_{4t} = \beta_{8t} = \beta_{4t}$ from Bartosz
Sobolewski and Lukas Spiegelhofer, *Block occurrences in
the binary expansion* (`arXiv:2309.00142`, `Block_occurences.tex`,
Section 3).

## Main declarations

* `Papers.arxiv_2309_00142.expI`: complex exponential $\mathrm{e}(x) = \exp(i x)$.
* `Papers.arxiv_2309_00142.summable_evenDiffDensity`,
  `Papers.arxiv_2309_00142.summable_oddDiffDensity`,
  `Papers.arxiv_2309_00142.summable_diffDensity`,
  `Papers.arxiv_2309_00142.summable_pow_mul_evenDiffDensity`,
  `Papers.arxiv_2309_00142.summable_pow_mul_oddDiffDensity`: summability of probability mass
  functions and all polynomial moments.
* `Papers.arxiv_2309_00142.tsum_evenDiffDensity`,
  `Papers.arxiv_2309_00142.tsum_oddDiffDensity`,
  `Papers.arxiv_2309_00142.tsum_diffDensity`: unit total probability mass
  $\sum_{k\in\mathbb{Z}} a_t(k) = \sum_{k\in\mathbb{Z}} b_t(k) = \sum_{k\in\mathbb{Z}} c_t(k) = 1$.
* `Papers.arxiv_2309_00142.evenCharFun`, `Papers.arxiv_2309_00142.oddCharFun`,
  `Papers.arxiv_2309_00142.charFun`: characteristic functions $\alpha_t, \beta_t, \gamma_t$.
* `Papers.arxiv_2309_00142.diffDensity_eq_integral_charFun`: Fourier inversion formula for
  $c_t(k)$.
* `Papers.arxiv_2309_00142.charVec`, `Papers.arxiv_2309_00142.matD0`,
  `Papers.arxiv_2309_00142.matD1`, `Papers.arxiv_2309_00142.charVec_two_mul`,
  `Papers.arxiv_2309_00142.charVec_two_mul_add_one`,
  `Papers.arxiv_2309_00142.charVec_zero`,
  `Papers.arxiv_2309_00142.evenCharFun_eight_mul_eq`: Proposition `\ref{prop_char_rec}`.

## Source correspondence

From `Block_occurences.tex` (`arXiv:2309.00142`):
* Subsection 1.1 (line 261): $\mathrm{e}(\vartheta) = \exp(i \vartheta)$ (`expI`).
* Section 3 opening (lines 453–455): $\gamma_t(\vartheta)$ and Fourier inversion
  (`diffDensity_eq_integral_charFun`).
* Subsection 3.1 (lines 654–730): $\alpha_t, \beta_t, \gamma_t$, $S_t, D_0, D_1$, and Proposition
  `\ref{prop_char_rec}`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex MeasureTheory Set

namespace Papers.arxiv_2309_00142

/-! ### Complex exponential $\mathrm{e}(x) = \exp(i x)$ -/

/-- Complex exponential $\mathrm{e}(x) = \exp(i x)$ (`Block_occurences.tex`, line 261). -/
noncomputable def expI (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (x : ℂ))

lemma expI_def (x : ℝ) : expI x = Complex.exp (Complex.I * (x : ℂ)) := rfl

@[simp]
lemma expI_zero : expI 0 = 1 := by
  simp [expI]

lemma expI_add (x y : ℝ) : expI (x + y) = expI x * expI y := by
  simp only [expI, ofReal_add, mul_add, Complex.exp_add]

lemma expI_sub (x y : ℝ) : expI (x - y) = expI x * expI (-y) := by
  rw [sub_eq_add_neg, expI_add]

@[simp]
lemma norm_expI (x : ℝ) : ‖expI x‖ = 1 := by
  rw [expI, mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma expI_two_mul (x : ℝ) : expI (2 * x) = expI x * expI x := by
  rw [two_mul, expI_add]

lemma expI_neg_mul_expI (x : ℝ) : expI (-x) * expI x = 1 := by
  rw [← expI_add, neg_add_cancel, expI_zero]

lemma expI_mul_expI_neg (x : ℝ) : expI x * expI (-x) = 1 := by
  rw [← expI_add, add_neg_cancel, expI_zero]

/-! ### Polynomial moment summability and unit mass of $a_t, b_t, c_t$ -/

private lemma summable_neg_zpow_two_mul_pow (p : ℕ) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℝ) ^ p) * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
  have hgeom : Summable (fun j : ℕ ↦ ((j + 1 : ℝ) ^ p) * (1 / 2 : ℝ) ^ j) := by
    have h0 := summable_pow_mul_geometric_of_norm_lt_one p
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have hshift : Summable (fun j : ℕ ↦ ((j + 1 : ℝ) ^ p) * (1 / 2 : ℝ) ^ (j + 1)) := by
      simpa using (summable_nat_add_iff 1).mpr h0
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hshift.mul_right (2 : ℝ)
  refine (hgeom.mul_left (1 / 2 : ℝ)).congr fun j ↦ ?_
  rw [zpow_neg, zpow_natCast, pow_succ, one_div, inv_pow]
  ring

/-- Polynomial moments $\sum_{k\in\mathbb{Z}} |k|^p a_t(k)$ are summable for every
$p \in \mathbb{N}$. -/
theorem summable_pow_mul_evenDiffDensity (t p : ℕ) :
    Summable (fun k : ℤ ↦ |(k : ℝ)| ^ p * evenDiffDensity t k) := by
  obtain ⟨C, hC0, hC⟩ := exists_geometric_bound_diffDensity t
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine summable_of_ne_finset_zero (s := Finset.Icc 0 (t + 1)) fun n hn ↦ ?_
    simp only [Finset.mem_Icc, zero_le, true_and, not_le] at hn
    have hzero := (evenDiffDensity_and_oddDiffDensity_eq_zero_of_gt t n (by omega)).1
    simp [hzero]
  · have hbound := (summable_neg_zpow_two_mul_pow p).mul_left (2 * C)
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) p)
      (evenDiffDensity_nonneg t _)) (fun n ↦ ?_) hbound
    push_cast
    have h1 := (hC (-(n : ℤ))).1
    have habs : |(-(n : ℝ))| ^ p ≤ (n + 1 : ℝ) ^ p := by
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) p
    have hz : (2 : ℝ) ^ (-(n : ℤ)) = 2 * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
      have : -(n : ℤ) = 1 + -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    have hnonneg : 0 ≤ evenDiffDensity t (-(n : ℤ)) := evenDiffDensity_nonneg t _
    have hpow_nn : 0 ≤ (n + 1 : ℝ) ^ p := pow_nonneg (by positivity) p
    calc |(-(n : ℝ))| ^ p * evenDiffDensity t (-(n : ℤ))
        ≤ (n + 1 : ℝ) ^ p * evenDiffDensity t (-(n : ℤ)) :=
          mul_le_mul_of_nonneg_right habs hnonneg
      _ ≤ (n + 1 : ℝ) ^ p * (C * (2 : ℝ) ^ (-(n : ℤ))) :=
          mul_le_mul_of_nonneg_left h1 hpow_nn
      _ = 2 * C * ((n + 1 : ℝ) ^ p * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) := by
          rw [hz]; ring

/-- Polynomial moments $\sum_{k\in\mathbb{Z}} |k|^p b_t(k)$ are summable for every
$p \in \mathbb{N}$. -/
theorem summable_pow_mul_oddDiffDensity (t p : ℕ) :
    Summable (fun k : ℤ ↦ |(k : ℝ)| ^ p * oddDiffDensity t k) := by
  obtain ⟨C, hC0, hC⟩ := exists_geometric_bound_diffDensity t
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine summable_of_ne_finset_zero (s := Finset.Icc 0 (t + 1)) fun n hn ↦ ?_
    simp only [Finset.mem_Icc, zero_le, true_and, not_le] at hn
    have hzero := (evenDiffDensity_and_oddDiffDensity_eq_zero_of_gt t n (by omega)).2
    simp [hzero]
  · have hbound := (summable_neg_zpow_two_mul_pow p).mul_left (2 * C)
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) p)
      (oddDiffDensity_nonneg t _)) (fun n ↦ ?_) hbound
    push_cast
    have h1 := (hC (-(n : ℤ))).2
    have habs : |(-(n : ℝ))| ^ p ≤ (n + 1 : ℝ) ^ p := by
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) p
    have hz : (2 : ℝ) ^ (-(n : ℤ)) = 2 * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
      have : -(n : ℤ) = 1 + -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    have hnonneg : 0 ≤ oddDiffDensity t (-(n : ℤ)) := oddDiffDensity_nonneg t _
    have hpow_nn : 0 ≤ (n + 1 : ℝ) ^ p := pow_nonneg (by positivity) p
    calc |(-(n : ℝ))| ^ p * oddDiffDensity t (-(n : ℤ))
        ≤ (n + 1 : ℝ) ^ p * oddDiffDensity t (-(n : ℤ)) :=
          mul_le_mul_of_nonneg_right habs hnonneg
      _ ≤ (n + 1 : ℝ) ^ p * (C * (2 : ℝ) ^ (-(n : ℤ))) :=
          mul_le_mul_of_nonneg_left h1 hpow_nn
      _ = 2 * C * ((n + 1 : ℝ) ^ p * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) := by
          rw [hz]; ring

theorem summable_evenDiffDensity (t : ℕ) : Summable (evenDiffDensity t) := by
  simpa using summable_pow_mul_evenDiffDensity t 0

theorem summable_oddDiffDensity (t : ℕ) : Summable (oddDiffDensity t) := by
  simpa using summable_pow_mul_oddDiffDensity t 0

theorem summable_diffDensity (t : ℕ) : Summable (diffDensity t) := by
  have h := ((summable_evenDiffDensity t).add (summable_oddDiffDensity t)).div_const 2
  exact h.congr fun k ↦ (diffDensity_eq t k).symm

theorem summable_int_mul_evenDiffDensity (t : ℕ) :
    Summable (fun k : ℤ ↦ (k : ℝ) * evenDiffDensity t k) := by
  refine Summable.of_norm_bounded (summable_pow_mul_evenDiffDensity t 1) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (evenDiffDensity_nonneg t k), pow_one]

theorem summable_int_mul_oddDiffDensity (t : ℕ) :
    Summable (fun k : ℤ ↦ (k : ℝ) * oddDiffDensity t k) := by
  refine Summable.of_norm_bounded (summable_pow_mul_oddDiffDensity t 1) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (oddDiffDensity_nonneg t k), pow_one]

theorem summable_sq_mul_evenDiffDensity (t : ℕ) :
    Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * evenDiffDensity t k) := by
  simpa [sq_abs] using summable_pow_mul_evenDiffDensity t 2

theorem summable_sq_mul_oddDiffDensity (t : ℕ) :
    Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * oddDiffDensity t k) := by
  simpa [sq_abs] using summable_pow_mul_oddDiffDensity t 2

private lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    (∑' k : ℤ, f k) =
      f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ))
      invFun := fun k : ℤ ↦
        if 0 ≤ k then Sum.inl k.natAbs else Sum.inr (k.natAbs - 1)
      left_inv := fun x ↦ by
        rcases x with n | n <;> simp only [Sum.elim_inl, Sum.elim_inr]
        · split_ifs with h <;> [congr 1; exfalso]; omega
        · split_ifs with h <;> [exfalso; congr 1]; omega
      right_inv := fun k ↦ by
        dsimp only
        split_ifs with h <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega }
  have hf_sum : Summable (fun c : ℕ ⊕ ℕ ↦ f (e c)) := (e.summable_iff).mpr hf
  have hnat : Summable (fun n : ℕ ↦ f (n : ℤ)) := hf.comp_injective Nat.cast_injective
  rw [← e.tsum_eq,
    ((hf_sum.comp_injective Sum.inl_injective).hasSum.sum
      (hf_sum.comp_injective Sum.inr_injective).hasSum).tsum_eq]
  dsimp only [e, Equiv.coe_fn_mk, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  rw [hnat.tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_assoc]

/-- Total probability mass of $a_t$ and $b_t$ is $1$ for every $t \in \mathbb{N}$. -/
theorem tsum_evenDiffDensity_and_oddDiffDensity (t : ℕ) :
    (∑' k : ℤ, evenDiffDensity t k) = 1 ∧ (∑' k : ℤ, oddDiffDensity t k) = 1 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · constructor
      · simp [evenDiffDensity_zero]
      · simp [oddDiffDensity_zero]
    rcases eq_or_ne t 1 with rfl | ht1
    · constructor
      · have hfin : ∀ k : ℤ, k ∉ ({0, 1} : Finset ℤ) → evenDiffDensity 1 k = 0 := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact evenDiffDensity_one_of_ne hk.1 hk.2
        rw [tsum_eq_sum hfin, Finset.sum_pair (by decide)]
        rw [evenDiffDensity_one_zero, evenDiffDensity_one_one]
        norm_num
      · rw [tsum_int_split (summable_oddDiffDensity 1)]
        have hpos : (∑' n : ℕ, oddDiffDensity 1 ((n + 1 : ℕ) : ℤ)) = 1 / 4 := by
          rw [tsum_eq_single 0]
          · simpa using oddDiffDensity_one_one
          · intro n hn
            exact oddDiffDensity_one_of_one_lt (by omega)
        have hneg : (∑' n : ℕ, oddDiffDensity 1 (-((n + 1 : ℕ) : ℤ))) = 3 / 8 := by
          have hterm : (fun n : ℕ ↦ oddDiffDensity 1 (-((n + 1 : ℕ) : ℤ))) =
              fun n : ℕ ↦ (3 / 16 : ℝ) * (1 / 2 : ℝ) ^ n := by
            ext n
            rw [oddDiffDensity_one_of_le_zero (by omega)]
            have hz : (-((n + 1 : ℕ) : ℤ) - 3) = -((n + 4 : ℕ) : ℤ) := by push_cast; ring
            rw [hz, zpow_neg, zpow_natCast, one_div, inv_pow]
            have hp : (2 : ℝ) ^ (n + 4) = 16 * (2 : ℝ) ^ n := by ring
            rw [hp]
            field_simp
          rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
        rw [hpos, hneg, oddDiffDensity_one_of_le_zero (le_refl 0)]
        have hz0 : ((0 : ℤ) - 3) = -((3 : ℕ) : ℤ) := by norm_num
        rw [hz0, zpow_neg, zpow_natCast]
        norm_num
    have hmod4 : t % 4 < 4 := Nat.mod_lt t (by decide)
    have hdiv4 : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
    have hshift_sub : ∀ (u : ℕ), (∑' k : ℤ, oddDiffDensity u (k - 1)) =
        ∑' k : ℤ, oddDiffDensity u k := fun u ↦ Equiv.tsum_eq (Equiv.subRight 1) _
    have hshift_sub_a : ∀ (u : ℕ), (∑' k : ℤ, evenDiffDensity u (k - 1)) =
        ∑' k : ℤ, evenDiffDensity u k := fun u ↦ Equiv.tsum_eq (Equiv.subRight 1) _
    have hshift_add : ∀ (u : ℕ), (∑' k : ℤ, oddDiffDensity u (k + 1)) =
        ∑' k : ℤ, oddDiffDensity u k := fun u ↦ Equiv.tsum_eq (Equiv.addRight 1) _
    rcases eq_or_ne (t % 4) 0 with hr0 | hr0
    · obtain ⟨ha, hb⟩ := ih (2 * (t / 4)) (by omega)
      have hsum :
          (∑' k : ℤ,
            (evenDiffDensity (2 * (t / 4)) k + oddDiffDensity (2 * (t / 4)) k) / 2) = 1 := by
        rw [tsum_div_const,
          ((summable_evenDiffDensity _).tsum_add (summable_oddDiffDensity _)), ha, hb]
        norm_num
      rw [hdiv4, hr0, add_zero]
      exact ⟨by simpa [evenDiffDensity_four_mul_zero] using hsum,
        by simpa [oddDiffDensity_four_mul_zero] using hsum⟩
    rcases eq_or_ne (t % 4) 1 with hr1 | hr1
    · obtain ⟨ha1, hb1⟩ := ih (2 * (t / 4)) (by omega)
      obtain ⟨ha2, hb2⟩ := ih (2 * (t / 4) + 1) (by omega)
      rw [hdiv4, hr1]
      constructor
      · simp_rw [evenDiffDensity_four_mul_one]
        let f₁ : ℤ → ℝ := fun k ↦ evenDiffDensity (2 * (t / 4)) k
        let f₂ : ℤ → ℝ := fun k ↦ oddDiffDensity (2 * (t / 4)) (k - 1)
        have hf₂ : Summable f₂ :=
          (summable_oddDiffDensity _).comp_injective (fun _ _ h ↦ by omega)
        change (∑' k : ℤ, (f₁ k + f₂ k) / 2) = 1
        rw [tsum_div_const, (summable_evenDiffDensity _).tsum_add hf₂]
        dsimp only [f₁, f₂]
        rw [ha1, hshift_sub, hb1]
        norm_num
      · simp_rw [oddDiffDensity_four_mul_one]
        let f₁ : ℤ → ℝ := fun k ↦ evenDiffDensity (2 * (t / 4) + 1) k
        let f₂ : ℤ → ℝ := fun k ↦ oddDiffDensity (2 * (t / 4) + 1) (k + 1)
        have hf₂ : Summable f₂ :=
          (summable_oddDiffDensity _).comp_injective (fun _ _ h ↦ by omega)
        change (∑' k : ℤ, (f₁ k + f₂ k) / 2) = 1
        rw [tsum_div_const, (summable_evenDiffDensity _).tsum_add hf₂]
        dsimp only [f₁, f₂]
        rw [ha2, hshift_add, hb2]
        norm_num
    rcases eq_or_ne (t % 4) 2 with hr2 | hr2
    · obtain ⟨ha, hb⟩ := ih (2 * (t / 4) + 1) (by omega)
      rw [hdiv4, hr2]
      constructor
      · simp_rw [evenDiffDensity_four_mul_two]
        rw [tsum_div_const,
          ((summable_evenDiffDensity _).tsum_add (summable_oddDiffDensity _)), ha, hb]
        norm_num
      · simp_rw [oddDiffDensity_four_mul_two]
        let f₁ : ℤ → ℝ := fun k ↦ evenDiffDensity (2 * (t / 4) + 1) (k - 1)
        let f₂ : ℤ → ℝ := fun k ↦ oddDiffDensity (2 * (t / 4) + 1) (k + 1)
        have hf₁ : Summable f₁ :=
          (summable_evenDiffDensity _).comp_injective (fun _ _ h ↦ by omega)
        have hf₂ : Summable f₂ :=
          (summable_oddDiffDensity _).comp_injective (fun _ _ h ↦ by omega)
        change (∑' k : ℤ, (f₁ k + f₂ k) / 2) = 1
        rw [tsum_div_const, hf₁.tsum_add hf₂]
        dsimp only [f₁, f₂]
        rw [hshift_sub_a, ha, hshift_add, hb]
        norm_num
    · have hr3 : t % 4 = 3 := by omega
      obtain ⟨ha1, hb1⟩ := ih (2 * (t / 4) + 1) (by omega)
      obtain ⟨ha2, hb2⟩ := ih (2 * (t / 4) + 2) (by omega)
      rw [hdiv4, hr3]
      constructor
      · simp_rw [evenDiffDensity_four_mul_three]
        let f₁ : ℤ → ℝ := fun k ↦ evenDiffDensity (2 * (t / 4) + 1) (k - 1)
        let f₂ : ℤ → ℝ := fun k ↦ oddDiffDensity (2 * (t / 4) + 1) k
        have hf₁ : Summable f₁ :=
          (summable_evenDiffDensity _).comp_injective (fun _ _ h ↦ by omega)
        change (∑' k : ℤ, (f₁ k + f₂ k) / 2) = 1
        rw [tsum_div_const, hf₁.tsum_add (summable_oddDiffDensity _)]
        dsimp only [f₁, f₂]
        rw [hshift_sub_a, ha1, hb1]
        norm_num
      · simp_rw [oddDiffDensity_four_mul_three]
        let f₁ : ℤ → ℝ := fun k ↦ evenDiffDensity (2 * (t / 4) + 2) k
        let f₂ : ℤ → ℝ := fun k ↦ oddDiffDensity (2 * (t / 4) + 2) (k + 1)
        have hf₂ : Summable f₂ :=
          (summable_oddDiffDensity _).comp_injective (fun _ _ h ↦ by omega)
        change (∑' k : ℤ, (f₁ k + f₂ k) / 2) = 1
        rw [tsum_div_const, (summable_evenDiffDensity _).tsum_add hf₂]
        dsimp only [f₁, f₂]
        rw [ha2, hshift_add, hb2]
        norm_num

theorem tsum_evenDiffDensity (t : ℕ) : (∑' k : ℤ, evenDiffDensity t k) = 1 :=
  (tsum_evenDiffDensity_and_oddDiffDensity t).1

theorem tsum_oddDiffDensity (t : ℕ) : (∑' k : ℤ, oddDiffDensity t k) = 1 :=
  (tsum_evenDiffDensity_and_oddDiffDensity t).2

theorem tsum_diffDensity (t : ℕ) : (∑' k : ℤ, diffDensity t k) = 1 := by
  simp_rw [diffDensity_eq]
  rw [tsum_div_const, ((summable_evenDiffDensity t).tsum_add (summable_oddDiffDensity t)),
    tsum_evenDiffDensity, tsum_oddDiffDensity]
  norm_num

/-! ### Characteristic functions $\alpha_t, \beta_t, \gamma_t$ and Fourier inversion -/

/-- Characteristic function
$\alpha_t(\vartheta) = \sum_{k\in\mathbb{Z}} a_t(k)\mathrm{e}(k\vartheta)$. -/
noncomputable def evenCharFun (t : ℕ) (θ : ℝ) : ℂ :=
  ∑' k : ℤ, (evenDiffDensity t k : ℂ) * expI ((k : ℝ) * θ)

/-- Characteristic function
$\beta_t(\vartheta) = \sum_{k\in\mathbb{Z}} b_t(k)\mathrm{e}(k\vartheta)$. -/
noncomputable def oddCharFun (t : ℕ) (θ : ℝ) : ℂ :=
  ∑' k : ℤ, (oddDiffDensity t k : ℂ) * expI ((k : ℝ) * θ)

/-- Characteristic function
$\gamma_t(\vartheta) = \sum_{k\in\mathbb{Z}} c_t(k)\mathrm{e}(k\vartheta)$. -/
noncomputable def charFun (t : ℕ) (θ : ℝ) : ℂ :=
  ∑' k : ℤ, (diffDensity t k : ℂ) * expI ((k : ℝ) * θ)

lemma charFun_def (t : ℕ) (θ : ℝ) :
    charFun t θ = ∑' k : ℤ, (diffDensity t k : ℂ) * expI ((k : ℝ) * θ) := rfl

lemma summable_evenCharFun_term (t : ℕ) (θ : ℝ) :
    Summable (fun k : ℤ ↦ (evenDiffDensity t k : ℂ) * expI ((k : ℝ) * θ)) := by
  refine Summable.of_norm_bounded (summable_evenDiffDensity t) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, norm_expI, mul_one,
    Real.norm_of_nonneg (evenDiffDensity_nonneg t k)]

lemma summable_oddCharFun_term (t : ℕ) (θ : ℝ) :
    Summable (fun k : ℤ ↦ (oddDiffDensity t k : ℂ) * expI ((k : ℝ) * θ)) := by
  refine Summable.of_norm_bounded (summable_oddDiffDensity t) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, norm_expI, mul_one,
    Real.norm_of_nonneg (oddDiffDensity_nonneg t k)]

lemma summable_charFun_term (t : ℕ) (θ : ℝ) :
    Summable (fun k : ℤ ↦ (diffDensity t k : ℂ) * expI ((k : ℝ) * θ)) := by
  refine Summable.of_norm_bounded (summable_diffDensity t) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, norm_expI, mul_one,
    Real.norm_of_nonneg (diffDensity_nonneg t k)]

/-- Relation $\gamma_t(\vartheta) = \frac{1}{2}(\alpha_t(\vartheta) + \beta_t(\vartheta))$. -/
theorem charFun_eq (t : ℕ) (θ : ℝ) :
    charFun t θ = (evenCharFun t θ + oddCharFun t θ) / 2 := by
  unfold charFun evenCharFun oddCharFun
  have hterm : (fun k : ℤ ↦ (diffDensity t k : ℂ) * expI ((k : ℝ) * θ)) =
      fun k : ℤ ↦ ((evenDiffDensity t k : ℂ) * expI ((k : ℝ) * θ) +
        (oddDiffDensity t k : ℂ) * expI ((k : ℝ) * θ)) / 2 := by
    ext k
    rw [diffDensity_eq]
    push_cast
    ring
  rw [hterm, tsum_div_const,
    (summable_evenCharFun_term t θ).tsum_add (summable_oddCharFun_term t θ)]

@[simp]
lemma evenCharFun_zero (t : ℕ) : evenCharFun t 0 = 1 := by
  simp only [evenCharFun, mul_zero, expI_zero, mul_one]
  exact_mod_cast tsum_evenDiffDensity t

@[simp]
lemma oddCharFun_zero (t : ℕ) : oddCharFun t 0 = 1 := by
  simp only [oddCharFun, mul_zero, expI_zero, mul_one]
  exact_mod_cast tsum_oddDiffDensity t

@[simp]
lemma charFun_zero (t : ℕ) : charFun t 0 = 1 := by
  rw [charFun_eq, evenCharFun_zero, oddCharFun_zero]
  norm_num

lemma norm_evenCharFun_le_one (t : ℕ) (θ : ℝ) : ‖evenCharFun t θ‖ ≤ 1 := by
  calc ‖evenCharFun t θ‖
      ≤ ∑' k : ℤ, ‖(evenDiffDensity t k : ℂ) * expI ((k : ℝ) * θ)‖ :=
        norm_tsum_le_tsum_norm (summable_evenCharFun_term t θ).norm
    _ = ∑' k : ℤ, evenDiffDensity t k := by
        congr 1 with k
        rw [norm_mul, Complex.norm_real, norm_expI, mul_one,
          Real.norm_of_nonneg (evenDiffDensity_nonneg t k)]
    _ = 1 := tsum_evenDiffDensity t

lemma norm_oddCharFun_le_one (t : ℕ) (θ : ℝ) : ‖oddCharFun t θ‖ ≤ 1 := by
  calc ‖oddCharFun t θ‖
      ≤ ∑' k : ℤ, ‖(oddDiffDensity t k : ℂ) * expI ((k : ℝ) * θ)‖ :=
        norm_tsum_le_tsum_norm (summable_oddCharFun_term t θ).norm
    _ = ∑' k : ℤ, oddDiffDensity t k := by
        congr 1 with k
        rw [norm_mul, Complex.norm_real, norm_expI, mul_one,
          Real.norm_of_nonneg (oddDiffDensity_nonneg t k)]
    _ = 1 := tsum_oddDiffDensity t

lemma norm_charFun_le_one (t : ℕ) (θ : ℝ) : ‖charFun t θ‖ ≤ 1 := by
  rw [charFun_eq, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (evenCharFun t θ) (oddCharFun t θ),
    norm_evenCharFun_le_one t θ, norm_oddCharFun_le_one t θ]

private lemma integral_expI_int_sub (m k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, expI ((m : ℝ) * θ) * expI (-(k : ℝ) * θ) =
      if m = k then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hmk
  · subst hmk
    have h1 : ∀ θ : ℝ, expI ((m : ℝ) * θ) * expI (-(m : ℝ) * θ) = 1 := fun θ ↦ by
      rw [← expI_add]
      have : (m : ℝ) * θ + -(m : ℝ) * θ = 0 := by ring
      rw [this, expI_zero]
    simp_rw [h1]
    rw [intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · have hsub_ne : ((m - k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmk)
    have hcoeff_ne : Complex.I * ((m - k : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero hsub_ne
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ ↦
          Complex.exp (Complex.I * ((m - k : ℤ) : ℂ) * (x : ℂ)) /
            (Complex.I * ((m - k : ℤ) : ℂ)))
          (expI ((m : ℝ) * θ) * expI (-(k : ℝ) * θ)) θ := by
      intro θ _
      have hd1 : HasDerivAt (fun x : ℝ ↦ Complex.I * ((m - k : ℤ) : ℂ) * (x : ℂ))
          (Complex.I * ((m - k : ℤ) : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul
          (Complex.I * ((m - k : ℤ) : ℂ))
      have hd2 := (Complex.hasDerivAt_exp _).comp θ hd1
      have hd3 := hd2.div_const (Complex.I * ((m - k : ℤ) : ℂ))
      simp only [Function.comp_apply, mul_div_cancel_right₀ _ hcoeff_ne] at hd3
      convert hd3 using 1
      rw [← expI_add]
      simp only [expI, Int.cast_sub]
      congr 1
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by
        unfold expI
        fun_prop) _ _)]
    have hexp_eq : Complex.exp (Complex.I * ((m - k : ℤ) : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * ((m - k : ℤ) : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨m - k, ?_⟩
      push_cast
      ring
    rw [hexp_eq, sub_self]

/-- Fourier inversion formula (`Block_occurences.tex`, lines 455 and 1467):
$c_t(k) = \frac{1}{2\pi} \int_{-\pi}^{\pi} \gamma_t(\vartheta)\,
\mathrm{e}(-k\vartheta)\,d\vartheta$.
-/
theorem diffDensity_eq_integral_charFun (t : ℕ) (k : ℤ) :
    (diffDensity t k : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi, charFun t θ * expI (-(k : ℝ) * θ) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hpi_le]
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let F : ℤ → ℝ → ℂ := fun m θ ↦
    (diffDensity t m : ℂ) * (expI ((m : ℝ) * θ) * expI (-(k : ℝ) * θ))
  have hF_int : ∀ m : ℤ, Integrable (F m) μ := by
    intro m
    refine Continuous.integrableOn_Ioc ?_
    unfold F expI
    fun_prop
  have hF_norm : ∀ m : ℤ, (∫ θ, ‖F m θ‖ ∂μ) = (2 * Real.pi) * diffDensity t m := by
    intro m
    have hnorm_eq : ∀ θ : ℝ, ‖F m θ‖ = diffDensity t m := fun θ ↦ by
      simp only [F, norm_mul, Complex.norm_real, norm_expI, mul_one,
        Real.norm_of_nonneg (diffDensity_nonneg t m)]
    simp_rw [hnorm_eq]
    dsimp only [μ]
    rw [MeasureTheory.integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioc, smul_eq_mul,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hF_sum : Summable (fun m : ℤ ↦ ∫ θ, ‖F m θ‖ ∂μ) := by
    simp_rw [hF_norm]
    exact (summable_diffDensity t).mul_left (2 * Real.pi)
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpoint : ∀ θ : ℝ, charFun t θ * expI (-(k : ℝ) * θ) = ∑' m : ℤ, F m θ := by
    intro θ
    unfold charFun F
    rw [← tsum_mul_right]
    congr 1 with m
    ring
  simp_rw [hpoint]
  rw [← hswap]
  have hterm_int : ∀ m : ℤ, (∫ θ, F m θ ∂μ) =
      if m = k then (diffDensity t k : ℂ) * (2 * Real.pi : ℂ) else 0 := by
    intro m
    dsimp only [F, μ]
    rw [← intervalIntegral.integral_of_le hpi_le, intervalIntegral.integral_const_mul,
      integral_expI_int_sub]
    split_ifs with hmk
    · subst hmk; rfl
    · simp
  simp_rw [hterm_int]
  rw [tsum_ite_eq]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num) this
  field_simp

/-! ### Matrix recurrences for characteristic functions -/

/-- Column vector $S_t(\vartheta) = (\alpha_{2t}, \beta_{2t}, \alpha_{2t+1}, \beta_{2t+1},
\alpha_{2t+2}, \beta_{2t+2})^T \in \mathbb{C}^6$. -/
noncomputable def charVec (t : ℕ) (θ : ℝ) : Fin 6 → ℂ
  | 0 => evenCharFun (2 * t) θ
  | 1 => oddCharFun (2 * t) θ
  | 2 => evenCharFun (2 * t + 1) θ
  | 3 => oddCharFun (2 * t + 1) θ
  | 4 => evenCharFun (2 * t + 2) θ
  | 5 => oddCharFun (2 * t + 2) θ

lemma charVec_zero_apply (t : ℕ) (θ : ℝ) : charVec t θ 0 = evenCharFun (2 * t) θ := rfl
lemma charVec_one_apply (t : ℕ) (θ : ℝ) : charVec t θ 1 = oddCharFun (2 * t) θ := rfl
lemma charVec_two_apply (t : ℕ) (θ : ℝ) : charVec t θ 2 = evenCharFun (2 * t + 1) θ := rfl
lemma charVec_three_apply (t : ℕ) (θ : ℝ) : charVec t θ 3 = oddCharFun (2 * t + 1) θ := rfl
lemma charVec_four_apply (t : ℕ) (θ : ℝ) : charVec t θ 4 = evenCharFun (2 * t + 2) θ := rfl
lemma charVec_five_apply (t : ℕ) (θ : ℝ) : charVec t θ 5 = oddCharFun (2 * t + 2) θ := rfl

/-- Transition matrix $D_0(\vartheta) \in M_6(\mathbb{C})$ (`Block_occurences.tex`, line 679). -/
noncomputable def matD0 (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  (1 / 2 : ℂ) • !![
    1, 1, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0;
    1, expI θ, 0, 0, 0, 0;
    0, 0, 1, expI (-θ), 0, 0;
    0, 0, 1, 1, 0, 0;
    0, 0, expI θ, expI (-θ), 0, 0
  ]

/-- Transition matrix $D_1(\vartheta) \in M_6(\mathbb{C})$ (`Block_occurences.tex`, line 690). -/
noncomputable def matD1 (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  (1 / 2 : ℂ) • !![
    0, 0, 1, 1, 0, 0;
    0, 0, expI θ, expI (-θ), 0, 0;
    0, 0, expI θ, 1, 0, 0;
    0, 0, 0, 0, 1, expI (-θ);
    0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 1, 1
  ]

lemma matD0_mulVec (θ : ℝ) (v : Fin 6 → ℂ) :
    Matrix.mulVec (matD0 θ) v =
      ![(v 0 + v 1) / 2, (v 0 + v 1) / 2, (v 0 + expI θ * v 1) / 2,
        (v 2 + expI (-θ) * v 3) / 2, (v 2 + v 3) / 2,
        (expI θ * v 2 + expI (-θ) * v 3) / 2] := by
  ext i; fin_cases i <;>
    simp only [matD0, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
  · change 1 / 2 * 1 * v 0 + 1 / 2 * 1 * v 1 + 1 / 2 * 0 * v 2 +
      1 / 2 * 0 * v 3 + 1 / 2 * 0 * v 4 + 1 / 2 * 0 * v 5 = (v 0 + v 1) / 2; ring
  · change 1 / 2 * 1 * v 0 + 1 / 2 * 1 * v 1 + 1 / 2 * 0 * v 2 +
      1 / 2 * 0 * v 3 + 1 / 2 * 0 * v 4 + 1 / 2 * 0 * v 5 = (v 0 + v 1) / 2; ring
  · change 1 / 2 * 1 * v 0 + 1 / 2 * expI θ * v 1 + 1 / 2 * 0 * v 2 +
      1 / 2 * 0 * v 3 + 1 / 2 * 0 * v 4 + 1 / 2 * 0 * v 5 =
      (v 0 + expI θ * v 1) / 2; ring
  · change 1 / 2 * 0 * v 0 + 1 / 2 * 0 * v 1 + 1 / 2 * 1 * v 2 +
      1 / 2 * expI (-θ) * v 3 + 1 / 2 * 0 * v 4 + 1 / 2 * 0 * v 5 =
      (v 2 + expI (-θ) * v 3) / 2; ring
  · change 1 / 2 * 0 * v 0 + 1 / 2 * 0 * v 1 + 1 / 2 * 1 * v 2 +
      1 / 2 * 1 * v 3 + 1 / 2 * 0 * v 4 + 1 / 2 * 0 * v 5 = (v 2 + v 3) / 2; ring
  · change 1 / 2 * 0 * v 0 + 1 / 2 * 0 * v 1 + 1 / 2 * expI θ * v 2 +
      1 / 2 * expI (-θ) * v 3 + 1 / 2 * 0 * v 4 + 1 / 2 * 0 * v 5 =
      (expI θ * v 2 + expI (-θ) * v 3) / 2; ring

lemma matD1_mulVec (θ : ℝ) (v : Fin 6 → ℂ) :
    Matrix.mulVec (matD1 θ) v =
      ![(v 2 + v 3) / 2, (expI θ * v 2 + expI (-θ) * v 3) / 2,
        (expI θ * v 2 + v 3) / 2, (v 4 + expI (-θ) * v 5) / 2,
        (v 4 + v 5) / 2, (v 4 + v 5) / 2] := by
  ext i; fin_cases i <;>
    simp only [matD1, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
  · change 1 / 2 * 0 * v 0 + 1 / 2 * 0 * v 1 + 1 / 2 * 1 * v 2 +
      1 / 2 * 1 * v 3 + 1 / 2 * 0 * v 4 + 1 / 2 * 0 * v 5 = (v 2 + v 3) / 2; ring
  · change 1 / 2 * 0 * v 0 + 1 / 2 * 0 * v 1 + 1 / 2 * expI θ * v 2 +
      1 / 2 * expI (-θ) * v 3 + 1 / 2 * 0 * v 4 + 1 / 2 * 0 * v 5 =
      (expI θ * v 2 + expI (-θ) * v 3) / 2; ring
  · change 1 / 2 * 0 * v 0 + 1 / 2 * 0 * v 1 + 1 / 2 * expI θ * v 2 +
      1 / 2 * 1 * v 3 + 1 / 2 * 0 * v 4 + 1 / 2 * 0 * v 5 =
      (expI θ * v 2 + v 3) / 2; ring
  · change 1 / 2 * 0 * v 0 + 1 / 2 * 0 * v 1 + 1 / 2 * 0 * v 2 +
      1 / 2 * 0 * v 3 + 1 / 2 * 1 * v 4 + 1 / 2 * expI (-θ) * v 5 =
      (v 4 + expI (-θ) * v 5) / 2; ring
  · change 1 / 2 * 0 * v 0 + 1 / 2 * 0 * v 1 + 1 / 2 * 0 * v 2 +
      1 / 2 * 0 * v 3 + 1 / 2 * 1 * v 4 + 1 / 2 * 1 * v 5 = (v 4 + v 5) / 2; ring
  · change 1 / 2 * 0 * v 0 + 1 / 2 * 0 * v 1 + 1 / 2 * 0 * v 2 +
      1 / 2 * 0 * v 3 + 1 / 2 * 1 * v 4 + 1 / 2 * 1 * v 5 = (v 4 + v 5) / 2; ring

private lemma evenCharFun_four_mul_zero (t : ℕ) (θ : ℝ) :
    evenCharFun (4 * t) θ = (evenCharFun (2 * t) θ + oddCharFun (2 * t) θ) / 2 := by
  unfold evenCharFun oddCharFun
  have hterm : (fun k : ℤ ↦ (evenDiffDensity (4 * t) k : ℂ) * expI ((k : ℝ) * θ)) =
      fun k : ℤ ↦ ((evenDiffDensity (2 * t) k : ℂ) * expI ((k : ℝ) * θ) +
        (oddDiffDensity (2 * t) k : ℂ) * expI ((k : ℝ) * θ)) / 2 := by
    ext k; rw [evenDiffDensity_four_mul_zero]; push_cast; ring
  rw [hterm, tsum_div_const,
    (summable_evenCharFun_term (2 * t) θ).tsum_add (summable_oddCharFun_term (2 * t) θ)]

private lemma oddCharFun_four_mul_zero (t : ℕ) (θ : ℝ) :
    oddCharFun (4 * t) θ = (evenCharFun (2 * t) θ + oddCharFun (2 * t) θ) / 2 := by
  unfold evenCharFun oddCharFun
  have hterm : (fun k : ℤ ↦ (oddDiffDensity (4 * t) k : ℂ) * expI ((k : ℝ) * θ)) =
      fun k : ℤ ↦ ((evenDiffDensity (2 * t) k : ℂ) * expI ((k : ℝ) * θ) +
        (oddDiffDensity (2 * t) k : ℂ) * expI ((k : ℝ) * θ)) / 2 := by
    ext k; rw [oddDiffDensity_four_mul_zero]; push_cast; ring
  rw [hterm, tsum_div_const,
    (summable_evenCharFun_term (2 * t) θ).tsum_add (summable_oddCharFun_term (2 * t) θ)]

private lemma summable_shift_sub_one_expI {f : ℤ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    (θ : ℝ) :
    Summable (fun k : ℤ ↦ (f (k - 1) : ℂ) * expI ((k : ℝ) * θ)) := by
  have hsub : Summable (fun k : ℤ ↦ f (k - 1)) :=
    hf.comp_injective (fun a b (h : a - 1 = b - 1) ↦ by omega)
  refine Summable.of_norm_bounded hsub fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, norm_expI, mul_one, Real.norm_of_nonneg (hf0 _)]

private lemma summable_shift_add_one_expI {f : ℤ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    (θ : ℝ) :
    Summable (fun k : ℤ ↦ (f (k + 1) : ℂ) * expI ((k : ℝ) * θ)) := by
  have hadd : Summable (fun k : ℤ ↦ f (k + 1)) :=
    hf.comp_injective (fun a b (h : a + 1 = b + 1) ↦ by omega)
  refine Summable.of_norm_bounded hadd fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, norm_expI, mul_one, Real.norm_of_nonneg (hf0 _)]

private lemma tsum_shift_sub_one_expI (f : ℤ → ℝ) (θ : ℝ) :
    (∑' k : ℤ, (f (k - 1) : ℂ) * expI ((k : ℝ) * θ)) =
      expI θ * ∑' k : ℤ, (f k : ℂ) * expI ((k : ℝ) * θ) := by
  rw [← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  congr 1 with k
  change (f ((k + 1) - 1) : ℂ) * expI (((k + 1 : ℤ) : ℝ) * θ) =
    expI θ * ((f k : ℂ) * expI ((k : ℝ) * θ))
  rw [add_sub_cancel_right]
  push_cast
  have harg : ((k : ℝ) + 1) * θ = θ + (k : ℝ) * θ := by ring
  rw [harg, expI_add]
  ring

private lemma tsum_shift_add_one_expI (f : ℤ → ℝ) (θ : ℝ) :
    (∑' k : ℤ, (f (k + 1) : ℂ) * expI ((k : ℝ) * θ)) =
      expI (-θ) * ∑' k : ℤ, (f k : ℂ) * expI ((k : ℝ) * θ) := by
  rw [← tsum_mul_left, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
  congr 1 with k
  change (f ((k - 1) + 1) : ℂ) * expI (((k - 1 : ℤ) : ℝ) * θ) =
    expI (-θ) * ((f k : ℂ) * expI ((k : ℝ) * θ))
  rw [sub_add_cancel]
  push_cast
  have harg : ((k : ℝ) - 1) * θ = -θ + (k : ℝ) * θ := by ring
  rw [harg, expI_add]
  ring

private lemma evenCharFun_four_mul_one (t : ℕ) (θ : ℝ) :
    evenCharFun (4 * t + 1) θ = (evenCharFun (2 * t) θ + expI θ * oddCharFun (2 * t) θ) / 2 := by
  unfold evenCharFun oddCharFun
  have hterm : (fun k : ℤ ↦ (evenDiffDensity (4 * t + 1) k : ℂ) * expI ((k : ℝ) * θ)) =
      fun k : ℤ ↦ ((evenDiffDensity (2 * t) k : ℂ) * expI ((k : ℝ) * θ) +
        (oddDiffDensity (2 * t) (k - 1) : ℂ) * expI ((k : ℝ) * θ)) / 2 := by
    ext k; rw [evenDiffDensity_four_mul_one]; push_cast; ring
  rw [hterm, tsum_div_const,
    (summable_evenCharFun_term (2 * t) θ).tsum_add
      (summable_shift_sub_one_expI (summable_oddDiffDensity _) (oddDiffDensity_nonneg _) θ),
    tsum_shift_sub_one_expI]

private lemma oddCharFun_four_mul_one (t : ℕ) (θ : ℝ) :
    oddCharFun (4 * t + 1) θ =
      (evenCharFun (2 * t + 1) θ + expI (-θ) * oddCharFun (2 * t + 1) θ) / 2 := by
  unfold evenCharFun oddCharFun
  have hterm : (fun k : ℤ ↦ (oddDiffDensity (4 * t + 1) k : ℂ) * expI ((k : ℝ) * θ)) =
      fun k : ℤ ↦ ((evenDiffDensity (2 * t + 1) k : ℂ) * expI ((k : ℝ) * θ) +
        (oddDiffDensity (2 * t + 1) (k + 1) : ℂ) * expI ((k : ℝ) * θ)) / 2 := by
    ext k; rw [oddDiffDensity_four_mul_one]; push_cast; ring
  rw [hterm, tsum_div_const,
    (summable_evenCharFun_term (2 * t + 1) θ).tsum_add
      (summable_shift_add_one_expI (summable_oddDiffDensity _) (oddDiffDensity_nonneg _) θ),
    tsum_shift_add_one_expI]

private lemma evenCharFun_four_mul_two (t : ℕ) (θ : ℝ) :
    evenCharFun (4 * t + 2) θ = (evenCharFun (2 * t + 1) θ + oddCharFun (2 * t + 1) θ) / 2 := by
  unfold evenCharFun oddCharFun
  have hterm : (fun k : ℤ ↦ (evenDiffDensity (4 * t + 2) k : ℂ) * expI ((k : ℝ) * θ)) =
      fun k : ℤ ↦ ((evenDiffDensity (2 * t + 1) k : ℂ) * expI ((k : ℝ) * θ) +
        (oddDiffDensity (2 * t + 1) k : ℂ) * expI ((k : ℝ) * θ)) / 2 := by
    ext k; rw [evenDiffDensity_four_mul_two]; push_cast; ring
  rw [hterm, tsum_div_const,
    (summable_evenCharFun_term (2 * t + 1) θ).tsum_add (summable_oddCharFun_term (2 * t + 1) θ)]

private lemma oddCharFun_four_mul_two (t : ℕ) (θ : ℝ) :
    oddCharFun (4 * t + 2) θ =
      (expI θ * evenCharFun (2 * t + 1) θ + expI (-θ) * oddCharFun (2 * t + 1) θ) / 2 := by
  unfold evenCharFun oddCharFun
  have hterm : (fun k : ℤ ↦ (oddDiffDensity (4 * t + 2) k : ℂ) * expI ((k : ℝ) * θ)) =
      fun k : ℤ ↦ ((evenDiffDensity (2 * t + 1) (k - 1) : ℂ) * expI ((k : ℝ) * θ) +
        (oddDiffDensity (2 * t + 1) (k + 1) : ℂ) * expI ((k : ℝ) * θ)) / 2 := by
    ext k; rw [oddDiffDensity_four_mul_two]; push_cast; ring
  have hs1 := summable_shift_sub_one_expI (summable_evenDiffDensity (2 * t + 1))
    (evenDiffDensity_nonneg _) θ
  have hs2 := summable_shift_add_one_expI (summable_oddDiffDensity (2 * t + 1))
    (oddDiffDensity_nonneg _) θ
  rw [hterm, tsum_div_const, hs1.tsum_add hs2,
    tsum_shift_sub_one_expI, tsum_shift_add_one_expI]

private lemma evenCharFun_four_mul_three (t : ℕ) (θ : ℝ) :
    evenCharFun (4 * t + 3) θ =
      (expI θ * evenCharFun (2 * t + 1) θ + oddCharFun (2 * t + 1) θ) / 2 := by
  unfold evenCharFun oddCharFun
  have hterm : (fun k : ℤ ↦ (evenDiffDensity (4 * t + 3) k : ℂ) * expI ((k : ℝ) * θ)) =
      fun k : ℤ ↦ ((evenDiffDensity (2 * t + 1) (k - 1) : ℂ) * expI ((k : ℝ) * θ) +
        (oddDiffDensity (2 * t + 1) k : ℂ) * expI ((k : ℝ) * θ)) / 2 := by
    ext k; rw [evenDiffDensity_four_mul_three]; push_cast; ring
  have hs1 := summable_shift_sub_one_expI (summable_evenDiffDensity (2 * t + 1))
    (evenDiffDensity_nonneg _) θ
  rw [hterm, tsum_div_const, hs1.tsum_add (summable_oddCharFun_term (2 * t + 1) θ),
    tsum_shift_sub_one_expI]

private lemma oddCharFun_four_mul_three (t : ℕ) (θ : ℝ) :
    oddCharFun (4 * t + 3) θ =
      (evenCharFun (2 * t + 2) θ + expI (-θ) * oddCharFun (2 * t + 2) θ) / 2 := by
  unfold evenCharFun oddCharFun
  have hterm : (fun k : ℤ ↦ (oddDiffDensity (4 * t + 3) k : ℂ) * expI ((k : ℝ) * θ)) =
      fun k : ℤ ↦ ((evenDiffDensity (2 * t + 2) k : ℂ) * expI ((k : ℝ) * θ) +
        (oddDiffDensity (2 * t + 2) (k + 1) : ℂ) * expI ((k : ℝ) * θ)) / 2 := by
    ext k; rw [oddDiffDensity_four_mul_three]; push_cast; ring
  rw [hterm, tsum_div_const,
    (summable_evenCharFun_term (2 * t + 2) θ).tsum_add
      (summable_shift_add_one_expI (summable_oddDiffDensity _) (oddDiffDensity_nonneg _) θ),
    tsum_shift_add_one_expI]

/-- Matrix recurrence $S_{2t}(\vartheta) = D_0(\vartheta) S_t(\vartheta)$. -/
theorem charVec_two_mul (t : ℕ) (θ : ℝ) :
    charVec (2 * t) θ = Matrix.mulVec (matD0 θ) (charVec t θ) := by
  have h0 : 2 * (2 * t) = 4 * t := by omega
  have h1 : 2 * (2 * t) + 1 = 4 * t + 1 := by omega
  have h2 : 2 * (2 * t) + 2 = 4 * t + 2 := by omega
  ext i
  fin_cases i
  · simp [charVec, h0, evenCharFun_four_mul_zero, matD0, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six]; ring
  · simp [charVec, h0, oddCharFun_four_mul_zero, matD0, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six]; ring
  · simp [charVec, h1, evenCharFun_four_mul_one, matD0, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six]; ring
  · simp [charVec, h1, oddCharFun_four_mul_one, matD0, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six]; ring
  · simp [charVec, h2, evenCharFun_four_mul_two, matD0, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six]; ring
  · simp [charVec, h2, oddCharFun_four_mul_two, matD0, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six]; ring

/-- Matrix recurrence $S_{2t+1}(\vartheta) = D_1(\vartheta) S_t(\vartheta)$. -/
theorem charVec_two_mul_add_one (t : ℕ) (θ : ℝ) :
    charVec (2 * t + 1) θ = Matrix.mulVec (matD1 θ) (charVec t θ) := by
  have h0 : 2 * (2 * t + 1) = 4 * t + 2 := by omega
  have h1 : 2 * (2 * t + 1) + 1 = 4 * t + 3 := by omega
  have h2 : 2 * (2 * t + 1) + 2 = 4 * (t + 1) := by omega
  have h3 : 2 * (t + 1) = 2 * t + 2 := by omega
  ext i
  fin_cases i
  · simp [charVec, h0, evenCharFun_four_mul_two, matD1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six]; ring
  · simp [charVec, h0, oddCharFun_four_mul_two, matD1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six]; ring
  · simp [charVec, h1, evenCharFun_four_mul_three, matD1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six]; ring
  · simp [charVec, h1, oddCharFun_four_mul_three, matD1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six]; ring
  · simp [charVec, h2, evenCharFun_four_mul_zero, h3, matD1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six]; ring
  · simp [charVec, h2, oddCharFun_four_mul_zero, h3, matD1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six]; ring

lemma two_sub_expI_neg_ne_zero (θ : ℝ) : (2 : ℂ) - expI (-θ) ≠ 0 := by
  intro h
  have heq : (2 : ℂ) = expI (-θ) := sub_eq_zero.mp h
  have hnorm : ‖(2 : ℂ)‖ = ‖expI (-θ)‖ := congrArg norm heq
  rw [Complex.norm_ofNat, norm_expI] at hnorm
  norm_num at hnorm

/-- Explicit initial vector $S_0(\vartheta)$. -/
theorem charVec_zero (θ : ℝ) :
    charVec 0 θ = ![
      1,
      1,
      (expI θ + 1) / 2,
      (expI θ + 1) / (2 * (2 - expI (-θ))),
      (3 * expI θ + 2 - expI (-θ)) / (4 * (2 - expI (-θ))),
      (2 * expI (2 * θ) + expI θ + expI (-θ)) / (4 * (2 - expI (-θ)))
    ] := by
  have ha0 : evenCharFun 0 θ = 1 := by
    unfold evenCharFun
    have hfin : ∀ k : ℤ, k ∉ ({0} : Finset ℤ) →
        (evenDiffDensity 0 k : ℂ) * expI ((k : ℝ) * θ) = 0 := by
      intro k hk
      simp only [Finset.mem_singleton] at hk
      simp [evenDiffDensity_zero, hk]
    rw [tsum_eq_sum hfin, Finset.sum_singleton, evenDiffDensity_zero]
    simp
  have hb0 : oddCharFun 0 θ = 1 := by
    unfold oddCharFun
    have hfin : ∀ k : ℤ, k ∉ ({0} : Finset ℤ) →
        (oddDiffDensity 0 k : ℂ) * expI ((k : ℝ) * θ) = 0 := by
      intro k hk
      simp only [Finset.mem_singleton] at hk
      simp [oddDiffDensity_zero, hk]
    rw [tsum_eq_sum hfin, Finset.sum_singleton, oddDiffDensity_zero]
    simp
  have ha1 : evenCharFun 1 θ = (expI θ + 1) / 2 := by
    unfold evenCharFun
    have hfin : ∀ k : ℤ, k ∉ ({0, 1} : Finset ℤ) →
        (evenDiffDensity 1 k : ℂ) * expI ((k : ℝ) * θ) = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [evenDiffDensity_one_of_ne hk.1 hk.2]
    rw [tsum_eq_sum hfin, Finset.sum_pair (by decide),
      evenDiffDensity_one_zero, evenDiffDensity_one_one]
    push_cast
    simp only [zero_mul, expI_zero, mul_one, one_mul]
    ring
  have hfix : charVec 0 θ = Matrix.mulVec (matD0 θ) (charVec 0 θ) := by
    simpa using charVec_two_mul 0 θ
  have hb1_rec : oddCharFun 1 θ = (evenCharFun 1 θ + expI (-θ) * oddCharFun 1 θ) / 2 := by
    have h3 := congrFun hfix 3
    simp [charVec, matD0, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h3
    linear_combination h3
  have hb1 : oddCharFun 1 θ = (expI θ + 1) / (2 * (2 - expI (-θ))) := by
    have hne := two_sub_expI_neg_ne_zero θ
    rw [ha1] at hb1_rec
    field_simp
    linear_combination 4 * hb1_rec
  have ha2_rec : evenCharFun 2 θ = (evenCharFun 1 θ + oddCharFun 1 θ) / 2 := by
    have h4 := congrFun hfix 4
    simp [charVec, matD0, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h4
    linear_combination h4
  have hb2_rec : oddCharFun 2 θ =
      (expI θ * evenCharFun 1 θ + expI (-θ) * oddCharFun 1 θ) / 2 := by
    have h5 := congrFun hfix 5
    simp [charVec, matD0, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h5
    linear_combination h5
  have hne := two_sub_expI_neg_ne_zero θ
  have hid := expI_mul_expI_neg θ
  have ha2 : evenCharFun 2 θ = (3 * expI θ + 2 - expI (-θ)) / (4 * (2 - expI (-θ))) := by
    rw [ha2_rec, ha1, hb1]
    field_simp
    linear_combination -4 * hid
  have hb2 : oddCharFun 2 θ =
      (2 * expI (2 * θ) + expI θ + expI (-θ)) / (4 * (2 - expI (-θ))) := by
    rw [hb2_rec, ha1, hb1, expI_two_mul]
    field_simp
    linear_combination -4 * expI θ * hid
  ext i
  fin_cases i <;> simp [charVec, ha0, hb0, ha1, hb1, ha2, hb2]

/-- Stabilization $\alpha_{8t}(\vartheta) = \alpha_{4t}(\vartheta) = \beta_{8t}(\vartheta) =
\beta_{4t}(\vartheta)$. -/
theorem evenCharFun_eight_mul_eq (t : ℕ) (θ : ℝ) :
    evenCharFun (8 * t) θ = evenCharFun (4 * t) θ ∧
      oddCharFun (4 * t) θ = evenCharFun (4 * t) θ ∧
      oddCharFun (8 * t) θ = evenCharFun (4 * t) θ := by
  have h4 : oddCharFun (4 * t) θ = evenCharFun (4 * t) θ := by
    rw [oddCharFun_four_mul_zero, evenCharFun_four_mul_zero]
  have h22 : 2 * (2 * t) = 4 * t := by omega
  have h8a : evenCharFun (8 * t) θ = evenCharFun (4 * t) θ := by
    rw [show 8 * t = 4 * (2 * t) by omega, evenCharFun_four_mul_zero, h22, h4]
    ring
  have h8b : oddCharFun (8 * t) θ = evenCharFun (4 * t) θ := by
    rw [show 8 * t = 4 * (2 * t) by omega, oddCharFun_four_mul_zero, h22, h4]
    ring
  exact ⟨h8a, h4, h8b⟩

end Papers.arxiv_2309_00142
