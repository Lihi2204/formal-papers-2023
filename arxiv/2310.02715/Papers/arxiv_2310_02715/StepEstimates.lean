module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Davydov, Stefano Marcugini,
   Fernanda Pambianco, "Further results on covering codes with radius R and codimension tR + 1",
   arXiv:2310.02715 (v1), https://arxiv.org/abs/2310.02715. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2310_02715.AffineEstimates

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Construction B Product Estimates, Bernoulli Polynomials, and Sufficiency Criterion

This module formalizes the finite-step exponential and Bernoulli-Faulhaber product bounds from
Subsection 3.2 (Eqs. (3.10)–(3.15), Lemma 3.3, Corollary 3.4, and Lemma 3.5) of Davydov,
Marcugini, and Pambianco (`arXiv:2310.02715v1`) under standard Lean axioms:

1. **Product and single-step exponential bounds (Lemma 3.3)**: `gBound`, `fProd`,
   `gBound_nonneg_and_le`, `bCount_lower_and_upper`, `bCount_le_pow_div_factorial`,
   `one_sub_div_lt_exp_lem33`, and `one_sub_div_le_exp_repaired`.
2. **Bernoulli-Faulhaber polynomials and sufficiency (Corollary 3.4 & Lemma 3.5)**:
   `dMinus`, `dPlus`, `dMinus_eq_sum_Ico`, `dPlus_eq_sum_Icc`, `fProd_lt_exp`,
   `prod_one_sub_div_le_fProd`, `prod_one_sub_div_lt_exp`, `mul_fProd_le_one_of_le_dMinus_sub`, and
   `mul_prod_one_sub_div_le_one_of_le_dMinus_sub`.
3. **Trace-dependent `gMin` product bounds and repaired finite-`w` sufficiency**:
   `gMinProd`, `gMinProd_def`, `gMin_le_bCount_mul_pow`, `gMin_le_mul_pow_add_one`,
   `gMinProd_le_fProd`, `gMinProd_lt_exp`, `mul_gMinProd_le_one_of_le_dMinus_sub`, and
   `ncard_uncoveredSet_le_one_of_le_dMinus_sub_repaired`.

## Main declarations

* `Papers.arxiv_2310_02715.gBound`, `Papers.arxiv_2310_02715.fProd`,
  `Papers.arxiv_2310_02715.gBound_nonneg_and_le`,
  `Papers.arxiv_2310_02715.bCount_lower_and_upper`,
  `Papers.arxiv_2310_02715.bCount_le_pow_div_factorial`,
  `Papers.arxiv_2310_02715.one_sub_div_lt_exp_lem33`,
  `Papers.arxiv_2310_02715.one_sub_div_le_exp_repaired`.
* `Papers.arxiv_2310_02715.dMinus`, `Papers.arxiv_2310_02715.dPlus`,
  `Papers.arxiv_2310_02715.dMinus_eq_sum_Ico`, `Papers.arxiv_2310_02715.dPlus_eq_sum_Icc`,
  `Papers.arxiv_2310_02715.fProd_lt_exp`, `Papers.arxiv_2310_02715.prod_one_sub_div_le_fProd`,
  `Papers.arxiv_2310_02715.prod_one_sub_div_lt_exp`,
  `Papers.arxiv_2310_02715.mul_fProd_le_one_of_le_dMinus_sub`,
  `Papers.arxiv_2310_02715.mul_prod_one_sub_div_le_one_of_le_dMinus_sub`.
* `Papers.arxiv_2310_02715.gMinProd`, `Papers.arxiv_2310_02715.gMinProd_def`,
  `Papers.arxiv_2310_02715.gMin_le_bCount_mul_pow`,
  `Papers.arxiv_2310_02715.gMin_le_mul_pow_add_one`,
  `Papers.arxiv_2310_02715.gMinProd_le_fProd`, `Papers.arxiv_2310_02715.gMinProd_lt_exp`,
  `Papers.arxiv_2310_02715.mul_gMinProd_le_one_of_le_dMinus_sub`,
  `Papers.arxiv_2310_02715.ncard_uncoveredSet_le_one_of_le_dMinus_sub_repaired`.

## Source correspondence

* `main.tex` (`arXiv:2310.02715v1`, Section 3.2, lines 682–742):
  * Lines 682–699: `gBound`, `one_sub_div_lt_exp_lem33`,
    `one_sub_div_le_exp_repaired`.
  * Lines 700–742: `fProd`, `gMinProd`, `gMin_le_bCount_mul_pow`,
    `gMin_le_mul_pow_add_one`, `dMinus`, `dPlus`, `dMinus_eq_sum_Ico`, `dPlus_eq_sum_Icc`,
    `fProd_lt_exp`, `prod_one_sub_div_le_fProd`, `prod_one_sub_div_lt_exp`, `gMinProd_le_fProd`,
    `gMinProd_lt_exp`, `mul_fProd_le_one_of_le_dMinus_sub`,
    `mul_prod_one_sub_div_le_one_of_le_dMinus_sub`, `mul_gMinProd_le_one_of_le_dMinus_sub`,
    `ncard_uncoveredSet_le_one_of_le_dMinus_sub_repaired`.

## Formalization notes

* Eq. (3.2) omits the subtraction of at most `bCount R w 1 * theta (R - 3) q` forbidden points in
  the hyperplane when transitioning from `wideGammaUnion` to `affineGammaUnion`; accordingly we ship
  both the original Lemma 3.3 inequality (`one_sub_div_lt_exp_lem33`) and the repaired single-step
  bound `one_sub_div_le_exp_repaired`.
* `fProd` uses the analytic Bonferroni lower bound `gBound`, whereas `gMinProd` uses the genuine
  trace-dependent geometric minimum `gMin` along a `ConstructionBTrace` (with unconditional
  upper bounds `gMin_le_bCount_mul_pow` and `gMin_le_mul_pow_add_one` via
  `gMin_eq_zero_of_not_nonempty`, and `gMinProd ≤ fProd` for non-exhausted traces).
* Because the unadjusted step bound `#U_w ≤ q^R f_w(q, R)` depends on the refuted Eq. (3.2), the
  trace sufficiency criterion `ncard_uncoveredSet_le_one_of_le_dMinus_sub_repaired` incorporates
  the cumulative Eq. (3.2) forbidden-point correction sum.
-/

public section

namespace Papers.arxiv_2310_02715

open Finset Function Set

/-! ### 1. Binomial bounds and Lemma 3.3 -/

private lemma sub_one_le_choose_mul_factorial (n k : ℕ) :
    ((n - (k - 1) : ℕ) : ℝ) ^ k ≤ (Nat.choose n k : ℝ) * (k.factorial : ℝ) ∧
      (Nat.choose n k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
  have hdesc : (Nat.choose n k : ℝ) * (k.factorial : ℝ) = (Nat.descFactorial n k : ℝ) := by
    exact_mod_cast (mul_comm (Nat.choose n k) k.factorial).trans
      (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  rw [hdesc]
  induction k with
  | zero => simp
  | succ k ih =>
    have hdesc_k : (Nat.choose n k : ℝ) * (k.factorial : ℝ) = (Nat.descFactorial n k : ℝ) := by
      exact_mod_cast (mul_comm (Nat.choose n k) k.factorial).trans
        (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    have ih' := ih hdesc_k
    by_cases hkn : k ≤ n
    · have hrec : Nat.descFactorial n (k + 1) = (n - k) * Nat.descFactorial n k := by
        rw [Nat.descFactorial_succ, mul_comm]
      have hsub_le : (n - k : ℕ) ≤ n := Nat.sub_le n k
      rcases eq_or_lt_of_le hkn with rfl | _hk_lt
      · simp
      · have hn_sub_ge : n - k ≤ n - (k - 1) := Nat.sub_le_sub_left (Nat.sub_le k 1) n
        have ih_pow : ((n - k : ℕ) : ℝ) ^ k ≤ ((n - (k - 1) : ℕ) : ℝ) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn_sub_ge) k
        have hlo_k : ((n - k : ℕ) : ℝ) ^ k ≤ (Nat.descFactorial n k : ℝ) := ih_pow.trans ih'.1
        rw [hrec, Nat.cast_mul]
        refine ⟨?_, ?_⟩
        · have hpow_lo : ((n - k : ℕ) : ℝ) ^ (k + 1) =
              ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) ^ k := pow_succ' _ _
          rw [show k + 1 - 1 = k by omega, hpow_lo]
          exact mul_le_mul_of_nonneg_left hlo_k (Nat.cast_nonneg _)
        · have hpow_hi : (n : ℝ) ^ (k + 1) = (n : ℝ) * (n : ℝ) ^ k := pow_succ' _ _
          rw [hpow_hi]
          exact mul_le_mul (Nat.cast_le.mpr hsub_le) ih'.2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hdesc0 : Nat.descFactorial n (k + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have hsub0 : n - (k + 1 - 1) = 0 := by omega
      rw [hdesc0, hsub0]; simp

private lemma choose_le_pow_div_factorial (n k : ℕ) :
    (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact (le_div_iff₀ hfac).mpr (sub_one_le_choose_mul_factorial n k).2

private lemma pow_div_factorial_le_choose (n k : ℕ) :
    ((n - (k - 1) : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤ (Nat.choose n k : ℝ) := by
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact (div_le_iff₀ hfac).mpr (sub_one_le_choose_mul_factorial n k).1

private lemma choose_strict_lt_pow_div_factorial {n k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (Nat.choose n k : ℝ) < (n : ℝ) ^ k / (k.factorial : ℝ) := by
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [lt_div_iff₀ hfac]
  have hdesc : (Nat.choose n k : ℝ) * (k.factorial : ℝ) = (Nat.descFactorial n k : ℝ) := by
    exact_mod_cast (mul_comm (Nat.choose n k) k.factorial).trans
      (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  rw [hdesc]
  by_cases hkn : k ≤ n
  · have hlt : Nat.descFactorial n k < n ^ k := by
      rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
      rw [Nat.descFactorial_succ, pow_succ']
      rcases m with _ | m
      · rw [Nat.descFactorial_one, pow_one]
        exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hn Nat.one_pos) hn
      · have hle : Nat.descFactorial n (m + 1 + 1) ≤ n ^ (m + 1 + 1) := by
          have h2 := (sub_one_le_choose_mul_factorial n (m + 1 + 1)).2
          have hdesc' : (Nat.choose n (m + 1 + 1) : ℝ) * ((m + 1 + 1).factorial : ℝ) =
              (Nat.descFactorial n (m + 1 + 1) : ℝ) := by
            exact_mod_cast (mul_comm (Nat.choose n (m + 1 + 1)) (m + 1 + 1).factorial).trans
              (Nat.descFactorial_eq_factorial_mul_choose n (m + 1 + 1)).symm
          rw [hdesc'] at h2
          exact_mod_cast h2
        have hpos : 0 < Nat.descFactorial n (m + 1 + 1) :=
          Nat.descFactorial_pos.mpr (by omega)
        have hlt_left : n - (m + 1 + 1) < n := Nat.sub_lt hn (by omega)
        exact Nat.mul_lt_mul_of_lt_of_le' hlt_left hle hpos
    exact_mod_cast hlt
  · have hdesc0 : Nat.descFactorial n k = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hkn)
    rw [hdesc0, Nat.cast_zero]
    exact pow_pos (Nat.cast_pos.mpr hn) k

/-- Upper bound `(bCount R w i : ℝ) ≤ (w * R + i - 1)^(R - 1) / (R - 1)!`. -/
theorem bCount_le_pow_div_factorial (R w i : ℕ) :
    (bCount R w i : ℝ) ≤ ((w * R + i - 1 : ℕ) : ℝ) ^ (R - 1) / ((R - 1).factorial : ℝ) := by
  rw [bCount_def]
  exact choose_le_pow_div_factorial (w * R + i - 1) (R - 1)

/-- Analytic lower-bound term `q ^ (R - 3) * bCount R w 1 * (q + 1 / 2 - bCount R w 1 / 2)`. -/
noncomputable def gBound (q R w : ℕ) : ℝ :=
  (q : ℝ) ^ (R - 3) * (bCount R w 1 : ℝ) * ((q : ℝ) + 1 / 2 - (bCount R w 1 : ℝ) / 2)

/-- Definitional unfolding of `gBound`. -/
theorem gBound_def (q R w : ℕ) :
    gBound q R w =
      (q : ℝ) ^ (R - 3) * (bCount R w 1 : ℝ) * ((q : ℝ) + 1 / 2 - (bCount R w 1 : ℝ) / 2) := by
  rfl

/-- Uncovered-fraction product bound `∏ m ∈ Icc 1 w, (1 - gBound q R m / (q^(R - 2) * (q + 1)))`. -/
noncomputable def fProd (q R w : ℕ) : ℝ :=
  ∏ m ∈ Finset.Icc 1 w, (1 - gBound q R m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))

/-- Definitional unfolding of `fProd`. -/
theorem fProd_def (q R w : ℕ) :
    fProd q R w =
      ∏ m ∈ Finset.Icc 1 w, (1 - gBound q R m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) := by
  rfl

/-- Elementary nonnegativity and upper bound on `gBound q R w` when `bCount R w 1 ≤ q + 1`. -/
theorem gBound_nonneg_and_le {q R w : ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q) (hb : bCount R w 1 ≤ q + 1) :
    0 ≤ gBound q R w ∧ gBound q R w ≤ (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := by
  have hbR : (bCount R w 1 : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hb
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : 0 ≤ (q : ℝ) + 1 / 2 - (bCount R w 1 : ℝ) / 2 := by linarith
  have hnonneg : 0 ≤ gBound q R w := by rw [gBound_def]; positivity
  have hpow : (q : ℝ) ^ (R - 2) = (q : ℝ) ^ (R - 3) * (q : ℝ) := by
    rw [← pow_succ, show R - 3 + 1 = R - 2 by omega]
  have hstep : (bCount R w 1 : ℝ) * ((q : ℝ) + 1 / 2 - (bCount R w 1 : ℝ) / 2) ≤
      (q : ℝ) * ((q : ℝ) + 1) := by
    nlinarith
  have hle : gBound q R w ≤ (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := by
    rw [gBound_def, hpow]
    calc
      (q : ℝ) ^ (R - 3) * (bCount R w 1 : ℝ) * ((q : ℝ) + 1 / 2 - (bCount R w 1 : ℝ) / 2)
          = (q : ℝ) ^ (R - 3) *
              ((bCount R w 1 : ℝ) * ((q : ℝ) + 1 / 2 - (bCount R w 1 : ℝ) / 2)) := by ring
      _ ≤ (q : ℝ) ^ (R - 3) * ((q : ℝ) * ((q : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (q : ℝ) ^ (R - 3) * (q : ℝ) * ((q : ℝ) + 1) := by ring
  exact ⟨hnonneg, hle⟩

private lemma bCount_one_eq_choose (R w : ℕ) :
    bCount R w 1 = Nat.choose (w * R) (R - 1) := by
  simp [bCount_def]

private lemma one_sub_div_pos_of_bCount_le {q R w : ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q)
    (hb : bCount R w 1 ≤ q + 1) :
    0 < 1 - gBound q R w / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) := by
  have hbR : (bCount R w 1 : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hb
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := by positivity
  have hpow : (q : ℝ) ^ (R - 2) = (q : ℝ) ^ (R - 3) * (q : ℝ) := by
    rw [← pow_succ, show R - 3 + 1 = R - 2 by omega]
  have hnum_lt : gBound q R w < (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := by
    rw [gBound_def, hpow]
    have hquad : (bCount R w 1 : ℝ) * ((q : ℝ) + 1 / 2 - (bCount R w 1 : ℝ) / 2) <
        (q : ℝ) * ((q : ℝ) + 1) := by
      have hsq : 0 ≤ ((bCount R w 1 : ℝ) - ((q : ℝ) + 1 / 2)) ^ 2 := sq_nonneg _
      nlinarith
    have hq3_pos : (0 : ℝ) < (q : ℝ) ^ (R - 3) := by positivity
    calc
      (q : ℝ) ^ (R - 3) * (bCount R w 1 : ℝ) * ((q : ℝ) + 1 / 2 - (bCount R w 1 : ℝ) / 2)
          = (q : ℝ) ^ (R - 3) *
              ((bCount R w 1 : ℝ) * ((q : ℝ) + 1 / 2 - (bCount R w 1 : ℝ) / 2)) := by ring
      _ < (q : ℝ) ^ (R - 3) * ((q : ℝ) * ((q : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hquad hq3_pos
      _ = (q : ℝ) ^ (R - 3) * (q : ℝ) * ((q : ℝ) + 1) := by ring
  rw [sub_pos, div_lt_one hden_pos]
  exact hnum_lt

/-- Two-sided factorial envelope on `bCount R w 1` for `3 ≤ R` and `1 ≤ w`:
`(w - 1)^(R - 1) * R^R / R! ≤ bCount R w 1 < w^(R - 1) * R^R / R!`. -/
theorem bCount_lower_and_upper {R w : ℕ} (hR : 3 ≤ R) (hw : 1 ≤ w) :
    (((w - 1 : ℕ) : ℝ) ^ (R - 1) * (R : ℝ) ^ R / (R.factorial : ℝ) ≤ (bCount R w 1 : ℝ)) ∧
      ((bCount R w 1 : ℝ) < (w : ℝ) ^ (R - 1) * (R : ℝ) ^ R / (R.factorial : ℝ)) := by
  rw [bCount_one_eq_choose]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hfac_eq : ((R - 1).factorial : ℝ) * (R : ℝ) = (R.factorial : ℝ) := by
    have h : (R - 1).factorial * R = R.factorial :=
      (mul_comm (R - 1).factorial R).trans (Nat.mul_factorial_pred (by omega : R ≠ 0))
    exact_mod_cast h
  have hfac_pos : (0 : ℝ) < ((R - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpowR : (R : ℝ) ^ (R - 1) * (R : ℝ) = (R : ℝ) ^ R := by
    rw [← pow_succ, show R - 1 + 1 = R by omega]
  have hlo : (((w - 1 : ℕ) : ℝ) ^ (R - 1) * (R : ℝ) ^ R / (R.factorial : ℝ) ≤
      (Nat.choose (w * R) (R - 1) : ℝ)) := by
    have hbase : ((w - 1 : ℕ) * R : ℝ) ^ (R - 1) ≤ ((w * R - (R - 2) : ℕ) : ℝ) ^ (R - 1) := by
      apply pow_le_pow_left₀ (by positivity)
      have hnat : (w - 1) * R ≤ w * R - (R - 2) := by
        have hw1 : (w - 1) * R + R = w * R := by
          have : (w - 1 + 1) * R = w * R := by rw [Nat.sub_add_cancel hw]
          linarith [Nat.add_mul (w - 1) 1 R]
        omega
      exact_mod_cast hnat
    have hmul : ((w - 1 : ℕ) : ℝ) ^ (R - 1) * (R : ℝ) ^ R / (R.factorial : ℝ) =
        ((w - 1 : ℕ) * R : ℝ) ^ (R - 1) / ((R - 1).factorial : ℝ) := by
      rw [mul_pow, ← hfac_eq, ← hpowR]
      field_simp [hR_pos.ne', hfac_pos.ne']
    rw [hmul]
    have hchoose := pow_div_factorial_le_choose (w * R) (R - 1)
    have hsub : R - 1 - 1 = R - 2 := by omega
    rw [hsub] at hchoose
    exact (div_le_div_of_nonneg_right hbase hfac_pos.le).trans hchoose
  have hhi : (Nat.choose (w * R) (R - 1) : ℝ) <
      (w : ℝ) ^ (R - 1) * (R : ℝ) ^ R / (R.factorial : ℝ) := by
    have hwR_pos : 1 ≤ w * R := Nat.mul_le_mul hw (by omega : 1 ≤ R)
    have hlt := choose_strict_lt_pow_div_factorial (n := w * R) (k := R - 1) (by omega) hwR_pos
    have hmul : ((w * R : ℕ) : ℝ) ^ (R - 1) / ((R - 1).factorial : ℝ) =
        (w : ℝ) ^ (R - 1) * (R : ℝ) ^ R / (R.factorial : ℝ) := by
      rw [Nat.cast_mul, mul_pow, ← hfac_eq, ← hpowR]
      field_simp [hR_pos.ne', hfac_pos.ne']
    rwa [hmul] at hlt
  exact ⟨hlo, hhi⟩

private lemma neg_gBound_div_lt_lem33 {q R w : ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q) (hw : 1 ≤ w) :
    -gBound q R w / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) <
      ((R : ℝ) ^ R / (R.factorial : ℝ)) *
        (-(((w - 1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
          ((w : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) / (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hpow : (q : ℝ) ^ (R - 2) = (q : ℝ) ^ (R - 3) * (q : ℝ) := by
    rw [← pow_succ, show R - 3 + 1 = R - 2 by omega]
  have hsplit :
      -gBound q R w / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) =
        -(bCount R w 1 : ℝ) * (2 * (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1)) +
          (bCount R w 1 : ℝ) ^ 2 / (2 * (q : ℝ) * ((q : ℝ) + 1)) := by
    rw [gBound_def, hpow]
    have hq3 : (q : ℝ) ^ (R - 3) ≠ 0 := by positivity
    field_simp [hq3, hq_pos.ne']
    ring
  obtain ⟨hb_lo, hb_hi⟩ := bCount_lower_and_upper hR hw
  have hb_pos : (0 : ℝ) < (bCount R w 1 : ℝ) := by
    rw [bCount_one_eq_choose]
    exact_mod_cast Nat.choose_pos (by
      have h1 : 1 * (R - 1) ≤ w * R := Nat.mul_le_mul hw (by omega)
      simpa using h1)
  have hterm1 :
      -(bCount R w 1 : ℝ) * (2 * (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1)) ≤
        -((R : ℝ) ^ R / (R.factorial : ℝ)) * (((w - 1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) := by
    have hlo' : ((R : ℝ) ^ R / (R.factorial : ℝ)) * (((w - 1 : ℕ) : ℝ) ^ (R - 1)) ≤
        (bCount R w 1 : ℝ) := by
      calc
        ((R : ℝ) ^ R / (R.factorial : ℝ)) * (((w - 1 : ℕ) : ℝ) ^ (R - 1))
            = (((w - 1 : ℕ) : ℝ) ^ (R - 1)) * (R : ℝ) ^ R / (R.factorial : ℝ) := by ring
        _ ≤ (bCount R w 1 : ℝ) := hb_lo
    have hmul : ((R : ℝ) ^ R / (R.factorial : ℝ)) * (((w - 1 : ℕ) : ℝ) ^ (R - 1)) /
          ((q : ℝ) + 1) ≤
        (bCount R w 1 : ℝ) / ((q : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlo' (by positivity)
    have hneg_le : -((bCount R w 1 : ℝ) / ((q : ℝ) + 1)) ≤
        -(((R : ℝ) ^ R / (R.factorial : ℝ)) * (((w - 1 : ℕ) : ℝ) ^ (R - 1)) /
          ((q : ℝ) + 1)) := neg_le_neg hmul
    have heq21 : (bCount R w 1 : ℝ) * (2 * (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1)) =
        (bCount R w 1 : ℝ) / ((q : ℝ) + 1) +
          (bCount R w 1 : ℝ) / (2 * (q : ℝ) * ((q : ℝ) + 1)) := by
      field_simp [hq_pos.ne']
    calc
      -(bCount R w 1 : ℝ) * (2 * (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1))
          = -((bCount R w 1 : ℝ) * (2 * (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1))) := by ring
      _ = -((bCount R w 1 : ℝ) / ((q : ℝ) + 1) +
            (bCount R w 1 : ℝ) / (2 * (q : ℝ) * ((q : ℝ) + 1))) := by rw [heq21]
      _ ≤ -((bCount R w 1 : ℝ) / ((q : ℝ) + 1)) := by
        have hdiff_nonneg : 0 ≤ (bCount R w 1 : ℝ) / (2 * (q : ℝ) * ((q : ℝ) + 1)) := by positivity
        linarith
      _ ≤ -(((R : ℝ) ^ R / (R.factorial : ℝ)) * (((w - 1 : ℕ) : ℝ) ^ (R - 1)) /
            ((q : ℝ) + 1)) := hneg_le
      _ = -((R : ℝ) ^ R / (R.factorial : ℝ)) * (((w - 1 : ℕ) : ℝ) ^ (R - 1)) /
            ((q : ℝ) + 1) := by ring
  have hterm2 :
      (bCount R w 1 : ℝ) ^ 2 / (2 * (q : ℝ) * ((q : ℝ) + 1)) <
        ((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (((w : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) / (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) := by
    have hsq : (bCount R w 1 : ℝ) ^ 2 <
        ((w : ℝ) ^ (R - 1) * (R : ℝ) ^ R / (R.factorial : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hb_hi hb_pos.le (by omega)
    have hpow2 : ((w : ℝ) ^ (R - 1) * (R : ℝ) ^ R / (R.factorial : ℝ)) ^ 2 /
          (2 * (q : ℝ) ^ 2) =
        ((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (((w : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) / (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) := by
      have h2r : (w : ℝ) ^ (2 * R - 2) = ((w : ℝ) ^ (R - 1)) ^ 2 := by
        rw [← pow_mul]; congr 1; omega
      rw [h2r]; ring
    have hden_lt : 2 * (q : ℝ) ^ 2 < 2 * (q : ℝ) * ((q : ℝ) + 1) := by nlinarith
    have h1 : (bCount R w 1 : ℝ) ^ 2 / (2 * (q : ℝ) * ((q : ℝ) + 1)) <
        (bCount R w 1 : ℝ) ^ 2 / (2 * (q : ℝ) ^ 2) :=
      div_lt_div_of_pos_left (sq_pos_of_pos hb_pos) (by positivity) hden_lt
    have h2 : (bCount R w 1 : ℝ) ^ 2 / (2 * (q : ℝ) ^ 2) <
        ((w : ℝ) ^ (R - 1) * (R : ℝ) ^ R / (R.factorial : ℝ)) ^ 2 / (2 * (q : ℝ) ^ 2) :=
      div_lt_div_of_pos_right hsq (by positivity)
    linarith
  rw [hsplit]
  have hrhs_eq :
      ((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-(((w - 1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
            ((w : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) / (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) =
        -((R : ℝ) ^ R / (R.factorial : ℝ)) * (((w - 1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
          ((R : ℝ) ^ R / (R.factorial : ℝ)) *
            (((w : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) / (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) := by
    ring
  rw [hrhs_eq]
  exact add_lt_add_of_le_of_lt hterm1 hterm2

/-- Exponential single-step inequality:
for `3 ≤ R`, `2 ≤ q`, `1 ≤ w`, and any `G ≥ gBound q R w`,
`1 - G / (q^(R - 2) * (q + 1)) < exp ((R^R / R!) * (-(w - 1)^(R - 1) / (q + 1) + ...))`. -/
theorem one_sub_div_lt_exp_lem33 {q R w : ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q) (hw : 1 ≤ w)
    {G : ℝ} (hG : gBound q R w ≤ G) :
    1 - G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) <
      Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
        (-(((w - 1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
          ((w : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) / (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ)))) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := by positivity
  have hexp1 : 1 - G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) ≤
      Real.exp (-G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) := by
    have h := Real.add_one_le_exp (-G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))
    have hr : -G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) + 1 =
        1 - G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) := by ring
    linarith
  have hexp2 : Real.exp (-G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) ≤
      Real.exp (-gBound q R w / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) := by
    rw [Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (neg_le_neg hG) hden_pos.le
  exact lt_of_le_of_lt (hexp1.trans hexp2)
    (Real.exp_lt_exp.mpr (neg_gBound_div_lt_lem33 hR hq hw))

/-- Single-step exponential inequality incorporating the `bCount R w 1 * theta (R - 3) q`
forbidden-locus correction term. -/
theorem one_sub_div_le_exp_repaired {q R w : ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q) (hw : 1 ≤ w)
    {G : ℝ} (hG : gBound q R w - (bCount R w 1 : ℝ) * (theta (R - 3) q : ℝ) ≤ G) :
    1 - G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) ≤
      Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
        (-(((w - 1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
          ((w : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) / (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) +
        ((bCount R w 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := by positivity
  have h1 : 1 - G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) ≤
      Real.exp (-G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) := by
    have h := Real.add_one_le_exp (-G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))
    have hr : -G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) + 1 =
        1 - G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) := by ring
    linarith
  have h2 : -G / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) ≤
      -gBound q R w / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
        ((bCount R w 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) := by
    have hdiv := div_le_div_of_nonneg_right (neg_le_neg hG) hden_pos.le
    linarith [show -(gBound q R w - (bCount R w 1 : ℝ) * (theta (R - 3) q : ℝ)) /
        ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) =
        -gBound q R w / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
          ((bCount R w 1 : ℝ) * (theta (R - 3) q : ℝ)) /
            ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) by ring]
  have h3 :
      -gBound q R w / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
          ((bCount R w 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) ≤
        ((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-(((w - 1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
            ((w : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) / (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) +
          ((bCount R w 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) := by
    linarith [neg_gBound_div_lt_lem33 hR hq hw]
  exact h1.trans (Real.exp_le_exp.mpr (h2.trans h3))

/-! ### 2. Bernoulli-Faulhaber polynomials, Corollary 3.4, and Lemma 3.5 -/

/-- Lower Bernoulli-Faulhaber polynomial $\mathcal{D}^-_w(q, R)$. -/
noncomputable def dMinus (q R w : ℕ) : ℝ :=
  (((w - 1 : ℕ) : ℝ) ^ R) / ((R : ℝ) * ((q : ℝ) + 1)) +
    (((w - 1 : ℕ) : ℝ) ^ (R - 1)) / (2 * ((q : ℝ) + 1)) +
    ∑ j ∈ Finset.Icc 1 ((R - 1) / 2),
      ((bernoulli (2 * j) : ℝ) / (2 * (j : ℝ))) *
        ((Nat.choose (R - 1) (2 * j - 1) : ℝ)) *
        ((((w - 1 : ℕ) : ℝ) ^ (R - 2 * j)) / ((q : ℝ) + 1))

/-- Definitional unfolding of `dMinus`. -/
theorem dMinus_def (q R w : ℕ) :
    dMinus q R w =
      (((w - 1 : ℕ) : ℝ) ^ R) / ((R : ℝ) * ((q : ℝ) + 1)) +
        (((w - 1 : ℕ) : ℝ) ^ (R - 1)) / (2 * ((q : ℝ) + 1)) +
        ∑ j ∈ Finset.Icc 1 ((R - 1) / 2),
          ((bernoulli (2 * j) : ℝ) / (2 * (j : ℝ))) *
            ((Nat.choose (R - 1) (2 * j - 1) : ℝ)) *
            ((((w - 1 : ℕ) : ℝ) ^ (R - 2 * j)) / ((q : ℝ) + 1)) := by
  rfl

/-- Upper Bernoulli-Faulhaber polynomial $\mathcal{D}^+_w(q, R)$. -/
noncomputable def dPlus (q R w : ℕ) : ℝ :=
  ((w : ℝ) ^ (2 * R - 1)) / (2 * (2 * (R : ℝ) - 1) * (q : ℝ) ^ 2) +
    ((w : ℝ) ^ (2 * R - 2)) / (4 * (q : ℝ) ^ 2) +
    ∑ j ∈ Finset.Icc 1 (R - 1),
      ((bernoulli (2 * j) : ℝ) / (2 * (j : ℝ))) *
        ((Nat.choose (2 * R - 2) (2 * j - 1) : ℝ)) *
        (((w : ℝ) ^ (2 * R - 2 * j - 1)) / (2 * (q : ℝ) ^ 2))

/-- Definitional unfolding of `dPlus`. -/
theorem dPlus_def (q R w : ℕ) :
    dPlus q R w =
      ((w : ℝ) ^ (2 * R - 1)) / (2 * (2 * (R : ℝ) - 1) * (q : ℝ) ^ 2) +
        ((w : ℝ) ^ (2 * R - 2)) / (4 * (q : ℝ) ^ 2) +
        ∑ j ∈ Finset.Icc 1 (R - 1),
          ((bernoulli (2 * j) : ℝ) / (2 * (j : ℝ))) *
            ((Nat.choose (2 * R - 2) (2 * j - 1) : ℝ)) *
            (((w : ℝ) ^ (2 * R - 2 * j - 1)) / (2 * (q : ℝ) ^ 2)) := by
  rfl

private lemma faulhaber_sum_Ico_eq_bernoulli (n p : ℕ) (hp : 1 ≤ p) :
    (∑ k ∈ Finset.Ico 1 (n + 1), (k : ℝ) ^ p) =
      ((n : ℝ) ^ (p + 1)) / ((p : ℝ) + 1) + ((n : ℝ) ^ p) / 2 +
        ∑ j ∈ Finset.Icc 1 (p / 2),
          ((bernoulli (2 * j) : ℝ) / (2 * (j : ℝ))) *
            ((Nat.choose p (2 * j - 1) : ℝ)) * ((n : ℝ) ^ (p + 1 - 2 * j)) := by
  have hq :
      (∑ k ∈ Finset.Ico 1 (n + 1), (k : ℚ) ^ p) =
        ∑ i ∈ Finset.range (p + 1),
          bernoulli' i * ((p + 1).choose i : ℚ) * (n : ℚ) ^ (p + 1 - i) / ((p : ℚ) + 1) := by
    have h := sum_Ico_pow n p
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hcast :
      (∑ k ∈ Finset.Ico 1 (n + 1), (k : ℝ) ^ p) =
        ∑ i ∈ Finset.range (p + 1),
          (bernoulli' i : ℝ) * (((p + 1).choose i : ℕ) : ℝ) *
            (n : ℝ) ^ (p + 1 - i) / ((p : ℝ) + 1) := by
    have hrat := congrArg (Rat.cast (K := ℝ)) hq
    push_cast at hrat
    exact hrat
  rw [hcast]
  have ht0 : (bernoulli' 0 : ℝ) * (((p + 1).choose 0 : ℕ) : ℝ) *
      (n : ℝ) ^ (p + 1 - 0) / ((p : ℝ) + 1) = (n : ℝ) ^ (p + 1) / ((p : ℝ) + 1) := by
    simp [bernoulli'_zero]
  have ht1 : (bernoulli' 1 : ℝ) * (((p + 1).choose 1 : ℕ) : ℝ) *
      (n : ℝ) ^ (p + 1 - 1) / ((p : ℝ) + 1) = (n : ℝ) ^ p / 2 := by
    have hp1ne : (p : ℝ) + 1 ≠ 0 := by positivity
    simp only [bernoulli'_one, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Nat.choose_one_right, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp [hp1ne]
  have hsplit :
      (∑ x ∈ Finset.range (p - 1),
          (bernoulli' (x + 2) : ℝ) * (((p + 1).choose (x + 2) : ℕ) : ℝ) *
            (n : ℝ) ^ (p + 1 - (x + 2)) / ((p : ℝ) + 1)) =
        ∑ j ∈ Finset.Icc 1 (p / 2),
          ((bernoulli (2 * j) : ℝ) / (2 * (j : ℝ))) *
            ((Nat.choose p (2 * j - 1) : ℝ)) * ((n : ℝ) ^ (p + 1 - 2 * j)) := by
    have hreindex :
        (∑ x ∈ Finset.range (p - 1),
            (bernoulli' (x + 2) : ℝ) * (((p + 1).choose (x + 2) : ℕ) : ℝ) *
              (n : ℝ) ^ (p + 1 - (x + 2)) / ((p : ℝ) + 1)) =
          ∑ i ∈ Finset.Icc 2 p,
            (bernoulli' i : ℝ) * (((p + 1).choose i : ℕ) : ℝ) *
              (n : ℝ) ^ (p + 1 - i) / ((p : ℝ) + 1) := by
      refine Finset.sum_bij (fun x _ ↦ x + 2) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
      · intro x y _ _ h; omega
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨i - 2, Finset.mem_range.mpr (by omega), by omega⟩
      · intro x _; rfl
    rw [hreindex]
    have hsplit_ev :
        (∑ i ∈ Finset.Icc 2 p,
            (bernoulli' i : ℝ) * (((p + 1).choose i : ℕ) : ℝ) *
              (n : ℝ) ^ (p + 1 - i) / ((p : ℝ) + 1)) =
          ∑ i ∈ (Finset.Icc 2 p).filter Even,
            (bernoulli' i : ℝ) * (((p + 1).choose i : ℕ) : ℝ) *
              (n : ℝ) ^ (p + 1 - i) / ((p : ℝ) + 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 p) Even]
      have hodd :
          ∑ i ∈ (Finset.Icc 2 p).filter (fun i ↦ ¬ Even i),
              (bernoulli' i : ℝ) * (((p + 1).choose i : ℕ) : ℝ) *
                (n : ℝ) ^ (p + 1 - i) / ((p : ℝ) + 1) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        obtain ⟨hi_mem, hnot_ev⟩ := Finset.mem_filter.mp hi
        have hi_lt : 1 < i := by have := (Finset.mem_Icc.mp hi_mem).1; omega
        have hi_odd : Odd i := Nat.not_even_iff_odd.mp hnot_ev
        simp [bernoulli'_eq_zero_of_odd hi_odd hi_lt]
      rw [hodd, add_zero]
    rw [hsplit_ev]
    refine Finset.sum_bij (fun i _ ↦ i / 2) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi_mem, _⟩ := Finset.mem_filter.mp hi
      obtain ⟨h2, hp'⟩ := Finset.mem_Icc.mp hi_mem
      rw [Finset.mem_Icc]; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      obtain ⟨_, k₁, rfl⟩ := Finset.mem_filter.mp hi₁
      obtain ⟨_, k₂, rfl⟩ := Finset.mem_filter.mp hi₂
      omega
    · intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      refine ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, by ring⟩⟩,
        by omega⟩
    · intro i hi
      obtain ⟨hi_mem, hev⟩ := Finset.mem_filter.mp hi
      obtain ⟨h2, hp'⟩ := Finset.mem_Icc.mp hi_mem
      obtain ⟨j, rfl⟩ := hev
      have hj_eq : (j + j) / 2 = j := by omega
      have h2j_eq : 2 * j = j + j := by ring
      rw [hj_eq, ← h2j_eq]
      have hj_pos : 1 ≤ j := by omega
      have hne1 : 2 * j ≠ 1 := by omega
      rw [← bernoulli_eq_bernoulli'_of_ne_one hne1]
      have hch : (p + 1) * Nat.choose p (2 * j - 1) = (2 * j) * Nat.choose (p + 1) (2 * j) := by
        have h := Nat.add_one_mul_choose_eq p (2 * j - 1)
        rw [show 2 * j - 1 + 1 = 2 * j by omega] at h
        linarith
      have hchR : ((p : ℝ) + 1) * (Nat.choose p (2 * j - 1) : ℝ) =
          (2 * (j : ℝ)) * (Nat.choose (p + 1) (2 * j) : ℝ) := by
        exact_mod_cast hch
      have hp1ne : (p : ℝ) + 1 ≠ 0 := by positivity
      have hjne : (2 * (j : ℝ)) ≠ 0 := by
        have : (0 : ℝ) < j := Nat.cast_pos.mpr hj_pos; positivity
      have hdiv : (((p + 1).choose (2 * j) : ℕ) : ℝ) / ((p : ℝ) + 1) =
          (Nat.choose p (2 * j - 1) : ℝ) / (2 * (j : ℝ)) := by
        field_simp [hp1ne, hjne]
        linarith
      calc
        (bernoulli (2 * j) : ℝ) * (((p + 1).choose (2 * j) : ℕ) : ℝ) *
              (n : ℝ) ^ (p + 1 - 2 * j) / ((p : ℝ) + 1)
            = (bernoulli (2 * j) : ℝ) *
                ((((p + 1).choose (2 * j) : ℕ) : ℝ) / ((p : ℝ) + 1)) *
                (n : ℝ) ^ (p + 1 - 2 * j) := by ring
        _ = (bernoulli (2 * j) : ℝ) * ((Nat.choose p (2 * j - 1) : ℝ) / (2 * (j : ℝ))) *
              (n : ℝ) ^ (p + 1 - 2 * j) := by rw [hdiv]
        _ = ((bernoulli (2 * j) : ℝ) / (2 * (j : ℝ))) *
              (Nat.choose p (2 * j - 1) : ℝ) * (n : ℝ) ^ (p + 1 - 2 * j) := by ring
  have hsplit2 :
      ∑ i ∈ Finset.range (p + 1),
        (bernoulli' i : ℝ) * (((p + 1).choose i : ℕ) : ℝ) *
          (n : ℝ) ^ (p + 1 - i) / ((p : ℝ) + 1) =
      ∑ i ∈ Finset.range (p - 1 + 2),
        (bernoulli' i : ℝ) * (((p + 1).choose i : ℕ) : ℝ) *
          (n : ℝ) ^ (p + 1 - i) / ((p : ℝ) + 1) := by
    congr 2; omega
  rw [hsplit2, Finset.sum_range_succ', Finset.sum_range_succ', ht0, ht1]
  have hrange_eq :
      (∑ x ∈ Finset.range (p - 1),
        (bernoulli' (x + 1 + 1) : ℝ) * ↑((p + 1).choose (x + 1 + 1)) *
          (n : ℝ) ^ (p + 1 - (x + 1 + 1)) / ((p : ℝ) + 1)) =
      ∑ x ∈ Finset.range (p - 1),
        (bernoulli' (x + 2) : ℝ) * ↑((p + 1).choose (x + 2)) *
          (n : ℝ) ^ (p + 1 - (x + 2)) / ((p : ℝ) + 1) := by rfl
  rw [hrange_eq, hsplit]
  ring

/-- **Faulhaber identity for `dMinus`**:
`dMinus q R w = (∑ u ∈ Finset.Ico 1 w, (u : ℝ) ^ (R - 1)) / ((q : ℝ) + 1)` for `3 ≤ R`, `1 ≤ w`. -/
theorem dMinus_eq_sum_Ico {q R w : ℕ} (hR : 3 ≤ R) (hw : 1 ≤ w) :
    dMinus q R w = (∑ u ∈ Finset.Ico 1 w, (u : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) := by
  have hfaul := faulhaber_sum_Ico_eq_bernoulli (w - 1) (R - 1) (by omega)
  rw [show w - 1 + 1 = w by omega, show R - 1 + 1 = R by omega] at hfaul
  rw [dMinus_def, hfaul, add_div, add_div, Finset.sum_div]
  have hR_cast : ((R - 1 : ℕ) : ℝ) + 1 = (R : ℝ) := by
    have : (1 : ℕ) ≤ R := by omega
    exact_mod_cast Nat.sub_add_cancel this
  rw [hR_cast]
  congr 1
  · congr 1
    · rw [div_div, mul_comm (R : ℝ) _]
    · rw [div_div]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- **Faulhaber identity for `dPlus`**:
`dPlus q R w = (∑ m ∈ Finset.Icc 1 w, (m : ℝ) ^ (2 * R - 2)) / (2 * (q : ℝ) ^ 2)` for `3 ≤ R`. -/
theorem dPlus_eq_sum_Icc {q R w : ℕ} (hR : 3 ≤ R) :
    dPlus q R w = (∑ m ∈ Finset.Icc 1 w, (m : ℝ) ^ (2 * R - 2)) / (2 * (q : ℝ) ^ 2) := by
  have hfaul := faulhaber_sum_Ico_eq_bernoulli w (2 * R - 2) (by omega)
  have hIcc : Finset.Icc 1 w = Finset.Ico 1 (w + 1) := rfl
  rw [hIcc, dPlus_def, hfaul, add_div, add_div, Finset.sum_div]
  have hR_cast : ((2 * R - 2 : ℕ) : ℝ) + 1 = 2 * (R : ℝ) - 1 := by
    have : 2 ≤ 2 * R := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  have hpow1 : 2 * R - 2 + 1 = 2 * R - 1 := by omega
  have hdiv : (2 * R - 2) / 2 = R - 1 := by omega
  rw [hR_cast, hpow1, hdiv]
  congr 1
  · congr 1
    · rw [div_div]; congr 1; ring
    · rw [div_div]; congr 1; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpowj : 2 * R - 1 - 2 * j = 2 * R - 2 * j - 1 := by omega
    rw [hpowj]; ring

/-- Exponential product upper bound in terms of `dMinus` and `dPlus`:
`fProd q R w < exp ((R^R / R!) * (-dMinus q R w + (R^R / R!) * dPlus q R w))`
for `3 ≤ R`, `2 ≤ q`, `1 ≤ w`, `bCount R w 1 ≤ q + 1`. -/
theorem fProd_lt_exp {q R w : ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q) (hw : 1 ≤ w)
    (hb : bCount R w 1 ≤ q + 1) :
    fProd q R w <
      Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
        (-dMinus q R w + ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hterm_pos : ∀ m ∈ Finset.Icc 1 w,
      0 < 1 - gBound q R m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) := by
    intro m hm
    have hm_le : m ≤ w := (Finset.mem_Icc.mp hm).2
    have hbm : bCount R m 1 ≤ q + 1 :=
      (bCount_mono (by rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
                       exact Nat.mul_le_mul_right R hm_le)).trans hb
    exact one_sub_div_pos_of_bCount_le hR hq hbm
  have hterm_lt : ∀ m ∈ Finset.Icc 1 w,
      1 - gBound q R m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) <
        Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-(((m - 1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
            ((m : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) / (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ)))) :=
    fun m hm ↦ one_sub_div_lt_exp_lem33 hR hq (Finset.mem_Icc.mp hm).1 le_rfl
  have hne : (Finset.Icc 1 w).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hw⟩⟩
  have hlog_lt : ∀ m ∈ Finset.Icc 1 w,
      Real.log (1 - gBound q R m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) <
        ((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-(((m - 1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
            ((m : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) / (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) :=
    fun m hm ↦ (Real.log_lt_iff_lt_exp (hterm_pos m hm)).mpr (hterm_lt m hm)
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hlog_lt
  have hprod_pos : 0 < fProd q R w := by
    rw [fProd_def]
    exact Finset.prod_pos hterm_pos
  have hlog_prod :
      Real.log (fProd q R w) =
        ∑ m ∈ Finset.Icc 1 w,
          Real.log (1 - gBound q R m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) := by
    rw [fProd_def, Real.log_prod (fun m hm ↦ (hterm_pos m hm).ne')]
  have hprod_lt : fProd q R w <
      Real.exp (∑ m ∈ Finset.Icc 1 w, ((R : ℝ) ^ R / (R.factorial : ℝ)) *
        (-(((m - 1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
          ((m : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) / (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ)))) := by
    rwa [← Real.log_lt_iff_lt_exp hprod_pos, hlog_prod]
  refine hprod_lt.trans_eq ?_
  congr 1
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
  have hsum_neg :
      (∑ m ∈ Finset.Icc 1 w, -(((m - 1 : ℕ) : ℝ) ^ (R - 1))) =
        -(∑ u ∈ Finset.Ico 1 w, (u : ℝ) ^ (R - 1)) := by
    rw [Finset.sum_neg_distrib]
    congr 1
    have h1 : Finset.Icc 1 w = insert 1 (Finset.Icc 2 w) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rcases eq_or_lt_of_le hw with rfl | hw2
    · simp [zero_pow (by omega : R - 1 ≠ 0)]
    · have hIco : Finset.Ico 1 w = Finset.Icc 1 (w - 1) := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco]
      have hre : (∑ m ∈ Finset.Icc 1 w, ((m - 1 : ℕ) : ℝ) ^ (R - 1)) =
          ((1 - 1 : ℕ) : ℝ) ^ (R - 1) +
            ∑ m ∈ Finset.Icc 2 w, ((m - 1 : ℕ) : ℝ) ^ (R - 1) := by
        rw [h1, Finset.sum_insert (by simp)]
      have hz : ((1 - 1 : ℕ) : ℝ) ^ (R - 1) = 0 := by
        simp [zero_pow (by omega : R - 1 ≠ 0)]
      rw [hre, hz, zero_add]
      refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro u hu; rw [Finset.mem_Icc] at hu
        exact ⟨u + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m _; rfl
  have hsum_m :
      (∑ m ∈ Finset.Icc 1 w, ((m : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
          (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) =
        ((R : ℝ) ^ R / (R.factorial : ℝ)) *
          ((∑ m ∈ Finset.Icc 1 w, (m : ℝ) ^ (2 * R - 2)) / (2 * (q : ℝ) ^ 2)) := by
    rw [← Finset.sum_div, ← Finset.sum_mul]
    ring
  rw [hsum_neg, hsum_m, dMinus_eq_sum_Ico hR hw, dPlus_eq_sum_Icc hR]
  have hRfac_ne : (R.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R)
  have hq1_ne : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hRfac_ne, hq1_ne, hq_pos.ne']

/-- Monotonicity comparison against `fProd`: if `gBound q R m ≤ G m ≤ q^(R - 2) * (q + 1)` for
all `m ∈ Finset.Icc 1 w`, then `∏ m ∈ Icc 1 w, (1 - G m / (q^(R - 2) * (q + 1))) ≤ fProd q R w`.
-/
theorem prod_one_sub_div_le_fProd {q R w : ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q) {G : ℕ → ℝ}
    (hG : ∀ m ∈ Finset.Icc 1 w,
      gBound q R m ≤ G m ∧ G m ≤ (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) :
    (∏ m ∈ Finset.Icc 1 w, (1 - G m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) ≤ fProd q R w := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (R - 2) := by
    rw [show R - 2 = (R - 3) + 1 by omega]
    positivity
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := by positivity
  rw [fProd_def]
  refine Finset.prod_le_prod₀ (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · rw [sub_nonneg, div_le_one hden_pos]
    exact (hG m hm).2
  · exact sub_le_sub_left (div_le_div_of_nonneg_right (hG m hm).1 hden_pos.le) 1

/-- Exponential upper bound for a general product bounded below by `gBound` and above by
`q^(R - 2) * (q + 1)` on `Finset.Icc 1 w`. -/
theorem prod_one_sub_div_lt_exp {q R w : ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q) (hw : 1 ≤ w)
    (hb : bCount R w 1 ≤ q + 1) {G : ℕ → ℝ}
    (hG : ∀ m ∈ Finset.Icc 1 w,
      gBound q R m ≤ G m ∧ G m ≤ (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) :
    (∏ m ∈ Finset.Icc 1 w, (1 - G m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) <
      Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
        (-dMinus q R w + ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w)) :=
  (prod_one_sub_div_le_fProd hR hq hG).trans_lt (fProd_lt_exp hR hq hw hb)

/-- Sufficiency criterion for `q^R * fProd q R w ≤ 1`:
if `bCount R w 1 ≤ q + 1` and
`(R! / R^(R - 1)) * log q ≤ dMinus q R w - (R^R / R!) * dPlus q R w`,
then `q^R * fProd q R w ≤ 1` (and hence `≤ R`). -/
theorem mul_fProd_le_one_of_le_dMinus_sub {q R w : ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q) (hw : 1 ≤ w)
    (hb : bCount R w 1 ≤ q + 1)
    (hsuff : ((R.factorial : ℝ) / (R : ℝ) ^ (R - 1)) * Real.log q ≤
      dMinus q R w - ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w) :
    (q : ℝ) ^ R * fProd q R w ≤ 1 ∧ (q : ℝ) ^ R * fProd q R w ≤ (R : ℝ) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hfac_pos : (0 : ℝ) < (R.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  have hcor := fProd_lt_exp hR hq hw hb
  have hneg :
      ((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-dMinus q R w + ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w) ≤
        -(R : ℝ) * Real.log q := by
    have hmul := mul_le_mul_of_nonneg_left hsuff
      (div_nonneg (pow_nonneg hR_pos.le R) hfac_pos.le)
    have hlhs : ((R : ℝ) ^ R / (R.factorial : ℝ)) *
        (((R.factorial : ℝ) / (R : ℝ) ^ (R - 1)) * Real.log q) = (R : ℝ) * Real.log q := by
      have hpow : (R : ℝ) ^ R = (R : ℝ) ^ (R - 1) * (R : ℝ) := by
        rw [← pow_succ, show R - 1 + 1 = R by omega]
      rw [hpow]
      field_simp [hfac_pos.ne', hR_pos.ne']
    linarith
  have hexp_q : Real.exp (-(R : ℝ) * Real.log q) = ((q : ℝ) ^ R)⁻¹ := by
    rw [show -(R : ℝ) * Real.log q = -((R : ℕ) * Real.log q) by ring, Real.exp_neg,
      ← Real.log_pow, Real.exp_log (pow_pos hq_pos R)]
  have hprod_le : fProd q R w ≤ ((q : ℝ) ^ R)⁻¹ :=
    (hcor.le.trans (Real.exp_le_exp.mpr hneg)).trans_eq hexp_q
  have h1 : (q : ℝ) ^ R * fProd q R w ≤ 1 := by
    calc
      (q : ℝ) ^ R * fProd q R w ≤ (q : ℝ) ^ R * ((q : ℝ) ^ R)⁻¹ :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  exact ⟨h1, h1.trans hR1⟩

/-- Sufficiency criterion for a general product bounded below by `gBound` and above by
`q^(R - 2) * (q + 1)` on `Finset.Icc 1 w`. -/
theorem mul_prod_one_sub_div_le_one_of_le_dMinus_sub {q R w : ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q)
    (hw : 1 ≤ w) (hb : bCount R w 1 ≤ q + 1)
    (hsuff : ((R.factorial : ℝ) / (R : ℝ) ^ (R - 1)) * Real.log q ≤
      dMinus q R w - ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w)
    {G : ℕ → ℝ}
    (hG : ∀ m ∈ Finset.Icc 1 w,
      gBound q R m ≤ G m ∧ G m ≤ (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) :
    (q : ℝ) ^ R *
        (∏ m ∈ Finset.Icc 1 w, (1 - G m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) ≤ 1 ∧
      (q : ℝ) ^ R *
        (∏ m ∈ Finset.Icc 1 w, (1 - G m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) ≤ (R : ℝ) := by
  have hle :
      (q : ℝ) ^ R *
          (∏ m ∈ Finset.Icc 1 w, (1 - G m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) ≤
        (q : ℝ) ^ R * fProd q R w :=
    mul_le_mul_of_nonneg_left (prod_one_sub_div_le_fProd hR hq hG) (by positivity)
  obtain ⟨h1, h2⟩ := mul_fProd_le_one_of_le_dMinus_sub hR hq hw hb hsuff
  exact ⟨hle.trans h1, hle.trans h2⟩

/-! ### 3. Trace-dependent `gMinProd` bounds and repaired finite-`w` sufficiency -/

/-- Geometric product `∏ m : Fin w, (1 - gMin (T.hyp m) (T.K m.castSucc) / (q^(R - 2) * (q + 1)))`
along a `ConstructionBTrace`. -/
noncomputable def gMinProd {F : Type*} [Field F] [Fintype F] {R w : ℕ}
    (T : ConstructionBTrace F R w) : ℝ :=
  ∏ m : Fin w,
    (1 - (gMin (T.hyp m) (T.K m.castSucc) : ℝ) /
      ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)))

/-- Definitional unfolding of `gMinProd`. -/
theorem gMinProd_def {F : Type*} [Field F] [Fintype F] {R w : ℕ}
    (T : ConstructionBTrace F R w) :
    gMinProd T =
      ∏ m : Fin w,
        (1 - (gMin (T.hyp m) (T.K m.castSucc) : ℝ) /
          ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))) := by
  rfl

private lemma ncard_biUnion_finset_le' {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ x ∈ s, f x).ncard ≤ ∑ x ∈ s, (f x).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma gMin_le_bCount_mul_pow_of_nonempty {F : Type*} [Field F] [Fintype F] {R w : ℕ}
    (hR : 3 ≤ R) (T : ConstructionBTrace F R w) (m : Fin w)
    (hne : (uncoveredSet (T.K m.castSucc : Set (PG F R)) \ (T.hyp m : Set (PG F R))).Nonempty) :
    gMin (T.hyp m) (T.K m.castSucc) ≤ bCount R (m.1 + 1) 1 * (Fintype.card F) ^ (R - 2) := by
  classical
  obtain ⟨B, hB⟩ := hne
  have hK_card : (T.K m.castSucc).card = (m.1 + 1) * R := by
    rw [T.card_K (by omega) m.castSucc, Fin.val_castSucc]
  have hgp := T.inGeneralPosition_K (by omega) m.castSucc
  have hmin := gMin_le_ncard_wideGammaUnion hB
  have hbi : wideGammaUnion (T.hyp m) (T.K m.castSucc) B =
      ⋃ D ∈ (T.K m.castSucc).powersetCard (R - 1), wideGamma (T.hyp m) D B := by
    rw [wideGammaUnion_def]
  have hunion_le :
      (wideGammaUnion (T.hyp m) (T.K m.castSucc) B).ncard ≤
        ∑ D ∈ (T.K m.castSucc).powersetCard (R - 1), (wideGamma (T.hyp m) D B).ncard := by
    rw [hbi]
    exact ncard_biUnion_finset_le' _ _
  have hterm : ∀ D ∈ (T.K m.castSucc).powersetCard (R - 1),
      (wideGamma (T.hyp m) D B).ncard = Fintype.card F ^ (R - 2) := fun D hD ↦
    ncard_wideGamma hR (w := m.1 + 1) (by omega) (T.hyp_isHyperplane m) (T.hyp_disjoint m)
      hK_card hgp hD hB.1 hB.2
  have hcard_pow : ((T.K m.castSucc).powersetCard (R - 1)).card = bCount R (m.1 + 1) 1 := by
    rw [Finset.card_powersetCard, hK_card, bCount_one_eq_choose]
  calc
    gMin (T.hyp m) (T.K m.castSucc) ≤ (wideGammaUnion (T.hyp m) (T.K m.castSucc) B).ncard := hmin
    _ ≤ ∑ D ∈ (T.K m.castSucc).powersetCard (R - 1), (wideGamma (T.hyp m) D B).ncard := hunion_le
    _ = bCount R (m.1 + 1) 1 * Fintype.card F ^ (R - 2) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_pow, smul_eq_mul]

private lemma gMin_le_mul_pow_add_one_of_nonempty {F : Type*} [Field F] [Fintype F] {R w : ℕ}
    (hR : 3 ≤ R) (T : ConstructionBTrace F R w) (hb : bCount R w 1 ≤ Fintype.card F + 1)
    (m : Fin w)
    (hne : (uncoveredSet (T.K m.castSucc : Set (PG F R)) \ (T.hyp m : Set (PG F R))).Nonempty) :
    (gMin (T.hyp m) (T.K m.castSucc) : ℝ) ≤
      (Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1) := by
  have hnat := gMin_le_bCount_mul_pow_of_nonempty hR T m hne
  have hbm : bCount R (m.1 + 1) 1 ≤ Fintype.card F + 1 :=
    (bCount_mono (by
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
      exact Nat.mul_le_mul_right R m.isLt)).trans hb
  have hnat2 : gMin (T.hyp m) (T.K m.castSucc) ≤
      Fintype.card F ^ (R - 2) * (Fintype.card F + 1) := by
    calc
      gMin (T.hyp m) (T.K m.castSucc) ≤ bCount R (m.1 + 1) 1 * Fintype.card F ^ (R - 2) := hnat
      _ ≤ (Fintype.card F + 1) * Fintype.card F ^ (R - 2) := Nat.mul_le_mul_right _ hbm
      _ = Fintype.card F ^ (R - 2) * (Fintype.card F + 1) := by ring
  exact_mod_cast hnat2

/-- Unconditional stepwise upper bound on `gMin (T.hyp m) (T.K m.castSucc)` in terms of
`bCount R (m.1 + 1) 1 * q^(R - 2)` along any `ConstructionBTrace`. -/
theorem gMin_le_bCount_mul_pow {F : Type*} [Field F] [Fintype F] {R w : ℕ} (hR : 3 ≤ R)
    (T : ConstructionBTrace F R w) (m : Fin w) :
    gMin (T.hyp m) (T.K m.castSucc) ≤ bCount R (m.1 + 1) 1 * (Fintype.card F) ^ (R - 2) := by
  by_cases hne :
      (uncoveredSet (T.K m.castSucc : Set (PG F R)) \ (T.hyp m : Set (PG F R))).Nonempty
  · exact gMin_le_bCount_mul_pow_of_nonempty hR T m hne
  · rw [gMin_eq_zero_of_not_nonempty hne]
    exact Nat.zero_le _

/-- Unconditional stepwise denominator upper bound
`(gMin (T.hyp m) (T.K m.castSucc) : ℝ) ≤ q^(R - 2) * (q + 1)` along a `ConstructionBTrace`
satisfying `bCount R w 1 ≤ q + 1`. -/
theorem gMin_le_mul_pow_add_one {F : Type*} [Field F] [Fintype F] {R w : ℕ} (hR : 3 ≤ R)
    (T : ConstructionBTrace F R w) (hb : bCount R w 1 ≤ Fintype.card F + 1) (m : Fin w) :
    (gMin (T.hyp m) (T.K m.castSucc) : ℝ) ≤
      (Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1) := by
  by_cases hne :
      (uncoveredSet (T.K m.castSucc : Set (PG F R)) \ (T.hyp m : Set (PG F R))).Nonempty
  · exact gMin_le_mul_pow_add_one_of_nonempty hR T hb m hne
  · rw [gMin_eq_zero_of_not_nonempty hne, Nat.cast_zero]
    positivity

/-- Comparison between the trace-dependent product `gMinProd` and the analytic bound `fProd`
when each step has at least one uncovered point outside `T.hyp m`. -/
theorem gMinProd_le_fProd {F : Type*} [Field F] [Fintype F] {R w : ℕ} (hR : 3 ≤ R)
    (T : ConstructionBTrace F R w) (hb : bCount R w 1 ≤ Fintype.card F + 1)
    (hne : ∀ m : Fin w,
      (uncoveredSet (T.K m.castSucc : Set (PG F R)) \ (T.hyp m : Set (PG F R))).Nonempty) :
    gMinProd T ≤ fProd (Fintype.card F) R w := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card F)
  have hden_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1) := by
    positivity
  have hf_eq :
      fProd (Fintype.card F) R w =
        ∏ m : Fin w, (1 - gBound (Fintype.card F) R (m.1 + 1) /
          ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))) := by
    rw [fProd_def]
    refine (Finset.prod_bij (fun (m : Fin w) _ ↦ m.1 + 1) ?_ ?_ ?_ ?_).symm
    · intro m _; rw [Finset.mem_Icc]; exact ⟨by omega, m.isLt⟩
    · intro m₁ _ m₂ _ h; exact Fin.ext (by omega)
    · intro m hm; rw [Finset.mem_Icc] at hm
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro _ _; rfl
  rw [gMinProd_def, hf_eq]
  refine Finset.prod_le_prod₀ (fun m _ ↦ ?_) (fun m _ ↦ ?_)
  · rw [sub_nonneg, div_le_one hden_pos]
    exact gMin_le_mul_pow_add_one_of_nonempty hR T hb m (hne m)
  · have hK_card : (T.K m.castSucc).card = (m.1 + 1) * R := by
      rw [T.card_K (by omega) m.castSucc, Fin.val_castSucc]
    have hge := gMin_ge hR (w := m.1 + 1) (by omega) (T.hyp_isHyperplane m)
      (T.hyp_disjoint m) hK_card (T.inGeneralPosition_K (by omega) m.castSucc) (hne m)
    have hg : gBound (Fintype.card F) R (m.1 + 1) ≤
        (gMin (T.hyp m) (T.K m.castSucc) : ℝ) := by
      rw [gBound_def]
      exact hge
    exact sub_le_sub_left (div_le_div_of_nonneg_right hg hden_pos.le) 1

/-- Exponential upper bound for the trace-dependent product `gMinProd`. -/
theorem gMinProd_lt_exp {F : Type*} [Field F] [Fintype F] {R w : ℕ} (hR : 3 ≤ R) (hw : 1 ≤ w)
    (T : ConstructionBTrace F R w) (hb : bCount R w 1 ≤ Fintype.card F + 1)
    (hne : ∀ m : Fin w,
      (uncoveredSet (T.K m.castSucc : Set (PG F R)) \ (T.hyp m : Set (PG F R))).Nonempty) :
    gMinProd T <
      Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
        (-dMinus (Fintype.card F) R w +
          ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus (Fintype.card F) R w)) :=
  (gMinProd_le_fProd hR T hb hne).trans_lt (fProd_lt_exp hR Fintype.one_lt_card hw hb)

/-- Sufficiency criterion for `q^R * gMinProd T ≤ 1` (and hence `≤ R`). -/
theorem mul_gMinProd_le_one_of_le_dMinus_sub {F : Type*} [Field F] [Fintype F] {R w : ℕ}
    (hR : 3 ≤ R) (hw : 1 ≤ w) (T : ConstructionBTrace F R w)
    (hb : bCount R w 1 ≤ Fintype.card F + 1)
    (hne : ∀ m : Fin w,
      (uncoveredSet (T.K m.castSucc : Set (PG F R)) \ (T.hyp m : Set (PG F R))).Nonempty)
    (hsuff : ((R.factorial : ℝ) / (R : ℝ) ^ (R - 1)) * Real.log (Fintype.card F) ≤
      dMinus (Fintype.card F) R w -
        ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus (Fintype.card F) R w) :
    (Fintype.card F : ℝ) ^ R * gMinProd T ≤ 1 ∧
      (Fintype.card F : ℝ) ^ R * gMinProd T ≤ (R : ℝ) := by
  have hle : (Fintype.card F : ℝ) ^ R * gMinProd T ≤
      (Fintype.card F : ℝ) ^ R * fProd (Fintype.card F) R w :=
    mul_le_mul_of_nonneg_left (gMinProd_le_fProd hR T hb hne) (by positivity)
  obtain ⟨h1, h2⟩ := mul_fProd_le_one_of_le_dMinus_sub hR Fintype.one_lt_card hw hb hsuff
  exact ⟨hle.trans h1, hle.trans h2⟩

/-- Repaired finite-`w` sufficiency criterion for a greedy `ConstructionBTrace` incorporating the
cumulative hyperplane forbidden-locus correction sum: if `bCount R w 1 ≤ q + 1` and the corrected
Bernoulli-Faulhaber threshold holds, then at most `1` (hence `≤ R`) point remains uncovered after
step `w`. -/
theorem ncard_uncoveredSet_le_one_of_le_dMinus_sub_repaired {F : Type*} [Field F] [Fintype F]
    {R w : ℕ} (hR : 3 ≤ R) (hw : 1 ≤ w) (hb : bCount R w 1 ≤ Fintype.card F + 1)
    (T : ConstructionBTrace F R w)
    (hTavg : ∀ m : Fin w,
      (sumDelta (T.hyp m) (T.K m.castSucc) : ℝ) /
          ((candidateSet (T.hyp m) (T.K m.castSucc) ∅).ncard : ℝ) ≤
        (deltaCount (T.hyp m) (T.K m.castSucc : Set (PG F R))
          (T.stepPts m ⟨0, by omega⟩) : ℝ))
    (hsuff : ((R.factorial : ℝ) / (R : ℝ) ^ (R - 1)) * Real.log (Fintype.card F) +
        ((R.factorial : ℝ) / (R : ℝ) ^ R) *
          ∑ m ∈ Finset.Icc 1 w,
            ((bCount R m 1 : ℝ) * (theta (R - 3) (Fintype.card F) : ℝ)) /
              ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) ≤
      dMinus (Fintype.card F) R w -
        ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus (Fintype.card F) R w) :
    (uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard ≤ 1 ∧
      (uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard ≤ R := by
  classical
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hfac_pos : (0 : ℝ) < (R.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  let g : Fin w → ℝ := fun m ↦
    gBound q R (m.1 + 1) - (bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ)
  have hg_le_den : ∀ m : Fin w, g m ≤ (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := by
    intro m
    have hbm : bCount R (m.1 + 1) 1 ≤ q + 1 :=
      (bCount_mono (by
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
        exact Nat.mul_le_mul_right R m.isLt)).trans hb
    have hgb := (gBound_nonneg_and_le hR hq hbm).2
    have hcorr : 0 ≤ (bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ) := by positivity
    dsimp [g]
    linarith
  have hg_le : ∀ m : Fin w, ∀ B ∈ uncoveredSet (T.K m.castSucc : Set (PG F R)) \
      (T.hyp m : Set (PG F R)),
      g m ≤ ((affineGammaUnion (T.hyp m) (T.K m.castSucc) B).ncard : ℝ) := by
    intro m B ⟨hB_unc, hBH⟩
    have hK_card : (T.K m.castSucc).card = (m.1 + 1) * R := by
      rw [T.card_K (by omega) m.castSucc, Fin.val_castSucc]
    have hgp := T.inGeneralPosition_K (by omega) m.castSucc
    have hlem31 := wideGammaUnion_ncard_ge hR (w := m.1 + 1) (by omega)
      (T.hyp_isHyperplane m) (T.hyp_disjoint m) hK_card hgp hB_unc hBH
    have hrep := wideGammaUnion_ncard_sub_le_affineGammaUnion_ncard hR (w := m.1 + 1) (by omega) B
      (T.hyp_isHyperplane m) (T.hyp_disjoint m) hK_card hgp
    dsimp [g]
    rw [gBound_def]
    linarith
  have htrace := ncard_uncoveredSet_trace_le hR T hTavg hg_le_den hg_le
  have hfac_nonneg : ∀ m : Fin w,
      0 ≤ 1 - g m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) := by
    intro m
    have hden_pos : (0 : ℝ) < (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := by positivity
    rw [sub_nonneg, div_le_one hden_pos]
    exact hg_le_den m
  have hfac_le : ∀ m : Fin w,
      1 - g m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) ≤
        Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-(((m.1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
            (((m.1 + 1 : ℕ) : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
              (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) +
          ((bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ)) /
            ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) := by
    intro m
    simpa [g] using one_sub_div_le_exp_repaired hR hq (w := m.1 + 1) (by omega) (G := g m) le_rfl
  have hprod_le :
      (∏ m : Fin w, (1 - g m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) ≤
        Real.exp (∑ m : Fin w, (((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-(((m.1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
            (((m.1 + 1 : ℕ) : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
              (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) +
          ((bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ)) /
            ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun m _ ↦ hfac_nonneg m) (fun m _ ↦ hfac_le m)
  have hsum_fin_eq_Icc :
      (∑ m : Fin w,
        (((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-(((m.1 : ℕ) : ℝ) ^ (R - 1)) / ((q : ℝ) + 1) +
            (((m.1 + 1 : ℕ) : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
              (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) +
          ((bCount R (m.1 + 1) 1 : ℝ) * (theta (R - 3) q : ℝ)) /
            ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))) =
      ((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-dMinus q R w + ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w) +
        ∑ m ∈ Finset.Icc 1 w,
          ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
            ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) := by
    have hre : ∀ f : ℕ → ℝ,
        (∑ m : Fin w, f (m.1 + 1)) = ∑ m ∈ Finset.Icc 1 w, f m := by
      intro f
      rw [Fin.sum_univ_eq_sum_range (f := fun m ↦ f (m + 1))]
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro m₁ m₂ _ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _; rfl
    rw [Finset.sum_add_distrib, hre (fun m ↦
      ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))]
    congr 1
    have hRfac_ne : (R.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R)
    have hq1_ne : (q : ℝ) + 1 ≠ 0 := by positivity
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
    have hsum1 :
        (∑ m : Fin w, -((m.1 : ℝ) ^ (R - 1))) = -(∑ u ∈ Finset.Ico 1 w, (u : ℝ) ^ (R - 1)) := by
      rw [Finset.sum_neg_distrib]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (f := fun m ↦ (m : ℝ) ^ (R - 1))]
      rcases eq_or_lt_of_le hw with hw_eq | hw2
      · have hw_one : w = 1 := hw_eq.symm
        rw [hw_one]; simp [zero_pow (by omega : R - 1 ≠ 0)]
      · have hIco : Finset.Ico 1 w = Finset.Icc 1 (w - 1) := by
          ext u; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hIco]
        have hr0 : Finset.range w = insert 0 (Finset.Icc 1 (w - 1)) := by
          ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr0, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega : R - 1 ≠ 0),
          zero_add]
    have hsum2 :
        (∑ m : Fin w, (((m.1 + 1 : ℕ) : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
            (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))) =
          ((R : ℝ) ^ R / (R.factorial : ℝ)) *
            ((∑ m ∈ Finset.Icc 1 w, (m : ℝ) ^ (2 * R - 2)) / (2 * (q : ℝ) ^ 2)) := by
      rw [hre (fun m ↦ ((m : ℝ) ^ (2 * R - 2) * (R : ℝ) ^ R) /
        (2 * (q : ℝ) ^ 2 * (R.factorial : ℝ))), ← Finset.sum_div, ← Finset.sum_mul]
      ring
    rw [hsum1, hsum2, dMinus_eq_sum_Ico hR hw, dPlus_eq_sum_Icc hR]
    field_simp [hRfac_ne, hq1_ne, hq_pos.ne']
  rw [hsum_fin_eq_Icc] at hprod_le
  have hqR_eq : (q : ℝ) ^ R = Real.exp ((R : ℝ) * Real.log q) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hq_pos R)]
  have hexp_le_zero :
      ((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (-dMinus q R w + ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w) +
        ∑ m ∈ Finset.Icc 1 w,
          ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
            ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
        (R : ℝ) * Real.log q ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hsuff
      (div_nonneg (pow_nonneg hR_pos.le R) hfac_pos.le)
    have hlhs :
        ((R : ℝ) ^ R / (R.factorial : ℝ)) *
          (((R.factorial : ℝ) / (R : ℝ) ^ (R - 1)) * Real.log q +
            ((R.factorial : ℝ) / (R : ℝ) ^ R) *
              ∑ m ∈ Finset.Icc 1 w,
                ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
                  ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) =
          (R : ℝ) * Real.log q +
            ∑ m ∈ Finset.Icc 1 w,
              ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
                ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) := by
      have hpow : (R : ℝ) ^ R = (R : ℝ) ^ (R - 1) * (R : ℝ) := by
        rw [← pow_succ, show R - 1 + 1 = R by omega]
      have hcancel : ((R : ℝ) ^ R / (R.factorial : ℝ)) * ((R.factorial : ℝ) / (R : ℝ) ^ R) = 1 := by
        field_simp [hfac_pos.ne', hR_pos.ne']
      rw [mul_add]
      congr 1
      · rw [hpow]
        field_simp [hfac_pos.ne', hR_pos.ne']
      · rw [← mul_assoc, hcancel, one_mul]
    linarith
  have hunc_le_one_real :
      ((uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard : ℝ) ≤ 1 := by
    calc
      ((uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard : ℝ)
          ≤ (q : ℝ) ^ R * ∏ m : Fin w, (1 - g m / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) :=
        htrace
      _ ≤ (q : ℝ) ^ R *
            Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
              (-dMinus q R w + ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w) +
              ∑ m ∈ Finset.Icc 1 w,
                ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
                  ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = Real.exp (((R : ℝ) ^ R / (R.factorial : ℝ)) *
            (-dMinus q R w + ((R : ℝ) ^ R / (R.factorial : ℝ)) * dPlus q R w) +
            ∑ m ∈ Finset.Icc 1 w,
              ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
                ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) +
            (R : ℝ) * Real.log q) := by
        rw [hqR_eq, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_le_zero
      _ = 1 := Real.exp_zero
  have hunc_le_one : (uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard ≤ 1 := by
    exact_mod_cast hunc_le_one_real
  exact ⟨hunc_le_one, hunc_le_one.trans (by omega)⟩

end Papers.arxiv_2310_02715
