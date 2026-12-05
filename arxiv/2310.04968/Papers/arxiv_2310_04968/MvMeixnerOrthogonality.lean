module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
   "Multivariate Meixner polynomials as Birth and Death polynomials",
   arXiv:2310.04968 (v1), https://arxiv.org/abs/2310.04968v1. Copyright (c) 2023
   Ryu Sasaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2310_04968.MvMeixnerGenFun

/-!
# Orthogonality of Multivariate Meixner Polynomials

Lean 4 formalization of Iliev's general orthogonality theorem (`\label{theoort}`, `\eqref{ortrel}`,
`\eqref{barWdef}`) for arbitrary parameter matrices satisfying `\eqref{ocond1}` and
`\eqref{ocond2}`, and the orthogonality theorem for the explicit Birth-and-Death
parameters $u_{ij} = \lambda_j / (\lambda_j - c_i^{-1})$, from Section 4 (`main.tex` lines
295–328) and Section 5.3 (`main.tex` lines 638–656) of Ryu Sasaki, *Multivariate Meixner
polynomials as Birth and Death polynomials* (`arXiv:2310.04968v1`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2310_04968.tsum_mvMeixnerWeight_mul_mvMeixnerPoly_of_isIlievParam`: general
  orthogonality and $L^2(W)$ norm identity (`\label{theoort}`, `\eqref{ortrel}`) for any
  `IsIlievParam c u`.
* `Papers.arxiv_2310_04968.tsum_mvMeixnerWeight_mul_mvMeixnerPoly`: orthogonality and $L^2(W)$
  norm identity for the canonical Birth-and-Death parameters
  `canonicalMeixnerParam c`.

## Source correspondence

* `\label{theoort}`, `\eqref{ortrel}`, `\eqref{barWdef}`:
  `tsum_mvMeixnerWeight_mul_mvMeixnerPoly_of_isIlievParam`.
* `\label{Pmort}`: `tsum_mvMeixnerWeight_mul_mvMeixnerPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_04968

open scoped Nat Topology
open Finset Filter Matrix MvPolynomial Polynomial

/-! ### Orthogonality Theorems -/

section Orthogonality

variable {n : ℕ}

private noncomputable def ilievPolyDiscRadius {n : ℕ} (c : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 - ∑ i : Fin n, c i) /
    (3 * ((n : ℝ) + 1) * (∑ i : Fin n, ∑ j : Fin n, (|u i j| + |1 - u i j|) + 1))

private lemma ilievPolyDiscRadius_pos {n : ℕ} {c : Fin n → ℝ} (hc_sum : ∑ i : Fin n, c i < 1)
    (u : Matrix (Fin n) (Fin n) ℝ) : 0 < ilievPolyDiscRadius c u := by
  have h1c : 0 < 1 - ∑ i : Fin n, c i := sub_pos.mpr hc_sum
  have hB : 0 < ∑ i : Fin n, ∑ j : Fin n, (|u i j| + |1 - u i j|) + 1 := by
    have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (|u i j| + |1 - u i j|) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  have hn : 0 < (n : ℝ) + 1 := by positivity
  dsimp only [ilievPolyDiscRadius]
  positivity

private lemma ilievPolyDisc_bounds {n : ℕ} {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (u : Matrix (Fin n) (Fin n) ℝ)
    {t : Fin n → ℝ} (ht : ∀ j : Fin n, |t j| < ilievPolyDiscRadius c u) :
    (∑ j : Fin n, |t j| < (1 - ∑ i : Fin n, c i) / 3) ∧
      (∀ i : Fin n, ∑ j : Fin n, |1 - u i j| * |t j| ≤ 1) ∧
      (∑ i : Fin n, ∑ j : Fin n, |u i j| * |t j| ≤ (1 - ∑ i : Fin n, c i) / 3) := by
  have h1c : 0 < 1 - ∑ i : Fin n, c i := sub_pos.mpr hc_sum
  have hc_nn : 0 ≤ ∑ i : Fin n, c i := Finset.sum_nonneg fun i _ ↦ (hc_pos i).le
  have h1c_le1 : 1 - ∑ i : Fin n, c i ≤ 1 := by linarith
  set B : ℝ := ∑ i : Fin n, ∑ j : Fin n, (|u i j| + |1 - u i j|) + 1
  have hB_ge1 : 1 ≤ B := by
    have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (|u i j| + |1 - u i j|) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    dsimp only [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hn_pos : 0 < (n : ℝ) + 1 := by positivity
  have hden_pos : 0 < 3 * ((n : ℝ) + 1) * B := by positivity
  have ht_sum : ∑ j : Fin n, |t j| < (1 - ∑ i : Fin n, c i) / 3 := by
    calc ∑ j : Fin n, |t j|
        ≤ ∑ _j : Fin n, ilievPolyDiscRadius c u := Finset.sum_le_sum fun j _ ↦ (ht j).le
      _ = (n : ℝ) * ((1 - ∑ i : Fin n, c i) / (3 * ((n : ℝ) + 1) * B)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ilievPolyDiscRadius, B]
      _ < (1 - ∑ i : Fin n, c i) / 3 := by
          rw [← mul_div_assoc, div_lt_div_iff₀ hden_pos (by norm_num)]
          have hden_ge : 3 * ((n : ℝ) + 1) ≤ 3 * ((n : ℝ) + 1) * B :=
            le_mul_of_one_le_right (by positivity) hB_ge1
          have hden_gt : (n : ℝ) * 3 < 3 * ((n : ℝ) + 1) * B := by linarith
          nlinarith
  have hb_row : ∀ i : Fin n, ∑ j : Fin n, |1 - u i j| * |t j| ≤ 1 := by
    intro i
    calc ∑ j : Fin n, |1 - u i j| * |t j|
        ≤ ∑ _j : Fin n, B * ilievPolyDiscRadius c u := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul ?_ (ht j).le (abs_nonneg _) hB_pos.le
          have h1 : |1 - u i j| ≤ |u i j| + |1 - u i j| := le_add_of_nonneg_left (abs_nonneg _)
          have h2 : |u i j| + |1 - u i j| ≤ ∑ j' : Fin n, (|u i j'| + |1 - u i j'|) :=
            Finset.single_le_sum (f := fun j' : Fin n ↦ |u i j'| + |1 - u i j'|)
              (fun _ _ ↦ by positivity) (Finset.mem_univ j)
          have h3 : ∑ j' : Fin n, (|u i j'| + |1 - u i j'|) ≤
              ∑ a : Fin n, ∑ j' : Fin n, (|u a j'| + |1 - u a j'|) :=
            Finset.single_le_sum (f := fun a : Fin n ↦ ∑ j' : Fin n, (|u a j'| + |1 - u a j'|))
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
          dsimp only [B]; linarith
      _ ≤ 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ilievPolyDiscRadius, B]
          rw [← mul_assoc, ← mul_div_assoc, div_le_one hden_pos]
          nlinarith
  have hu_all : ∑ i : Fin n, ∑ j : Fin n, |u i j| * |t j| ≤ (1 - ∑ i : Fin n, c i) / 3 := by
    calc ∑ i : Fin n, ∑ j : Fin n, |u i j| * |t j|
        ≤ ∑ _i : Fin n, B * ilievPolyDiscRadius c u := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc ∑ j : Fin n, |u i j| * |t j|
              ≤ ∑ j : Fin n, (|u i j| + |1 - u i j|) * ilievPolyDiscRadius c u := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) (ht j).le
                  (abs_nonneg _) (by positivity)
            _ = (∑ j : Fin n, (|u i j| + |1 - u i j|)) * ilievPolyDiscRadius c u :=
                (Finset.sum_mul ..).symm
            _ ≤ B * ilievPolyDiscRadius c u := by
                refine mul_le_mul_of_nonneg_right ?_ (ilievPolyDiscRadius_pos hc_sum u).le
                have h3 : ∑ j : Fin n, (|u i j| + |1 - u i j|) ≤
                    ∑ a : Fin n, ∑ j : Fin n, (|u a j| + |1 - u a j|) :=
                  Finset.single_le_sum (f := fun a : Fin n ↦ ∑ j : Fin n, (|u a j| + |1 - u a j|))
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
                dsimp only [B]; linarith
      _ ≤ (1 - ∑ i : Fin n, c i) / 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ilievPolyDiscRadius, B]
          rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hden_pos]
          nlinarith
  exact ⟨ht_sum, hb_row, hu_all⟩

private lemma ascPochhammer_eval_add_nat_real (m k : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (m + k)).eval a =
      (ascPochhammer ℝ m).eval a * (ascPochhammer ℝ k).eval (a + (m : ℝ)) := by
  have h1 : (Polynomial.X + (m : ℝ[X])) =
      (Polynomial.X + (m : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
  rw [← ascPochhammer_mul, Polynomial.eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma hasSum_mvMeixnerWeight_mul_poch_mul_genFun {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u)
    {t : Fin n → ℝ} (ht : ∀ j : Fin n, |t j| < ilievPolyDiscRadius c u)
    (r : Fin n → ℕ) :
    HasSum (fun x : Fin n → ℕ ↦
        mvMeixnerWeight β c x *
          (∏ i : Fin n, (ascPochhammer ℝ (r i)).eval (-(x i : ℝ))) *
          mvMeixnerGenFun β u x t)
      ((-1 : ℝ) ^ (∑ i : Fin n, r i) * (ascPochhammer ℝ (∑ i : Fin n, r i)).eval β *
        ∏ i : Fin n,
          (c i * (1 - ∑ j : Fin n, (1 - u i j) * t j) / (1 - ∑ k : Fin n, c k)) ^ r i) := by
  obtain ⟨ht_sum_lt, hb_row, _⟩ := ilievPolyDisc_bounds hc_pos hc_sum u ht
  have h1c : 0 < 1 - ∑ i : Fin n, c i := sub_pos.mpr hc_sum
  have hc_nn : 0 ≤ ∑ i : Fin n, c i := Finset.sum_nonneg fun i _ ↦ (hc_pos i).le
  have ht_sum_1 : ∑ j : Fin n, |t j| < 1 := lt_trans ht_sum_lt (by linarith)
  have h1t : 0 < 1 - ∑ j : Fin n, t j := by
    have hle : ∑ j : Fin n, t j ≤ ∑ j : Fin n, |t j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
    linarith
  let q : Fin n → ℝ := fun i ↦ c i * (1 - ∑ j : Fin n, (1 - u i j) * t j) / (1 - ∑ j : Fin n, t j)
  have hq0 : ∀ i : Fin n, 0 ≤ q i := by
    intro i
    dsimp only [q]
    refine div_nonneg (mul_nonneg (hc_pos i).le ?_) h1t.le
    have hle : ∑ j : Fin n, (1 - u i j) * t j ≤ ∑ j : Fin n, |1 - u i j| * |t j| :=
      Finset.sum_le_sum fun j _ ↦ by rw [← abs_mul]; exact le_abs_self _
    linarith [hb_row i]
  have hq_sum_eq : 1 - ∑ i : Fin n, q i = (1 - ∑ i : Fin n, c i) / (1 - ∑ j : Fin n, t j) := by
    dsimp only [q]
    rw [← Finset.sum_div]
    have hnum : ∑ i : Fin n, c i * (1 - ∑ j : Fin n, (1 - u i j) * t j) =
        ∑ i : Fin n, c i - ∑ j : Fin n, t j := by
      have hsplit : ∀ i : Fin n, c i * (1 - ∑ j : Fin n, (1 - u i j) * t j) =
          c i - ∑ j : Fin n, (c i * (1 - u i j)) * t j := fun i ↦ by
        rw [mul_sub, mul_one, Finset.mul_sum]
        refine congrArg (c i - ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
      simp_rw [hsplit, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      have hb_sum := (isIlievParam_iff_ilievB c u).mp hu
      simp_rw [← Finset.sum_mul, ← ilievB_apply, hb_sum.1, one_mul]
    rw [hnum]
    field_simp [h1t.ne']
    ring
  have hq_sum_lt1 : ∑ i : Fin n, q i < 1 := by
    have hpos : 0 < 1 - ∑ i : Fin n, q i := by
      rw [hq_sum_eq]; exact div_pos h1c h1t
    linarith
  have h1q : 0 < 1 - ∑ i : Fin n, q i := sub_pos.mpr hq_sum_lt1
  let γ : ℝ := β + ((∑ i : Fin n, r i : ℕ) : ℝ)
  have hγ : 0 < γ := by
    have : 0 ≤ ((∑ i : Fin n, r i : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [γ]; linarith
  let A : ℝ := (-1 : ℝ) ^ (∑ i : Fin n, r i) * (ascPochhammer ℝ (∑ i : Fin n, r i)).eval β *
    (1 - ∑ i : Fin n, c i) ^ β * (1 - ∑ j : Fin n, t j) ^ (-γ) *
    (1 - ∑ i : Fin n, q i) ^ (-γ) *
    ∏ i : Fin n, (c i * (1 - ∑ j : Fin n, (1 - u i j) * t j)) ^ r i
  have hsum_y := (hasSum_mvMeixnerWeight hγ hq0 hq_sum_lt1).mul_left A
  have htarget : A * 1 = (-1 : ℝ) ^ (∑ i : Fin n, r i) *
      (ascPochhammer ℝ (∑ i : Fin n, r i)).eval β *
      ∏ i : Fin n, (c i * (1 - ∑ j : Fin n, (1 - u i j) * t j) / (1 - ∑ k : Fin n, c k)) ^ r i := by
    rw [mul_one]
    dsimp only [A]
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      ← Real.rpow_natCast (1 - ∑ k : Fin n, c k), div_eq_mul_inv, ← Real.rpow_neg h1c.le]
    have hq_rpow : (1 - ∑ i : Fin n, q i) ^ (-γ) =
        (1 - ∑ i : Fin n, c i) ^ (-γ) * (1 - ∑ j : Fin n, t j) ^ γ := by
      rw [hq_sum_eq, Real.div_rpow h1c.le h1t.le, div_eq_mul_inv,
        ← Real.rpow_neg h1t.le, neg_neg]
    have hrpow_eq : (1 - ∑ i : Fin n, c i) ^ β * (1 - ∑ j : Fin n, t j) ^ (-γ) *
        (1 - ∑ i : Fin n, q i) ^ (-γ) =
        (1 - ∑ k : Fin n, c k) ^ (-((∑ i : Fin n, r i : ℕ) : ℝ)) := by
      rw [hq_rpow]
      calc (1 - ∑ i : Fin n, c i) ^ β * (1 - ∑ j : Fin n, t j) ^ (-γ) *
            ((1 - ∑ i : Fin n, c i) ^ (-γ) * (1 - ∑ j : Fin n, t j) ^ γ)
          = ((1 - ∑ i : Fin n, c i) ^ β * (1 - ∑ i : Fin n, c i) ^ (-γ)) *
              ((1 - ∑ j : Fin n, t j) ^ (-γ) * (1 - ∑ j : Fin n, t j) ^ γ) := by ring
        _ = (1 - ∑ i : Fin n, c i) ^ (β + -γ) *
              (1 - ∑ j : Fin n, t j) ^ (-γ + γ) := by
              rw [← Real.rpow_add h1c, ← Real.rpow_add h1t]
        _ = (1 - ∑ k : Fin n, c k) ^ (-((∑ i : Fin n, r i : ℕ) : ℝ)) := by
              rw [neg_add_cancel, Real.rpow_zero, mul_one]
              congr 1; dsimp only [γ]; ring
    calc (-1 : ℝ) ^ (∑ i : Fin n, r i) * (ascPochhammer ℝ (∑ i : Fin n, r i)).eval β *
          (1 - ∑ i : Fin n, c i) ^ β * (1 - ∑ j : Fin n, t j) ^ (-γ) *
          (1 - ∑ i : Fin n, q i) ^ (-γ) *
          ∏ i : Fin n, (c i * (1 - ∑ j : Fin n, (1 - u i j) * t j)) ^ r i
        = (-1 : ℝ) ^ (∑ i : Fin n, r i) * (ascPochhammer ℝ (∑ i : Fin n, r i)).eval β *
            ((1 - ∑ i : Fin n, c i) ^ β * (1 - ∑ j : Fin n, t j) ^ (-γ) *
              (1 - ∑ i : Fin n, q i) ^ (-γ)) *
            ∏ i : Fin n, (c i * (1 - ∑ j : Fin n, (1 - u i j) * t j)) ^ r i := by ring
      _ = (-1 : ℝ) ^ (∑ i : Fin n, r i) * (ascPochhammer ℝ (∑ i : Fin n, r i)).eval β *
            ((∏ i : Fin n, (c i * (1 - ∑ j : Fin n, (1 - u i j) * t j)) ^ r i) *
              (1 - ∑ k : Fin n, c k) ^ (-((∑ i : Fin n, r i : ℕ) : ℝ))) := by
            rw [hrpow_eq]; ring
  rw [htarget] at hsum_y
  let g_shift : (Fin n → ℕ) → ℝ := fun x ↦
    if ∀ i : Fin n, r i ≤ x i then
      mvMeixnerWeight β c x *
        (∏ i : Fin n, (ascPochhammer ℝ (r i)).eval (-(x i : ℝ))) *
        mvMeixnerGenFun β u x t
    else 0
  have hg_out : ∀ x ∉ Set.range (fun y : Fin n → ℕ ↦ y + r), g_shift x = 0 := by
    intro x hx
    dsimp only [g_shift]
    split_ifs with hle
    · exfalso
      exact hx ⟨fun i ↦ x i - r i, funext fun i ↦ Nat.sub_add_cancel (hle i)⟩
    · rfl
  have hshift_eq : HasSum g_shift
      ((-1 : ℝ) ^ (∑ i : Fin n, r i) * (ascPochhammer ℝ (∑ i : Fin n, r i)).eval β *
        ∏ i : Fin n,
          (c i * (1 - ∑ j : Fin n, (1 - u i j) * t j) / (1 - ∑ k : Fin n, c k)) ^ r i) := by
    refine ((add_left_injective r).hasSum_iff hg_out).mp ?_
    refine hsum_y.congr_fun fun y ↦ ?_
    have hle_y : ∀ i : Fin n, r i ≤ (y + r) i := fun i ↦ by simp
    dsimp only [Function.comp_apply, g_shift]
    split_ifs
    · rw [mvMeixnerWeight_def, mvMeixnerWeight_def, mvMeixnerGenFun_def]
      simp_rw [ascPochhammer_eval_neg_natCast_real]
      have hsum_yr : (∑ i : Fin n, (y + r) i) = (∑ i : Fin n, r i) + (∑ i : Fin n, y i) := by
        simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      have hpoch_yr : (ascPochhammer ℝ (∑ i : Fin n, (y + r) i)).eval β =
          (ascPochhammer ℝ (∑ i : Fin n, r i)).eval β *
            (ascPochhammer ℝ (∑ i : Fin n, y i)).eval γ := by
        rw [hsum_yr, ascPochhammer_eval_add_nat_real]
      have hfac_id : ∀ i : Fin n,
          (((y + r) i).choose (r i) : ℝ) * ((r i)! : ℝ) * ((y i)! : ℝ) =
            (((y + r) i)! : ℝ) := fun i ↦ by
        have hc : ((y + r) i).choose (r i) * (r i)! * (((y + r) i - r i)!) = ((y + r) i)! :=
          Nat.choose_mul_factorial_mul_factorial (by simp)
        have hsub_yr : (y + r) i - r i = y i := Nat.add_sub_cancel _ _
        rw [hsub_yr] at hc
        exact_mod_cast hc
      have hfac_prod : (∏ i : Fin n, (((y + r) i).choose (r i) : ℝ)) *
          (∏ i : Fin n, ((r i)! : ℝ)) * (∏ i : Fin n, ((y i)! : ℝ)) =
          ∏ i : Fin n, (((y + r) i)! : ℝ) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ hfac_id i
      have hfac_ne1 : (∏ i : Fin n, (((y + r) i)! : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_ne2 : (∏ i : Fin n, ((y i)! : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpoch_r_ne : (ascPochhammer ℝ (∑ i : Fin n, r i)).eval β ≠ 0 :=
        (ascPochhammer_pos _ β hβ).ne'
      have hq_pow : (∏ i : Fin n, q i ^ y i) =
          (∏ i : Fin n, c i ^ y i) *
            (∏ i : Fin n, (1 - ∑ j : Fin n, (1 - u i j) * t j) ^ y i) *
            (1 - ∑ j : Fin n, t j) ^ (-((∑ i : Fin n, y i : ℕ) : ℝ)) := by
        dsimp only [q]
        simp_rw [div_pow, Finset.prod_div_distrib, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast (1 - ∑ j : Fin n, t j),
          div_eq_mul_inv, ← Real.rpow_neg h1t.le]
      have ht_rpow : (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ i : Fin n, (y + r) i : ℕ) : ℝ)) =
          (1 - ∑ j : Fin n, t j) ^ (-γ) *
            (1 - ∑ j : Fin n, t j) ^ (-((∑ i : Fin n, y i : ℕ) : ℝ)) := by
        rw [← Real.rpow_add h1t]
        congr 1
        rw [hsum_yr, Nat.cast_add]
        dsimp only [γ]
        ring
      have hq_cancel : (1 - ∑ i : Fin n, q i) ^ (-γ) * (1 - ∑ i : Fin n, q i) ^ γ = 1 := by
        rw [← Real.rpow_add h1q, neg_add_cancel, Real.rpow_zero]
      dsimp only [A]
      rw [hpoch_yr, hq_pow, ht_rpow]
      simp_rw [Pi.add_apply, pow_add, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      field_simp [hfac_ne1, hfac_ne2, hpoch_r_ne]
      simp only [Pi.add_apply] at hfac_prod
      rw [← hfac_prod]
      calc _ = ((Polynomial.eval γ (ascPochhammer ℝ (∑ i, y i)) * (∏ x, c x ^ y x) *
              (∏ x, c x ^ r x) * (∏ x, (1 - ∑ l, (1 - u x l) * t l) ^ y x) *
              (∏ x, (1 - ∑ l, (1 - u x l) * t l) ^ r x) *
              (∏ x, (((y + r) x).choose (r x) : ℝ)) *
              (∏ x, ((r x)! : ℝ)) * (∏ i, ((y i)! : ℝ)))) *
              ((1 - ∑ i : Fin n, q i) ^ (-γ) * (1 - ∑ i : Fin n, q i) ^ γ) := by
            rw [hq_cancel]; simp only [Pi.add_apply]; ring
        _ = _ := by simp only [Pi.add_apply]; ring
  refine hshift_eq.congr_fun fun x ↦ ?_
  dsimp only [g_shift]
  split_ifs with hx
  · rfl
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hpoch0 : (ascPochhammer ℝ (r i)).eval (-(x i : ℝ)) = 0 :=
      ascPochhammer_eval_neg_natCast_of_lt hi
    have hprod0 : (∏ k : Fin n, (ascPochhammer ℝ (r k)).eval (-(x k : ℝ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hpoch0
    rw [hprod0, mul_zero, zero_mul]

private lemma prod_fin_sum_piFinset {α : Type*} :
    ∀ {n : ℕ} (s : Fin n → Finset α) (f : Fin n → α → ℝ),
      (∏ j : Fin n, ∑ v ∈ s j, f j v) =
        ∑ p ∈ Fintype.piFinset s, ∏ j : Fin n, f j (p j)
  | 0, s, f => by
    classical
    have huniv : Fintype.piFinset s = {fun j : Fin 0 ↦ j.elim0} := by
      ext p
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ _root_.funext fun j ↦ j.elim0, fun _ j ↦ j.elim0⟩
    rw [huniv]
    simp
  | n + 1, s, f => by
    classical
    rw [Fin.prod_univ_succ, prod_fin_sum_piFinset (fun j ↦ s j.succ) (fun j ↦ f j.succ),
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_coe_sort (s 0), Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ ↦ Fin.cons q.1.1 q.2)
      (fun q hq ↦ Fintype.mem_piFinset.mpr
        (Fin.cases q.1.2 fun j ↦ Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hq).2 j))
      ?_ ?_ ?_
    · rintro ⟨⟨x₁, hx₁⟩, v₁⟩ _ ⟨⟨x₂, hx₂⟩, v₂⟩ _ h
      have hx : x₁ = x₂ := by simpa using congr_fun h 0
      have hv : v₁ = v₂ := _root_.funext fun j ↦ by simpa using congr_fun h j.succ
      subst hx; subst hv; rfl
    · intro p hp
      refine ⟨⟨⟨p 0, Fintype.mem_piFinset.mp hp 0⟩, Fin.tail p⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp hp j.succ⟩,
        Fin.cons_self_tail p⟩
    · intro q _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]

private lemma hasSum_mvMeixnerWeight_mul_poly_mul_genFun {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u)
    {t : Fin n → ℝ} (ht : ∀ j : Fin n, |t j| < ilievPolyDiscRadius c u)
    (m : Fin n → ℕ) :
    HasSum (fun x : Fin n → ℕ ↦
        mvMeixnerWeight β c x *
          MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
          mvMeixnerGenFun β u x t)
      (∏ j : Fin n, (t j / mvMeixnerDualParam c u j) ^ m j) := by
  have h1c : 0 < 1 - ∑ i : Fin n, c i := sub_pos.mpr hc_sum
  have htot_eq_row : ∀ A : Fin n × Fin n → ℕ,
      (∑ p : Fin n × Fin n, A p) = ∑ i : Fin n, ∑ j : Fin n, A (i, j) := fun A ↦ by
    rw [Fintype.sum_prod_type]
  have htot_eq_col : ∀ A : Fin n × Fin n → ℕ,
      (∑ p : Fin n × Fin n, A p) = ∑ j : Fin n, ∑ i : Fin n, A (i, j) := fun A ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  let Kbox : Finset (Fin n → ℕ) := Fintype.piFinset fun j : Fin n ↦ Finset.range (m j + 1)
  let fiber : (Fin n → ℕ) → Finset (Fin n × Fin n → ℕ) := fun k ↦
    (Fintype.piFinset fun j : Fin n ↦ finVecSumEq n (k j)).image
      fun f (p : Fin n × Fin n) ↦ f p.2 p.1
  let S_col : Finset (Fin n × Fin n → ℕ) := Kbox.biUnion fiber
  have hS_col : ∀ A : Fin n × Fin n → ℕ,
      (∀ j : Fin n, ∑ i : Fin n, A (i, j) ≤ m j) → A ∈ S_col := by
    intro A hA
    simp only [S_col, Kbox, fiber, Finset.mem_biUnion, Fintype.mem_piFinset, Finset.mem_range,
      Nat.lt_succ_iff, Finset.mem_image, mem_finVecSumEq]
    exact ⟨fun j ↦ ∑ i : Fin n, A (i, j), hA, fun j i ↦ A (i, j), fun _ ↦ rfl, rfl⟩
  have hbox_eval : ∀ x : Fin n → ℕ,
      mvMeixnerWeight β c x *
        MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
        mvMeixnerGenFun β u x t =
      ∑ A ∈ S_col,
        ((∏ j : Fin n, (ascPochhammer ℝ (∑ i : Fin n, A (i, j))).eval (-(m j : ℝ))) *
          (∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) /
          ((ascPochhammer ℝ (∑ p : Fin n × Fin n, A p)).eval β *
            ∏ p : Fin n × Fin n, ((A p)! : ℝ))) *
          (mvMeixnerWeight β c x *
            (∏ i : Fin n, (ascPochhammer ℝ (∑ j : Fin n, A (i, j))).eval (-(x i : ℝ))) *
            mvMeixnerGenFun β u x t) := by
    intro x
    rw [mvMeixnerPoly_eq_sum_of_subset β u m hS_col, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [mvMeixnerTerm_def, map_mul, MvPolynomial.eval_C, map_prod]
    have hX : (∏ i : Fin n, MvPolynomial.eval (fun r : Fin n ↦ (x r : ℝ))
        (Polynomial.aeval (-X i : MvPolynomial (Fin n) ℝ)
          (ascPochhammer ℝ (∑ j : Fin n, A (i, j))))) =
        ∏ i : Fin n, (ascPochhammer ℝ (∑ j : Fin n, A (i, j))).eval (-(x i : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Polynomial.aeval_def, Polynomial.eval, Polynomial.hom_eval₂,
        show (MvPolynomial.eval (fun r : Fin n ↦ (x r : ℝ))).comp
          (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) = RingHom.id ℝ from
          RingHom.ext fun a ↦ by simp]
      simp
    rw [hX]; ring
  have hs_eq : (fun x : Fin n → ℕ ↦
      mvMeixnerWeight β c x *
        MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
        mvMeixnerGenFun β u x t) =
      fun x : Fin n → ℕ ↦ ∑ A ∈ S_col,
        ((∏ j : Fin n, (ascPochhammer ℝ (∑ i : Fin n, A (i, j))).eval (-(m j : ℝ))) *
          (∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) /
          ((ascPochhammer ℝ (∑ p : Fin n × Fin n, A p)).eval β *
            ∏ p : Fin n × Fin n, ((A p)! : ℝ))) *
          (mvMeixnerWeight β c x *
            (∏ i : Fin n, (ascPochhammer ℝ (∑ j : Fin n, A (i, j))).eval (-(x i : ℝ))) *
            mvMeixnerGenFun β u x t) := funext hbox_eval
  rw [hs_eq]
  have hs_sum : HasSum (fun x : Fin n → ℕ ↦ ∑ A ∈ S_col,
      ((∏ j : Fin n, (ascPochhammer ℝ (∑ i : Fin n, A (i, j))).eval (-(m j : ℝ))) *
        (∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) /
        ((ascPochhammer ℝ (∑ p : Fin n × Fin n, A p)).eval β *
          ∏ p : Fin n × Fin n, ((A p)! : ℝ))) *
        (mvMeixnerWeight β c x *
          (∏ i : Fin n, (ascPochhammer ℝ (∑ j : Fin n, A (i, j))).eval (-(x i : ℝ))) *
          mvMeixnerGenFun β u x t))
      (∑ A ∈ S_col,
        ((∏ j : Fin n, (ascPochhammer ℝ (∑ i : Fin n, A (i, j))).eval (-(m j : ℝ))) *
          (∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) /
          ((ascPochhammer ℝ (∑ p : Fin n × Fin n, A p)).eval β *
            ∏ p : Fin n × Fin n, ((A p)! : ℝ))) *
          ((-1 : ℝ) ^ (∑ i : Fin n, ∑ j : Fin n, A (i, j)) *
            (ascPochhammer ℝ (∑ i : Fin n, ∑ j : Fin n, A (i, j))).eval β *
            ∏ i : Fin n,
              (c i * (1 - ∑ j : Fin n, (1 - u i j) * t j) / (1 - ∑ k : Fin n, c k)) ^
                (∑ j : Fin n, A (i, j)))) :=
    hasSum_sum fun A _ ↦
      (hasSum_mvMeixnerWeight_mul_poch_mul_genFun hβ hc_pos hc_sum hu ht
        (fun i ↦ ∑ j : Fin n, A (i, j))).mul_left _
  have hcol_val : ∀ j : Fin n,
      (∑ i : Fin n, u i j * (c i * (1 - ∑ l : Fin n, (1 - u i l) * t l) / (1 - ∑ k : Fin n, c k))) =
        -(1 - t j / mvMeixnerDualParam c u j) := by
    intro j
    have hnum : (∑ i : Fin n, u i j * (c i * (1 - ∑ l : Fin n, (1 - u i l) * t l))) =
        ((∑ i : Fin n, c i) - 1) -
          ∑ l : Fin n, t l * ((∑ i : Fin n, c i * u i j) - ∑ i : Fin n, c i * u i j * u i l) := by
      have hpt : ∀ i : Fin n, u i j * (c i * (1 - ∑ l : Fin n, (1 - u i l) * t l)) =
          c i * u i j - ∑ l : Fin n, t l * (c i * u i j - c i * u i j * u i l) := by
        intro i
        have hsub : c i * (1 - ∑ l : Fin n, (1 - u i l) * t l) =
            c i - ∑ l : Fin n, c i * (1 - u i l) * t l := by
          rw [mul_sub, mul_one, Finset.mul_sum]
          refine congrArg (c i - ·) (Finset.sum_congr rfl fun l _ ↦ by ring)
        rw [hsub, mul_sub, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun l _ ↦ by ring
      simp_rw [hpt, Finset.sum_sub_distrib]
      rw [hu.1 j, Finset.sum_comm]
      refine congrArg (((∑ i : Fin n, c i) - 1) - ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, hu.1 j]
    have hdiag :
        (∑ l : Fin n, t l * ((∑ i : Fin n, c i * u i j) - ∑ i : Fin n, c i * u i j * u i l)) =
        t j * (((∑ i : Fin n, c i) - 1) - ∑ i : Fin n, c i * u i j ^ 2) := by
      rw [Finset.sum_eq_single j]
      · simp_rw [sq, ← mul_assoc, hu.1 j]
      · intro l _ hlj
        rw [hu.1 j, hu.2 j l hlj.symm, sub_self, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hden_pos : 0 < 1 - ∑ i : Fin n, c i + ∑ i : Fin n, c i * u i j ^ 2 := by
      have : 0 ≤ ∑ i : Fin n, c i * u i j ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc_pos i).le (sq_nonneg _)
      linarith
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, hnum, hdiag, mvMeixnerDualParam_def]
    field_simp [h1c.ne', hden_pos.ne']
    ring
  have hcol_sum : ∀ j : Fin n,
      (∑ k ∈ Finset.range (m j + 1),
        (ascPochhammer ℝ k).eval (-(m j : ℝ)) *
          ((-1 : ℝ) ^ k / (k ! : ℝ)) * (-(1 - t j / mvMeixnerDualParam c u j)) ^ k) =
        (t j / mvMeixnerDualParam c u j) ^ m j := by
    intro j
    have hterm : ∀ k ∈ Finset.range (m j + 1),
        (ascPochhammer ℝ k).eval (-(m j : ℝ)) *
          ((-1 : ℝ) ^ k / (k ! : ℝ)) * (-(1 - t j / mvMeixnerDualParam c u j)) ^ k =
        (-(1 - t j / mvMeixnerDualParam c u j)) ^ k * (1 : ℝ) ^ (m j - k) *
          ((m j).choose k : ℝ) := fun k _ ↦ by
      rw [ascPochhammer_eval_neg_natCast_real, one_pow, mul_one]
      have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hsign : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      field_simp [hkf]
      linear_combination ((m j).choose k : ℝ) *
        (-(1 - t j / mvMeixnerDualParam c u j)) ^ k * hsign
    rw [Finset.sum_congr rfl hterm, ← add_pow]
    congr 1; ring
  have hdisj : Set.PairwiseDisjoint (Kbox : Set (Fin n → ℕ)) fiber := by
    intro k₁ _ k₂ _ hne
    change Disjoint (fiber k₁) (fiber k₂)
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    simp only [fiber, Finset.mem_image, Fintype.mem_piFinset, mem_finVecSumEq] at hA1 hA2
    obtain ⟨f₁, hf₁, rfl⟩ := hA1
    obtain ⟨f₂, hf₂, hf12⟩ := hA2
    apply hne
    ext j
    have hcol_eq : (fun i : Fin n ↦ f₁ j i) = (fun i : Fin n ↦ f₂ j i) :=
      funext fun i ↦ (congr_fun hf12 (i, j)).symm
    rw [← hf₁ j, ← hf₂ j, hcol_eq]
  have hcol_expanded : ∀ j : Fin n,
      (t j / mvMeixnerDualParam c u j) ^ m j =
        ∑ k ∈ Finset.range (m j + 1), ∑ v ∈ finVecSumEq n k,
          (ascPochhammer ℝ k).eval (-(m j : ℝ)) * ((-1 : ℝ) ^ k / (k ! : ℝ)) *
            (((k ! : ℝ) / ∏ i : Fin n, ((v i)! : ℝ)) *
              ∏ i : Fin n,
                (u i j * (c i * (1 - ∑ l : Fin n, (1 - u i l) * t l) /
                  (1 - ∑ r : Fin n, c r))) ^ v i) := by
    intro j
    rw [← hcol_sum j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hcol_val j, finMultinomial_pow_eq, Finset.mul_sum]
  have hprod_cols : (∏ j : Fin n, (t j / mvMeixnerDualParam c u j) ^ m j) =
      ∑ A ∈ S_col,
        ((∏ j : Fin n, (ascPochhammer ℝ (∑ i : Fin n, A (i, j))).eval (-(m j : ℝ))) *
          (∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) /
          ((ascPochhammer ℝ (∑ p : Fin n × Fin n, A p)).eval β *
            ∏ p : Fin n × Fin n, ((A p)! : ℝ))) *
          ((-1 : ℝ) ^ (∑ i : Fin n, ∑ j : Fin n, A (i, j)) *
            (ascPochhammer ℝ (∑ i : Fin n, ∑ j : Fin n, A (i, j))).eval β *
            ∏ i : Fin n,
              (c i * (1 - ∑ j : Fin n, (1 - u i j) * t j) / (1 - ∑ k : Fin n, c k)) ^
                (∑ j : Fin n, A (i, j))) := by
    simp only [hcol_expanded, prod_fin_sum_piFinset]
    rw [Finset.sum_biUnion (s := Kbox) (t := fiber) (M := ℝ) hdisj]
    refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
    dsimp only [fiber]
    rw [Finset.sum_image (M := ℝ)]
    · refine Finset.sum_congr (M := ℝ) rfl fun f hf ↦ ?_
      have hf_sum : ∀ j : Fin n, ∑ i : Fin n, f j i = k j := fun j ↦
        mem_finVecSumEq.mp (Fintype.mem_piFinset.mp hf j)
      let A : Fin n × Fin n → ℕ := fun p ↦ f p.2 p.1
      have hA_col : ∀ j : Fin n, ∑ i : Fin n, A (i, j) = k j := hf_sum
      have htot_eq : (∑ p : Fin n × Fin n, A p) = ∑ j : Fin n, k j := by
        rw [htot_eq_col]; exact Finset.sum_congr rfl fun j _ ↦ hA_col j
      have hrow_eq : (∑ i : Fin n, ∑ j : Fin n, A (i, j)) = ∑ j : Fin n, k j := by
        rw [← htot_eq_row, htot_eq]
      have hk_fac : (∏ j : Fin n, ((k j)! : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (k j).factorial_ne_zero
      have hpoch_k : (ascPochhammer ℝ (∑ j : Fin n, k j)).eval β ≠ 0 :=
        (ascPochhammer_pos _ β hβ).ne'
      have hfac_A : (∏ p : Fin n × Fin n, ((A p)! : ℝ)) =
          ∏ j : Fin n, ∏ i : Fin n, ((f j i)! : ℝ) := by
        rw [Fintype.prod_prod_type, Finset.prod_comm]
      have hfac_ne : (∏ j : Fin n, ∏ i : Fin n, ((f j i)! : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (f j i).factorial_ne_zero
      have hprod_u : (∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) =
          ∏ j : Fin n, ∏ i : Fin n, u i j ^ f j i := by
        rw [Fintype.prod_prod_type, Finset.prod_comm]
      have hprod_c : (∏ i : Fin n,
          (c i * (1 - ∑ j : Fin n, (1 - u i j) * t j) / (1 - ∑ r : Fin n, c r)) ^
            (∑ j : Fin n, A (i, j))) =
          ∏ j : Fin n, ∏ i : Fin n,
            (c i * (1 - ∑ l : Fin n, (1 - u i l) * t l) / (1 - ∑ r : Fin n, c r)) ^ f j i := by
        simp_rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_comm
      change _ =
        ((∏ j : Fin n, (ascPochhammer ℝ (∑ i : Fin n, A (i, j))).eval (-(m j : ℝ))) *
          (∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) /
          ((ascPochhammer ℝ (∑ p : Fin n × Fin n, A p)).eval β *
            ∏ p : Fin n × Fin n, ((A p)! : ℝ))) *
          ((-1 : ℝ) ^ (∑ i : Fin n, ∑ j : Fin n, A (i, j)) *
            (ascPochhammer ℝ (∑ i : Fin n, ∑ j : Fin n, A (i, j))).eval β *
            ∏ i : Fin n,
              (c i * (1 - ∑ j : Fin n, (1 - u i j) * t j) / (1 - ∑ r : Fin n, c r)) ^
                (∑ j : Fin n, A (i, j)))
      rw [htot_eq, hrow_eq, hfac_A, hprod_u, hprod_c]
      simp_rw [hA_col, mul_pow, Finset.prod_mul_distrib, Finset.prod_div_distrib,
        Finset.prod_pow_eq_pow_sum]
      field_simp [hk_fac, hfac_ne, hpoch_k]
    · intro f₁ _ f₂ _ hf12
      ext j i
      exact congr_fun hf12 (i, j)
  rwa [← hprod_cols] at hs_sum

/-- General orthogonality relation (`\label{theoort}`, `\eqref{ortrel}`) for multivariate Meixner
polynomials under Iliev's orthogonality constraints `IsIlievParam c u`: for `0 < β`, `0 < c i`,
`∑ i, c i < 1`, and any `m, m' : Fin n → ℕ`,
$\sum_{\mathbf{x} \in \mathbb{N}_0^n} W(\beta, \mathbf{c}; \mathbf{x})
P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{x}) P_{\mathbf{m}'}(\beta, \mathbf{u}; \mathbf{x}) =
\frac{\delta_{\mathbf{m}, \mathbf{m}'}}{\bar{W}(\beta, \bar{\mathbf{c}}; \mathbf{m})}$. -/
theorem tsum_mvMeixnerWeight_mul_mvMeixnerPoly_of_isIlievParam {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) (m m' : Fin n → ℕ) :
    (∑' x : Fin n → ℕ, mvMeixnerWeight β c x *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m')) =
      if m' = m then 1 / mvMeixnerDualWeight β (mvMeixnerDualParam c u) m else 0 := by
  let δ : ℝ := ilievPolyDiscRadius c u
  have hδ : 0 < δ := ilievPolyDiscRadius_pos hc_sum u
  let a : (Fin n → ℕ) → ℝ := fun r ↦
    (ascPochhammer ℝ (∑ j : Fin n, r j)).eval β / (∏ j : Fin n, ((r j)! : ℝ)) *
      (∑' x : Fin n → ℕ, mvMeixnerWeight β c x *
        MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
        MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u r)) -
      if r = m then ∏ j : Fin n, (mvMeixnerDualParam c u j)⁻¹ ^ m j else 0
  have ha_zero : ∀ r : Fin n → ℕ, a r = 0 := by
    refine mvPowerSeries_eq_zero_of_ball hδ fun t ht ↦ ?_
    obtain ⟨ht_sum_lt, _, hu_all⟩ := ilievPolyDisc_bounds hc_pos hc_sum u ht
    have h1c : 0 < 1 - ∑ i : Fin n, c i := sub_pos.mpr hc_sum
    have hc_nn : 0 ≤ ∑ i : Fin n, c i := Finset.sum_nonneg fun i _ ↦ (hc_pos i).le
    have ht_sum_1 : ∑ j : Fin n, |t j| < 1 := lt_trans ht_sum_lt (by linarith)
    have h1t_abs : 0 < 1 - ∑ j : Fin n, |t j| := sub_pos.mpr ht_sum_1
    have h1t_ge : 2 * (1 - ∑ i : Fin n, c i) / 3 ≤ 1 - ∑ j : Fin n, |t j| := by linarith
    -- Construct majorant weight `c'` with `0 ≤ c' i` and `∑ i, c' i < 1` for Fubini summability.
    let c' : Fin n → ℝ := fun i ↦
      c i * (1 + (∑ j : Fin n, |u i j| * |t j|) / (1 - ∑ j : Fin n, |t j|))
    have hc'0 : ∀ i : Fin n, 0 ≤ c' i := fun i ↦ by
      have hnum : 0 ≤ ∑ j : Fin n, |u i j| * |t j| :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hden : 0 < 1 - ∑ j : Fin n, |t j| := h1t_abs
      have hci : 0 ≤ c i := (hc_pos i).le
      dsimp only [c']
      positivity
    have hc'_sum : ∑ i : Fin n, c' i < 1 := by
      have hnum_le : ∑ i : Fin n, c i * (∑ j : Fin n, |u i j| * |t j|) ≤
          (1 - ∑ i : Fin n, c i) / 3 := by
        calc ∑ i : Fin n, c i * (∑ j : Fin n, |u i j| * |t j|)
            ≤ ∑ i : Fin n, 1 * (∑ j : Fin n, |u i j| * |t j|) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
                (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
              have hci_le : c i ≤ ∑ k : Fin n, c k :=
                Finset.single_le_sum (fun k _ ↦ (hc_pos k).le) (Finset.mem_univ i)
              linarith
          _ = ∑ i : Fin n, ∑ j : Fin n, |u i j| * |t j| := by simp
          _ ≤ (1 - ∑ i : Fin n, c i) / 3 := hu_all
      have hfrac_le : (∑ i : Fin n, c i * (∑ j : Fin n, |u i j| * |t j|)) /
          (1 - ∑ j : Fin n, |t j|) ≤ (1 - ∑ i : Fin n, c i) / 2 := by
        rw [div_le_div_iff₀ h1t_abs (by norm_num)]
        nlinarith
      have hsplit_c' : ∑ i : Fin n, c' i =
          (∑ i : Fin n, c i) +
            (∑ i : Fin n, c i * (∑ j : Fin n, |u i j| * |t j|)) / (1 - ∑ j : Fin n, |t j|) := by
        dsimp only [c']
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
      linarith
    let C₀ : ℝ := (1 - ∑ j : Fin n, |t j|) ^ (-β) *
      ((1 - ∑ i : Fin n, c i) ^ β / (1 - ∑ i : Fin n, c' i) ^ β)
    have hC₀_pos : 0 < C₀ := by
      have : 0 < 1 - ∑ i : Fin n, c' i := sub_pos.mpr hc'_sum
      dsimp only [C₀]; positivity
    have hmaj_x : Summable (fun x : Fin n → ℕ ↦
        mvMeixnerWeight β c x *
          |MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m)| *
          ((1 - ∑ j : Fin n, |t j|) ^ (-β) *
            ∏ i : Fin n,
              (1 + (∑ j : Fin n, |u i j| * |t j|) / (1 - ∑ j : Fin n, |t j|)) ^ x i)) := by
      have hpoly_maj := (summable_norm_mvMeixnerWeight_mul_eval hβ hc'0 hc'_sum
        (mvMeixnerPoly β u m) 1).mul_left C₀
      refine hpoly_maj.congr fun x ↦ ?_
      have h1c'_ne : (1 - ∑ i : Fin n, c' i) ^ β ≠ 0 :=
        (Real.rpow_pos_of_pos (sub_pos.mpr hc'_sum) β).ne'
      have hprod_c' : (∏ i : Fin n, c' i ^ x i) =
          (∏ i : Fin n, c i ^ x i) *
            ∏ i : Fin n, (1 + (∑ j : Fin n, |u i j| * |t j|) / (1 - ∑ j : Fin n, |t j|)) ^ x i := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ mul_pow _ _ _
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (mvMeixnerWeight_nonneg hβ hc'0 hc'_sum.le x),
        mvMeixnerWeight_def, mvMeixnerWeight_def, hprod_c']
      dsimp only [C₀]
      simp only [map_one]
      field_simp [h1c'_ne]
      ring
    let F : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p ↦
      mvMeixnerWeight β c p.1 *
        MvPolynomial.eval (fun i : Fin n ↦ (p.1 i : ℝ)) (mvMeixnerPoly β u m) *
        ((ascPochhammer ℝ (∑ j : Fin n, p.2 j)).eval β / (∏ j : Fin n, ((p.2 j)! : ℝ)) *
          MvPolynomial.eval (fun i : Fin n ↦ (p.1 i : ℝ)) (mvMeixnerPoly β u p.2) *
          ∏ j : Fin n, t j ^ p.2 j)
    let G : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p ↦
      mvMeixnerWeight β c p.1 *
        |MvPolynomial.eval (fun i : Fin n ↦ (p.1 i : ℝ)) (mvMeixnerPoly β u m)| *
        ((ascPochhammer ℝ (∑ j : Fin n, p.2 j)).eval β / (∏ j : Fin n, ((p.2 j)! : ℝ)) *
          MvPolynomial.eval (fun i : Fin n ↦ (p.1 i : ℝ)) (mvMeixnerPoly β (u.map abs) p.2) *
          ∏ j : Fin n, |t j| ^ p.2 j)
    have hG_nonneg : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), 0 ≤ G p := by
      rintro ⟨x, r⟩
      have hw := mvMeixnerWeight_nonneg hβ (fun i ↦ (hc_pos i).le) hc_sum.le x
      have hpoch_b := (ascPochhammer_pos (∑ j : Fin n, r j) β hβ).le
      have hfac : 0 ≤ ∏ j : Fin n, ((r j)! : ℝ) :=
        Finset.prod_nonneg fun j _ ↦ Nat.cast_nonneg (r j)!
      have ht_nn : 0 ≤ ∏ j : Fin n, |t j| ^ r j :=
        Finset.prod_nonneg fun j _ ↦ pow_nonneg (abs_nonneg (t j)) (r j)
      have hpoly_nn : 0 ≤ MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ))
          (mvMeixnerPoly β (u.map abs) r) := by
        rw [← mul_nonneg_iff_of_pos_left (div_pos (ascPochhammer_pos (∑ j : Fin n, r j) β hβ)
          (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (r j)))),
          mvMeixnerPoly_coeff_eq_rowBox_sum hβ (u.map abs) x r]
        refine Finset.sum_nonneg fun A _ ↦ ?_
        split_ifs
        · have h1 : 0 ≤ ∏ i : Fin n, ((x i)! : ℝ) / (((x i - ∑ j, A (i, j))! : ℝ)) :=
            Finset.prod_nonneg fun i _ ↦
              div_nonneg (Nat.cast_nonneg (x i)!) (Nat.cast_nonneg (x i - ∑ j, A (i, j))!)
          have h2_num : 0 ≤ ∏ q : Fin n × Fin n, (u.map abs) q.1 q.2 ^ A q :=
            Finset.prod_nonneg fun q _ ↦
              pow_nonneg (by simp [Matrix.map_apply, abs_nonneg]) _
          have h2_den : 0 ≤ ∏ q : Fin n × Fin n, ((A q)! : ℝ) :=
            Finset.prod_nonneg fun q _ ↦ Nat.cast_nonneg (A q)!
          have h3 : 0 ≤ (ascPochhammer ℝ (∑ j, (r j - ∑ i, A (i, j)))).eval
                (β + ((∑ p, A p : ℕ) : ℝ)) /
                ∏ j : Fin n, (((r j - ∑ i, A (i, j))! : ℝ)) :=
            div_nonneg (ascPochhammer_pos _ _ (by positivity)).le
              (Finset.prod_nonneg fun j _ ↦ Nat.cast_nonneg (r j - ∑ i, A (i, j))!)
          exact mul_nonneg (mul_nonneg h1 (div_nonneg h2_num h2_den)) h3
        · exact le_rfl
      dsimp only [G]
      positivity
    have hG_inner : ∀ x : Fin n → ℕ, HasSum (fun r : Fin n → ℕ ↦ G (x, r))
        (mvMeixnerWeight β c x *
          |MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m)| *
          ((1 - ∑ j : Fin n, |t j|) ^ (-β) *
            ∏ i : Fin n,
              (1 + (∑ j : Fin n, |u i j| * |t j|) / (1 - ∑ j : Fin n, |t j|)) ^ x i)) :=
      fun x ↦ (hasSum_mvMeixnerGenFun_abs_bound hβ u x ht_sum_1).2.mul_left _
    have hG_summable : Summable G :=
      (summable_prod_of_nonneg hG_nonneg).mpr ⟨fun x ↦ (hG_inner x).summable, by
        simpa only [fun x ↦ (hG_inner x).tsum_eq] using hmaj_x⟩
    have hF_summable : Summable F := by
      refine Summable.of_norm_bounded hG_summable ?_
      rintro ⟨x, r⟩
      dsimp only [F, G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (mvMeixnerWeight_nonneg hβ (fun i ↦ (hc_pos i).le) hc_sum.le x)]
      have hbound := (hasSum_mvMeixnerGenFun_abs_bound hβ u x ht_sum_1).1 r
      rw [Real.norm_eq_abs] at hbound
      simp_rw [mul_assoc] at hbound ⊢
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (abs_nonneg _))
        (mvMeixnerWeight_nonneg hβ (fun i ↦ (hc_pos i).le) hc_sum.le x)
    have hF_swap : (∑' x : Fin n → ℕ, ∑' r : Fin n → ℕ, F (x, r)) =
        ∑' r : Fin n → ℕ, ∑' x : Fin n → ℕ, F (x, r) :=
      hF_summable.prod_symm.tsum_comm' (fun r ↦ hF_summable.prod_symm.prod_factor r)
        (fun x ↦ hF_summable.prod_factor x)
    have hLHS_hasSum : HasSum (fun x : Fin n → ℕ ↦ ∑' r : Fin n → ℕ, F (x, r))
        (∏ j : Fin n, (t j / mvMeixnerDualParam c u j) ^ m j) := by
      refine (hasSum_mvMeixnerWeight_mul_poly_mul_genFun hβ hc_pos hc_sum hu ht m).congr_fun
        fun x ↦ ?_
      dsimp only [F]
      rw [tsum_mul_left, tsum_mvMeixnerGenFun_eq hβ u x ht_sum_1]
    have hRHS_hasSum : HasSum (fun r : Fin n → ℕ ↦
        ((ascPochhammer ℝ (∑ j : Fin n, r j)).eval β / (∏ j : Fin n, ((r j)! : ℝ)) *
          (∑' x : Fin n → ℕ, mvMeixnerWeight β c x *
            MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
            MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u r))) *
          ∏ j : Fin n, t j ^ r j)
        (∏ j : Fin n, (t j / mvMeixnerDualParam c u j) ^ m j) := by
      have hsumm_r : Summable (fun r : Fin n → ℕ ↦ ∑' x : Fin n → ℕ, F (x, r)) :=
        hF_summable.prod_symm.prod
      have htsum_eq : (∑' r : Fin n → ℕ, ∑' x : Fin n → ℕ, F (x, r)) =
          ∏ j : Fin n, (t j / mvMeixnerDualParam c u j) ^ m j := by
        rw [← hF_swap, hLHS_hasSum.tsum_eq]
      rw [← htsum_eq]
      refine hsumm_r.hasSum.congr_fun fun r ↦ ?_
      dsimp only [F]
      have hfactor : ∀ x : Fin n → ℕ,
          mvMeixnerWeight β c x *
            MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
            ((ascPochhammer ℝ (∑ j : Fin n, r j)).eval β / (∏ j : Fin n, ((r j)! : ℝ)) *
              MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u r) *
              ∏ j : Fin n, t j ^ r j) =
          (mvMeixnerWeight β c x *
            MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
            MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u r)) *
            ((ascPochhammer ℝ (∑ j : Fin n, r j)).eval β / (∏ j : Fin n, ((r j)! : ℝ)) *
              ∏ j : Fin n, t j ^ r j) := fun _ ↦ by ring
      simp_rw [hfactor, tsum_mul_right]
      ring
    have hsingle_hasSum : HasSum (fun r : Fin n → ℕ ↦
        (if r = m then ∏ j : Fin n, (mvMeixnerDualParam c u j)⁻¹ ^ m j else 0) *
          ∏ j : Fin n, t j ^ r j)
        (∏ j : Fin n, (t j / mvMeixnerDualParam c u j) ^ m j) := by
      have hite : (fun r : Fin n → ℕ ↦
          (if r = m then ∏ j : Fin n, (mvMeixnerDualParam c u j)⁻¹ ^ m j else 0) *
            ∏ j : Fin n, t j ^ r j) =
          fun r : Fin n → ℕ ↦
            if r = m then ∏ j : Fin n, (t j / mvMeixnerDualParam c u j) ^ m j else 0 := by
        ext r
        split_ifs with hr
        · subst hr
          simp_rw [div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib]
          ring
        · simp
      rw [hite]
      exact hasSum_ite_eq m _
    have hdiff := hRHS_hasSum.sub hsingle_hasSum
    rw [sub_self] at hdiff
    refine hdiff.congr_fun fun r ↦ ?_
    dsimp only [a]
    ring
  have ham' := ha_zero m'
  dsimp only [a] at ham'
  have hpoch_m' : 0 < (ascPochhammer ℝ (∑ j : Fin n, m' j)).eval β := ascPochhammer_pos _ β hβ
  have hm'_fac : 0 < ∏ j : Fin n, ((m' j)! : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcoeff_pos : 0 < (ascPochhammer ℝ (∑ j : Fin n, m' j)).eval β /
      (∏ j : Fin n, ((m' j)! : ℝ)) := div_pos hpoch_m' hm'_fac
  have heq_div : (∑' x : Fin n → ℕ, mvMeixnerWeight β c x *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m')) =
      (if m' = m then ∏ j : Fin n, (mvMeixnerDualParam c u j)⁻¹ ^ m j else 0) /
        ((ascPochhammer ℝ (∑ j : Fin n, m' j)).eval β / (∏ j : Fin n, ((m' j)! : ℝ))) := by
    rw [eq_div_iff hcoeff_pos.ne']
    linarith
  rw [heq_div]
  split_ifs with hm'
  · subst hm'
    rw [mvMeixnerDualWeight_def]
    simp_rw [inv_pow, Finset.prod_inv_distrib]
    field_simp [hpoch_m'.ne', hm'_fac.ne',
      (Finset.prod_pos fun j _ ↦ pow_pos (mvMeixnerDualParam_pos hc_pos hc_sum u j) (m' j)).ne']
  · simp

/-- Orthogonality relation for the multivariate Meixner polynomials with the
canonical Birth-and-Death system parameters `canonicalMeixnerParam c`: for `0 < β`, `0 < c i`,
`∑ i, c i < 1`, and `Function.Injective c`,
$\sum_{\mathbf{x} \in \mathbb{N}_0^n} W(\beta, \mathbf{c}; \mathbf{x})
P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{x}) P_{\mathbf{m}'}(\beta, \mathbf{u}; \mathbf{x}) =
\frac{\delta_{\mathbf{m}, \mathbf{m}'}}{\bar{W}(\beta, \bar{\mathbf{c}}; \mathbf{m})}$. -/
theorem tsum_mvMeixnerWeight_mul_mvMeixnerPoly {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (m m' : Fin n → ℕ) :
    (∑' x : Fin n → ℕ, mvMeixnerWeight β c x *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ))
        (mvMeixnerPoly β (canonicalMeixnerParam c) m) *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ))
        (mvMeixnerPoly β (canonicalMeixnerParam c) m')) =
      if m' = m then
        1 / mvMeixnerDualWeight β (mvMeixnerDualParam c (canonicalMeixnerParam c)) m
      else 0 :=
  tsum_mvMeixnerWeight_mul_mvMeixnerPoly_of_isIlievParam hβ hc_pos hc_sum
    (isIlievParam_canonicalMeixnerParam hc_pos hc_sum hc_inj) m m'

end Orthogonality

end Papers.arxiv_2310_04968
