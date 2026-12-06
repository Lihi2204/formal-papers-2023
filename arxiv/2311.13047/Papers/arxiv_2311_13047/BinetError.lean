module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13047.Defs

import Papers.arxiv_2311_13047.Irreducibility
import Papers.arxiv_2311_13047.BinetFormula
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exponential Error Bound and Error Decomposition for $L_n^{(k)}$

This module proves the uniform $3 / 2$ error bound `\eqref{eq2.6}` (right) and the dominant-root
decomposition `\eqref{eq:Lnwitherror}` for $k$-generalized Lucas numbers from Section 2.1 of
Batte and Luca (`arXiv:2311.13047`).

## Main declarations

* `Papers.arxiv_2311_13047.abs_genLucas_sub_binet_lt`: uniform bound
  $|L_n^{(k)} - f_k(\alpha(k))(2\alpha(k) - 1)\alpha(k)^{n-1}| < 3 / 2$ for all $k \ge 2$ and
  $n \ge 2 - k$.
* `Papers.arxiv_2311_13047.binetError`: error term
  $e_k(n) = L_n^{(k)} - f_k(\alpha(k))(2\alpha(k) - 1)\alpha(k)^{n-1}$.
* `Papers.arxiv_2311_13047.binetError_def`: explicit formula for `binetError`.
* `Papers.arxiv_2311_13047.genLucas_eq_binet_add_binetError`: decomposition
  $L_n^{(k)} = f_k(\alpha(k))(2\alpha(k) - 1)\alpha(k)^{n-1} + e_k(n)$.
* `Papers.arxiv_2311_13047.abs_binetError_lt`: uniform bound $|e_k(n)| < 3 / 2$ for all
  $k \ge 2$ and $n \ge 2 - k$.

## Source correspondence

* Section 2.1, `\eqref{eq2.6}` (right): `abs_genLucas_sub_binet_lt`.
* Section 2.1, `\eqref{eq:Lnwitherror}`: `binetError`, `genLucas_eq_binet_add_binetError`,
  `abs_binetError_lt`.

## Formalization notes

None.
-/

@[expose] public section

open Polynomial Finset Complex

namespace Papers.arxiv_2311_13047

/-! ### Exponential Error Bound `\eqref{eq2.6}` (Right) and Error Term `\eqref{eq:Lnwitherror}` -/

private lemma bernoulli_one_add {x : ℝ} (hx : -1 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 + (m : ℝ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith only [hx])
    nlinarith only [hmul, sq_nonneg x]

private lemma one_sub_pow_mul_one_add_le {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m * (1 + (m : ℝ) * x) ≤ 1 := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    have h1 : (1 - x) * (1 + ((r : ℝ) + 1) * x) ≤ 1 + (r : ℝ) * x := by
      nlinarith only [sq_nonneg x, mul_nonneg (Nat.cast_nonneg r) (sq_nonneg x)]
    exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg (sub_nonneg.mpr hx1) r)).trans ih

private lemma three_mul_sub_four_le_two_pow (d : ℕ) : (3 * (d : ℝ) - 4) ≤ (2 : ℝ) ^ d := by
  have hnat : 3 * d ≤ 2 ^ d + 4 := by
    induction d with
    | zero => decide
    | succ r ih =>
      rcases (by omega : r ≤ 2 ∨ 3 ≤ r) with hr2 | hr3
      · interval_cases r <;> decide
      · have h4 : 4 ≤ 2 ^ r := (by decide : 4 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hr3)
        rw [pow_succ']; omega
  have hreal : ((3 * d : ℕ) : ℝ) ≤ ((2 ^ d + 4 : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith only [hreal]

private lemma two_add_sq_le_mul_two_pow {k : ℕ} (hk : 4 ≤ k) :
    2 + k ^ 2 ≤ 18 * 2 ^ (k - 4) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hpow : 2 ^ (r + 1 - 4) = 2 * 2 ^ (r - 4) := by
      rw [show r + 1 - 4 = (r - 4) + 1 by omega, pow_succ']
    have h2r : 2 * r + 1 ≤ 18 * 2 ^ (r - 4) := by
      clear ih hpow
      induction r, hr using Nat.le_induction with
      | base => decide
      | succ m hm ihm =>
        have hpow' : 2 ^ (m + 1 - 4) = 2 * 2 ^ (m - 4) := by
          rw [show m + 1 - 4 = (m - 4) + 1 by omega, pow_succ']
        omega
    have hsq : (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) := by ring
    omega

private lemma dominantRoot_three_mem_Ioo :
    dominantRoot 3 ∈ Set.Ioo ((9 : ℝ) / 5) (37 / 20) := by
  let P : ℝ[X] := (charPoly 3).map (Int.castRingHom ℝ)
  have hP_eval : ∀ x : ℝ, P.eval x = x ^ 3 - x ^ 2 - x - 1 := fun x ↦ by
    dsimp [P]
    rw [charPoly_def]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sum, map_X,
      eval_sub, eval_pow, eval_X, ← coe_evalRingHom x, map_sum, coe_evalRingHom]
    rw [sum_range_succ, sum_range_succ, sum_range_one]; ring
  have hP_lo : P.eval ((9 : ℝ) / 5) < 0 := by rw [hP_eval]; norm_num
  have hP_hi : 0 < P.eval ((37 : ℝ) / 20) := by rw [hP_eval]; norm_num
  obtain ⟨x, hx_mem, hx_eval⟩ :=
    intermediate_value_Ioo (by norm_num : (9 : ℝ) / 5 ≤ 37 / 20) P.continuous.continuousOn
      (Set.mem_Ioo.mpr ⟨hP_lo, hP_hi⟩)
  have hx_root : aeval x (charPoly 3) = 0 := by
    simpa [P, aeval_def, eval₂_eq_eval_map] using hx_eval
  rwa [← eq_dominantRoot_of_pos (by decide : 2 ≤ 3) (by linarith only [hx_mem.1]) hx_root]

private lemma sub_one_le_three_mul_two_pow {k : ℕ} (hk : 4 ≤ k) :
    k - 1 ≤ 3 * 2 ^ (k - 4) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ r _ ih =>
    have hpow : 2 ^ (r + 1 - 4) = 2 * 2 ^ (r - 4) := by
      rw [show r + 1 - 4 = (r - 4) + 1 by omega, pow_succ']
    have h1 : 1 ≤ 2 ^ (r - 4) := Nat.one_le_pow _ 2 (by decide)
    omega

private lemma six_mul_add_three_le_four_mul_two_pow {n : ℕ} (hn : 4 ≤ n) :
    6 * n + 3 ≤ 4 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ r _ ih => rw [pow_succ']; omega

private lemma eight_add_three_mul_sq_sub_one_le {n : ℕ} (hn : 4 ≤ n) :
    8 + 3 * (n * n - 1) ≤ 4 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have h4r := six_mul_add_three_le_four_mul_two_pow hr
    have hrr : 1 ≤ r * r := Nat.mul_pos (by omega) (by omega)
    have hr1 : 1 ≤ (r + 1) * (r + 1) := Nat.mul_pos (by omega) (by omega)
    have hsq : (r + 1) * (r + 1) - 1 = (r * r - 1) + (2 * r + 1) := by zify [hrr, hr1]; ring
    rw [hsq, pow_succ']; omega

private lemma succ_le_five_mul_two_pow {k : ℕ} (hk : 4 ≤ k) : k + 1 ≤ 5 * 2 ^ (k - 4) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ r _ ih =>
    have hpow : 2 ^ (r + 1 - 4) = 2 * 2 ^ (r - 4) := by
      rw [show r + 1 - 4 = (r - 4) + 1 by omega, pow_succ']
    have h1 : 1 ≤ 2 ^ (r - 4) := Nat.one_le_pow _ 2 (by decide)
    calc r + 1 + 1 ≤ 5 * 2 ^ (r - 4) + 1 := Nat.add_le_add_right ih 1
      _ ≤ 5 * 2 ^ (r - 4) + 5 * 2 ^ (r - 4) := Nat.add_le_add_left (by omega) _
      _ = 5 * 2 ^ (r + 1 - 4) := by rw [hpow]; ring

private lemma binet_small_n_error_lt {k n : ℕ} (hk : 2 ≤ k) (hn2 : 2 ≤ n) (hnk : n ≤ k) :
    |(3 : ℝ) * 2 ^ (n - 2) -
      binetCoeff k (dominantRoot k) * (2 * dominantRoot k - 1) * dominantRoot k ^ (n - 1)| <
      3 / 2 := by
  set α := dominantRoot k
  have ha_pos : 0 < α := dominantRoot_pos hk
  have ha_lt2 : α < 2 := dominantRoot_lt_two hk
  have ha_gt1 : 1 < α := one_lt_dominantRoot hk
  have hcoeff_bounds := binetCoeff_bounds hk
  have hcoeff_lt : binetCoeff k α < 3 / 4 := hcoeff_bounds.2
  have hcoeff_gt : (1 : ℝ) / 2 < binetCoeff k α := hcoeff_bounds.1
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hn2_eq : n = 2 := by omega
    subst hn2_eq
    have ha_sq : α ^ 2 = α + 1 := by
      have h := dominantRoot_pow_eq_sum (by decide : 2 ≤ 2)
      rw [sum_range_succ, sum_range_one, pow_zero, pow_one] at h
      linarith only [h]
    have ha_ub : α < 13 / 8 := by nlinarith only [ha_sq, ha_gt1]
    have hpos : 0 < binetCoeff 2 α := binetCoeff_pos (by decide)
    have hu1 : binetCoeff 2 α * (2 * α - 1) < (3 : ℝ) / 4 * (2 * (13 / 8) - 1) :=
      mul_lt_mul'' hcoeff_lt (by linarith only [ha_ub]) hpos.le (by linarith only [ha_gt1])
    have hu2 : binetCoeff 2 α * (2 * α - 1) * α ^ 1 <
        ((3 : ℝ) / 4 * (2 * (13 / 8) - 1)) * (13 / 8) := by
      have hprod_nn : 0 ≤ binetCoeff 2 α * (2 * α - 1) :=
        mul_nonneg hpos.le (by linarith only [ha_gt1])
      simpa using mul_lt_mul'' hu1 ha_ub hprod_nn ha_pos.le
    have ha15 : (3 : ℝ) / 2 < α := by
      have h := two_mul_one_sub_lt_dominantRoot (by decide : 2 ≤ 2)
      norm_num at h; exact h
    have hl1 : (1 : ℝ) / 2 * (2 * (3 / 2) - 1) < binetCoeff 2 α * (2 * α - 1) :=
      mul_lt_mul'' hcoeff_gt (by linarith only [ha15]) (by norm_num) (by norm_num)
    have hl2 : (1 : ℝ) / 2 * (2 * (3 / 2) - 1) * (3 / 2) ^ 1 <
        binetCoeff 2 α * (2 * α - 1) * α ^ 1 :=
      mul_lt_mul'' hl1 (by simpa using ha15) (by norm_num) (by positivity)
    change |(3 : ℝ) * 2 ^ (2 - 2) - binetCoeff 2 α * (2 * α - 1) * α ^ (2 - 1)| < 3 / 2
    norm_num at hu2 hl2 ⊢
    exact abs_sub_lt_iff.mpr ⟨by linarith only [hl2], by linarith only [hu2]⟩
  · set lam : ℝ := 2 - α
    have hlam_pos : 0 < lam := sub_pos.mpr ha_lt2
    have hlam_lt : lam < 2 * (2 : ℝ)⁻¹ ^ k := by
      linarith only [two_mul_one_sub_lt_dominantRoot hk]
    have hlam_div : lam < 2 / (2 : ℝ) ^ k := by
      have h := hlam_lt
      rw [inv_pow, inv_eq_one_div, ← mul_div_assoc, mul_one] at h; exact h
    have hlam_lt14 : lam < 1 / 4 := by
      have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (show 2 ^ 3 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk3)
      have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 / 8 := by
        rw [inv_pow, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h8
      linarith only [hlam_lt, hpow]
    set den1 : ℝ := 1 - ((k : ℝ) + 1) / 2 * lam
    have hden_eq : 2 + ((k : ℝ) + 1) * (α - 2) = 2 * den1 := by dsimp [den1, lam]; ring
    have hden1_pos : 0 < den1 := by
      linarith only [two_add_mul_dominantRoot_sub_two_pos hk, hden_eq]
    have hcoeff_eq : binetCoeff k α * (2 * α - 1) =
        (3 - 5 * lam + 2 * lam ^ 2) / (2 * den1) := by
      rw [binetCoeff_def, hden_eq, div_mul_eq_mul_div]
      have hnum : (α - 1) * (2 * α - 1) = 3 - 5 * lam + 2 * lam ^ 2 := by dsimp [lam]; ring
      rw [hnum]
    have hnum_nn : 0 ≤ 3 - 5 * lam + 2 * lam ^ 2 := by nlinarith only [hlam_pos, hlam_lt14]
    have hden1_lb_of_hk4 (hk4 : 4 ≤ k) : (11 : ℝ) / 16 < den1 := by
      have hk_real : ((k : ℝ) + 1) ≤ 5 * (2 : ℝ) ^ (k - 4) := by
        exact_mod_cast succ_le_five_mul_two_pow hk4
      have hpow_k : (2 : ℝ) ^ k = 16 * (2 : ℝ) ^ (k - 4) := by
        conv_lhs => rw [show k = (k - 4) + 4 by omega, pow_add]
        ring
      have h1 : ((k : ℝ) + 1) / 2 * lam < ((k : ℝ) + 1) / (2 : ℝ) ^ k := by
        have h1' := mul_lt_mul_of_pos_left hlam_div (by positivity : (0 : ℝ) < ((k : ℝ) + 1) / 2)
        have hreq : ((k : ℝ) + 1) / 2 * (2 / (2 : ℝ) ^ k) = ((k : ℝ) + 1) / (2 : ℝ) ^ k := by ring
        linarith only [h1', hreq]
      have h2 : ((k : ℝ) + 1) / (2 : ℝ) ^ k ≤ 5 / 16 := by
        rw [hpow_k, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hk_real]
      dsimp [den1]; linarith only [h1, h2]
    have hub : binetCoeff k α * (2 * α - 1) * α ^ (n - 1) < (3 : ℝ) * 2 ^ (n - 2) + 3 / 2 := by
      have ha_pow_eq : α ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) * (1 - lam / 2) ^ (n - 1) := by
        have h1 : α = 2 * (1 - lam / 2) := by dsimp [lam]; ring
        rw [h1, mul_pow, show n - 1 = (n - 2) + 1 by omega, pow_succ' (2 : ℝ) (n - 2), mul_assoc]
      set den2 : ℝ := 1 + ((n : ℝ) - 1) / 2 * lam
      have hden2_ge : 1 ≤ den2 := by
        have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        dsimp [den2]; nlinarith only [hn2', hlam_pos]
      have hbern2 : (1 - lam / 2) ^ (n - 1) ≤ 1 / den2 := by
        rw [le_div_iff₀ (by linarith only [hden2_ge])]
        have hden2_eq : den2 = 1 + ((n - 1 : ℕ) : ℝ) * (lam / 2) := by
          dsimp [den2]; rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring
        rw [hden2_eq]
        exact one_sub_pow_mul_one_add_le (by linarith only [hlam_lt14]) (n - 1)
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := by positivity
      have hle_quot : binetCoeff k α * (2 * α - 1) * α ^ (n - 1) ≤
          ((2 : ℝ) ^ (n - 2) * (3 - 5 * lam + 2 * lam ^ 2)) / (den1 * den2) := by
        rw [hcoeff_eq, ha_pow_eq]
        have h1 : (3 - 5 * lam + 2 * lam ^ 2) / (2 * den1) *
            (2 * (2 : ℝ) ^ (n - 2) * (1 - lam / 2) ^ (n - 1)) =
            ((2 : ℝ) ^ (n - 2) * (3 - 5 * lam + 2 * lam ^ 2)) / den1 *
              (1 - lam / 2) ^ (n - 1) := by field_simp [hden1_pos.ne']
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left hbern2
          (div_nonneg (mul_nonneg h2m_pos.le hnum_nn) hden1_pos.le)
        have h3 : ((2 : ℝ) ^ (n - 2) * (3 - 5 * lam + 2 * lam ^ 2)) / den1 * (1 / den2) =
            ((2 : ℝ) ^ (n - 2) * (3 - 5 * lam + 2 * lam ^ 2)) / (den1 * den2) := by
          rw [div_mul_div_comm, mul_one]
        linarith only [h2, h3]
      have hden_prod_pos : 0 < den1 * den2 := mul_pos hden1_pos (by linarith only [hden2_ge])
      have hdiff_id : (2 : ℝ) ^ (n - 2) * (3 - 5 * lam + 2 * lam ^ 2) -
          3 * (2 : ℝ) ^ (n - 2) * (den1 * den2) =
          (2 : ℝ) ^ (n - 2) * ((3 * ((k : ℝ) - (n : ℝ)) - 4) / 2 * lam +
            (2 + 3 * (((k : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * lam ^ 2) := by
        dsimp [den1, den2]; ring
      have hexcess_lt : (2 : ℝ) ^ (n - 2) * ((3 * ((k : ℝ) - (n : ℝ)) - 4) / 2 * lam +
          (2 + 3 * (((k : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * lam ^ 2) <
          (3 / 2 : ℝ) * (den1 * den2) := by
        rcases eq_or_lt_of_le (by omega : 3 ≤ k) with rfl | hk4
        · have hden_lb : (1 : ℝ) / 2 < den1 * den2 := by
            have hd1 : (1 : ℝ) / 2 < den1 := by dsimp [den1]; norm_num; linarith only [hlam_lt14]
            nlinarith only [hd1, hden2_ge]
          rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
          · norm_num; nlinarith only [hden_lb, hlam_pos, hlam_lt14]
          · have hneg : (2 : ℝ) ^ (3 - 2) * ((3 * (((3 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)) - 4) / 2 * lam +
                (2 + 3 * ((((3 : ℕ) : ℝ) + 1) * (((3 : ℕ) : ℝ) - 1)) / 4) * lam ^ 2) < 0 := by
              norm_num; nlinarith only [hlam_pos, hlam_lt14]
            linarith only [hneg, hden_lb]
        · have hden1_lb := hden1_lb_of_hk4 hk4
          have hden_lb : (11 : ℝ) / 16 < den1 * den2 := by nlinarith only [hden1_lb, hden2_ge]
          rcases eq_or_lt_of_le hnk with rfl | hn_lt_k
          · have hquad : (2 + 3 * (((n : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * lam < 2 := by
              have hpos_q : (0 : ℝ) < 2 + 3 * (((n : ℝ) + 1) * ((n : ℝ) - 1)) / 4 := by
                have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
                nlinarith only [hn2']
              have h1 : (2 + 3 * (((n : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * lam <
                  (2 + 3 * (((n : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * (2 / (2 : ℝ) ^ n) :=
                mul_lt_mul_of_pos_left hlam_div hpos_q
              have hle_n :
                  (2 + 3 * (((n : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * (2 / (2 : ℝ) ^ n) ≤ 2 := by
                have hreal := (Nat.cast_le (α := ℝ)).mpr
                  (eight_add_three_mul_sq_sub_one_le (by omega : 4 ≤ n))
                have hrr : 1 ≤ n * n := Nat.mul_pos (by omega) (by omega)
                rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hrr, Nat.cast_mul, Nat.cast_one,
                  Nat.cast_mul, Nat.cast_pow] at hreal
                simp only [Nat.cast_ofNat] at hreal
                rw [show (2 + 3 * (((n : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * (2 / (2 : ℝ) ^ n) =
                    (8 + 3 * ((n : ℝ) * (n : ℝ) - 1)) / (2 * (2 : ℝ) ^ n) by ring,
                  div_le_iff₀ (by positivity)]
                linarith only [hreal]
              exact h1.trans_le hle_n
            have hneg : (2 : ℝ) ^ (n - 2) * ((3 * ((n : ℝ) - (n : ℝ)) - 4) / 2 * lam +
                (2 + 3 * (((n : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * lam ^ 2) < 0 := by
              have hinner : (3 * ((n : ℝ) - (n : ℝ)) - 4) / 2 * lam +
                  (2 + 3 * (((n : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * lam ^ 2 =
                  lam * ((2 + 3 * (((n : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * lam - 2) := by ring
              rw [hinner]
              exact mul_neg_of_pos_of_neg h2m_pos
                (mul_neg_of_pos_of_neg hlam_pos (by linarith only [hquad]))
            linarith only [hneg, hden_lb]
          · have ht1 : (2 : ℝ) ^ (n - 2) * ((3 * ((k : ℝ) - (n : ℝ)) - 4) / 2 * lam) ≤ 1 / 4 := by
              rcases le_or_gt (3 * ((k : ℝ) - (n : ℝ)) - 4) 0 with hle0 | hgt0
              · have hnonpos :
                    (2 : ℝ) ^ (n - 2) * ((3 * ((k : ℝ) - (n : ℝ)) - 4) / 2 * lam) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos h2m_pos.le
                    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hle0]) hlam_pos.le)
                linarith only [hnonpos]
              · have h1 : (2 : ℝ) ^ (n - 2) * ((3 * ((k : ℝ) - (n : ℝ)) - 4) / 2 * lam) <
                    (2 : ℝ) ^ (n - 2) * ((3 * ((k : ℝ) - (n : ℝ)) - 4) / 2 * (2 / (2 : ℝ) ^ k)) :=
                  mul_lt_mul_of_pos_left
                    (mul_lt_mul_of_pos_left hlam_div (by linarith only [hgt0])) h2m_pos
                have hpow_eq :
                    (2 : ℝ) ^ (n - 2) * ((3 * ((k : ℝ) - (n : ℝ)) - 4) / 2 * (2 / (2 : ℝ) ^ k)) =
                    (3 * ((k - n : ℕ) : ℝ) - 4) / (2 : ℝ) ^ (k - n + 2) := by
                  have hcast : ((k - n : ℕ) : ℝ) = (k : ℝ) - (n : ℝ) := Nat.cast_sub (by omega)
                  have hpow_k : (2 : ℝ) ^ k = (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (k - n + 2) := by
                    rw [← pow_add]; congr 1; omega
                  rw [hcast, hpow_k]; field_simp
                have hdiv : (3 * ((k - n : ℕ) : ℝ) - 4) / (2 : ℝ) ^ (k - n + 2) ≤ 1 / 4 := by
                  rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_add]
                  have h3 := three_mul_sub_four_le_two_pow (k - n)
                  norm_num; linarith only [h3]
                linarith only [h1, hpow_eq, hdiv]
            have ht2 : (2 : ℝ) ^ (n - 2) *
                ((2 + 3 * (((k : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * lam ^ 2) ≤ 9 / 16 := by
              have hquad_le :
                  2 + 3 * (((k : ℝ) + 1) * ((n : ℝ) - 1)) / 4 ≤ 2 + (k : ℝ) ^ 2 := by
                have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
                have hnk' : (n : ℝ) ≤ (k : ℝ) - 1 := by
                  have h := (Nat.cast_le (α := ℝ)).mpr (by omega : n ≤ k - 1)
                  rw [Nat.cast_sub (by omega : 1 ≤ k)] at h; simpa using h
                nlinarith only [hk4', hnk']
              have hlam_sq : lam ^ 2 < 4 / (2 : ℝ) ^ (2 * k) := by
                have hsq := pow_lt_pow_left₀ hlam_div hlam_pos.le two_ne_zero
                rw [div_pow, ← pow_mul, mul_comm k 2] at hsq; norm_num at hsq; exact hsq
              have h2m_le : (2 : ℝ) ^ (n - 2) ≤ (2 : ℝ) ^ (k - 3) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hquad_pos : 0 < 2 + 3 * (((k : ℝ) + 1) * ((n : ℝ) - 1)) / 4 := by
                have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
                have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
                nlinarith only [hn2', hk4']
              have hinner_lt :
                  (2 + 3 * (((k : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * lam ^ 2 <
                    (2 + (k : ℝ) ^ 2) * (4 / (2 : ℝ) ^ (2 * k)) :=
                (mul_le_mul_of_nonneg_right hquad_le (sq_nonneg lam)).trans_lt
                  (mul_lt_mul_of_pos_left hlam_sq (by positivity))
              have h1 : (2 : ℝ) ^ (n - 2) *
                  ((2 + 3 * (((k : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * lam ^ 2) <
                  (2 : ℝ) ^ (k - 3) * ((2 + (k : ℝ) ^ 2) * (4 / (2 : ℝ) ^ (2 * k))) :=
                (mul_le_mul_of_nonneg_right h2m_le (by positivity)).trans_lt
                  (mul_lt_mul_of_pos_left hinner_lt (by positivity))
              have hpow_eq : (2 : ℝ) ^ (k - 3) * ((2 + (k : ℝ) ^ 2) * (4 / (2 : ℝ) ^ (2 * k))) =
                  (2 + (k : ℝ) ^ 2) / (2 : ℝ) ^ (k + 1) := by
                have hpow_k : (2 : ℝ) ^ (2 * k) = 4 * (2 : ℝ) ^ (k - 3) * (2 : ℝ) ^ (k + 1) := by
                  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, ← pow_add]
                  congr 1; omega
                rw [hpow_k]; field_simp
              have h2k : (2 + (k : ℝ) ^ 2) / (2 : ℝ) ^ (k + 1) ≤ 9 / 16 := by
                have hreal := (Nat.cast_le (α := ℝ)).mpr (two_add_sq_le_mul_two_pow hk4)
                rw [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
                  Nat.cast_ofNat, Nat.cast_ofNat] at hreal
                have hpow_k1 : (2 : ℝ) ^ (k + 1) = 32 * (2 : ℝ) ^ (k - 4) := by
                  rw [show k + 1 = (k - 4) + 5 by omega, pow_add]; ring
                rw [hpow_k1, div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith only [hreal]
              linarith only [h1, hpow_eq, h2k]
            have hdistrib : (2 : ℝ) ^ (n - 2) * ((3 * ((k : ℝ) - (n : ℝ)) - 4) / 2 * lam +
                (2 + 3 * (((k : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * lam ^ 2) =
                (2 : ℝ) ^ (n - 2) * ((3 * ((k : ℝ) - (n : ℝ)) - 4) / 2 * lam) +
                (2 : ℝ) ^ (n - 2) *
                  ((2 + 3 * (((k : ℝ) + 1) * ((n : ℝ) - 1)) / 4) * lam ^ 2) := by ring
            linarith only [hdistrib, ht1, ht2, hden_lb]
      have hquot_lt : ((2 : ℝ) ^ (n - 2) * (3 - 5 * lam + 2 * lam ^ 2)) / (den1 * den2) <
          (3 : ℝ) * 2 ^ (n - 2) + 3 / 2 := by
        rw [div_lt_iff₀ hden_prod_pos]; linarith only [hdiff_id, hexcess_lt]
      exact hle_quot.trans_lt hquot_lt
    have hlb : (3 : ℝ) * 2 ^ (n - 2) - 3 / 2 < binetCoeff k α * (2 * α - 1) * α ^ (n - 1) := by
      rcases eq_or_lt_of_le (by omega : 3 ≤ k) with rfl | hk4
      · have h3 : (9 : ℝ) / 5 < α ∧ α < 37 / 20 := dominantRoot_three_mem_Ioo
        have hcoeff3_gt : (4 : ℝ) / 7 < binetCoeff 3 α := by
          rw [binetCoeff_def]; norm_num
          rw [lt_div_iff₀ (by linarith only [h3.1])]
          nlinarith only [h3.1, h3.2]
        have h1 : (52 : ℝ) / 35 < binetCoeff 3 α * (2 * α - 1) := by
          nlinarith only [hcoeff3_gt, h3.1]
        rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
        · norm_num; nlinarith only [h1, h3.1]
        · have hsq : (81 : ℝ) / 25 < α ^ 2 := by nlinarith only [h3.1]
          norm_num; nlinarith only [h1, hsq]
      · have hden1_lb := hden1_lb_of_hk4 hk4
        have ha_pow :
            2 * (2 : ℝ) ^ (n - 2) * (1 - ((n : ℝ) - 1) / 2 * lam) ≤ α ^ (n - 1) := by
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have h1 : 1 - ((n : ℝ) - 1) / 2 * lam ≤ (1 - lam / 2) ^ (n - 1) := by
            have hb := bernoulli_one_add (x := -(lam / 2)) (by linarith only [hlam_lt14]) (n - 1)
            rw [hcast] at hb
            have hreq : 1 + ((n : ℝ) - 1) * -(lam / 2) = 1 - ((n : ℝ) - 1) / 2 * lam := by ring
            have hsub : (1 + -(lam / 2)) ^ (n - 1) = (1 - lam / 2) ^ (n - 1) := rfl
            linarith only [hb, hreq, hsub]
          have h2 : α ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) * (1 - lam / 2) ^ (n - 1) := by
            have ha_eq : α = 2 * (1 - lam / 2) := by dsimp [lam]; ring
            rw [ha_eq, mul_pow, show n - 1 = (n - 2) + 1 by omega, pow_succ' (2 : ℝ) (n - 2)]
          rw [h2]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hge_quot :
            ((2 : ℝ) ^ (n - 2) * ((3 - 5 * lam + 2 * lam ^ 2) * (1 - ((n : ℝ) - 1) / 2 * lam))) /
              den1 ≤ binetCoeff k α * (2 * α - 1) * α ^ (n - 1) := by
          rw [hcoeff_eq]
          have hprod_le :
              (3 - 5 * lam + 2 * lam ^ 2) / (2 * den1) *
                (2 * (2 : ℝ) ^ (n - 2) * (1 - ((n : ℝ) - 1) / 2 * lam)) ≤
              (3 - 5 * lam + 2 * lam ^ 2) / (2 * den1) * α ^ (n - 1) :=
            mul_le_mul_of_nonneg_left ha_pow (div_nonneg hnum_nn (by linarith only [hden1_pos]))
          have hreq :
              (3 - 5 * lam + 2 * lam ^ 2) / (2 * den1) *
                (2 * (2 : ℝ) ^ (n - 2) * (1 - ((n : ℝ) - 1) / 2 * lam)) =
              ((2 : ℝ) ^ (n - 2) *
                ((3 - 5 * lam + 2 * lam ^ 2) * (1 - ((n : ℝ) - 1) / 2 * lam))) / den1 := by
            field_simp [hden1_pos.ne']
          linarith only [hprod_le, hreq]
        have hdiff_id :
            3 * (2 : ℝ) ^ (n - 2) * den1 -
              (2 : ℝ) ^ (n - 2) *
                ((3 - 5 * lam + 2 * lam ^ 2) * (1 - ((n : ℝ) - 1) / 2 * lam)) =
            (2 : ℝ) ^ (n - 2) * ((4 - 3 * ((k : ℝ) - (n : ℝ))) / 2 * lam +
              ((n : ℝ) - 1) * lam ^ 3 - (2 + 5 * ((n : ℝ) - 1) / 2) * lam ^ 2) := by
          dsimp [den1]; ring
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := by positivity
        have hinner_le :
            (4 - 3 * ((k : ℝ) - (n : ℝ))) / 2 * lam +
              ((n : ℝ) - 1) * lam ^ 3 - (2 + 5 * ((n : ℝ) - 1) / 2) * lam ^ 2 ≤
            2 * lam + ((k : ℝ) - 1) * lam ^ 3 := by
          have hnk' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
          have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have h1 : (4 - 3 * ((k : ℝ) - (n : ℝ))) / 2 * lam ≤ 2 * lam := by
            nlinarith only [hnk', hlam_pos]
          have h2 : ((n : ℝ) - 1) * lam ^ 3 ≤ ((k : ℝ) - 1) * lam ^ 3 := by
            have hpow3 : 0 ≤ lam ^ 3 := by positivity
            nlinarith only [hnk', hpow3]
          have h3 : 0 ≤ (2 + 5 * ((n : ℝ) - 1) / 2) * lam ^ 2 := by
            have hpow2 : 0 ≤ lam ^ 2 := by positivity
            nlinarith only [hn2', hpow2]
          linarith only [h1, h2, h3]
        have h2n_le : (2 : ℝ) ^ (n - 2) ≤ (2 : ℝ) ^ (k - 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hrhs_pos : 0 < 2 * lam + ((k : ℝ) - 1) * lam ^ 3 := by
          have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
          nlinarith only [hk4', hlam_pos, pow_pos hlam_pos 3]
        have hterm1 : (2 : ℝ) ^ (k - 2) * (2 * lam) < 1 := by
          have h1 : (2 : ℝ) ^ (k - 2) * (2 * lam) <
              (2 : ℝ) ^ (k - 2) * (2 * (2 / (2 : ℝ) ^ k)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlam_div (by norm_num)) (by positivity)
          have hpow_eq : (2 : ℝ) ^ (k - 2) * (2 * (2 / (2 : ℝ) ^ k)) = 1 := by
            have hpow2 : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2) * 4 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]; congr 1; omega
            rw [hpow2]; field_simp; ring
          linarith only [h1, hpow_eq]
        have hterm2 : (2 : ℝ) ^ (k - 2) * (((k : ℝ) - 1) * lam ^ 3) < 3 / 128 := by
          have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
            have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
            linarith only [hk4']
          have hlam3 : lam ^ 3 < 8 / (2 : ℝ) ^ (3 * k) := by
            have hsq := pow_lt_pow_left₀ hlam_div hlam_pos.le (by decide : 3 ≠ 0)
            rw [div_pow, ← pow_mul, mul_comm k 3] at hsq; norm_num at hsq; exact hsq
          have h1 : (2 : ℝ) ^ (k - 2) * (((k : ℝ) - 1) * lam ^ 3) <
              (2 : ℝ) ^ (k - 2) * (((k : ℝ) - 1) * (8 / (2 : ℝ) ^ (3 * k))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlam3 hk_sub_pos) (by positivity)
          have hpow_eq : (2 : ℝ) ^ (k - 2) * (((k : ℝ) - 1) * (8 / (2 : ℝ) ^ (3 * k))) =
              ((k : ℝ) - 1) / (2 : ℝ) ^ (2 * k - 1) := by
            have hpow2 : (2 : ℝ) ^ (3 * k) = 8 * (2 : ℝ) ^ (k - 2) * (2 : ℝ) ^ (2 * k - 1) := by
              rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
            rw [hpow2]; field_simp
          have hk_real : (k : ℝ) - 1 ≤ 3 * (2 : ℝ) ^ (k - 4) := by
            have h := (Nat.cast_le (α := ℝ)).mpr (sub_one_le_three_mul_two_pow (by omega : 4 ≤ k))
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
              Nat.cast_ofNat, Nat.cast_ofNat] at h
            exact h
          have hpow_den : 128 * (2 : ℝ) ^ (k - 4) ≤ (2 : ℝ) ^ (2 * k - 1) := by
            have hpow_split : (2 : ℝ) ^ (2 * k - 1) = (2 : ℝ) ^ (k - 4) * (2 : ℝ) ^ (k + 3) := by
              rw [← pow_add]; congr 1; omega
            have h128 : (128 : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by
              exact_mod_cast
                (show 2 ^ 7 ≤ 2 ^ (k + 3) from Nat.pow_le_pow_right (by decide) (by omega))
            rw [hpow_split, mul_comm (128 : ℝ)]
            exact mul_le_mul_of_nonneg_left h128 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 4))
          have hdiv : ((k : ℝ) - 1) / (2 : ℝ) ^ (2 * k - 1) ≤ 3 / 128 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith only [hk_real, hpow_den]
          linarith only [h1, hpow_eq, hdiv]
        have hexcess_lt :
            3 * (2 : ℝ) ^ (n - 2) * den1 -
              (2 : ℝ) ^ (n - 2) *
                ((3 - 5 * lam + 2 * lam ^ 2) * (1 - ((n : ℝ) - 1) / 2 * lam)) <
              (3 / 2 : ℝ) * den1 := by
          have h1 := mul_le_mul_of_nonneg_left hinner_le h2n_pos.le
          have h2 := mul_le_mul_of_nonneg_right h2n_le hrhs_pos.le
          have hdist : (2 : ℝ) ^ (k - 2) * (2 * lam + ((k : ℝ) - 1) * lam ^ 3) =
              (2 : ℝ) ^ (k - 2) * (2 * lam) +
                (2 : ℝ) ^ (k - 2) * (((k : ℝ) - 1) * lam ^ 3) := by ring
          linarith only [hdiff_id, h1, h2, hdist, hterm1, hterm2, hden1_lb]
        have hquot_lt :
            (3 : ℝ) * 2 ^ (n - 2) - 3 / 2 <
              ((2 : ℝ) ^ (n - 2) *
                ((3 - 5 * lam + 2 * lam ^ 2) * (1 - ((n : ℝ) - 1) / 2 * lam))) / den1 := by
          rw [lt_div_iff₀ hden1_pos]; linarith only [hexcess_lt]
        linarith only [hquot_lt, hge_quot]
    change |(3 : ℝ) * 2 ^ (n - 2) - binetCoeff k α * (2 * α - 1) * α ^ (n - 1)| < 3 / 2
    exact abs_sub_lt_iff.mpr ⟨by linarith only [hlb], by linarith only [hub]⟩

/-- Exponential error bound for the $k$-generalized Lucas numbers: for all $k \ge 2$ and all
$n \ge 2 - k$,
$$\left|L_n^{(k)} - f_k(\alpha(k))(2\alpha(k) - 1)\alpha(k)^{n-1}\right| < \frac{3}{2}.$$ -/
theorem abs_genLucas_sub_binet_lt {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : (2 : ℤ) - k ≤ n) :
    |(genLucas k n : ℝ) -
      binetCoeff k (dominantRoot k) * (2 * dominantRoot k - 1) *
        dominantRoot k ^ (n - 1)| < 3 / 2 := by
  set α := dominantRoot k
  have ha_pos : 0 < α := dominantRoot_pos hk
  have ha_gt1 : 1 < α := one_lt_dominantRoot hk
  have ha_lt2 : α < 2 := dominantRoot_lt_two hk
  have ha15 : (3 : ℝ) / 2 < α := by
    have h := two_mul_one_sub_lt_dominantRoot hk
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (show 2 ^ 2 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk)
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 / 4 := by
      rw [inv_pow, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h4
    linarith only [h, hpow]
  have hcoeff_bounds := binetCoeff_bounds hk
  have hcoeff_pos : 0 < binetCoeff k α := binetCoeff_pos hk
  have hcoeff_gt : (1 : ℝ) / 2 < binetCoeff k α := hcoeff_bounds.1
  have hcoeff_lt : binetCoeff k α < 3 / 4 := hcoeff_bounds.2
  have h2a1_pos : 0 < 2 * α - 1 := by linarith only [ha_gt1]
  have h2a1_lt3 : 2 * α - 1 < 3 := by linarith only [ha_lt2]
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · rw [genLucas_neg hn_neg, Int.cast_zero, zero_sub, abs_neg]
    have hpos : 0 < binetCoeff k α * (2 * α - 1) * α ^ (n - 1) := by
      have hz : 0 < α ^ (n - 1) := zpow_pos ha_pos _
      positivity
    rw [abs_of_pos hpos]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n - 1 = -((m + 2 : ℕ) : ℤ) := ⟨((-1 - n) : ℤ).toNat, by omega⟩
    have hzpow_le : α ^ (n - 1) ≤ (4 : ℝ) / 9 := by
      rw [hm, zpow_neg, zpow_natCast]
      have hpow1 : (3 / 2 : ℝ) ^ 2 ≤ α ^ (m + 2) :=
        (pow_le_pow_right₀ (by norm_num) (by omega)).trans
          (pow_le_pow_left₀ (by norm_num) ha15.le (m + 2))
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith only [hpow1]
    have hzpow_pos : 0 < α ^ (n - 1) := zpow_pos ha_pos _
    have h1 : binetCoeff k α * (2 * α - 1) < (9 : ℝ) / 4 := by
      nlinarith only [hcoeff_lt, h2a1_lt3, hcoeff_pos, h2a1_pos]
    have h2 : binetCoeff k α * (2 * α - 1) * α ^ (n - 1) < (9 : ℝ) / 4 * (4 / 9) :=
      (mul_lt_mul_of_pos_right h1 hzpow_pos).trans_le
        (mul_le_mul_of_nonneg_left hzpow_le (by norm_num))
    linarith only [h2]
  · have h0 : ((genLucas k 0 : ℤ) : ℝ) = 2 := by rw [genLucas_zero]; norm_num
    rw [h0, show ((0 : ℤ) - 1) = -1 from rfl, zpow_neg_one]
    have hmul_eq : (2 * α - 1) * α⁻¹ = 2 - α⁻¹ := by field_simp [ha_pos.ne']
    have ha_inv_lt : α⁻¹ < 2 / 3 := by
      rw [inv_lt_comm₀ ha_pos (by norm_num)]; linarith only [ha15]
    have ha_inv_pos : 0 < α⁻¹ := inv_pos.mpr ha_pos
    have hprod_gt : (2 : ℝ) / 3 < binetCoeff k α * (2 * α - 1) * α⁻¹ := by
      rw [mul_assoc, hmul_eq]
      have h1 : (1 : ℝ) / 2 * (2 - 2 / 3) < binetCoeff k α * (2 - α⁻¹) :=
        mul_lt_mul'' hcoeff_gt (by linarith only [ha_inv_lt]) (by norm_num)
          (by linarith only [ha_inv_lt])
      linarith only [h1]
    have hprod_lt : binetCoeff k α * (2 * α - 1) * α⁻¹ < 3 / 2 := by
      have h1 : binetCoeff k α * (2 * α - 1) < (9 : ℝ) / 4 := by
        nlinarith only [hcoeff_lt, h2a1_lt3, hcoeff_pos, h2a1_pos]
      have h2 : binetCoeff k α * (2 * α - 1) * α⁻¹ < (9 : ℝ) / 4 * (2 / 3) :=
        mul_lt_mul'' h1 ha_inv_lt (by positivity) ha_inv_pos.le
      linarith only [h2]
    exact abs_sub_lt_iff.mpr ⟨by linarith only [hprod_gt], by linarith only [hprod_lt]⟩
  · lift n to ℕ using (by omega)
    rcases eq_or_lt_of_le (by omega : 1 ≤ n) with rfl | hn2
    · have h1_eq : ((genLucas k (1 : ℕ) : ℤ) : ℝ) = 1 := by
        rw [genLucas_natCast, genLucasNat_one]; norm_num
      rw [h1_eq, show (((1 : ℕ) : ℤ) - 1) = 0 from rfl, zpow_zero, mul_one]
      have h1 : (1 : ℝ) / 2 * (2 * (3 / 2) - 1) < binetCoeff k α * (2 * α - 1) :=
        mul_lt_mul'' hcoeff_gt (by linarith only [ha15]) (by norm_num) (by norm_num)
      have h2 : binetCoeff k α * (2 * α - 1) < (3 : ℝ) / 4 * 3 :=
        mul_lt_mul'' hcoeff_lt h2a1_lt3 hcoeff_pos.le h2a1_pos.le
      exact abs_sub_lt_iff.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
    · rcases le_or_gt n k with hnk | hkn
      · rw [genLucas_natCast, genLucasNat_eq_three_mul_two_pow hn2 hnk]
        push_cast
        rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
        exact binet_small_n_error_lt hk hn2 hnk
      · set P : ℂ[X] := (charPoly k).map (Int.castRingHom ℂ)
        have hP_mon : P.Monic := (monic_charPoly k).map _
        have hP_rat : (charPoly k).map (Int.castRingHom ℚ) = minpoly ℚ α :=
          (minpoly_rat_dominantRoot hk).symm
        have hsepQ : Separable ((charPoly k).map (Int.castRingHom ℚ)) := by
          rw [hP_rat]
          exact (minpoly.irreducible (isIntegral_dominantRoot hk).tower_top).separable
        have hP_eq : P = ((charPoly k).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
          dsimp [P]; rw [Polynomial.map_map]; congr 1
        have hnodup : P.roots.Nodup := nodup_roots (by rw [hP_eq]; exact hsepQ.map)
        have hdegP : P.natDegree = k := by
          dsimp [P]
          rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_charPoly]
        have hcard : P.roots.toFinset.card = k := by
          rw [Multiset.toFinset_card_of_nodup hnodup,
            ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hdegP]
        have ha_mem : (α : ℂ) ∈ P.roots.toFinset := by
          rw [Multiset.mem_toFinset, mem_roots hP_mon.ne_zero, IsRoot.def]
          have h0 : ((charPoly k).map (Int.castRingHom ℝ)).eval α = 0 := by
            simpa [aeval_def, eval₂_eq_eval_map] using aeval_dominantRoot hk
          have hmap : P = ((charPoly k).map (Int.castRingHom ℝ)).map Complex.ofRealHom := by
            dsimp [P]; rw [Polynomial.map_map]; congr 1
          rw [hmap]
          change (((charPoly k).map (Int.castRingHom ℝ)).map Complex.ofRealHom).eval
            (Complex.ofRealHom α) = 0
          rw [eval_map, eval₂_hom, h0, map_zero]
        have hbinet := genLucas_binet hk hn
        have hroots_eq : ((charPoly k).aroots ℂ).toFinset = P.roots.toFinset := rfl
        rw [hroots_eq] at hbinet
        have hsplit_sum :
            ∑ r ∈ P.roots.toFinset, (2 * r - 1) * binetCoeff k r * r ^ ((n : ℤ) - 1) =
              (2 * (α : ℂ) - 1) * binetCoeff k (α : ℂ) * (α : ℂ) ^ ((n : ℤ) - 1) +
                ∑ r ∈ P.roots.toFinset.erase (α : ℂ),
                  (2 * r - 1) * binetCoeff k r * r ^ ((n : ℤ) - 1) :=
          (add_sum_erase P.roots.toFinset
            (fun r ↦ (2 * r - 1) * binetCoeff k r * r ^ ((n : ℤ) - 1)) ha_mem).symm
        have hcoeff_c : ((binetCoeff k α : ℝ) : ℂ) = binetCoeff k (α : ℂ) := by
          simp only [binetCoeff_def]; push_cast; rfl
        have hdiff_c :
            (((genLucas k (n : ℤ) : ℝ) -
              binetCoeff k α * (2 * α - 1) * α ^ ((n : ℤ) - 1) : ℝ) : ℂ) =
              ∑ r ∈ P.roots.toFinset.erase (α : ℂ),
                (2 * r - 1) * binetCoeff k r * r ^ ((n : ℤ) - 1) := by
          push_cast; rw [hbinet, hsplit_sum, hcoeff_c]; ring
        have hnorm_eq :
            |(genLucas k (n : ℤ) : ℝ) -
              binetCoeff k α * (2 * α - 1) * α ^ ((n : ℤ) - 1)| =
              ‖∑ r ∈ P.roots.toFinset.erase (α : ℂ),
                (2 * r - 1) * binetCoeff k r * r ^ ((n : ℤ) - 1)‖ := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_c]
        rw [hnorm_eq]
        have hterm_lt : ∀ r ∈ P.roots.toFinset.erase (α : ℂ),
            ‖(2 * r - 1) * binetCoeff k r * r ^ ((n : ℤ) - 1)‖ < 1 / ((k : ℝ) - 1) := by
          intro r hr
          obtain ⟨hne, hr_mem⟩ := mem_erase.mp hr
          have hr_eval : P.eval r = 0 :=
            (mem_roots hP_mon.ne_zero).mp (Multiset.mem_toFinset.mp hr_mem)
          obtain ⟨_, hrk⟩ := (charPoly_eval_eq_zero_iff_complex hk).mp hr_eval
          have hr_lt1 : ‖r‖ < 1 := norm_lt_one_of_root_charPoly hk hr_eval hne
          have htail := norm_sub_root_tail_lt hk hr_lt1 hrk
          have hexp : ((n : ℤ) - 1) = ((k + (n - 1 - k) : ℕ) : ℤ) := by omega
          rw [hexp, zpow_natCast, pow_add, ← mul_assoc, norm_mul, norm_pow]
          have hpow_le : ‖r‖ ^ (n - 1 - k) ≤ 1 := pow_le_one₀ (norm_nonneg _) hr_lt1.le
          have h1 : ‖(2 * r - 1) * binetCoeff k r * r ^ k‖ * ‖r‖ ^ (n - 1 - k) ≤
              ‖(2 * r - 1) * binetCoeff k r * r ^ k‖ :=
            mul_le_of_le_one_right (norm_nonneg _) hpow_le
          linarith only [htail, h1]
        have hcard_erase : (P.roots.toFinset.erase (α : ℂ)).card = k - 1 := by
          rw [card_erase_of_mem ha_mem, hcard]
        have hne_erase : (P.roots.toFinset.erase (α : ℂ)).Nonempty := by
          rw [← card_pos, hcard_erase]; omega
        have hsum_lt :
            ∑ r ∈ P.roots.toFinset.erase (α : ℂ),
              ‖(2 * r - 1) * binetCoeff k r * r ^ ((n : ℤ) - 1)‖ <
                ∑ _r ∈ P.roots.toFinset.erase (α : ℂ), (1 / ((k : ℝ) - 1)) :=
          sum_lt_sum_of_nonempty hne_erase hterm_lt
        have hconst_sum :
            (∑ _r ∈ P.roots.toFinset.erase (α : ℂ), (1 / ((k : ℝ) - 1))) = 1 := by
          rw [sum_const, hcard_erase, nsmul_eq_mul]
          have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
            have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
            linarith only [hk2]
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            simpa using Nat.cast_sub (by omega : 1 ≤ k)
          rw [hcast, mul_one_div_cancel hk_sub_pos.ne']
        exact (norm_sum_le _ _).trans_lt (by linarith only [hsum_lt, hconst_sum])

/-- Error term $e_k(n) = L_n^{(k)} - f_k(\alpha(k))(2\alpha(k) - 1)\alpha(k)^{n - 1}$ in the
dominant-root approximation to the $k$-generalized Lucas number $L_n^{(k)}$. -/
noncomputable def binetError (k : ℕ) (n : ℤ) : ℝ :=
  (genLucas k n : ℝ) -
    binetCoeff k (dominantRoot k) * (2 * dominantRoot k - 1) * dominantRoot k ^ (n - 1)

/-- Explicit formula for the dominant-root Binet approximation error $e_k(n)$. -/
theorem binetError_def (k : ℕ) (n : ℤ) :
    binetError k n =
      (genLucas k n : ℝ) -
        binetCoeff k (dominantRoot k) * (2 * dominantRoot k - 1) * dominantRoot k ^ (n - 1) :=
  rfl

/-- Decomposition $L_n^{(k)} = f_k(\alpha(k))(2\alpha(k) - 1)\alpha(k)^{n - 1} + e_k(n)$ of the
$k$-generalized Lucas number into its dominant-root main term and error term. -/
theorem genLucas_eq_binet_add_binetError (k : ℕ) (n : ℤ) :
    (genLucas k n : ℝ) =
      binetCoeff k (dominantRoot k) * (2 * dominantRoot k - 1) * dominantRoot k ^ (n - 1) +
        binetError k n := by
  rw [binetError_def]
  ring

/-- Uniform bound $|e_k(n)| < 3 / 2$ on the dominant-root Binet approximation error for all
$k \ge 2$ and $n \ge 2 - k$. -/
theorem abs_binetError_lt {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : (2 : ℤ) - k ≤ n) :
    |binetError k n| < 3 / 2 := by
  rw [binetError_def]
  exact abs_genLucas_sub_binet_lt hk hn

end Papers.arxiv_2311_13047
