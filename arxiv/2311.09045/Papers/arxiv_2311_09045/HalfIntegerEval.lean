module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiraku Kawanoue, "On a conjecture of
   Feigin, Wang and Yoshinaga", arXiv:2311.09045, https://arxiv.org/abs/2311.09045. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09045.HalfIntegerSum
public import Papers.arxiv_2311_09045.Recurrence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Evaluation of $\widetilde{f_i^m}(x, y)$ at Half-Integer Specializations (Proposition 2)

This module formalizes Proposition 2 (`\label{prop2}`, lines 563–653) of Kawanoue's note
`arXiv:2311.09045` together with its polynomial specialization for $k \le m$ and the half-integer
vanishing corollaries used in Proposition 3 (lines 766–768 and 818–819), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2311_09045.two_mul_fTilde_neg_half_sub_ratFunc`: Proposition 2 in $\mathbb{Q}(X)$,
  expressing $2\widetilde{f_i^m}(-1/2 - k, X)$ as $U_{i,m,k,0}(X)$ for all $i, m, k \in \mathbb{N}$.
* `Papers.arxiv_2311_09045.two_mul_fTilde_neg_half_sub`: Proposition 2 over any
  characteristic-zero field $F$ at values $y \in F$ avoiding half-integer poles
  ($y + n + 1/2 \ne 0$).
* `Papers.arxiv_2311_09045.two_mul_fTilde_neg_half_sub_poly`: polynomial specialization of
  Proposition 2 in $\mathbb{Q}[X]$ when $k \le m$ (where $2m - 2k \ge 0$, so no poles occur).
* `Papers.arxiv_2311_09045.fTilde_eval_neg_half_sub_eq_zero` and
  `Papers.arxiv_2311_09045.fTilde_eval_half_add_eq_zero`: vanishing of
  $\widetilde{f_i^m}(-1/2 - k, k - m + 1/2)$ and $\widetilde{f_i^m}(k + 1/2, m - k - 1/2)$ for
  $k < m$.

## Source correspondence

* `main.tex` (`arXiv:2311.09045`):
  - Lines 563–653: `two_mul_fTilde_neg_half_sub_ratFunc`, `two_mul_fTilde_neg_half_sub`,
    `two_mul_fTilde_neg_half_sub_poly`.
  - Lines 766–768: `fTilde_eval_neg_half_sub_eq_zero`.
  - Lines 815–819: `fTilde_eval_half_add_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09045

noncomputable section

open MvPolynomial
open scoped RatFunc

/-! ### Base case $m = 0$ of Proposition 2 -/

private lemma descPochZ_half_base {F : Type*} [Field F] [CharZero F] (i k : ℕ) :
    descPochZ ((i : F) - 1 / 2) (2 * (i : ℤ) + ((0 : ℕ) : ℤ) - k) *
      descPoch ((i + ((0 : ℕ) : F) + k) + 1 / 2) k =
    descPoch ((i + k : F) + 1 / 2) (2 * i + 1) / ((i : F) + 1 / 2) := by
  have ha : ∀ n : ℤ, ((i + k : F) + 1 / 2) + n ≠ 0 := by
    intro n
    convert halfInt_add_intCast_ne_zero (K := F) (i + k) n using 1
    push_cast; ring
  have h1 := descPochZ_add ha (k : ℤ) (2 * (i : ℤ) - k + 1)
  have hsum : (k : ℤ) + (2 * (i : ℤ) - k + 1) = ((2 * i + 1 : ℕ) : ℤ) := by omega
  have hdiff : ((i + k : F) + 1 / 2) - ((k : ℤ) : F) = (i : F) + 1 / 2 := by
    push_cast; ring
  rw [hsum, descPochZ_natCast, descPochZ_natCast, hdiff] at h1
  have ha2 : ∀ n : ℤ, ((i : F) + 1 / 2) + n ≠ 0 := by
    intro n
    simpa using halfInt_add_intCast_ne_zero (K := F) i n
  have h2 := descPochZ_succ_left ha2 (2 * (i : ℤ) - k)
  have hexp : 2 * (i : ℤ) - k + 1 = (2 * (i : ℤ) - k) + 1 := by ring
  have hsub1 : ((i : F) + 1 / 2) - 1 = (i : F) - 1 / 2 := by ring
  rw [hexp, h2, hsub1] at h1
  have hne : (i : F) + 1 / 2 ≠ 0 := by
    simpa using halfInt_add_intCast_ne_zero (K := F) i 0
  have heq : (2 * (i : ℤ) + ((0 : ℕ) : ℤ) - k) = 2 * (i : ℤ) - k := by omega
  have hzero : (i + ((0 : ℕ) : F) + k) = (i + k : F) := by push_cast; ring
  rw [heq, hzero]
  apply (eq_div_iff hne).mpr
  rw [h1]
  ring

private lemma descPoch_t_factor {F : Type*} [Field F] [CharZero F] (i k t : ℕ) (ht : t ≤ k) :
    descPoch ((i + 2 * ((0 : ℕ) : F) + t) + 1 / 2) t *
      descPoch ((i + ((0 : ℕ) : F) + k) + 1 / 2) (k - t) =
    descPoch ((i + ((0 : ℕ) : F) + k) + 1 / 2) k := by
  have hk : k = (k - t) + t := (Nat.sub_add_cancel ht).symm
  have hsplit := descPoch_add ((i + ((0 : ℕ) : F) + k) + 1 / 2) (k - t) t
  rw [← hk] at hsplit
  have hsub : ((k - t : ℕ) : F) = (k : F) - t := Nat.cast_sub ht
  have harg : ((i + ((0 : ℕ) : F) + k) + 1 / 2) - ((k - t : ℕ) : F) =
      (i + 2 * ((0 : ℕ) : F) + t) + 1 / 2 := by
    rw [hsub]; push_cast; ring
  rw [hsplit, harg, mul_comm]

private lemma descPoch_y_split {F : Type*} [Field F] [CharZero F] (k t : ℕ) (ht : t ≤ k) (y : F) :
    descPoch (y + ((0 : ℕ) : F) + k + 1 / 2) (k - t) *
      descPoch (y + t + 1 / 2) (2 * t + 2) *
      descPoch (y - ((0 : ℕ) : F) - t - 3 / 2) (k - t) =
    (y + k + 1 / 2) *
      descPoch (y + ((0 : ℕ) : F) - k - 1 / 2 + ((2 * k : ℕ) : F)) (2 * k) *
      (y - k - 1 / 2) := by
  have hsub : ((k - t : ℕ) : F) = (k : F) - t := Nat.cast_sub ht
  have hsum1 : 2 * k + 2 = ((k - t) + (2 * t + 2)) + (k - t) := by omega
  have h1 := descPoch_add (y + k + 1 / 2) ((k - t) + (2 * t + 2)) (k - t)
  have h2 := descPoch_add (y + k + 1 / 2) (k - t) (2 * t + 2)
  have ha1 : (y + k + 1 / 2) - ((k - t : ℕ) : F) = y + t + 1 / 2 := by
    rw [hsub]; ring
  have ha2 : (y + k + 1 / 2) - (((k - t) + (2 * t + 2) : ℕ) : F) =
      y - ((0 : ℕ) : F) - t - 3 / 2 := by
    rw [Nat.cast_add, hsub]; push_cast; ring
  have ha0 : y + ((0 : ℕ) : F) + k + 1 / 2 = y + k + 1 / 2 := by push_cast; ring
  have hlhs : descPoch (y + k + 1 / 2) (2 * k + 2) =
      descPoch (y + ((0 : ℕ) : F) + k + 1 / 2) (k - t) *
        descPoch (y + t + 1 / 2) (2 * t + 2) *
        descPoch (y - ((0 : ℕ) : F) - t - 3 / 2) (k - t) := by
    rw [hsum1, h1, h2, ha1, ha2, ha0]
  have hr1 := descPoch_succ_right (y + k + 1 / 2) (2 * k + 1)
  have hr2 := descPoch_succ_left (y + k + 1 / 2) (2 * k)
  have hb1 : y + k + 1 / 2 - 1 = y + ((0 : ℕ) : F) - k - 1 / 2 + ((2 * k : ℕ) : F) := by
    push_cast; ring
  have hb2 : y + k + 1 / 2 - ((2 * k + 1 : ℕ) : F) = y - k - 1 / 2 := by
    push_cast; ring
  rw [← hlhs, show 2 * k + 2 = (2 * k + 1) + 1 by omega, hr1, hr2, hb1, hb2]

private lemma partialU_zero_m_eq {F : Type*} [Field F] [CharZero F] (i k : ℕ) {y : F}
    (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) :
    partialU (i : ℤ) 0 k 0 y =
      -descPoch ((i + k : F) + 1 / 2) (2 * i + 1) / ((i : F) + 1 / 2) := by
  have hy_pos : y + (k : F) + 1 / 2 ≠ 0 := by
    simpa using hy k
  have hy_neg : y - (k : F) - 1 / 2 ≠ 0 := by
    convert hy (-(k : ℤ) - 1) using 1
    push_cast; field_simp; ring
  have hdp_ne : descPoch (y + ((0 : ℕ) : F) - k - 1 / 2 + ((2 * k : ℕ) : F)) (2 * k) ≠ 0 := by
    rw [descPoch_eq_prod_range, Finset.prod_ne_zero_iff]
    intro j _
    convert hy ((k : ℤ) - 1 - j) using 1
    push_cast; field_simp; ring
  have hterm : ∀ t ∈ Finset.Icc 0 k,
      termG (i : ℤ) 0 k t y =
        -(descPoch ((i + k : F) + 1 / 2) (2 * i + 1) / ((i : F) + 1 / 2)) *
          ((y + k + 1 / 2) * (y - k - 1 / 2)) *
          (descPoch ((k + t : ℕ) : F) (2 * t) /
            descPoch ((y + 1 / 2) + t) (2 * t + 2)) := by
    intro t ht
    have htk : t ≤ k := (Finset.mem_Icc.mp ht).2
    have hdp_t_ne : descPoch ((y + 1 / 2) + t) (2 * t + 2) ≠ 0 := by
      rw [descPoch_eq_prod_range, Finset.prod_ne_zero_iff]
      intro j _
      convert hy ((t : ℤ) - j) using 1
      push_cast; ring
    have hdz : descPochZ (y + ((0 : ℕ) : F) - k - 1 / 2) (2 * ((0 : ℕ) : ℤ) - 2 * k) =
        (descPoch (y + ((0 : ℕ) : F) - k - 1 / 2 + ((2 * k : ℕ) : F)) (2 * k))⁻¹ := by
      have hexp : (2 * ((0 : ℕ) : ℤ) - 2 * k) = -((2 * k : ℕ) : ℤ) := by omega
      rw [hexp, descPochZ_neg_natCast]
    have hbase := descPochZ_half_base (F := F) i k
    have htf := descPoch_t_factor (F := F) i k t htk
    have hys := descPoch_y_split (F := F) k t htk y
    have hy_arg : (y + 1 / 2) + (t : F) = y + t + 1 / 2 := by ring
    rw [termG_def, hdz, descPoch_zero]
    simp only [Int.cast_natCast]
    have hprod_y :
        (descPoch (y + ((0 : ℕ) : F) - k - 1 / 2 + ((2 * k : ℕ) : F)) (2 * k))⁻¹ *
          descPoch (y + ((0 : ℕ) : F) + k + 1 / 2) (k - t) *
          descPoch (y - ((0 : ℕ) : F) - t - 3 / 2) (k - t) =
        ((y + k + 1 / 2) * (y - k - 1 / 2)) / descPoch ((y + 1 / 2) + t) (2 * t + 2) := by
      rw [hy_arg] at hdp_t_ne ⊢
      apply (eq_div_iff hdp_t_ne).mpr
      calc
        (descPoch (y + ((0 : ℕ) : F) - k - 1 / 2 + ((2 * k : ℕ) : F)) (2 * k))⁻¹ *
            descPoch (y + ((0 : ℕ) : F) + k + 1 / 2) (k - t) *
            descPoch (y - ((0 : ℕ) : F) - t - 3 / 2) (k - t) *
            descPoch (y + t + 1 / 2) (2 * t + 2)
          = (descPoch (y + ((0 : ℕ) : F) - k - 1 / 2 + ((2 * k : ℕ) : F)) (2 * k))⁻¹ *
              (descPoch (y + ((0 : ℕ) : F) + k + 1 / 2) (k - t) *
                descPoch (y + t + 1 / 2) (2 * t + 2) *
                descPoch (y - ((0 : ℕ) : F) - t - 3 / 2) (k - t)) := by ring
        _ = (descPoch (y + ((0 : ℕ) : F) - k - 1 / 2 + ((2 * k : ℕ) : F)) (2 * k))⁻¹ *
              ((y + k + 1 / 2) *
                descPoch (y + ((0 : ℕ) : F) - k - 1 / 2 + ((2 * k : ℕ) : F)) (2 * k) *
                (y - k - 1 / 2)) := by rw [hys]
        _ = ((descPoch (y + ((0 : ℕ) : F) - k - 1 / 2 + ((2 * k : ℕ) : F)) (2 * k))⁻¹ *
              descPoch (y + ((0 : ℕ) : F) - k - 1 / 2 + ((2 * k : ℕ) : F)) (2 * k)) *
              ((y + k + 1 / 2) * (y - k - 1 / 2)) := by ring
        _ = (y + k + 1 / 2) * (y - k - 1 / 2) := by rw [inv_mul_cancel₀ hdp_ne, one_mul]
    calc
      -descPochZ ((i : F) - 1 / 2) (2 * (i : ℤ) + ((0 : ℕ) : ℤ) - k) *
          (descPoch (y + ((0 : ℕ) : F) - k - 1 / 2 + ((2 * k : ℕ) : F)) (2 * k))⁻¹ * 1 *
          descPoch ((k + t : ℕ) : F) (2 * t) *
          descPoch ((i + 2 * ((0 : ℕ) : F) + t) + 1 / 2) t *
          descPoch ((i + ((0 : ℕ) : F) + k) + 1 / 2) (k - t) *
          descPoch (y + ((0 : ℕ) : F) + k + 1 / 2) (k - t) *
          descPoch (y - ((0 : ℕ) : F) - t - 3 / 2) (k - t)
        = -(descPochZ ((i : F) - 1 / 2) (2 * (i : ℤ) + ((0 : ℕ) : ℤ) - k) *
            (descPoch ((i + 2 * ((0 : ℕ) : F) + t) + 1 / 2) t *
              descPoch ((i + ((0 : ℕ) : F) + k) + 1 / 2) (k - t))) *
            ((descPoch (y + ((0 : ℕ) : F) - k - 1 / 2 + ((2 * k : ℕ) : F)) (2 * k))⁻¹ *
              descPoch (y + ((0 : ℕ) : F) + k + 1 / 2) (k - t) *
              descPoch (y - ((0 : ℕ) : F) - t - 3 / 2) (k - t)) *
            descPoch ((k + t : ℕ) : F) (2 * t) := by ring
      _ = -(descPoch ((i + k : F) + 1 / 2) (2 * i + 1) / ((i : F) + 1 / 2)) *
            (((y + k + 1 / 2) * (y - k - 1 / 2)) / descPoch ((y + 1 / 2) + t) (2 * t + 2)) *
            descPoch ((k + t : ℕ) : F) (2 * t) := by
          rw [htf, hbase, hprod_y]
      _ = _ := by ring
  rw [partialU_def, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hlem2 := lem2_finset 0 k (z := y + 1 / 2) (fun n _ _ => by
    convert hy n using 1; ring)
  simp only [Nat.max_eq_right (Nat.zero_le k), Nat.add_zero, Nat.mul_zero, descPoch_zero,
    Nat.cast_zero] at hlem2
  rw [hlem2]
  have hz1 : (y + 1 / 2) + (k : F) = y + k + 1 / 2 := by ring
  have hz2 : (y + 1 / 2) - (k : F) - 1 = y - k - 1 / 2 := by ring
  have hy_prod_ne : (y + (k : F) + 1 / 2) * (y - (k : F) - 1 / 2) ≠ 0 :=
    mul_ne_zero hy_pos hy_neg
  rw [hz1, hz2, mul_one]
  calc
    -(descPoch ((i + k : F) + 1 / 2) (2 * i + 1) / ((i : F) + 1 / 2)) *
        ((y + k + 1 / 2) * (y - k - 1 / 2)) *
        (1 / ((y + k + 1 / 2) * (y - k - 1 / 2)))
      = -(descPoch ((i + k : F) + 1 / 2) (2 * i + 1) / ((i : F) + 1 / 2)) *
          (((y + k + 1 / 2) * (y - k - 1 / 2)) /
            ((y + k + 1 / 2) * (y - k - 1 / 2))) := by ring
    _ = -descPoch ((i + k : F) + 1 / 2) (2 * i + 1) / ((i : F) + 1 / 2) := by
        rw [div_self hy_prod_ne, mul_one, neg_div]

private lemma two_mul_fTilde_zero_m_eval {F : Type*} [Field F] [CharZero F]
    [Algebra ℚ F] (i k : ℕ) (y : F) :
    MvPolynomial.aeval ![(-1 / 2 - (k : F)), y] (2 * fTilde i 0) =
      -descPoch ((i + k : F) + 1 / 2) (2 * i + 1) / ((i : F) + 1 / 2) := by
  rw [two_mul_fTilde_eq_partialS_zero, partialS_def, Finset.Icc_self, Finset.sum_singleton,
    termF_def]
  simp only [Nat.choose_self, Nat.cast_one, pow_zero, Nat.factorial_zero, mul_one,
    Nat.cast_zero, zero_add, add_zero, Nat.sub_self, descPoch_one, descPoch_zero]
  have hexp : (2 * (0 : ℤ) + 2 * (i : ℤ) + 2 * (0 : ℤ) + 1).toNat = 2 * i + 1 := by omega
  rw [hexp]
  have hp_map :
      MvPolynomial.aeval ![(-1 / 2 - (k : F)), y]
          (descPoch (MvPolynomial.X 0 + MvPolynomial.C ((i : ℤ) : ℚ)) (2 * i + 1)) =
        descPoch ((-1 / 2 - (k : F)) + (i : F)) (2 * i + 1) := by
    change (MvPolynomial.aeval ![(-1 / 2 - (k : F)), y]).toRingHom
      (descPoch (MvPolynomial.X 0 + MvPolynomial.C ((i : ℤ) : ℚ)) (2 * i + 1)) = _
    rw [descPoch_map]
    simp
  rw [map_mul, hp_map]
  simp only [aeval_C, map_div₀, map_one, map_add, map_ofNat, Int.cast_natCast, map_natCast]
  have hx_neg : (-1 / 2 - (k : F)) + (i : F) = -((i + k : F) + 1 / 2 - (2 * i : ℕ)) := by
    push_cast; ring
  have hx_poch :
      descPoch ((-1 / 2 - (k : F)) + (i : F)) (2 * i + 1) =
        -descPoch ((i + k : F) + 1 / 2) (2 * i + 1) := by
    rw [hx_neg, descPoch_neg]
    have hodd : (-1 : F) ^ (2 * i + 1) = -1 := by
      rw [pow_add, pow_one, Even.neg_one_pow ⟨i, by ring⟩, one_mul]
    have harg : ((i + k : F) + 1 / 2 - (2 * i : ℕ)) + ((2 * i + 1 : ℕ) : F) - 1 =
        (i + k : F) + 1 / 2 := by
      push_cast; ring
    rw [hodd, harg, neg_one_mul]
  rw [hx_poch]
  ring

/-! ### Proposition 2: General $m \ge 0$ by induction on $m$ -/

/-- Evaluation of $2 \widetilde{f_i^m}(-1/2 - k, y)$ over any characteristic-zero
$\mathbb{Q}$-algebra field $F$ at any $y \in F$ avoiding half-integer poles
($y + n + 1/2 \ne 0$ for all $n \in \mathbb{Z}$):
$2 \widetilde{f_i^m}(-1/2 - k, y) = U_{i,m,k,0}(y)$. -/
theorem two_mul_fTilde_neg_half_sub {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]
    (m i k : ℕ) {y : F} (hy : ∀ n : ℤ, y + n + 1 / 2 ≠ 0) :
    MvPolynomial.aeval ![(-1 / 2 - (k : F)), y] (2 * fTilde i m) =
      partialU (i : ℤ) m k 0 y := by
  induction m generalizing i with
  | zero =>
    rw [two_mul_fTilde_zero_m_eval i k y, partialU_zero_m_eq i k hy]
  | succ m ih =>
    have hrec_poly := fTilde_recurrence (i := i + 1) (m := m) (Nat.le_add_left 1 i)
    simp only [Nat.add_sub_cancel] at hrec_poly
    have hrec_eval := congrArg (MvPolynomial.aeval ![(-1 / 2 - (k : F)), y] ∘ (2 * ·)) hrec_poly
    simp only [Function.comp_apply] at hrec_eval
    have hcoeff_ne : (2 * ((i + 1 : ℕ) : F) - 1) / (2 * (m : F) + 2) ≠ 0 := by
      refine div_ne_zero ?_ ?_
      · have hn : ((2 * i + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        convert hn using 1
        push_cast; ring
      · have hd : ((2 * m + 2 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        convert hd using 1
        push_cast; ring
    have hN := termN_zero_eq_zero ((i + 1 : ℕ) : ℤ) m k hy
    rw [termN_def] at hN
    have hi_sub : (((i + 1 : ℕ) : ℤ) - 1) = (i : ℤ) := by omega
    have hi_add : (((i + 1 : ℕ) : ℤ) + 1) = ((i + 2 : ℕ) : ℤ) := by omega
    rw [hi_sub, hi_add] at hN
    have hlhs :
        MvPolynomial.aeval ![(-1 / 2 - (k : F)), y]
            (2 * (MvPolynomial.C ((2 * ((i + 1 : ℕ) : ℚ) - 1) / (2 * m + 2)) *
              fTilde i (m + 1))) =
          ((2 * ((i + 1 : ℕ) : F) - 1) / (2 * (m : F) + 2)) *
            MvPolynomial.aeval ![(-1 / 2 - (k : F)), y] (2 * fTilde i (m + 1)) := by
      have hcomm :
          (2 : MvPolynomial (Fin 2) ℚ) *
              (MvPolynomial.C ((2 * ((i + 1 : ℕ) : ℚ) - 1) / (2 * m + 2)) * fTilde i (m + 1)) =
            MvPolynomial.C ((2 * ((i + 1 : ℕ) : ℚ) - 1) / (2 * m + 2)) *
              (2 * fTilde i (m + 1)) := by
        ring
      rw [hcomm, map_mul, aeval_C]
      congr 1
      simp [map_div₀, map_sub, map_add, map_mul]
    have hrhs :
        MvPolynomial.aeval ![(-1 / 2 - (k : F)), y]
            (2 * ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
                MvPolynomial.C ((((i + 1) + m + 1 : ℕ) : ℚ) ^ 2 + ((i + 1 : ℕ) : ℚ) ^ 2)) *
              fTilde (i + 1) m - 2 * fTilde (i + 2) m)) =
          (((k : F) + 1 / 2) ^ 2 + y ^ 2 -
              ((((i + 1 : ℕ) : ℤ) + m + 1 : F) ^ 2) - (((i + 1 : ℕ) : ℤ) : F) ^ 2) *
            partialU ((i + 1 : ℕ) : ℤ) m k 0 y -
          2 * partialU ((i + 2 : ℕ) : ℤ) m k 0 y := by
      have hdist :
          (2 : MvPolynomial (Fin 2) ℚ) *
              ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
                  MvPolynomial.C ((((i + 1) + m + 1 : ℕ) : ℚ) ^ 2 + ((i + 1 : ℕ) : ℚ) ^ 2)) *
                fTilde (i + 1) m - 2 * fTilde (i + 2) m) =
            (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
                MvPolynomial.C ((((i + 1) + m + 1 : ℕ) : ℚ) ^ 2 + ((i + 1 : ℕ) : ℚ) ^ 2)) *
              (2 * fTilde (i + 1) m) - 2 * (2 * fTilde (i + 2) m) := by
        ring
      have h1 := ih (i + 1)
      have h2 := ih (i + 2)
      rw [hdist, map_sub,
        map_mul (MvPolynomial.aeval ![(-1 / 2 - (k : F)), y]) _ (2 * fTilde (i + 1) m),
        map_mul (MvPolynomial.aeval ![(-1 / 2 - (k : F)), y]) 2 (2 * fTilde (i + 2) m),
        map_ofNat, h1, h2]
      simp only [map_sub, map_add, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_natCast, Int.cast_natCast]
      push_cast
      ring
    rw [hlhs, hrhs] at hrec_eval
    simp only [Int.cast_natCast] at hN hrhs hrec_eval
    apply mul_left_cancel₀ hcoeff_ne
    linear_combination hrec_eval + hN

/-- Rational-function identity in $\mathbb{Q}(X)$ (with $X$ representing the indeterminate $y$):
$2 \widetilde{f_i^m}(-1/2 - k, X) = U_{i,m,k,0}(X)$ for all $i, m, k \in \mathbb{N}$. -/
theorem two_mul_fTilde_neg_half_sub_ratFunc (i m k : ℕ) :
    MvPolynomial.aeval ![(-1 / 2 - (k : RatFunc ℚ)), RatFunc.X] (2 * fTilde i m) =
      partialU (i : ℤ) m k 0 (RatFunc.X : RatFunc ℚ) := by
  refine two_mul_fTilde_neg_half_sub m i k fun n => ?_
  have h := ratFunc_X_add_halfInt_add_intCast_ne_zero (K := ℚ) 0 n
  have hc : RatFunc.C (((0 : ℤ) : ℚ) + 1 / 2) = (1 / 2 : RatFunc ℚ) := by simp
  rw [hc] at h
  convert h using 1
  ring

/-! ### Polynomial specialization for $k \le m$ and vanishing corollaries for $k < m$ -/

/-- When $k \le m$, all descending Pochhammer exponents in $U_{i,m,k,0}(X)$ are non-negative,
giving an exact identity in the polynomial ring $\mathbb{Q}[X]$ without denominator restrictions
on $y$. -/
theorem two_mul_fTilde_neg_half_sub_poly (i m k : ℕ) (hkm : k ≤ m) :
    MvPolynomial.aeval ![Polynomial.C (-1 / 2 - (k : ℚ)), Polynomial.X] (2 * fTilde i m) =
      Polynomial.C (-descPochZ ((i : ℚ) - 1 / 2) (2 * (i : ℤ) + m - k)) *
        descPoch (Polynomial.X + Polynomial.C ((m : ℚ) - k - 1 / 2)) (2 * m - 2 * k) *
        ∑ t ∈ Finset.Icc 0 k,
          Polynomial.C (descPoch ((m + t : ℕ) : ℚ) m * descPoch ((k + t : ℕ) : ℚ) (2 * t) *
            descPoch ((i + 2 * m + t : ℚ) + 1 / 2) t *
            descPoch ((i + m + k : ℚ) + 1 / 2) (k - t)) *
          descPoch (Polynomial.X + Polynomial.C ((m : ℚ) + k + 1 / 2)) (k - t) *
          descPoch (Polynomial.X - Polynomial.C ((m : ℚ) + t + 3 / 2)) (k - t) := by
  apply RatFunc.algebraMap_injective ℚ
  let φ : Polynomial ℚ →ₐ[ℚ] RatFunc ℚ := IsScalarTower.toAlgHom ℚ (Polynomial ℚ) (RatFunc ℚ)
  have hmap_lhs :
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
          (MvPolynomial.aeval ![Polynomial.C (-1 / 2 - (k : ℚ)), Polynomial.X]
            (2 * fTilde i m)) =
        MvPolynomial.aeval ![(-1 / 2 - (k : RatFunc ℚ)), RatFunc.X] (2 * fTilde i m) := by
    change (φ.comp (MvPolynomial.aeval ![Polynomial.C (-1 / 2 - (k : ℚ)), Polynomial.X]))
      (2 * fTilde i m) = _
    rw [MvPolynomial.comp_aeval]
    congr 1
    ext j
    fin_cases j
    · simp [φ, RatFunc.algebraMap_C]
    · simp [φ, RatFunc.algebraMap_X]
  rw [hmap_lhs, two_mul_fTilde_neg_half_sub_ratFunc, partialU_def]
  simp only [map_mul, map_sum, RatFunc.algebraMap_C, descPoch_map, map_add, map_sub,
    RatFunc.algebraMap_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [termG_def]
  have hdz_i : RatFunc.C (-descPochZ ((i : ℚ) - 1 / 2) (2 * (i : ℤ) + m - k)) =
      -descPochZ ((i : RatFunc ℚ) - 1 / 2) (2 * (i : ℤ) + m - k) := by
    rw [map_neg, descPochZ_map]
    simp
  have hdz_y :
      descPoch ((RatFunc.X : RatFunc ℚ) +
          (RatFunc.C (m : ℚ) - RatFunc.C (k : ℚ) - RatFunc.C (1 / 2 : ℚ))) (2 * m - 2 * k) =
        descPochZ ((RatFunc.X : RatFunc ℚ) + m - k - 1 / 2) (2 * (m : ℤ) - 2 * k) := by
    have hexp : (2 * (m : ℤ) - 2 * k) = ((2 * m - 2 * k : ℕ) : ℤ) := by omega
    rw [hexp, descPochZ_natCast]
    congr 1
    simp only [map_natCast, one_div, map_inv₀, map_ofNat]
    ring
  rw [hdz_i, hdz_y]
  simp only [Int.cast_natCast, map_natCast, one_div, map_inv₀, map_div₀, map_ofNat]
  have hy1 : (RatFunc.X : RatFunc ℚ) + ((m : RatFunc ℚ) + (k : RatFunc ℚ) + 2⁻¹) =
      (RatFunc.X : RatFunc ℚ) + m + k + 2⁻¹ := by
    ring
  have hy2 : (RatFunc.X : RatFunc ℚ) - ((m : RatFunc ℚ) + (t : RatFunc ℚ) + 3 / 2) =
      (RatFunc.X : RatFunc ℚ) - m - t - 3 / 2 := by
    ring
  rw [hy1, hy2]
  ring

/-- Vanishing at negative half-integers along $x + y + m = 0$:
for $0 \le k < m$, $\widetilde{f_i^m}(-1/2 - k, k - m + 1/2) = 0$. -/
theorem fTilde_eval_neg_half_sub_eq_zero (i m k : ℕ) (hkm : k < m) :
    MvPolynomial.eval ![(-1 / 2 - (k : ℚ)), (k : ℚ) - m + 1 / 2] (fTilde i m) = 0 := by
  have hpoly := congrArg (Polynomial.eval ((k : ℚ) - m + 1 / 2))
    (two_mul_fTilde_neg_half_sub_poly i m k hkm.le)
  have hlhs :
      Polynomial.eval ((k : ℚ) - m + 1 / 2)
          (MvPolynomial.aeval ![Polynomial.C (-1 / 2 - (k : ℚ)), Polynomial.X] (2 * fTilde i m)) =
        2 * MvPolynomial.eval ![(-1 / 2 - (k : ℚ)), (k : ℚ) - m + 1 / 2] (fTilde i m) := by
    let ev : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval ((k : ℚ) - m + 1 / 2)
    change (ev.comp (MvPolynomial.aeval ![Polynomial.C (-1 / 2 - (k : ℚ)), Polynomial.X]))
      (2 * fTilde i m) = _
    rw [MvPolynomial.comp_aeval, map_mul, map_ofNat]
    congr 1
    have heq : (fun j : Fin 2 => ev (![Polynomial.C (-1 / 2 - (k : ℚ)), Polynomial.X] j)) =
        ![(-1 / 2 - (k : ℚ)), (k : ℚ) - m + 1 / 2] := by
      ext j
      fin_cases j <;> simp [ev]
    rw [heq, MvPolynomial.aeval_eq_eval]
  have hzero_poch :
      Polynomial.eval ((k : ℚ) - m + 1 / 2)
          (descPoch (Polynomial.X + Polynomial.C ((m : ℚ) - k - 1 / 2)) (2 * m - 2 * k)) = 0 := by
    change Polynomial.evalRingHom ((k : ℚ) - m + 1 / 2)
      (descPoch (Polynomial.X + Polynomial.C ((m : ℚ) - k - 1 / 2)) (2 * m - 2 * k)) = 0
    rw [descPoch_map]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    have harg : ((k : ℚ) - m + 1 / 2) + ((m : ℚ) - k - 1 / 2) = ((0 : ℕ) : ℚ) := by
      push_cast; ring
    rw [harg]
    exact descPoch_eq_zero_of_nat_lt (by omega : 0 < 2 * m - 2 * k)
  rw [hlhs, Polynomial.eval_mul, Polynomial.eval_mul, hzero_poch, mul_zero, zero_mul] at hpoly
  linarith

/-- Vanishing at positive half-integers along $x + y - m = 0$:
for $0 \le k < m$, $\widetilde{f_i^m}(k + 1/2, m - k - 1/2) = 0$. -/
theorem fTilde_eval_half_add_eq_zero (i m k : ℕ) (hkm : k < m) :
    MvPolynomial.eval ![(k : ℚ) + 1 / 2, (m : ℚ) - k - 1 / 2] (fTilde i m) = 0 := by
  have hodd := congrArg (MvPolynomial.eval ![(-1 / 2 - (k : ℚ)), (m : ℚ) - k - 1 / 2])
    (fTilde_neg_X i m)
  have heven := congrArg (MvPolynomial.eval ![(-1 / 2 - (k : ℚ)), (k : ℚ) - m + 1 / 2])
    (fTilde_neg_Y i m)
  let ev1 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ :=
    MvPolynomial.aeval ![(-1 / 2 - (k : ℚ)), (m : ℚ) - k - 1 / 2]
  let ev2 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ :=
    MvPolynomial.aeval ![(-1 / 2 - (k : ℚ)), (k : ℚ) - m + 1 / 2]
  have hlhs_odd :
      MvPolynomial.eval ![(-1 / 2 - (k : ℚ)), (m : ℚ) - k - 1 / 2]
          (MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1] (fTilde i m)) =
        MvPolynomial.eval ![(k : ℚ) + 1 / 2, (m : ℚ) - k - 1 / 2] (fTilde i m) := by
    change (ev1.comp (MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1]))
      (fTilde i m) = _
    rw [MvPolynomial.comp_aeval]
    have heq : (fun j : Fin 2 => ev1 (![-MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1] j)) =
        ![(k : ℚ) + 1 / 2, (m : ℚ) - k - 1 / 2] := by
      ext j
      fin_cases j
      · simp [ev1]; ring
      · simp [ev1]
    rw [heq, MvPolynomial.aeval_eq_eval]
  have hlhs_even :
      MvPolynomial.eval ![(-1 / 2 - (k : ℚ)), (k : ℚ) - m + 1 / 2]
          (MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1] (fTilde i m)) =
        MvPolynomial.eval ![(-1 / 2 - (k : ℚ)), (m : ℚ) - k - 1 / 2] (fTilde i m) := by
    change (ev2.comp (MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1]))
      (fTilde i m) = _
    rw [MvPolynomial.comp_aeval]
    have heq : (fun j : Fin 2 => ev2 (![MvPolynomial.X (0 : Fin 2), -MvPolynomial.X 1] j)) =
        ![(-1 / 2 - (k : ℚ)), (m : ℚ) - k - 1 / 2] := by
      ext j
      fin_cases j
      · simp [ev2]
      · simp [ev2]; ring
    rw [heq, MvPolynomial.aeval_eq_eval]
  rw [hlhs_odd, map_neg] at hodd
  rw [hlhs_even] at heven
  rw [hodd, heven, fTilde_eval_neg_half_sub_eq_zero i m k hkm, neg_zero]

end

end Papers.arxiv_2311_09045
