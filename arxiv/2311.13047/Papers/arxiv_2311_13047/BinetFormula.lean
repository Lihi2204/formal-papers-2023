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

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic
import Papers.arxiv_2311_13047.Irreducibility

/-!
# Binet-Like Formula and Subunit Root Tail Bound for $L_n^{(k)}$

This module establishes the exact Binet-like formula `\eqref{eq2.6}` (left) for $k$-generalized
Lucas numbers and bounds the contribution of each complex root of $\Psi_k$ inside the open unit
disk, from Section 2.1 of Batte and Luca (`arXiv:2311.13047`).

## Main declarations

* `Papers.arxiv_2311_13047.genLucas_binet`: exact Binet-like identity
  $L_n^{(k)} = \sum_{i=1}^k (2\alpha_i - 1) f_k(\alpha_i) \alpha_i^{n-1}$ for all $k \ge 2$ and
  $n \ge 2 - k$.
* `Papers.arxiv_2311_13047.norm_sub_root_tail_lt`: subunit root tail estimate
  $\|(2z - 1) f_k(z) z^k\| < 1 / (k - 1)$ whenever $k \ge 2$, $\|z\| < 1$, and $z^k(2 - z) = 1$.

## Source correspondence

* Section 2.1, `\eqref{eq2.6}` (left): `genLucas_binet`, `norm_sub_root_tail_lt`.

## Formalization notes

None.
-/

@[expose] public section

open Polynomial Finset Complex

namespace Papers.arxiv_2311_13047

/-! ### Exact Binet-Like Formula `\eqref{eq2.6}` (Left) and Subunit Root Tail Bound -/

private lemma sum_root_pow_div_derivative {k : ℕ} (hk : 2 ≤ k) :
    let P : ℂ[X] := (charPoly k).map (Int.castRingHom ℂ)
    ∀ m : ℕ, m < k →
      ∑ r ∈ P.roots.toFinset, r ^ m / (derivative P).eval r =
        if m = k - 1 then 1 else 0 := by
  intro P m hm
  have hP_rat : (charPoly k).map (Int.castRingHom ℚ) = minpoly ℚ (dominantRoot k) :=
    (minpoly_rat_dominantRoot hk).symm
  have hsepQ : Separable ((charPoly k).map (Int.castRingHom ℚ)) := by
    rw [hP_rat]
    exact (minpoly.irreducible (isIntegral_dominantRoot hk).tower_top).separable
  have hP_eq : P = ((charPoly k).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    dsimp [P]
    rw [Polynomial.map_map]
    congr 1
  have hsepC : Separable P := by
    rw [hP_eq]
    exact hsepQ.map
  have hnodup : P.roots.Nodup := nodup_roots hsepC
  have hmonP : P.Monic := (monic_charPoly k).map _
  have hdegP : P.natDegree = k := by
    dsimp [P]
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_charPoly]
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplits.natDegree_eq_card_roots, hdegP]
  have hP_prod : P = ∏ r ∈ P.roots.toFinset, (X - C r) := by
    rw [Finset.prod_eq_multiset_prod]
    simpa [Multiset.dedup_eq_self.mpr hnodup] using hsplits.eq_prod_roots_of_monic hmonP
  let Q : ℂ → ℂ[X] := fun r ↦ ∏ r' ∈ P.roots.toFinset.erase r, (X - C r')
  have hPQ : ∀ r ∈ P.roots.toFinset, P = (X - C r) * Q r := fun r hr ↦ by
    conv_lhs => rw [hP_prod]
    exact (mul_prod_erase P.roots.toFinset (fun x ↦ X - C x) hr).symm
  have hderiv_eq : ∀ r ∈ P.roots.toFinset, (derivative P).eval r = (Q r).eval r := by
    intro r hr
    have hd := congrArg derivative (hPQ r hr)
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hd
    have hev := congrArg (eval r) hd
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hev
    exact hev
  have hQ_eval_ne : ∀ r ∈ P.roots.toFinset, ∀ r' ∈ P.roots.toFinset, r' ≠ r →
      (Q r).eval r' = 0 := by
    intro r _ r' hr' hne
    dsimp [Q]
    rw [eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨hne, hr'⟩) (by simp)
  have hQ_mon : ∀ r : ℂ, (Q r).Monic := fun r ↦ monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hQ_deg : ∀ r ∈ P.roots.toFinset, (Q r).natDegree = k - 1 := by
    intro r hr
    dsimp [Q]
    rw [natDegree_prod _ _ fun _ _ ↦ X_sub_C_ne_zero _]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    rw [card_erase_of_mem hr, hcard]
  let f : ℂ[X] := X ^ m
  let g : ℂ[X] := ∑ r ∈ P.roots.toFinset, C (r ^ m / (derivative P).eval r) * Q r
  have hf_deg : f.degree < (P.roots.toFinset.card : WithBot ℕ) := by
    rw [hcard, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hm
  have hg_deg : g.degree < (P.roots.toFinset.card : WithBot ℕ) := by
    rw [hcard]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun r hr ↦ ?_
    refine (degree_mul_le _ _).trans_lt ?_
    have hQdeg_nat : (Q r).natDegree < k := by
      rw [hQ_deg r hr]
      exact Nat.sub_lt (by omega) Nat.one_pos
    have hQdeg : (Q r).degree < (k : WithBot ℕ) :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hQdeg_nat)
    exact (add_le_add (degree_C_le : (C (r ^ m / (derivative P).eval r)).degree ≤ 0)
      (le_rfl : (Q r).degree ≤ (Q r).degree)).trans_lt (by rw [zero_add]; exact hQdeg)
  have hfg_eval : ∀ x ∈ P.roots.toFinset, f.eval x = g.eval x := by
    intro x hx
    dsimp [f, g]
    rw [eval_X_pow, ← coe_evalRingHom x, map_sum]
    simp only [coe_evalRingHom]
    rw [Finset.sum_eq_single x]
    · rw [eval_mul, eval_C, hderiv_eq x hx]
      have hQx_ne : (Q x).eval x ≠ 0 := by
        rw [← hderiv_eq x hx]
        exact derivative_charPoly_ne_zero_of_root hk
          (by simpa [P, eval_map] using (mem_roots hmonP.ne_zero).mp (Multiset.mem_toFinset.mp hx))
      exact (div_mul_cancel₀ _ hQx_ne).symm
    · intro r hr hrx
      rw [eval_mul, eval_C, hQ_eval_ne r hr x hx hrx.symm, mul_zero]
    · intro hnx
      exact absurd hx hnx
  have hfg : f = g := eq_of_degrees_lt_of_eval_finset_eq P.roots.toFinset hf_deg hg_deg hfg_eval
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (k - 1)) hfg
  have hf_coeff : f.coeff (k - 1) = if m = k - 1 then 1 else 0 := by
    simp only [f, coeff_X_pow]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  have hg_coeff : g.coeff (k - 1) = ∑ r ∈ P.roots.toFinset, r ^ m / (derivative P).eval r := by
    dsimp [g]
    rw [← lcoeff_apply, map_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [lcoeff_apply, coeff_C_mul, ← hQ_deg r hr, (hQ_mon r).coeff_natDegree, mul_one]
  rw [← hcoeff, hf_coeff] at hg_coeff
  exact hg_coeff.symm

/-- Binet-like formula for the $k$-generalized Lucas numbers: for all $k \ge 2$ and all
$n \ge 2 - k$,
$$L_n^{(k)} = \sum_{i=1}^k (2\alpha_i - 1) f_k(\alpha_i) \alpha_i^{n - 1},$$
where the sum ranges over the complex roots $\alpha_i$ of $\Psi_k$. -/
theorem genLucas_binet {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : (2 : ℤ) - k ≤ n) :
    (genLucas k n : ℂ) =
      ∑ r ∈ ((charPoly k).aroots ℂ).toFinset, (2 * r - 1) * binetCoeff k r * r ^ (n - 1) := by
  set P : ℂ[X] := (charPoly k).map (Int.castRingHom ℂ)
  have hroots_eq : ((charPoly k).aroots ℂ).toFinset = P.roots.toFinset := rfl
  rw [hroots_eq]
  have hroot_eval : ∀ r ∈ P.roots.toFinset, P.eval r = 0 := fun r hr ↦ by
    have hmon : P.Monic := (monic_charPoly k).map _
    exact (mem_roots hmon.ne_zero).mp (Multiset.mem_toFinset.mp hr)
  have hroot_ne0 : ∀ r ∈ P.roots.toFinset, r ≠ 0 := fun r hr h0 ↦ by
    have hev := hroot_eval r hr
    rw [h0] at hev
    have hP0 : P.eval 0 = (((charPoly k).eval 0 : ℤ) : ℂ) := by simp [P]
    rw [hP0, charPoly_eval_zero (by omega : 1 ≤ k)] at hev
    norm_num at hev
  have hroot_pow_eq : ∀ r ∈ P.roots.toFinset, r ^ k = ∑ j ∈ range k, r ^ j := fun r hr ↦ by
    have hev := hroot_eval r hr
    simp only [P, charPoly_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sum,
      map_X, eval_sub, eval_pow, eval_X, ← coe_evalRingHom r, map_sum, coe_evalRingHom] at hev
    exact sub_eq_zero.mp hev
  have hterm_eq : ∀ r ∈ P.roots.toFinset, ∀ m : ℤ,
      (2 * r - 1) * binetCoeff k r * r ^ m =
        (2 * r - 1) * r ^ (m + (k - 1 : ℕ)) / (derivative P).eval r := by
    intro r hr m
    rw [binetCoeff_eq_pow_div_derivative hk (hroot_eval r hr)]
    have hzpow : r ^ ((k - 1 : ℕ) : ℤ) * r ^ m = r ^ (m + (k - 1 : ℕ)) := by
      rw [← zpow_add₀ (hroot_ne0 r hr), add_comm]
    rw [zpow_natCast] at hzpow
    calc (2 * r - 1) * (r ^ (k - 1) / (derivative P).eval r) * r ^ m
        = (2 * r - 1) * (r ^ (k - 1) * r ^ m) / (derivative P).eval r := by ring
      _ = (2 * r - 1) * r ^ (m + (k - 1 : ℕ)) / (derivative P).eval r := by rw [hzpow]
  have hsum_step : ∀ m : ℤ,
      (∑ r ∈ P.roots.toFinset, (2 * r - 1) * binetCoeff k r * r ^ m) =
        ∑ j ∈ range k, ∑ r ∈ P.roots.toFinset,
          (2 * r - 1) * binetCoeff k r * r ^ (m - 1 - j) := by
    intro m
    rw [Finset.sum_comm]
    refine sum_congr rfl fun r hr ↦ ?_
    have hr0 := hroot_ne0 r hr
    have hpow : r ^ m = ∑ j ∈ range k, r ^ (m - 1 - j) := by
      have h1 : r ^ m = r ^ (m - k) * r ^ k := by
        rw [← zpow_natCast r k, ← zpow_add₀ hr0, sub_add_cancel]
      rw [h1, hroot_pow_eq r hr, mul_sum]
      rw [← sum_range_reflect (fun j ↦ r ^ (m - k) * r ^ j) k]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' := mem_range.mp hj
      rw [← zpow_natCast r (k - 1 - j), ← zpow_add₀ hr0]
      congr 1
      omega
    rw [hpow, mul_sum]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, n = (N : ℤ) + (2 - k) := ⟨(n - (2 - k)).toNat, by omega⟩
  rw [hN]
  clear hN hn
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    set m : ℤ := (N : ℤ) + (2 - k)
    rcases lt_trichotomy m 0 with hm_neg | hm0 | hm_pos
    · rw [genLucas_neg hm_neg, Int.cast_zero]
      obtain ⟨d, hd⟩ : ∃ d : ℕ, m - 1 + (k - 1 : ℕ) = d ∧ d ≤ k - 3 :=
        ⟨(m - 1 + (k - 1 : ℕ)).toNat, by omega, by omega⟩
      have hcongr : ∀ r ∈ P.roots.toFinset,
          (2 * r - 1) * binetCoeff k r * r ^ (m - 1) =
            2 * (r ^ (d + 1) / (derivative P).eval r) - r ^ d / (derivative P).eval r := by
        intro r hr
        rw [hterm_eq r hr (m - 1), hd.1, zpow_natCast]
        ring
      rw [sum_congr rfl hcongr, sum_sub_distrib, ← mul_sum]
      rw [sum_root_pow_div_derivative hk (d + 1) (by omega),
        sum_root_pow_div_derivative hk d (by omega)]
      rw [ite_eq_right (by omega : d + 1 ≠ k - 1), ite_eq_right (by omega : d ≠ k - 1)]
      norm_num
    · rw [hm0, genLucas_zero]
      have hcongr : ∀ r ∈ P.roots.toFinset,
          (2 * r - 1) * binetCoeff k r * r ^ ((0 : ℤ) - 1) =
            2 * (r ^ (k - 1) / (derivative P).eval r) - r ^ (k - 2) / (derivative P).eval r := by
        intro r hr
        rw [hterm_eq r hr ((0 : ℤ) - 1)]
        have hexp : (0 : ℤ) - 1 + ((k - 1 : ℕ) : ℤ) = ((k - 2 : ℕ) : ℤ) := by omega
        rw [hexp, zpow_natCast]
        have hpow : r ^ (k - 1) = r * r ^ (k - 2) := by
          rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
        rw [hpow]
        ring
      rw [sum_congr rfl hcongr, sum_sub_distrib, ← mul_sum]
      rw [sum_root_pow_div_derivative hk (k - 1) (by omega),
        sum_root_pow_div_derivative hk (k - 2) (by omega)]
      rw [ite_eq_left rfl, ite_eq_right (by omega : k - 2 ≠ k - 1)]
      norm_num
    · rcases eq_or_lt_of_le (by omega : 1 ≤ m) with hm1 | hm2
      · rw [← hm1, genLucas_one]
        have hcongr : ∀ r ∈ P.roots.toFinset,
            (2 * r - 1) * binetCoeff k r * r ^ ((1 : ℤ) - 1) =
              r ^ (k - 1) / (derivative P).eval r +
                2 * ∑ j ∈ range (k - 1), r ^ j / (derivative P).eval r := by
          intro r hr
          rw [hterm_eq r hr ((1 : ℤ) - 1)]
          have hexp : (1 : ℤ) - 1 + ((k - 1 : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) := by omega
          rw [hexp, zpow_natCast]
          have h2r : (2 * r - 1) * r ^ (k - 1) = 2 * r ^ k - r ^ (k - 1) := by
            calc (2 * r - 1) * r ^ (k - 1)
                = 2 * (r ^ (k - 1) * r) - r ^ (k - 1) := by ring
              _ = 2 * r ^ k - r ^ (k - 1) := by
                  rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
          rw [h2r, hroot_pow_eq r hr, ← Nat.sub_add_cancel (by omega : 1 ≤ k), sum_range_succ,
            Nat.sub_add_cancel (by omega : 1 ≤ k)]
          have hsub : 2 * ((∑ x ∈ range (k - 1), r ^ x) + r ^ (k - 1)) - r ^ (k - 1) =
              r ^ (k - 1) + 2 * ∑ x ∈ range (k - 1), r ^ x := by ring
          rw [hsub, add_div, mul_div_assoc, sum_div]
        rw [sum_congr rfl hcongr, sum_add_distrib, ← mul_sum, Finset.sum_comm]
        rw [sum_root_pow_div_derivative hk (k - 1) (by omega), ite_eq_left rfl]
        have htail : ∑ x ∈ range (k - 1), ∑ r ∈ P.roots.toFinset, r ^ x / (derivative P).eval r =
            0 := by
          refine sum_eq_zero fun x hx ↦ ?_
          rw [sum_root_pow_div_derivative hk x (by have := mem_range.mp hx; omega)]
          exact ite_eq_right (by have := mem_range.mp hx; omega)
        rw [htail]
        norm_num
      · rw [genLucas_recurrence k hm2]
        let f : ℕ ↪ ℤ :=
          ⟨fun j : ℕ ↦ (j : ℤ) + 1, fun a b h ↦ Int.ofNat.inj (add_right_cancel h)⟩
        have hf : ∀ j : ℕ, f j = (j : ℤ) + 1 := fun _ ↦ rfl
        have himg : Icc (1 : ℤ) k = (range k).map f := by
          ext x
          simp only [mem_Icc, mem_map, mem_range, hf]
          constructor
          · rintro ⟨hx1, hxk⟩
            obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x - 1)
            refine ⟨j, ?_, ?_⟩
            · exact_mod_cast (by omega : (j : ℤ) < k)
            · omega
          · rintro ⟨j, hj, rfl⟩
            change 1 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ k
            omega
        rw [himg, Int.cast_sum, sum_map]
        have hrec_lhs :
            (∑ r ∈ P.roots.toFinset, (2 * r - 1) * binetCoeff k r * r ^ (m - 1)) =
              ∑ j ∈ range k, ∑ r ∈ P.roots.toFinset,
                (2 * r - 1) * binetCoeff k r * r ^ (m - ((j : ℤ) + 1) - 1) := by
          rw [hsum_step (m - 1)]
          refine sum_congr rfl fun j _ ↦ ?_
          congr 1
          ext r
          ring_nf
        rw [hrec_lhs]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [hf]
        have hj' := mem_range.mp hj
        obtain ⟨M, hM⟩ : ∃ M : ℕ, M < N ∧ m - ((j : ℤ) + 1) = (M : ℤ) + (2 - k) :=
          ⟨N - (j + 1), by omega, by omega⟩
        rw [hM.2]
        exact ih M hM.1

/-- For $k \ge 2$ and any complex number $z$ with $\|z\| < 1$ satisfying $z^k (2 - z) = 1$,
$$\|(2z - 1) f_k(z) z^k\| < \frac{1}{k - 1}.$$ -/
theorem norm_sub_root_tail_lt {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz_lt1 : ‖z‖ < 1)
    (hzk : z ^ k * (2 - z) = 1) :
    ‖(2 * z - 1) * binetCoeff k z * z ^ k‖ < 1 / ((k : ℝ) - 1) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_mul] at hzk
    exact zero_ne_one hzk
  have hcoeff_eq : (2 * z - 1) * binetCoeff k z * z ^ k =
      ((2 * z - 1) * (z - 1)) / ((2 - z) * (2 + ((k : ℂ) + 1) * (z - 2))) := by
    rw [binetCoeff_def, eq_inv_of_mul_eq_one_left hzk]
    field_simp
  rw [hcoeff_eq, norm_div, norm_mul, norm_mul]
  set u : ℝ := ‖(2 : ℂ) - z‖
  have hu_pos : 0 < u := by
    have hmul : ‖z‖ ^ k * u = 1 := by
      rw [← norm_pow, ← norm_mul, hzk, norm_one]
    have hne : u ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
    exact lt_of_le_of_ne (norm_nonneg _) hne.symm
  have hre_lt1 : z.re < 1 := lt_of_le_of_lt (Complex.re_le_norm z) hz_lt1
  set t : ℝ := 1 - z.re
  have ht_pos : 0 < t := sub_pos.mpr hre_lt1
  have ht_lt2 : t < 2 := by
    have hneg : -1 < z.re := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm z) hz_lt1)).1
    linarith only [hneg]
  have h2z_re : ((2 : ℂ) - z).re = 2 - z.re := by simp
  have h2z_im : ((2 : ℂ) - z).im = -z.im := by simp
  have hz1_re : (z - 1).re = z.re - 1 := by simp
  have hz1_im : (z - 1).im = z.im := by simp
  have h2z1_re : (2 * z - 1).re = 2 * z.re - 1 := by simp
  have h2z1_im : (2 * z - 1).im = 2 * z.im := by simp
  have hu_sq : u ^ 2 = (1 + t) ^ 2 + z.im ^ 2 := by
    dsimp [u, t]
    rw [Complex.sq_norm, Complex.normSq_apply, h2z_re, h2z_im]
    ring
  have him_sq_lt : z.im ^ 2 < 1 - z.re ^ 2 := by
    have h1 : z.re ^ 2 + z.im ^ 2 < 1 := by
      have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      nlinarith only [hsq, hz_lt1, norm_nonneg z]
    linarith only [h1]
  have hu_ge : 1 + t ≤ u := by
    have h1 : (1 + t) ^ 2 ≤ u ^ 2 := by linarith only [hu_sq, sq_nonneg z.im]
    nlinarith only [h1, norm_nonneg ((2 : ℂ) - z)]
  have hz1_sq : ‖z - 1‖ ^ 2 = t ^ 2 + z.im ^ 2 := by
    dsimp [t]
    rw [Complex.sq_norm, Complex.normSq_apply, hz1_re, hz1_im]
    ring
  have h2z1_sq : ‖2 * z - 1‖ ^ 2 = (1 - 2 * t) ^ 2 + 4 * z.im ^ 2 := by
    dsimp [t]
    rw [Complex.sq_norm, Complex.normSq_apply, h2z1_re, h2z1_im]
    ring
  have hz1_lt : ‖z - 1‖ ^ 2 < 2 * u - 2 := by
    have him' : z.im ^ 2 < t * (2 - t) := by
      have h : 1 - z.re ^ 2 = t * (2 - t) := by dsimp [t]; ring
      linarith only [him_sq_lt, h]
    have h1 : ‖z - 1‖ ^ 2 < 2 * t := by nlinarith only [hz1_sq, him', ht_pos, ht_lt2]
    linarith only [h1, hu_ge]
  have h2z1_lt : ‖2 * z - 1‖ ^ 2 < 4 * u - 3 := by
    have him' : z.im ^ 2 < t * (2 - t) := by
      have h : 1 - z.re ^ 2 = t * (2 - t) := by dsimp [t]; ring
      linarith only [him_sq_lt, h]
    have h1 : ‖2 * z - 1‖ ^ 2 < 4 * t + 1 := by nlinarith only [h2z1_sq, him', ht_pos, ht_lt2]
    linarith only [h1, hu_ge]
  have hden_lb : (k : ℝ) * u - 2 ≤ ‖2 + ((k : ℂ) + 1) * (z - 2)‖ := by
    have hid : 2 + ((k : ℂ) + 1) * (z - 2) = 2 - ((k : ℂ) + 1) * (2 - z) := by ring
    rw [hid]
    have htri : ‖((k : ℂ) + 1) * (2 - z)‖ ≤
        ‖(2 : ℂ)‖ + ‖2 - ((k : ℂ) + 1) * (2 - z)‖ := by
      have h := norm_sub_le (2 : ℂ) (2 - ((k : ℂ) + 1) * (2 - z))
      have hdiff : (2 : ℂ) - (2 - ((k : ℂ) + 1) * (2 - z)) =
          ((k : ℂ) + 1) * (2 - z) := by ring
      rwa [hdiff] at h
    have hk1_norm : ‖((k : ℂ) + 1) * (2 - z)‖ = ((k : ℝ) + 1) * u := by
      rw [norm_mul, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    have h2_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hexp : ((k : ℝ) + 1) * u = (k : ℝ) * u + u := by ring
    rw [hk1_norm, h2_norm, hexp] at htri
    linarith only [htri, hu_ge, ht_pos]
  have hden_pos : 0 < (k : ℝ) * u - 2 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hk2, hu_ge, ht_pos]
  have hnum_sq_lt : (‖2 * z - 1‖ * ‖z - 1‖) ^ 2 < (4 * u - 3) * (2 * u - 2) := by
    rw [mul_pow]
    exact mul_lt_mul'' h2z1_lt hz1_lt (sq_nonneg _) (sq_nonneg _)
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hk2]
  have hpoly_pos : ((k : ℝ) - 1) ^ 2 * ((4 * u - 3) * (2 * u - 2)) ≤
      (u * ((k : ℝ) * u - 2)) ^ 2 := by
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have hne1 : z ≠ 1 := by
        rintro rfl
        simp at hz_lt1
      have hz2 : z ^ 2 = z + 1 := by
        have hfac : (z ^ 2 - z - 1) * (z - 1) = 0 := by
          calc (z ^ 2 - z - 1) * (z - 1) = 1 - z ^ 2 * (2 - z) := by ring
            _ = 0 := by rw [hzk, sub_self]
        exact sub_eq_zero.mp (by
          have h := (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hne1)
          linear_combination h)
      have him0 : z.im = 0 := by
        by_contra him_ne
        have him_eq : (z ^ 2).im = (z + 1).im := congrArg Complex.im hz2
        simp only [sq, mul_im, add_im, one_im, add_zero] at him_eq
        have hre_half : z.re = 1 / 2 := by
          have hmul : (2 * z.re) * z.im = 1 * z.im := by linear_combination him_eq
          linarith only [mul_right_cancel₀ him_ne hmul]
        have hre_eq : (z ^ 2).re = (z + 1).re := congrArg Complex.re hz2
        simp only [sq, mul_re, add_re, one_re] at hre_eq
        nlinarith only [hre_eq, hre_half, sq_nonneg z.im]
      have hre_lt : z.re < -1 / 2 := by
        have hre_eq : (z ^ 2).re = (z + 1).re := congrArg Complex.re hz2
        simp only [sq, mul_re, add_re, one_re, him0, mul_zero, sub_zero] at hre_eq
        have hre_sq : z.re ^ 2 < 1 := by
          have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            ring
          nlinarith only [hsq, hz_lt1, norm_nonneg z]
        have hre_neg : z.re < 0 := by nlinarith only [hre_eq, hre_sq]
        by_contra hge
        have hge' : -1 / 2 ≤ z.re := not_lt.mp hge
        nlinarith only [hre_eq, hre_neg, hge']
      have hu52 : (5 : ℝ) / 2 < u := by
        dsimp [t] at hu_ge
        linarith only [hu_ge, hre_lt]
      set w : ℝ := u - 5 / 2
      have hw : 0 ≤ w := sub_nonneg.mpr hu52.le
      have hu_eq : u = 5 / 2 + w := by ring
      have hdiff : (u * (((2 : ℕ) : ℝ) * u - 2)) ^ 2 -
          (((2 : ℕ) : ℝ) - 1) ^ 2 * ((4 * u - 3) * (2 * u - 2)) =
          (3 + 2 * w) * (47 / 4 + 47 / 2 * w + 13 * w ^ 2 + 2 * w ^ 3) := by
        simp only [Nat.cast_ofNat]
        rw [hu_eq]
        ring
      have hpos : 0 ≤ (3 + 2 * w) * (47 / 4 + 47 / 2 * w + 13 * w ^ 2 + 2 * w ^ 3) := by
        positivity
      rw [← hdiff] at hpos
      linarith only [hpos]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
      set y : ℝ := u - 1
      have hy : 0 ≤ y := by linarith only [hu_ge, ht_pos]
      have hu_eq : u = 1 + y := by ring
      have hdiff : (u * (((m + 3 : ℕ) : ℝ) * u - 2)) ^ 2 -
          (((m + 3 : ℕ) : ℝ) - 1) ^ 2 * ((4 * u - 3) * (2 * u - 2)) =
          ((m : ℝ) + 1 - 2 * y - ((m : ℝ) + 3) * y ^ 2) ^ 2 +
            y * (4 * (1 - y) ^ 2 + (2 * (m : ℝ) ^ 2 + 8 * (m : ℝ)) +
              (4 * (m : ℝ) ^ 2 + 16 * (m : ℝ) + 8) * y ^ 2) := by
        push_cast
        rw [hu_eq]
        ring
      have hpos : 0 ≤ ((m : ℝ) + 1 - 2 * y - ((m : ℝ) + 3) * y ^ 2) ^ 2 +
          y * (4 * (1 - y) ^ 2 + (2 * (m : ℝ) ^ 2 + 8 * (m : ℝ)) +
            (4 * (m : ℝ) ^ 2 + 16 * (m : ℝ) + 8) * y ^ 2) := by
        positivity
      linarith only [hdiff, hpos]
  have hmul_sq_lt : (((k : ℝ) - 1) * (‖2 * z - 1‖ * ‖z - 1‖)) ^ 2 <
      (u * ‖2 + ((k : ℂ) + 1) * (z - 2)‖) ^ 2 := by
    have h1 : (((k : ℝ) - 1) * (‖2 * z - 1‖ * ‖z - 1‖)) ^ 2 =
        ((k : ℝ) - 1) ^ 2 * (‖2 * z - 1‖ * ‖z - 1‖) ^ 2 := by ring
    have h2 : ((k : ℝ) - 1) ^ 2 * (‖2 * z - 1‖ * ‖z - 1‖) ^ 2 <
        ((k : ℝ) - 1) ^ 2 * ((4 * u - 3) * (2 * u - 2)) :=
      mul_lt_mul_of_pos_left hnum_sq_lt (sq_pos_of_pos hk_sub_pos)
    have h3 : (u * ((k : ℝ) * u - 2)) ^ 2 ≤ (u * ‖2 + ((k : ℂ) + 1) * (z - 2)‖) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hu_pos.le hden_pos.le)
        (mul_le_mul_of_nonneg_left hden_lb hu_pos.le) 2
    linarith only [h1, h2, h3, hpoly_pos]
  have hmul_lt : ((k : ℝ) - 1) * (‖2 * z - 1‖ * ‖z - 1‖) <
      u * ‖2 + ((k : ℂ) + 1) * (z - 2)‖ :=
    (abs_lt_of_sq_lt_sq' hmul_sq_lt (mul_nonneg hu_pos.le (norm_nonneg _))).2
  have hden_prod_pos : 0 < u * ‖2 + ((k : ℂ) + 1) * (z - 2)‖ :=
    mul_pos hu_pos (lt_of_lt_of_le hden_pos hden_lb)
  rw [div_lt_div_iff₀ hden_prod_pos hk_sub_pos, one_mul, mul_comm]
  exact hmul_lt

end Papers.arxiv_2311_13047
