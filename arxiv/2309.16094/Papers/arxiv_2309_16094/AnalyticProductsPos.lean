module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16094.PosHalfSeries

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive-Hyperquadrant 3D and nD Analytic VPV Product Identities

This module re-exports `AnalyticProductsPosCore` and `PosHalfSeries` and formalizes the Section 4
(`3D` square pyramid), Section 5 (`nD` hyperpyramid and square hyperpyramid), and Section 1
(`\eqref{21.17i}`–`\eqref{21.19i}`) analytic VPV product identities and lower-Hessenberg
determinant Taylor-series expansions from Geoffrey B. Campbell's *"Visible Point Vector Partition
Identities for Hyperpyramid Lattices"* (`arXiv:2309.16094`), in Lean with standard Lean axioms.

## Main declarations & source notes

* **Section 4 (`3D` square pyramid)**:
  `hasProd_posLe3D_eq_exp`, `tprod_posLe3D_eq_exp`, `hasProd_posLe3D_inv_pow_inv`,
  `tprod_posLe3D_inv_pow_inv`, `tprod_posLe3D_one_sub_pow_inv`.
* **Section 5 & Section 1 (`nD` hyperpyramid & square hyperpyramid identities)**:
  `hasProd_posStrictPyramid_eq_exp`, `tprod_posStrictPyramid_eq_exp`,
  `tprod_posStrict2D_eq_exp`–`tprod_posStrict4D_eq_exp`, `hyperpyramidKernel`,
  `hasProd_posNonnegStrictPyramid_eq_exp`, `tprod_posNonnegStrictPyramid_eq_prod_cpow`,
  `tprod_posNonnegStrictPyramid_eq_tsum_campbellExp`, `tprod_posNonnegStrict2D_eq_cpow`,
  `tprod_posNonnegStrict2D_eq_tsum_campbellExp`, `tprod_posNonnegStrict2D_eq_poly_add_tsum`,
  `campbell2D_taylorCoeff_recurrence`, `tprod_posNonnegStrict3D_eq_cpow`,
  `tprod_posNonnegStrict3D_eq_tsum_campbellExp`, `tprod_posNonnegStrict4D_eq_split_cpow`,
  `tprod_posNonnegStrict4D_eq_cpow_of_norm_le`, `tprod_posNonnegStrict4D_eq_cpow_real`,
  `tprod_posNonnegStrict4D_eq_tsum_campbellExp`, `tprod_posNonnegStrict5D_eq_split_cpow`,
  `tprod_posNonnegStrict5D_eq_cpow_of_norm_le`, `tprod_posNonnegStrict5D_eq_cpow_real`,
  `tprod_posNonnegStrict5D_eq_tsum_campbellExp`.
* **Source discrepancy notes**: `\eqref{21.13}` pairs `a_i < a_n` (`PosStrictPyramid`,
  `1 ≤ j < k`) with inclusive `1 ≤ j ≤ k` (`PosLePyramid`); `\eqref{21.15}`–`\eqref{21.16a}`
  require positive coordinates for nonzero weights and `‖x‖ < 1` (`‖w‖, ‖x‖ < 1`) in `3D`/`4D`;
  and in `4D`/`5D` (`\eqref{21.19i}`, `\eqref{21.19}`, `\eqref{21.20}`), signed principal arguments
  can cross `±π` outside `(-1, 1)^d` or `‖z‖ ≤ 1/4` (witnessed in `ErrataAnalytic.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2309_16094

open Finset Filter
open scoped BigOperators Nat Topology

/-! ### 3. Section 4: 3D Square Pyramid VPV Identities (`1 ≤ l, m ≤ n`) -/

section Section4_3D

/-- Exponential VPV product (`HasProd` form) over the `3D` first-hyperquadrant pyramid
`1 ≤ l, m ≤ n`, `gcd(l, m, n) = 1` for `‖x‖, ‖y‖, ‖z‖ < 1` and `a + b + c = 1`. -/
theorem hasProd_posLe3D_eq_exp {x y z a b c : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1)
    (habc : a + b + c = 1) :
    HasProd (fun p : {p : ℕ × ℕ × ℕ //
        1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1} ↦
        ((1 - x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2)⁻¹) ^
          ((p.1.1 : ℂ) ^ a * (p.1.2.1 : ℂ) ^ b * (p.1.2.2 : ℂ) ^ c)⁻¹)
      (Complex.exp (∑' n : ℕ+,
        (∑ l ∈ Finset.Icc 1 (n : ℕ), x ^ l / (l : ℂ) ^ a) *
          (∑ m ∈ Finset.Icc 1 (n : ℕ), y ^ m / (m : ℂ) ^ b) *
          z ^ (n : ℕ) / (n : ℂ) ^ c)) := by
  have hρ : (∏ i : Fin 2, max (1 : ℝ) ‖(![x, y, z] : Fin 3 → ℂ) i.castSucc‖) * ‖z‖ < 1 := by
    simpa [Fin.prod_univ_two, max_eq_left hx.le, max_eq_left hy.le] using hz
  have hprod := hasProd_posLePyramid_eq_exp (n := 2) (x := ![x, y, z]) (b := ![a, b, c]) hρ
    (by simpa [Fin.sum_univ_three, add_assoc] using habc)
  have heq_sum :
      (∑' k : ℕ+,
        (∏ i : Fin 2, ∑ j ∈ Finset.Icc 1 (k : ℕ),
          (![x, y, z] : Fin 3 → ℂ) i.castSucc ^ j / (j : ℂ) ^ (![a, b, c] : Fin 3 → ℂ) i.castSucc) *
          (![x, y, z] : Fin 3 → ℂ) (Fin.last 2) ^ (k : ℕ) /
            (k : ℂ) ^ (![a, b, c] : Fin 3 → ℂ) (Fin.last 2)) =
      ∑' n : ℕ+,
        (∑ l ∈ Finset.Icc 1 (n : ℕ), x ^ l / (l : ℂ) ^ a) *
          (∑ m ∈ Finset.Icc 1 (n : ℕ), y ^ m / (m : ℂ) ^ b) *
          z ^ (n : ℕ) / (n : ℂ) ^ c :=
    tsum_congr fun k ↦ by simp [Fin.prod_univ_two]
  rw [heq_sum, ← posLe3DVPVEquiv.symm.hasProd_iff] at hprod
  refine hprod.congr_fun fun p ↦ ?_
  have h0 : (posLe3DVPVEquiv.symm p).1 0 = p.1.1 := rfl
  have h1 : (posLe3DVPVEquiv.symm p).1 1 = p.1.2.1 := rfl
  have h2 : (posLe3DVPVEquiv.symm p).1 2 = p.1.2.2 := rfl
  dsimp only [Function.comp_apply]
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, h2, mul_assoc]
  rfl

/-- Exponential VPV product (`tprod` form) over the `3D` first-hyperquadrant pyramid
`1 ≤ l, m ≤ n`, `gcd(l, m, n) = 1` for `‖x‖, ‖y‖, ‖z‖ < 1` and `a + b + c = 1`. -/
theorem tprod_posLe3D_eq_exp {x y z a b c : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1)
    (habc : a + b + c = 1) :
    (∏' p : {p : ℕ × ℕ × ℕ //
        1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1},
        ((1 - x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2)⁻¹) ^
          ((p.1.1 : ℂ) ^ a * (p.1.2.1 : ℂ) ^ b * (p.1.2.2 : ℂ) ^ c)⁻¹) =
      Complex.exp (∑' n : ℕ+,
        (∑ l ∈ Finset.Icc 1 (n : ℕ), x ^ l / (l : ℂ) ^ a) *
          (∑ m ∈ Finset.Icc 1 (n : ℕ), y ^ m / (m : ℂ) ^ b) *
          z ^ (n : ℕ) / (n : ℂ) ^ c) :=
  (hasProd_posLe3D_eq_exp hx hy hz habc).tprod_eq

private lemma quad_positive_3D {x w : ℂ} (hx : ‖x‖ < 1) (hw : ‖w‖ < 1) {r : ℝ} (hr : 0 ≤ r) :
    0 < ‖(1 - x * w) + (r : ℂ) * (1 - w)‖ ^ 2 -
      ‖w‖ ^ 2 * ‖(1 - x * w) + (r : ℂ) * x * (1 - w)‖ ^ 2 := by
  let A : ℝ := ‖1 - w‖ ^ 2 * (1 - ‖x * w‖ ^ 2)
  let C : ℝ := ‖1 - x * w‖ ^ 2 * (1 - ‖w‖ ^ 2)
  let B : ℝ := ((1 - x * w) * starRingEnd ℂ (1 - w) *
    (1 - ((Complex.normSq w : ℝ) : ℂ) * starRingEnd ℂ x)).re
  have h1w : 0 < ‖1 - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_norm_lt_one hw))
  have hxw : ‖x * w‖ < 1 := norm_mul_lt_one hx hw
  have h1xw : 0 < ‖1 - x * w‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_norm_lt_one hxw))
  have hA : 0 < A := mul_pos h1w (sub_pos.mpr (by nlinarith [norm_nonneg (x * w)]))
  have hC : 0 < C := mul_pos h1xw (sub_pos.mpr (by nlinarith [norm_nonneg w]))
  have hB : 0 ≤ B := by
    have hnw2 : ‖w‖ ^ 2 = Complex.normSq w := (Complex.normSq_eq_norm_sq w).symm
    have hnw4 : ‖w‖ ^ 4 = (Complex.normSq w) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hnw2]
    have hnx2 : ‖x‖ ^ 2 = Complex.normSq x := (Complex.normSq_eq_norm_sq x).symm
    have hpoly : B = (1 - ‖x‖ ^ 2 * ‖w‖ ^ 4) - (1 - ‖x‖ ^ 2 * ‖w‖ ^ 2) * w.re -
        (1 - ‖w‖ ^ 2) * (x * w).re := by
      rw [hnx2, hnw4, hnw2]
      simp only [B, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.normSq_apply]
      ring
    have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hw_sq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    have hx1 : 0 ≤ 1 - ‖x‖ ^ 2 * ‖w‖ ^ 2 :=
      sub_nonneg.mpr <| (mul_le_mul hx_sq hw_sq (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hw1 : 0 ≤ 1 - ‖w‖ ^ 2 := sub_nonneg.mpr hw_sq
    have hre_w : w.re ≤ ‖w‖ := Complex.re_le_norm w
    have hre_xw : (x * w).re ≤ ‖x‖ * ‖w‖ := by
      simpa only [norm_mul] using Complex.re_le_norm (x * w)
    have hm1 : (1 - ‖x‖ ^ 2 * ‖w‖ ^ 2) * w.re ≤ (1 - ‖x‖ ^ 2 * ‖w‖ ^ 2) * ‖w‖ :=
      mul_le_mul_of_nonneg_left hre_w hx1
    have hm2 : (1 - ‖w‖ ^ 2) * (x * w).re ≤ (1 - ‖w‖ ^ 2) * (‖x‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left hre_xw hw1
    have hbound : (1 - ‖x‖ ^ 2 * ‖w‖ ^ 4) - (1 - ‖x‖ ^ 2 * ‖w‖ ^ 2) * ‖w‖ -
        (1 - ‖w‖ ^ 2) * (‖x‖ * ‖w‖) ≤ B := by
      rw [hpoly]; linarith
    have hfact : (1 - ‖x‖ ^ 2 * ‖w‖ ^ 4) - (1 - ‖x‖ ^ 2 * ‖w‖ ^ 2) * ‖w‖ -
        (1 - ‖w‖ ^ 2) * (‖x‖ * ‖w‖) =
        (1 - ‖w‖) * ((1 - ‖w‖) ^ 2 * (1 + ‖w‖) +
          (1 - ‖x‖) * ‖w‖ * (1 + ‖w‖ - (1 + ‖x‖) * ‖w‖ ^ 2)) := by
      ring
    have hpos_inner : 0 ≤ (1 - ‖w‖) ^ 2 * (1 + ‖w‖) +
        (1 - ‖x‖) * ‖w‖ * (1 + ‖w‖ - (1 + ‖x‖) * ‖w‖ ^ 2) := by
      have hquad : 0 ≤ 1 + ‖w‖ - (1 + ‖x‖) * ‖w‖ ^ 2 := by
        have h2 : (1 + ‖x‖) * ‖w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have h3 : 2 * ‖w‖ ^ 2 ≤ 1 + ‖w‖ := by nlinarith [norm_nonneg w]
        linarith
      exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith [norm_nonneg w]))
        (mul_nonneg (mul_nonneg (by linarith) (norm_nonneg w)) hquad)
    have hprod_nonneg : 0 ≤ (1 - ‖w‖) * ((1 - ‖w‖) ^ 2 * (1 + ‖w‖) +
        (1 - ‖x‖) * ‖w‖ * (1 + ‖w‖ - (1 + ‖x‖) * ‖w‖ ^ 2)) :=
      mul_nonneg (sub_nonneg.mpr hw.le) hpos_inner
    linarith
  have hid : ‖(1 - x * w) + (r : ℂ) * (1 - w)‖ ^ 2 -
      ‖w‖ ^ 2 * ‖(1 - x * w) + (r : ℂ) * x * (1 - w)‖ ^ 2 =
      A * r ^ 2 + 2 * B * r + C := by
    simp only [A, B, C, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hid]
  nlinarith [sq_nonneg r]

private lemma log_3D_quotient_eq {x y z : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    let q := ((1 - x * z) * (1 - y * z)) / ((1 - z) * (1 - x * y * z))
    |(Complex.log q).im| < Real.pi ∧
      Complex.log q = Complex.log (1 - x * z) + Complex.log (1 - y * z) -
        Complex.log (1 - z) - Complex.log (1 - x * y * z) := by
  let g : ℝ → ℂ := fun t ↦
    Complex.log (1 - x * ((t : ℂ) * z)) + Complex.log (1 - y * ((t : ℂ) * z)) -
      Complex.log (1 - (t : ℂ) * z) - Complex.log (1 - x * y * ((t : ℂ) * z))
  have ht_slit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(t : ℂ) * z‖ < 1 := fun t ht ↦ by
    rw [norm_mul, Complex.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ht.2) hz
  have hxy_lt : ‖x * y‖ < 1 := norm_mul_lt_one hx hy
  have ht_cont : ContinuousOn (fun t : ℝ ↦ (g t).im) (Set.Icc 0 1) := by
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
      refine ((((ContinuousOn.clog (by fun_prop) fun t ht ↦
          one_sub_mem_slitPlane_of_norm_lt_one (norm_mul_lt_one hx (ht_slit t ht))).add
        (ContinuousOn.clog (by fun_prop) fun t ht ↦
          one_sub_mem_slitPlane_of_norm_lt_one (norm_mul_lt_one hy (ht_slit t ht)))).sub
        (ContinuousOn.clog (by fun_prop) fun t ht ↦
          one_sub_mem_slitPlane_of_norm_lt_one (ht_slit t ht))).sub
        (ContinuousOn.clog (by fun_prop) fun t ht ↦
          one_sub_mem_slitPlane_of_norm_lt_one (norm_mul_lt_one hxy_lt (ht_slit t ht))))
    exact Complex.continuous_im.comp_continuousOn hg_cont
  have hexp_g : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (g t) =
      ((1 - x * ((t : ℂ) * z)) * (1 - y * ((t : ℂ) * z))) /
        ((1 - (t : ℂ) * z) * (1 - x * y * ((t : ℂ) * z))) := fun t ht ↦ by
    have htz := ht_slit t ht
    have h3 := one_sub_ne_zero_of_norm_lt_one htz
    have h4 := one_sub_ne_zero_of_norm_lt_one (norm_mul_lt_one hxy_lt htz)
    simp only [g, Complex.exp_sub, Complex.exp_add,
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one (norm_mul_lt_one hx htz)),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one (norm_mul_lt_one hy htz)),
      Complex.exp_log h3, Complex.exp_log h4]
    field_simp [h3, h4]
  have hno_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (g t).im ≠ Real.pi ∧ (g t).im ≠ -Real.pi := by
    intro t ht
    have htz := ht_slit t ht
    have hnot_neg : ∀ (a : ℝ), a < 0 → Complex.exp (g t) ≠ (a : ℂ) := by
      intro a ha heq
      set w : ℂ := (t : ℂ) * z
      have h3 := one_sub_ne_zero_of_norm_lt_one htz
      have h4 := one_sub_ne_zero_of_norm_lt_one (norm_mul_lt_one hxy_lt htz)
      rw [hexp_g t ht] at heq
      have hcross : (1 - x * w) * (1 - y * w) + (-a : ℝ) * ((1 - w) * (1 - x * y * w)) = 0 := by
        have hmul := congrArg (· * ((1 - w) * (1 - x * y * w))) heq
        rw [div_mul_cancel₀ _ (mul_ne_zero h3 h4)] at hmul
        push_cast; linear_combination hmul
      have hlin : y * (w * ((1 - x * w) + ((-a : ℝ) : ℂ) * x * (1 - w))) =
          (1 - x * w) + ((-a : ℝ) : ℂ) * (1 - w) := by linear_combination -hcross
      have hnorm_le : ‖(1 - x * w) + ((-a : ℝ) : ℂ) * (1 - w)‖ ^ 2 ≤
          ‖w‖ ^ 2 * ‖(1 - x * w) + ((-a : ℝ) : ℂ) * x * (1 - w)‖ ^ 2 := by
        rw [← hlin, norm_mul, norm_mul, mul_pow, mul_pow]
        exact mul_le_of_le_one_left (by positivity) (by nlinarith [norm_nonneg y])
      linarith [quad_positive_3D hx htz (neg_pos.mpr ha).le]
    refine ⟨fun him ↦ ?_, fun him ↦ ?_⟩
    · have hexp_pi : Complex.exp (g t) = (-Real.exp (g t).re : ℝ) := by
        rw [← Complex.re_add_im (g t), Complex.exp_add, him, mul_comm, Complex.exp_pi_mul_I]
        simp [← Complex.ofReal_exp]
      exact hnot_neg (-Real.exp (g t).re) (neg_lt_zero.mpr (Real.exp_pos _)) hexp_pi
    · have hexp_npi : Complex.exp (g t) = (-Real.exp (g t).re : ℝ) := by
        rw [← Complex.re_add_im (g t), Complex.exp_add, him,
          Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg,
          inv_one, ← Complex.ofReal_exp]
        simp
      exact hnot_neg (-Real.exp (g t).re) (neg_lt_zero.mpr (Real.exp_pos _)) hexp_npi
  have hg0 : (g 0).im = 0 := by simp [g]
  have him_lt : |(g 1).im| < Real.pi := by
    rw [abs_lt]; refine ⟨?_, ?_⟩
    · by_contra! hle
      obtain ⟨t, ht, htp⟩ :=
        intermediate_value_Icc' zero_le_one ht_cont ⟨hle, by linarith [Real.pi_pos]⟩
      exact (hno_neg t ht).2 htp
    · by_contra! hle
      obtain ⟨t, ht, htp⟩ :=
        intermediate_value_Icc zero_le_one ht_cont ⟨by linarith [Real.pi_pos], hle⟩
      exact (hno_neg t ht).1 htp
  have hg1 : g 1 = Complex.log (1 - x * z) + Complex.log (1 - y * z) -
      Complex.log (1 - z) - Complex.log (1 - x * y * z) := by simp [g]
  have hexp1 : Complex.exp (g 1) = ((1 - x * z) * (1 - y * z)) / ((1 - z) * (1 - x * y * z)) := by
    simpa [one_mul] using hexp_g 1 ⟨zero_le_one, le_rfl⟩
  have hlog : Complex.log (((1 - x * z) * (1 - y * z)) / ((1 - z) * (1 - x * y * z))) = g 1 := by
    rw [← hexp1, Complex.log_exp (abs_lt.mp him_lt).1 (abs_lt.mp him_lt).2.le]
  exact ⟨by simpa [hlog] using him_lt, hlog.trans hg1⟩

/-- `3D` closed form (`HasProd`) for `(1 - x^l y^m z^n)^{-1/n}` over `1 ≤ l, m ≤ n`,
`gcd(l, m, n) = 1` on the open unit polydisk `‖x‖, ‖y‖, ‖z‖ < 1`. -/
theorem hasProd_posLe3D_inv_pow_inv {x y z : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    HasProd (fun p : {p : ℕ × ℕ × ℕ //
        1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1} ↦
        ((1 - x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2)⁻¹) ^ (p.1.2.2 : ℂ)⁻¹)
      ((((1 - x * z) * (1 - y * z)) / ((1 - z) * (1 - x * y * z))) ^
        (x * y / ((1 - x) * (1 - y)))) := by
  have hx1 : x ≠ 1 := fun h ↦ by subst h; simp at hx
  have hy1 : y ≠ 1 := fun h ↦ by subst h; simp at hy
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hxz := norm_mul_lt_one hx hz
  have hyz := norm_mul_lt_one hy hz
  have hxyz : ‖x * y * z‖ < 1 := norm_mul_lt_one (norm_mul_lt_one hx hy) hz
  have h := hasProd_posLe3D_eq_exp (a := 0) (b := 0) (c := 1) hx hy hz (by norm_num)
  have hcongr : (fun p : {p : ℕ × ℕ × ℕ //
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2 ∧
        Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1} ↦
      ((1 - x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2)⁻¹) ^ (p.1.2.2 : ℂ)⁻¹) =
      fun p ↦ ((1 - x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2)⁻¹) ^
        ((p.1.1 : ℂ) ^ (0 : ℂ) * (p.1.2.1 : ℂ) ^ (0 : ℂ) * (p.1.2.2 : ℂ) ^ (1 : ℂ))⁻¹ := by
    ext1 p; simp
  rw [hcongr]
  have hcomb := (((hasSum_pnat_pow_div hz).sub (hasSum_pnat_pow_div hxz)).sub
    (hasSum_pnat_pow_div hyz)).add (hasSum_pnat_pow_div hxyz)
    |>.mul_left (x * y / ((1 - x) * (1 - y)))
  have hsum_eq : (∑' n : ℕ+,
      (∑ l ∈ Finset.Icc 1 (n : ℕ), x ^ l / (l : ℂ) ^ (0 : ℂ)) *
        (∑ m ∈ Finset.Icc 1 (n : ℕ), y ^ m / (m : ℂ) ^ (0 : ℂ)) *
        z ^ (n : ℕ) / (n : ℂ) ^ (1 : ℂ)) =
      Complex.log (((1 - x * z) * (1 - y * z)) / ((1 - z) * (1 - x * y * z))) *
        (x * y / ((1 - x) * (1 - y))) := by
    have heq : (fun n : ℕ+ ↦ (∑ l ∈ Finset.Icc 1 (n : ℕ), x ^ l / (l : ℂ) ^ (0 : ℂ)) *
        (∑ m ∈ Finset.Icc 1 (n : ℕ), y ^ m / (m : ℂ) ^ (0 : ℂ)) *
        z ^ (n : ℕ) / (n : ℂ) ^ (1 : ℂ)) =
        fun n : ℕ+ ↦ x * y / ((1 - x) * (1 - y)) *
          (z ^ (n : ℕ) / (n : ℂ) - (x * z) ^ (n : ℕ) / (n : ℂ) -
            (y * z) ^ (n : ℕ) / (n : ℂ) + (x * y * z) ^ (n : ℕ) / (n : ℂ)) := by
      ext1 n
      simp only [Complex.cpow_zero, div_one, Complex.cpow_one,
        sum_Icc_one_geom x hx1, sum_Icc_one_geom y hy1, mul_pow]
      field_simp [h1x, h1y]; ring
    rw [heq, hcomb.tsum_eq, (log_3D_quotient_eq hx hy hz).2]
    ring
  have hq0 : ((1 - x * z) * (1 - y * z)) / ((1 - z) * (1 - x * y * z)) ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (one_sub_ne_zero_of_norm_lt_one hxz) (one_sub_ne_zero_of_norm_lt_one hyz))
      (mul_ne_zero (one_sub_ne_zero_of_norm_lt_one hz) (one_sub_ne_zero_of_norm_lt_one hxyz))
  rwa [hsum_eq, ← Complex.cpow_def_of_ne_zero hq0] at h

/-- `3D` closed form (`tprod`) for `(1 - x^l y^m z^n)^{-1/n}` on `‖x‖, ‖y‖, ‖z‖ < 1`. -/
theorem tprod_posLe3D_inv_pow_inv {x y z : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    (∏' p : {p : ℕ × ℕ × ℕ //
        1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1},
        ((1 - x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2)⁻¹) ^ (p.1.2.2 : ℂ)⁻¹) =
      (((1 - x * z) * (1 - y * z)) / ((1 - z) * (1 - x * y * z))) ^
        (x * y / ((1 - x) * (1 - y))) :=
  (hasProd_posLe3D_inv_pow_inv hx hy hz).tprod_eq

/-- Reciprocal `3D` closed form for `(1 - x^l y^m z^n)^{1/n}` over `1 ≤ l, m ≤ n`,
`gcd(l, m, n) = 1` on `‖x‖, ‖y‖, ‖z‖ < 1`. -/
theorem tprod_posLe3D_one_sub_pow_inv {x y z : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    (∏' p : {p : ℕ × ℕ × ℕ //
        1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1},
        (1 - x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2) ^ (p.1.2.2 : ℂ)⁻¹) =
      (((1 - z) * (1 - x * y * z)) / ((1 - x * z) * (1 - y * z))) ^
        (x * y / ((1 - x) * (1 - y))) := by
  have hxz := norm_mul_lt_one hx hz
  have hyz := norm_mul_lt_one hy hz
  have hxyz : ‖x * y * z‖ < 1 := norm_mul_lt_one (norm_mul_lt_one hx hy) hz
  have hq0 : ((1 - x * z) * (1 - y * z)) / ((1 - z) * (1 - x * y * z)) ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (one_sub_ne_zero_of_norm_lt_one hxz) (one_sub_ne_zero_of_norm_lt_one hyz))
      (mul_ne_zero (one_sub_ne_zero_of_norm_lt_one hz) (one_sub_ne_zero_of_norm_lt_one hxyz))
  have h := (hasProd_posLe3D_inv_pow_inv hx hy hz).inv₀ (by
    rw [Complex.cpow_def_of_ne_zero hq0]; exact Complex.exp_ne_zero _)
  refine (h.congr_fun fun p ↦ ?_).tprod_eq.trans ?_
  · have hrho : (∏ i : Fin 2, max (1 : ℝ) ‖(![x, y, z] : Fin 3 → ℂ) i.castSucc‖) * ‖z‖ < 1 := by
      simpa [Fin.prod_univ_two, max_eq_left hx.le, max_eq_left hy.le] using hz
    have hm : ‖x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2‖ < 1 := by
      have h' := norm_prod_le_of_rho ![x, y, z] hrho (a := ![p.1.1, p.1.2.1, p.1.2.2])
        (fun i ↦ by fin_cases i <;> [exact p.2.2.2.1; exact p.2.2.2.2.1])
        (le_trans p.2.1 p.2.2.2.1)
      simpa [Fin.prod_univ_three, mul_assoc] using h'
    rw [Complex.inv_cpow _ _
        (Complex.slitPlane_arg_ne_pi (one_sub_mem_slitPlane_of_norm_lt_one hm)),
      inv_inv]
  · have harg_lt : |(((1 - x * z) * (1 - y * z)) / ((1 - z) * (1 - x * y * z))).arg| < Real.pi := by
      simpa only [Complex.log_im] using (log_3D_quotient_eq hx hy hz).1
    rw [← Complex.inv_cpow _ _ (ne_of_lt (abs_lt.mp harg_lt).2), inv_div]

end Section4_3D

/-! ### 4. Section 5 & Section 1: nD Hyperpyramid and Square Hyperpyramid Identities -/

section Section5_ND

private lemma summable_posStrictPyramid_cpow {n : ℕ} {x b : Fin (n + 1) → ℂ}
    (hρ : (∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) * ‖x (Fin.last n)‖ < 1) :
    Summable fun v : {v : Fin (n + 1) → ℕ // v ∈ PosStrictPyramid n} ↦
      (∏ i, (v.1 i : ℂ) ^ b i)⁻¹ * ∏ i, x i ^ v.1 i := by
  have hs0 := summable_cone_pow_cpow (C := PosStrictPyramid n) (layer := posStrictLayer n)
    (fun k v ↦ mem_posStrictLayer) (fun v hv i ↦ (hv.2 i).le) (fun v hv ↦ hv.1 (Fin.last n))
    (fun k hk ↦ by rw [card_posStrictLayer n hk]; exact Nat.pow_le_pow_left (Nat.sub_le k 1) n)
    x b hρ
  refine hs0.congr fun v ↦ ?_
  have hprod_if : (∏ i : Fin (n + 1), if v.1 i = 0 then (1 : ℂ) else (v.1 i : ℂ) ^ (-b i)) =
      (∏ i : Fin (n + 1), (v.1 i : ℂ) ^ b i)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ite_eq_right (fun h0 ↦ absurd (v.2.1 i) (by omega)), Complex.cpow_neg]
  rw [hprod_if]

private lemma tsum_posStrictPyramid_eq_layer {n : ℕ} {x b : Fin (n + 1) → ℂ}
    (hsumm : Summable fun v : {v : Fin (n + 1) → ℕ // v ∈ PosStrictPyramid n} ↦
      (∏ i, (v.1 i : ℂ) ^ b i)⁻¹ * ∏ i, x i ^ v.1 i) :
    (∑' v : {v : Fin (n + 1) → ℕ // v ∈ PosStrictPyramid n},
      (∏ i, (v.1 i : ℂ) ^ b i)⁻¹ * ∏ i, x i ^ v.1 i) =
    ∑' k : ℕ+,
      (∏ i : Fin n, ∑ j ∈ Finset.Ico 1 (k : ℕ), x i.castSucc ^ j / (j : ℂ) ^ b i.castSucc) *
        x (Fin.last n) ^ (k : ℕ) / (k : ℂ) ^ b (Fin.last n) := by
  refine (tsum_cone_eq_tsum_layer (C := PosStrictPyramid n) (layer := posStrictLayer n)
    (F := fun v ↦ (∏ i, (v i : ℂ) ^ b i)⁻¹ * ∏ i, x i ^ v i)
    (fun _ _ ↦ mem_posStrictLayer) (fun _ hv ↦ hv.1 (Fin.last n)) hsumm).trans ?_
  refine tsum_congr fun k ↦ ?_
  have hterm : ∀ v : Fin (n + 1) → ℕ,
      (∏ i, (v i : ℂ) ^ b i)⁻¹ * ∏ i, x i ^ v i =
      (∏ i : Fin n, x i.castSucc ^ v i.castSucc / (v i.castSucc : ℂ) ^ b i.castSucc) *
        (x (Fin.last n) ^ v (Fin.last n) / (v (Fin.last n) : ℂ) ^ b (Fin.last n)) := fun v ↦ by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Finset.prod_div_distrib, mul_inv,
      mul_mul_mul_comm]
    simp only [div_eq_mul_inv]
    congr 1 <;> exact mul_comm _ _
  simp_rw [hterm]
  have hlayer_eq : posStrictLayer n (k : ℕ) =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Ico 1 (k : ℕ)).map (snocEmbedding (k : ℕ)) := by
    ext a
    simp only [mem_posStrictLayer, mem_posStrictPyramid_iff, Finset.mem_map, Fintype.mem_piFinset,
      Finset.mem_Ico, snocEmbedding_apply]
    refine ⟨fun ⟨⟨h1, hlt⟩, hl⟩ ↦ ⟨Fin.init a, fun i ↦ ⟨h1 i.castSucc, hl ▸ hlt i⟩,
      by rw [← hl, Fin.snoc_init_self]⟩, fun ⟨f, hf, ha⟩ ↦ ?_⟩
    subst ha
    refine ⟨⟨fun i ↦ ?_, fun i ↦ by simpa using (hf i).2⟩, by simp⟩
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact k.2
    | cast j => simpa using (hf j).1
  rw [hlayer_eq,
    sum_piFinset_snoc_eq (Finset.Ico 1 (k : ℕ)) (k : ℕ)
      (fun i j ↦ x i.castSucc ^ j / (j : ℂ) ^ b i.castSucc)
      (fun m ↦ x (Fin.last n) ^ m / (m : ℂ) ^ b (Fin.last n)),
    mul_div_assoc']

/-- Exponential VPV identity (`HasProd` form) over the `(n + 1)`-dimensional strict hyperpyramid
`1 ≤ a_i < a_n` for `‖x i‖ < 1` and `∑ i, b i = 1`. -/
theorem hasProd_posStrictPyramid_eq_exp {n : ℕ} {x b : Fin (n + 1) → ℂ}
    (hx : ∀ i, ‖x i‖ < 1) (hb : ∑ i, b i = 1) :
    HasProd (fun v : {v : Fin (n + 1) → ℕ // v ∈ PosStrictPyramid n ∧ IsNatVPV v} ↦
        ((1 - ∏ i, x i ^ v.1 i)⁻¹) ^ (∏ i, (v.1 i : ℂ) ^ b i)⁻¹)
      (Complex.exp (∑' k : ℕ+,
        (∏ i : Fin n, ∑ j ∈ Finset.Ico 1 (k : ℕ), x i.castSucc ^ j / (j : ℂ) ^ b i.castSucc) *
          x (Fin.last n) ^ (k : ℕ) / (k : ℂ) ^ b (Fin.last n))) := by
  have hρ : (∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) * ‖x (Fin.last n)‖ < 1 := by
    have hmax : ∀ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖ = 1 :=
      fun i ↦ max_eq_left (hx i.castSucc).le
    simpa [hmax] using hx (Fin.last n)
  have hsumm := summable_posStrictPyramid_cpow (x := x) (b := b) hρ
  have hprod := hasProd_coneVPV_eq_exp_tsum (C := PosStrictPyramid n)
    (w := fun v ↦ (∏ i, (v i : ℂ) ^ b i)⁻¹) (x := x)
    (isNatPosScaleInvariant_posStrictPyramid n)
    (fun h0 ↦ PosStrictPyramid.ne_zero h0 rfl)
    (fun v hv ↦ norm_prod_le_of_rho x hρ (fun i ↦ (hv.2 i).le) (hv.1 (Fin.last n)))
    (fun _ _ _ h ↦ cpow_weight_hom b hb h _) hsumm
  have htsum_eq := tsum_posStrictPyramid_eq_layer hsumm
  exact (congrArg (fun S : ℂ ↦
      HasProd (fun v : {v : Fin (n + 1) → ℕ // v ∈ PosStrictPyramid n ∧ IsNatVPV v} ↦
          ((1 - ∏ i, x i ^ v.1 i)⁻¹) ^ (∏ i, (v.1 i : ℂ) ^ b i)⁻¹)
        (Complex.exp S)) htsum_eq).mp hprod

/-- Exponential VPV identity (`tprod` form) over the `(n + 1)`-dimensional strict hyperpyramid
`PosStrictPyramid n`. -/
theorem tprod_posStrictPyramid_eq_exp {n : ℕ} {x b : Fin (n + 1) → ℂ}
    (hx : ∀ i, ‖x i‖ < 1) (hb : ∑ i, b i = 1) :
    (∏' v : {v : Fin (n + 1) → ℕ // v ∈ PosStrictPyramid n ∧ IsNatVPV v},
        ((1 - ∏ i, x i ^ v.1 i)⁻¹) ^ (∏ i, (v.1 i : ℂ) ^ b i)⁻¹) =
      Complex.exp (∑' k : ℕ+,
        (∏ i : Fin n, ∑ j ∈ Finset.Ico 1 (k : ℕ), x i.castSucc ^ j / (j : ℂ) ^ b i.castSucc) *
          x (Fin.last n) ^ (k : ℕ) / (k : ℂ) ^ b (Fin.last n)) :=
  (hasProd_posStrictPyramid_eq_exp hx hb).tprod_eq

/-- `2D` strict-pyramid VPV product (`1 ≤ a < b`, `gcd(a, b) = 1`) with `s + t = 1` on the sharp
convergence domain `‖y * z‖ < 1` and `‖z‖ < 1` (Section 5 Corollary `\ref{9.3a}`). -/
theorem tprod_posStrict2D_eq_exp {y z s t : ℂ} (hyz : ‖y * z‖ < 1) (hz : ‖z‖ < 1)
    (hst : s + t = 1) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2},
        ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ ((p.1.1 : ℂ) ^ s * (p.1.2 : ℂ) ^ t)⁻¹) =
      Complex.exp (∑' k : ℕ+,
        (∑ m ∈ Finset.Ico 1 (k : ℕ), y ^ m / (m : ℂ) ^ s) * z ^ (k : ℕ) / (k : ℂ) ^ t) := by
  have hρ : (∏ i : Fin 1, max (1 : ℝ) ‖(![y, z] : Fin 2 → ℂ) i.castSucc‖) * ‖z‖ < 1 := by
    rw [Fin.prod_univ_one]
    dsimp only [Fin.castSucc_zero, Matrix.cons_val_zero]
    rcases le_total ‖y‖ 1 with hy1 | hy1
    · rw [max_eq_left hy1, one_mul]; exact hz
    · rw [max_eq_right hy1, ← norm_mul]; exact hyz
  have hsumm := summable_posStrictPyramid_cpow (n := 1) (x := ![y, z]) (b := ![s, t]) hρ
  have hp0 := hasProd_coneVPV_eq_exp_tsum (C := PosStrictPyramid 1)
    (w := fun v ↦ (∏ i, (v i : ℂ) ^ (![s, t] : Fin 2 → ℂ) i)⁻¹) (x := ![y, z])
    (isNatPosScaleInvariant_posStrictPyramid 1)
    (fun h0 ↦ PosStrictPyramid.ne_zero h0 rfl)
    (fun v hv ↦ norm_prod_le_of_rho ![y, z] hρ (fun i ↦ (hv.2 i).le) (hv.1 (Fin.last 1)))
    (fun _ _ _ h ↦ cpow_weight_hom ![s, t] (by simpa [Fin.sum_univ_two] using hst) h _) hsumm
  have hp := (congrArg (fun S : ℂ ↦
      HasProd (fun v : {v : Fin 2 → ℕ // v ∈ PosStrictPyramid 1 ∧ IsNatVPV v} ↦
          ((1 - ∏ i, (![y, z] : Fin 2 → ℂ) i ^ v.1 i)⁻¹) ^
            (∏ i, (v.1 i : ℂ) ^ (![s, t] : Fin 2 → ℂ) i)⁻¹)
        (Complex.exp S)) (tsum_posStrictPyramid_eq_layer hsumm)).mp hp0
  let e : {v : Fin 2 → ℕ // v ∈ PosStrictPyramid 1 ∧ IsNatVPV v} ≃
      {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2} :=
    (fin2Equiv ℕ).subtypeEquiv fun v ↦ by
      rw [mem_posStrictPyramid_1_iff, isNatVPV_fin2_iff]; simp [and_assoc]
  rw [← e.symm.hasProd_iff] at hp
  refine (hp.congr_fun fun p ↦ ?_).tprod_eq.trans (congrArg Complex.exp (tsum_congr fun k ↦ ?_))
  · simp [e, fin2Equiv_symm_apply, Fin.prod_univ_two]
  · simp

/-- `3D` strict-pyramid VPV product (`1 ≤ a, b < c`, `gcd(a, b, c) = 1`) with `r + s + t = 1` for
`‖x‖, ‖y‖, ‖z‖ < 1`. -/
theorem tprod_posStrict3D_eq_exp {x y z r s t : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1)
    (hrst : r + s + t = 1) :
    (∏' p : {p : ℕ × ℕ × ℕ //
        1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 < p.2.2 ∧ p.2.1 < p.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1},
        ((1 - x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2)⁻¹) ^
          ((p.1.1 : ℂ) ^ r * (p.1.2.1 : ℂ) ^ s * (p.1.2.2 : ℂ) ^ t)⁻¹) =
      Complex.exp (∑' k : ℕ+,
        (∑ l ∈ Finset.Ico 1 (k : ℕ), x ^ l / (l : ℂ) ^ r) *
          (∑ m ∈ Finset.Ico 1 (k : ℕ), y ^ m / (m : ℂ) ^ s) *
          z ^ (k : ℕ) / (k : ℂ) ^ t) := by
  have hp := hasProd_posStrictPyramid_eq_exp (n := 2) (x := ![x, y, z]) (b := ![r, s, t])
    (fun i ↦ by fin_cases i <;> assumption) (by simpa [Fin.sum_univ_three, add_assoc] using hrst)
  let e : {v : Fin 3 → ℕ // v ∈ PosStrictPyramid 2 ∧ IsNatVPV v} ≃
      {p : ℕ × ℕ × ℕ //
        1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 < p.2.2 ∧ p.2.1 < p.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1} :=
    (fin3Equiv ℕ).subtypeEquiv fun v ↦ by
      rw [mem_posStrictPyramid_2_iff, isNatVPV_fin3_iff]; simp [and_assoc]
  rw [← e.symm.hasProd_iff] at hp
  refine (hp.congr_fun fun p ↦ ?_).tprod_eq.trans (congrArg Complex.exp (tsum_congr fun k ↦ ?_))
  · simp [e, fin3Equiv_symm_apply, Fin.prod_univ_three, mul_assoc]
  · simp [Fin.prod_univ_two]

/-- `4D` strict-pyramid VPV product (`1 ≤ a, b, c < d`, `gcd = 1`) with `r + s + t + u = 1` for
`‖w‖, ‖x‖, ‖y‖, ‖z‖ < 1`. -/
theorem tprod_posStrict4D_eq_exp {w x y z r s t u : ℂ} (hw : ‖w‖ < 1) (hx : ‖x‖ < 1)
    (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hrstu : r + s + t + u = 1) :
    (∏' p : {p : ℕ × ℕ × ℕ × ℕ //
        1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2.1 ∧
          p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1},
        ((1 - w ^ p.1.1 * x ^ p.1.2.1 * y ^ p.1.2.2.1 * z ^ p.1.2.2.2)⁻¹) ^
          ((p.1.1 : ℂ) ^ r * (p.1.2.1 : ℂ) ^ s * (p.1.2.2.1 : ℂ) ^ t *
            (p.1.2.2.2 : ℂ) ^ u)⁻¹) =
      Complex.exp (∑' k : ℕ+,
        (∑ j ∈ Finset.Ico 1 (k : ℕ), w ^ j / (j : ℂ) ^ r) *
          (∑ l ∈ Finset.Ico 1 (k : ℕ), x ^ l / (l : ℂ) ^ s) *
          (∑ m ∈ Finset.Ico 1 (k : ℕ), y ^ m / (m : ℂ) ^ t) *
          z ^ (k : ℕ) / (k : ℂ) ^ u) := by
  have hp := hasProd_posStrictPyramid_eq_exp (n := 3) (x := ![w, x, y, z]) (b := ![r, s, t, u])
    (fun i ↦ by fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_four, add_assoc] using hrstu)
  let e : {v : Fin 4 → ℕ // v ∈ PosStrictPyramid 3 ∧ IsNatVPV v} ≃
      {p : ℕ × ℕ × ℕ × ℕ //
        1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2.1 ∧
          p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1} :=
    (fin4Equiv ℕ).subtypeEquiv fun v ↦ by
      rw [mem_posStrictPyramid_3_iff, isNatVPV_fin4_iff]; simp [and_assoc]
  rw [← e.symm.hasProd_iff] at hp
  refine (hp.congr_fun fun p ↦ ?_).tprod_eq.trans (congrArg Complex.exp (tsum_congr fun k ↦ ?_))
  · simp [e, fin4Equiv_symm_apply, Fin.prod_univ_four, mul_assoc]
  · simp [Fin.prod_univ_three, mul_assoc]

/-- Kernel `∏_{i < n} ∑_{j < k} q_i^j` (and `0` at `k = 0`) governing the square hyperpyramid
(`0 ≤ a_i < a_n`) exponential Taylor series and lower-Hessenberg determinant expansion. -/
def hyperpyramidKernel {n : ℕ} (q : Fin n → ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else ∏ i : Fin n, ∑ j ∈ Finset.range k, q i ^ j

/-- Definitional unfolding of `hyperpyramidKernel`. -/
theorem hyperpyramidKernel_def {n : ℕ} (q : Fin n → ℂ) (k : ℕ) :
    hyperpyramidKernel q k =
      if k = 0 then 0 else ∏ i : Fin n, ∑ j ∈ Finset.range k, q i ^ j := rfl

/-- Value of `hyperpyramidKernel` at `0`. -/
@[simp, grind =]
theorem hyperpyramidKernel_zero {n : ℕ} (q : Fin n → ℂ) : hyperpyramidKernel q 0 = 0 := rfl

/-- Value of `hyperpyramidKernel` at `k + 1`. -/
@[simp, grind =]
theorem hyperpyramidKernel_succ {n : ℕ} (q : Fin n → ℂ) (k : ℕ) :
    hyperpyramidKernel q (k + 1) = ∏ i : Fin n, ∑ j ∈ Finset.range (k + 1), q i ^ j := rfl

/-- Identification of the `2D` (`n = 1`) hyperpyramid kernel with `campbell2DKernel`. -/
@[simp, grind =]
theorem hyperpyramidKernel_fin1 (y : ℂ) : hyperpyramidKernel ![y] = campbell2DKernel y := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp [campbell2DKernel_succ]

private lemma norm_finset_prod_le_one {ι : Type*} (S : Finset ι) {f : ι → ℂ}
    (hf : ∀ i, ‖f i‖ ≤ 1) : ‖∏ i ∈ S, f i‖ ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    exact (mul_le_mul (hf a) ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma hyperpyramidKernel_eq_div {n : ℕ} (q : Fin n → ℂ) (hq1 : ∀ i, q i ≠ 1) {k : ℕ}
    (hk : 1 ≤ k) :
    hyperpyramidKernel q k =
      (∏ i : Fin n, (1 - q i))⁻¹ * ∑ S : Finset (Fin n), (-1 : ℂ) ^ (#S) * (∏ i ∈ S, q i) ^ k := by
  have hgeom : ∀ i : Fin n, ∀ m : ℕ,
      ∑ j ∈ Finset.range m, q i ^ j = (1 - q i ^ m) / (1 - q i) := fun i m ↦ by
      have hi : 1 - q i ≠ 0 := sub_ne_zero.mpr (hq1 i).symm
      rw [eq_div_iff hi]
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [hyperpyramidKernel, ite_eq_right (Nat.ne_of_gt hk)]
  simp_rw [hgeom _ k, Finset.prod_div_distrib, div_eq_mul_inv,
    mul_comm _ (∏ i : Fin n, (1 - q i))⁻¹]
  congr 1
  rw [Finset.prod_sub (fun _ ↦ (1 : ℂ)) (fun i ↦ q i ^ k) Finset.univ]
  simp only [Finset.powerset_univ, Finset.prod_const_one, mul_one, Finset.prod_pow]

private lemma summable_posNonnegStrictPyramid_inv {n : ℕ} {q : Fin n → ℂ} {z : ℂ}
    (hρ : (∏ i : Fin n, max (1 : ℝ) ‖q i‖) * ‖z‖ < 1) :
    Summable fun v : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n} ↦
      (v.1 (Fin.last n) : ℂ)⁻¹ * ∏ i : Fin (n + 1), (Fin.snoc q z) i ^ v.1 i := by
  let x : Fin (n + 1) → ℂ := Fin.snoc q z
  have hρx : (∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) * ‖x (Fin.last n)‖ < 1 := by
    simpa [x, Fin.snoc_castSucc, Fin.snoc_last] using hρ
  let b : Fin (n + 1) → ℂ := Fin.snoc (fun _ ↦ 0) 1
  have hs0 := summable_cone_pow_cpow (C := PosNonnegStrictPyramid n)
    (layer := posNonnegStrictLayer n) (fun k v ↦ mem_posNonnegStrictLayer)
    (fun v hv i ↦ (hv.1 i).le) (fun v hv ↦ hv.2)
    (fun k hk ↦ by rw [card_posNonnegStrictLayer n hk]) x b hρx
  refine hs0.congr fun v ↦ ?_
  have hprod_if : (∏ i : Fin (n + 1), if v.1 i = 0 then (1 : ℂ) else (v.1 i : ℂ) ^ (-b i)) =
      (v.1 (Fin.last n) : ℂ)⁻¹ := by
    rw [Fin.prod_univ_castSucc]
    have hinit : (∏ i : Fin n,
        if v.1 i.castSucc = 0 then (1 : ℂ) else (v.1 i.castSucc : ℂ) ^ (-b i.castSucc)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [b, Fin.snoc_castSucc]
    rw [hinit, one_mul, ite_eq_right (Nat.ne_of_gt v.2.2)]
    simp [b, Fin.snoc_last, Complex.cpow_neg_one]
  rw [hprod_if]

private lemma tsum_posNonnegStrictPyramid_eq_layer {n : ℕ} {q : Fin n → ℂ} {z : ℂ}
    (hsumm : Summable fun v : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n} ↦
      (v.1 (Fin.last n) : ℂ)⁻¹ * ∏ i : Fin (n + 1), (Fin.snoc q z) i ^ v.1 i) :
    (∑' v : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n},
      (v.1 (Fin.last n) : ℂ)⁻¹ * ∏ i : Fin (n + 1), (Fin.snoc q z) i ^ v.1 i) =
    ∑' k : ℕ+, hyperpyramidKernel q k * z ^ (k : ℕ) / (k : ℂ) := by
  let x : Fin (n + 1) → ℂ := Fin.snoc q z
  let w : (Fin (n + 1) → ℕ) → ℂ := fun v ↦ (v (Fin.last n) : ℂ)⁻¹
  refine (tsum_cone_eq_tsum_layer (C := PosNonnegStrictPyramid n) (layer := posNonnegStrictLayer n)
    (F := fun v ↦ w v * ∏ i : Fin (n + 1), x i ^ v i)
    (fun _ _ ↦ mem_posNonnegStrictLayer) (fun _ hv ↦ hv.2) hsumm).trans ?_
  refine tsum_congr fun k ↦ ?_
  have hterm : ∀ v : Fin (n + 1) → ℕ,
      w v * ∏ i : Fin (n + 1), x i ^ v i =
      (∏ i : Fin n, q i ^ v i.castSucc) * (z ^ v (Fin.last n) / (v (Fin.last n) : ℂ)) := fun v ↦ by
    rw [Fin.prod_univ_castSucc]
    simp only [w, x, Fin.snoc_castSucc, Fin.snoc_last, div_eq_mul_inv]
    ring
  simp_rw [hterm]
  have hlayer_eq : posNonnegStrictLayer n (k : ℕ) =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k : ℕ)).map (snocEmbedding (k : ℕ)) := by
    ext a
    simp only [mem_posNonnegStrictLayer, mem_posNonnegStrictPyramid_iff, Finset.mem_map,
      Fintype.mem_piFinset, Finset.mem_range, snocEmbedding_apply]
    refine ⟨fun ⟨⟨hlt, _⟩, hl⟩ ↦ ⟨Fin.init a, fun i ↦ hl ▸ hlt i,
      by rw [← hl, Fin.snoc_init_self]⟩, fun ⟨f, hf, ha⟩ ↦ ?_⟩
    subst ha
    refine ⟨⟨fun i ↦ by simpa using hf i, by rw [Fin.snoc_last]; exact k.2⟩, by simp⟩
  rw [hlayer_eq,
    sum_piFinset_snoc_eq (Finset.range (k : ℕ)) (k : ℕ)
      (fun i j ↦ q i ^ j) (fun m ↦ z ^ m / (m : ℂ)),
    hyperpyramidKernel, ite_eq_right k.ne_zero, mul_div_assoc']

/-- **General `nD` square hyperpyramid (`0 ≤ a_i < a_n`) exponential VPV identity (`HasProd`)**:
for `(∏ i, max 1 ‖q i‖) * ‖z‖ < 1`, the VPV product with exponent `(a_n)⁻¹` equals
`exp (∑_{k ≥ 1} hyperpyramidKernel q k * z^k / k)`. -/
theorem hasProd_posNonnegStrictPyramid_eq_exp {n : ℕ} {q : Fin n → ℂ} {z : ℂ}
    (hρ : (∏ i : Fin n, max (1 : ℝ) ‖q i‖) * ‖z‖ < 1) :
    HasProd (fun v : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v} ↦
        ((1 - (∏ i : Fin n, q i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n))⁻¹) ^
          (v.1 (Fin.last n) : ℂ)⁻¹)
      (Complex.exp (∑' k : ℕ+, hyperpyramidKernel q k * z ^ (k : ℕ) / (k : ℂ))) := by
  let x : Fin (n + 1) → ℂ := Fin.snoc q z
  have hρx : (∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) * ‖x (Fin.last n)‖ < 1 := by
    simpa [x, Fin.snoc_castSucc, Fin.snoc_last] using hρ
  have hsumm := summable_posNonnegStrictPyramid_inv hρ
  have hprod := hasProd_coneVPV_eq_exp_tsum (C := PosNonnegStrictPyramid n)
    (w := fun v ↦ (v (Fin.last n) : ℂ)⁻¹) (x := x)
    (isNatPosScaleInvariant_posNonnegStrictPyramid n)
    (fun h0 ↦ PosNonnegStrictPyramid.ne_zero h0 rfl)
    (fun v hv ↦ norm_prod_le_of_rho x hρx (fun i ↦ (hv.1 i).le) hv.2)
    (fun v _ _ h ↦ by simp only [Nat.cast_mul, mul_inv]) hsumm
  have htsum_eq := tsum_posNonnegStrictPyramid_eq_layer hsumm
  have hprod' := (congrArg (fun S : ℂ ↦
      HasProd (fun v : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v} ↦
          ((1 - ∏ i, x i ^ v.1 i)⁻¹) ^ (v.1 (Fin.last n) : ℂ)⁻¹)
        (Complex.exp S)) htsum_eq).mp hprod
  refine hprod'.congr_fun fun v ↦ ?_
  rw [Fin.prod_univ_castSucc]
  simp [x, Fin.snoc_castSucc, Fin.snoc_last]

/-- **General `nD` square hyperpyramid VPV identity (`tprod` form)**. -/
theorem tprod_posNonnegStrictPyramid_eq_exp {n : ℕ} {q : Fin n → ℂ} {z : ℂ}
    (hρ : (∏ i : Fin n, max (1 : ℝ) ‖q i‖) * ‖z‖ < 1) :
    (∏' v : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v},
        ((1 - (∏ i : Fin n, q i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n))⁻¹) ^
          (v.1 (Fin.last n) : ℂ)⁻¹) =
      Complex.exp (∑' k : ℕ+, hyperpyramidKernel q k * z ^ (k : ℕ) / (k : ℂ)) :=
  (hasProd_posNonnegStrictPyramid_eq_exp hρ).tprod_eq

private lemma tsum_hyperpyramidKernel_eq_sum_log {n : ℕ} {q : Fin n → ℂ} {z : ℂ}
    (hq : ∀ i, ‖q i‖ < 1) (hz : ‖z‖ < 1) :
    (∑' k : ℕ+, hyperpyramidKernel q k * z ^ (k : ℕ) / (k : ℂ)) =
      (∏ i : Fin n, (1 - q i))⁻¹ *
        ∑ S : Finset (Fin n), (-1 : ℂ) ^ (#S + 1) * Complex.log (1 - (∏ i ∈ S, q i) * z) := by
  have hq1 : ∀ i, q i ≠ 1 := fun i h ↦ by
    have := hq i; rw [h, norm_one] at this; exact lt_irrefl 1 this
  have hS_norm : ∀ S : Finset (Fin n), ‖(∏ i ∈ S, q i) * z‖ < 1 := fun S ↦ by
    have hprod_le : ‖∏ i ∈ S, q i‖ ≤ 1 := norm_finset_prod_le_one S fun i ↦ (hq i).le
    rw [norm_mul]
    calc
      ‖∏ i ∈ S, q i‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
      _ < 1 := by simpa using hz
  have hS_sum : ∀ S : Finset (Fin n), HasSum
      (fun k : ℕ+ ↦ (-1 : ℂ) ^ (#S) * (((∏ i ∈ S, q i) * z) ^ (k : ℕ) / (k : ℂ)))
      ((-1 : ℂ) ^ (#S + 1) * Complex.log (1 - (∏ i ∈ S, q i) * z)) := fun S ↦ by
    have hs := (hasSum_pnat_pow_div (hS_norm S)).mul_left ((-1 : ℂ) ^ (#S))
    refine hs.trans_eq ?_
    rw [pow_succ, mul_assoc, neg_one_mul, mul_neg]
  have hfin := (hasSum_sum fun S (_ : S ∈ (Finset.univ : Finset (Finset (Fin n)))) ↦
    hS_sum S).mul_left (∏ i : Fin n, (1 - q i))⁻¹
  refine (hfin.congr_fun fun k ↦ ?_).tsum_eq
  rw [hyperpyramidKernel_eq_div (k := (k : ℕ)) q hq1 k.2, Finset.mul_sum]
  simp_rw [div_eq_mul_inv, mul_assoc]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_pow]; ring

/-- **General `nD` split-factor closed form** on `‖q i‖ < 1`, `‖z‖ < 1` for
`PosNonnegStrictPyramid n`. -/
theorem tprod_posNonnegStrictPyramid_eq_prod_cpow {n : ℕ} {q : Fin n → ℂ} {z : ℂ}
    (hq : ∀ i, ‖q i‖ < 1) (hz : ‖z‖ < 1) :
    (∏' v : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v},
        ((1 - (∏ i : Fin n, q i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n))⁻¹) ^
          (v.1 (Fin.last n) : ℂ)⁻¹) =
      ∏ S : Finset (Fin n),
        (1 - (∏ i ∈ S, q i) * z) ^ ((-1 : ℂ) ^ (#S + 1) * (∏ i : Fin n, (1 - q i))⁻¹) := by
  have hρ : (∏ i : Fin n, max (1 : ℝ) ‖q i‖) * ‖z‖ < 1 := by
    have hm : ∀ i, max (1 : ℝ) ‖q i‖ = 1 := fun i ↦ max_eq_left (hq i).le
    simpa [hm] using hz
  rw [tprod_posNonnegStrictPyramid_eq_exp hρ, tsum_hyperpyramidKernel_eq_sum_log hq hz,
    Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun S _ ↦ ?_
  have hS_norm : ‖(∏ i ∈ S, q i) * z‖ < 1 := by
    have hprod_le : ‖∏ i ∈ S, q i‖ ≤ 1 := norm_finset_prod_le_one S fun i ↦ (hq i).le
    rw [norm_mul]
    calc
      ‖∏ i ∈ S, q i‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
      _ < 1 := by simpa using hz
  rw [← cexp_log_one_sub_mul hS_norm]
  congr 1; ring

/-- **General `nD` lower-Hessenberg determinant Taylor-series expansion** on `‖q i‖ ≤ 1`,
`‖z‖ < 1` via `HessenbergExp`. -/
theorem tprod_posNonnegStrictPyramid_eq_tsum_campbellExp {n : ℕ} {q : Fin n → ℂ} {z : ℂ}
    (hq : ∀ i, ‖q i‖ ≤ 1) (hz : ‖z‖ < 1) :
    (∏' v : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v},
        ((1 - (∏ i : Fin n, q i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n))⁻¹) ^
          (v.1 (Fin.last n) : ℂ)⁻¹) =
      ∑' m : ℕ, (campbellExpMatrix (hyperpyramidKernel q) m).det / (m ! : ℂ) * z ^ m := by
  have hρ : (∏ i : Fin n, max (1 : ℝ) ‖q i‖) * ‖z‖ < 1 := by
    have hm : ∀ i, max (1 : ℝ) ‖q i‖ = 1 := fun i ↦ max_eq_left (hq i)
    simpa [hm] using hz
  rw [tprod_posNonnegStrictPyramid_eq_exp hρ]
  have hbound : ∀ k : ℕ, ‖hyperpyramidKernel q (k + 1)‖ ≤ (1 : ℝ) * ((k : ℝ) + 1) ^ n := fun k ↦ by
    rw [one_mul, hyperpyramidKernel, ite_eq_right (Nat.succ_ne_zero k), norm_prod]
    calc
      (∏ i : Fin n, ‖∑ j ∈ Finset.range (k + 1), q i ^ j‖)
          ≤ ∏ i : Fin n, ((k : ℝ) + 1) := by
            refine finset_prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ norm_nonneg _)
              fun i _ ↦ ?_
            calc
              ‖∑ j ∈ Finset.range (k + 1), q i ^ j‖
                  ≤ ∑ j ∈ Finset.range (k + 1), ‖q i ^ j‖ := norm_sum_le _ _
              _ = ∑ j ∈ Finset.range (k + 1), ‖q i‖ ^ j := by simp only [norm_pow]
              _ ≤ ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ (norm_nonneg _) (hq i)
              _ = (k : ℝ) + 1 := by simp [Nat.cast_add_one]
      _ = ((k : ℝ) + 1) ^ n := by simp
  rw [tsum_campbellExp_of_poly_bound hbound hz]
  congr 1
  let e : ℕ ≃ ℕ+ := ⟨fun m ↦ ⟨m + 1, Nat.succ_pos m⟩, fun k ↦ k.1 - 1,
    fun _ ↦ rfl, fun k ↦ PNat.eq (Nat.sub_add_cancel k.2)⟩
  refine (e.tsum_eq (fun k : ℕ+ ↦ hyperpyramidKernel q k * z ^ (k : ℕ) / (k : ℂ))).symm.trans ?_
  refine tsum_congr fun m ↦ ?_
  change hyperpyramidKernel q (m + 1) * z ^ (m + 1) / ((m + 1 : ℕ) : ℂ) =
    hyperpyramidKernel q (m + 1) * z ^ (m + 1) / ((m : ℂ) + 1)
  rw [Nat.cast_add_one]

/-- `2D` square-hyperpyramid VPV product (`0 ≤ a < b`, `gcd(a, b) = 1`) closed form for
`‖y‖ < 1`, `‖z‖ < 1`. -/
theorem tprod_posNonnegStrict2D_eq_cpow {y z : ℂ} (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    (∏' p : {p : ℕ × ℕ // p.1 < p.2 ∧ Nat.Coprime p.1 p.2},
        ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ (p.1.2 : ℂ)⁻¹) =
      ((1 - y * z) / (1 - z)) ^ (1 - y)⁻¹ := by
  have ht := tprod_posNonnegStrictPyramid_eq_prod_cpow (n := 1) (q := ![y]) (fun i ↦ by
    fin_cases i; exact hy) hz
  rw [← posNonnegStrict2DVPVEquiv.symm.tprod_eq] at ht
  have hcongr : (∏' p : {p : ℕ × ℕ // p.1 < p.2 ∧ Nat.Coprime p.1 p.2},
      ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ (p.1.2 : ℂ)⁻¹) =
      ∏' p : {p : ℕ × ℕ // p.1 < p.2 ∧ Nat.Coprime p.1 p.2},
        ((1 - (∏ i : Fin 1, (![y] : Fin 1 → ℂ) i ^
          (posNonnegStrict2DVPVEquiv.symm p).1 i.castSucc) *
          z ^ (posNonnegStrict2DVPVEquiv.symm p).1 (Fin.last 1))⁻¹) ^
            ((posNonnegStrict2DVPVEquiv.symm p).1 (Fin.last 1) : ℂ)⁻¹ :=
    tprod_congr fun p ↦ by
      have h0 : (posNonnegStrict2DVPVEquiv.symm p).1 0 = p.1.1 := rfl
      simp only [Fin.prod_univ_one, Fin.castSucc_zero, Matrix.cons_val_zero, h0]
      rfl
  rw [hcongr, ht]
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hyz := norm_mul_lt_one hy hz
  rw [huniv, Finset.prod_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})]
  simp only [Finset.card_empty, zero_add, pow_one, Finset.prod_empty, one_mul, Fin.prod_univ_one,
    Matrix.cons_val_zero, Finset.card_singleton, show 1 + 1 = 2 by rfl, neg_one_sq,
    Finset.prod_singleton, neg_one_mul]
  rw [cpow_div_of_re_pos (one_sub_re_pos_of_norm_lt_one hyz) (one_sub_re_pos_of_norm_lt_one hz),
    ← cexp_log_one_sub_mul hz, ← cexp_log_one_sub_mul hyz, ← Complex.exp_add]
  congr 1; ring

/-- For `‖y‖ ≤ 1`, `‖z‖ < 1`, the `2D` square-hyperpyramid VPV product equals
`∑' m, (campbellExpMatrix (campbell2DKernel y) m).det / m! * z^m`. -/
theorem tprod_posNonnegStrict2D_eq_tsum_campbellExp {y z : ℂ} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ < 1) :
    (∏' p : {p : ℕ × ℕ // p.1 < p.2 ∧ Nat.Coprime p.1 p.2},
        ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ (p.1.2 : ℂ)⁻¹) =
      ∑' m : ℕ, (campbellExpMatrix (campbell2DKernel y) m).det / (m ! : ℂ) * z ^ m := by
  have ht := tprod_posNonnegStrictPyramid_eq_tsum_campbellExp (n := 1) (q := ![y]) (fun i ↦ by
    fin_cases i; exact hy) hz
  rw [← posNonnegStrict2DVPVEquiv.symm.tprod_eq, hyperpyramidKernel_fin1] at ht
  refine Eq.trans ?_ ht
  refine tprod_congr fun p ↦ ?_
  have h0 : (posNonnegStrict2DVPVEquiv.symm p).1 0 = p.1.1 := rfl
  simp only [Fin.prod_univ_one, Fin.castSucc_zero, Matrix.cons_val_zero, h0]
  rfl

/-- Explicit degree-5 partial-sum Taylor expansion of `((1 - y * z) / (1 - z)) ^ (1 - y)⁻¹` for
`‖y‖ < 1`, `‖z‖ < 1`. -/
theorem tprod_posNonnegStrict2D_eq_poly_add_tsum {y z : ℂ} (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    (∏' p : {p : ℕ × ℕ // p.1 < p.2 ∧ Nat.Coprime p.1 p.2},
        ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ (p.1.2 : ℂ)⁻¹) =
      1 + z + (y + 2) * z ^ 2 / 2 + (2 * y ^ 2 + 5 * y + 6) * z ^ 3 / 6 +
        (6 * y ^ 3 + 17 * y ^ 2 + 26 * y + 24) * z ^ 4 / 24 +
        (24 * y ^ 4 + 74 * y ^ 3 + 129 * y ^ 2 + 154 * y + 120) * z ^ 5 / 120 +
        ∑' m : ℕ, (campbellExpMatrix (campbell2DKernel y) (m + 6)).det / ((m + 6)! : ℂ) *
          z ^ (m + 6) := by
  rw [tprod_posNonnegStrict2D_eq_tsum_campbellExp hy.le hz]
  have hs : Summable fun m : ℕ ↦
      (campbellExpMatrix (campbell2DKernel y) m).det / (m ! : ℂ) * z ^ m := by
    have hlog := hasSum_campbellExp_of_poly_bound (g := campbell2DKernel y) (C := 1) (d := 1)
      (fun k ↦ by
        rw [campbell2DKernel_succ, one_mul, pow_one]
        calc
          ‖∑ j ∈ Finset.range (k + 1), y ^ j‖
              ≤ ∑ j ∈ Finset.range (k + 1), ‖y‖ ^ j := by
                refine (norm_sum_le _ _).trans_eq ?_; simp only [norm_pow]
          _ ≤ ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ (norm_nonneg _) hy.le
          _ = (k : ℝ) + 1 := by simp [Nat.cast_add_one]) hz
    exact hlog.summable
  rw [← hs.sum_add_tsum_nat_add 6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, pow_zero, pow_one, Nat.cast_one, div_one, mul_one,
    det_campbellExpMatrix_2D_zero, det_campbellExpMatrix_2D_one, det_campbellExpMatrix_2D_two,
    det_campbellExpMatrix_2D_three, det_campbellExpMatrix_2D_four, det_campbellExpMatrix_2D_five]
  norm_num; ring

/-- Recurrence `n * y * c n + (n + 2) * c (n + 2) = (2 + n + y + n * y) * c (n + 1)` satisfied by
the Taylor coefficients `c m = det(campbellExpMatrix (campbell2DKernel y) m) / m!`. -/
theorem campbell2D_taylorCoeff_recurrence (y : ℂ) (n : ℕ) :
    let c : ℕ → ℂ := fun m ↦ (campbellExpMatrix (campbell2DKernel y) m).det / (m ! : ℂ)
    (n : ℂ) * y * c n + ((n : ℂ) + 2) * c (n + 2) =
      (2 + (n : ℂ) + y + (n : ℂ) * y) * c (n + 1) :=
  campbell2D_complex_recurrence y n

/-- `3D` square-hyperpyramid VPV product (`0 ≤ a, b < c`, `gcd(a, b, c) = 1`) closed form for
`‖x‖, ‖y‖, ‖z‖ < 1`. -/
theorem tprod_posNonnegStrict3D_eq_cpow {x y z : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    (∏' p : {p : ℕ × ℕ × ℕ // p.1 < p.2.2 ∧ p.2.1 < p.2.2 ∧
        Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1},
        ((1 - x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2)⁻¹) ^ (p.1.2.2 : ℂ)⁻¹) =
      (((1 - x * z) * (1 - y * z)) / ((1 - z) * (1 - x * y * z))) ^ ((1 - x) * (1 - y))⁻¹ := by
  have hxz := norm_mul_lt_one hx hz
  have hyz := norm_mul_lt_one hy hz
  have hxyz : ‖x * y * z‖ < 1 := norm_mul_lt_one (norm_mul_lt_one hx hy) hz
  have hρ : (∏ i : Fin 2, max (1 : ℝ) ‖(![x, y] : Fin 2 → ℂ) i‖) * ‖z‖ < 1 := by
    simpa [Fin.prod_univ_two, max_eq_left hx.le, max_eq_left hy.le] using hz
  have ht := tprod_posNonnegStrictPyramid_eq_exp (n := 2) (q := ![x, y]) (z := z) hρ
  rw [tsum_hyperpyramidKernel_eq_sum_log (fun i ↦ by fin_cases i <;> assumption) hz] at ht
  have hsum4 : (∑ S : Finset (Fin 2), (-1 : ℂ) ^ (#S + 1) *
      Complex.log (1 - (∏ i ∈ S, (![x, y] : Fin 2 → ℂ) i) * z)) =
      Complex.log (1 - x * z) + Complex.log (1 - y * z) -
        Complex.log (1 - z) - Complex.log (1 - x * y * z) := by
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    have h01 : (∏ i ∈ ({0, 1} : Finset (Fin 2)), (![x, y] : Fin 2 → ℂ) i) = x * y := by
      rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]; simp
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, h01]
    simp only [Finset.card_empty, Finset.card_singleton, Finset.prod_empty, Finset.prod_singleton,
      one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      show ({0, 1} : Finset (Fin 2)).card = 2 by decide]
    norm_num; ring
  have hq0 : ((1 - x * z) * (1 - y * z)) / ((1 - z) * (1 - x * y * z)) ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (one_sub_ne_zero_of_norm_lt_one hxz) (one_sub_ne_zero_of_norm_lt_one hyz))
      (mul_ne_zero (one_sub_ne_zero_of_norm_lt_one hz) (one_sub_ne_zero_of_norm_lt_one hxyz))
  rw [hsum4, ← (log_3D_quotient_eq hx hy hz).2, Fin.prod_univ_two] at ht
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ht
  rw [mul_comm ((1 - x) * (1 - y))⁻¹, ← Complex.cpow_def_of_ne_zero hq0] at ht
  rw [← posNonnegStrict3DVPVEquiv.symm.tprod_eq] at ht
  refine Eq.trans ?_ ht
  refine tprod_congr fun p ↦ ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]
  rfl

/-- For `‖x‖, ‖y‖ ≤ 1`, `‖z‖ < 1`, the `3D` square-hyperpyramid VPV product equals the Hessenberg
determinant series via `campbellExpMatrix`. -/
theorem tprod_posNonnegStrict3D_eq_tsum_campbellExp {x y z : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hz : ‖z‖ < 1) :
    (∏' p : {p : ℕ × ℕ × ℕ // p.1 < p.2.2 ∧ p.2.1 < p.2.2 ∧
        Nat.gcd p.1 (Nat.gcd p.2.1 p.2.2) = 1},
        ((1 - x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2)⁻¹) ^ (p.1.2.2 : ℂ)⁻¹) =
      ∑' m : ℕ, (campbellExpMatrix (hyperpyramidKernel ![x, y]) m).det / (m ! : ℂ) * z ^ m := by
  have ht := tprod_posNonnegStrictPyramid_eq_tsum_campbellExp (n := 2) (q := ![x, y])
    (fun i ↦ by fin_cases i <;> assumption) hz
  rw [← posNonnegStrict3DVPVEquiv.symm.tprod_eq] at ht
  refine Eq.trans ?_ ht
  refine tprod_congr fun p ↦ ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]
  rfl

/-- Full-polydisk split-factor closed form for the `4D` square-hyperpyramid VPV product
(`0 ≤ a, b, c < d`, `gcd = 1`) on `‖w‖, ‖x‖, ‖y‖, ‖z‖ < 1`. -/
theorem tprod_posNonnegStrict4D_eq_split_cpow {w x y z : ℂ} (hw : ‖w‖ < 1) (hx : ‖x‖ < 1)
    (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    let s : ℂ := ((1 - w) * (1 - x) * (1 - y))⁻¹
    (∏' p : {p : ℕ × ℕ × ℕ × ℕ // p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
        Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1},
        ((1 - w ^ p.1.1 * x ^ p.1.2.1 * y ^ p.1.2.2.1 * z ^ p.1.2.2.2)⁻¹) ^
          (p.1.2.2.2 : ℂ)⁻¹) =
      ((1 - w * z) ^ s * (1 - x * z) ^ s * (1 - y * z) ^ s * (1 - w * x * y * z) ^ s) /
        ((1 - z) ^ s * (1 - w * x * z) ^ s * (1 - w * y * z) ^ s * (1 - x * y * z) ^ s) := by
  intro s
  have ht := tprod_posNonnegStrictPyramid_eq_prod_cpow (n := 3) (q := ![w, x, y])
    (fun i ↦ by fin_cases i <;> assumption) hz
  rw [← posNonnegStrict4DVPVEquiv.symm.tprod_eq] at ht
  have heq : (∏' p : {p : ℕ × ℕ × ℕ × ℕ // p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
      Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1},
      ((1 - w ^ p.1.1 * x ^ p.1.2.1 * y ^ p.1.2.2.1 * z ^ p.1.2.2.2)⁻¹) ^
        (p.1.2.2.2 : ℂ)⁻¹) =
      ∏' p : {p : ℕ × ℕ × ℕ × ℕ // p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
        Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1},
        ((1 - (∏ i : Fin 3, (![w, x, y] : Fin 3 → ℂ) i ^
          (posNonnegStrict4DVPVEquiv.symm p).1 i.castSucc) *
            z ^ (posNonnegStrict4DVPVEquiv.symm p).1 (Fin.last 3))⁻¹) ^
          ((posNonnegStrict4DVPVEquiv.symm p).1 (Fin.last 3) : ℂ)⁻¹ :=
    tprod_congr fun p ↦ by
      have h0 : (posNonnegStrict4DVPVEquiv.symm p).1 0 = p.1.1 := rfl
      have h1 : (posNonnegStrict4DVPVEquiv.symm p).1 1 = p.1.2.1 := rfl
      simp only [Fin.prod_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, h0, h1, mul_assoc]
      rfl
  rw [heq, ht]
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hs_def : (∏ i : Fin 3, (1 - (![w, x, y] : Fin 3 → ℂ) i))⁻¹ = s := by
    simp [s, Fin.prod_univ_three, mul_assoc]
  have hprod01 : (∏ i ∈ ({0, 1} : Finset (Fin 3)), (![w, x, y] : Fin 3 → ℂ) i) = w * x := by
    rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]; simp
  have hprod02 : (∏ i ∈ ({0, 2} : Finset (Fin 3)), (![w, x, y] : Fin 3 → ℂ) i) = w * y := by
    rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]; simp
  have hprod12 : (∏ i ∈ ({1, 2} : Finset (Fin 3)), (![w, x, y] : Fin 3 → ℂ) i) = x * y := by
    rw [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]; simp
  have hprod012 :
      (∏ i ∈ ({0, 1, 2} : Finset (Fin 3)), (![w, x, y] : Fin 3 → ℂ) i) = w * x * y := by
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; simp [mul_assoc]
  set F : Finset (Fin 3) → ℂ := fun S ↦
    (1 - (∏ i ∈ S, (![w, x, y] : Fin 3 → ℂ) i) * z) ^
      ((-1 : ℂ) ^ (#S + 1) * (∏ i : Fin 3, (1 - (![w, x, y] : Fin 3 → ℂ) i))⁻¹)
  change (∏ S ∈ Finset.univ, F S) = _
  rw [huniv]
  repeat' rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  dsimp only [F]
  rw [hprod01, hprod02, hprod12, hprod012]
  have hv0 : (![w, x, y] : Fin 3 → ℂ) 0 = w := rfl
  have hv1 : (![w, x, y] : Fin 3 → ℂ) 1 = x := rfl
  have hv2 : (![w, x, y] : Fin 3 → ℂ) 2 = y := rfl
  simp only [hs_def, Finset.card_empty, Finset.card_singleton, Finset.prod_empty,
    Finset.prod_singleton, one_mul, hv0, hv1, hv2,
    show ({0, 1} : Finset (Fin 3)).card = 2 by decide,
    show ({0, 2} : Finset (Fin 3)).card = 2 by decide,
    show ({1, 2} : Finset (Fin 3)).card = 2 by decide,
    show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide,
    show (-1 : ℂ) ^ (0 + 1) = -1 by norm_num, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num,
    show (-1 : ℂ) ^ (2 + 1) = -1 by norm_num, show (-1 : ℂ) ^ (3 + 1) = 1 by norm_num,
    neg_one_mul]
  have hneg : ∀ u : ℂ, ‖u‖ < 1 → (1 - u) ^ (-s) = ((1 - u) ^ s)⁻¹ := fun u hu ↦ by
    rw [Complex.cpow_def_of_ne_zero (one_sub_ne_zero_of_norm_lt_one hu),
      Complex.cpow_def_of_ne_zero (one_sub_ne_zero_of_norm_lt_one hu), mul_neg, Complex.exp_neg]
  rw [hneg z hz, hneg (w * x * z) (norm_mul_lt_one (norm_mul_lt_one hw hx) hz),
    hneg (w * y * z) (norm_mul_lt_one (norm_mul_lt_one hw hy) hz),
    hneg (x * y * z) (norm_mul_lt_one (norm_mul_lt_one hx hy) hz)]
  simp only [mul_assoc, div_eq_mul_inv, mul_inv]
  ring

private lemma tprod_posNonnegStrict4D_eq_cpow_of_abs_im {w x y z : ℂ} (hw : ‖w‖ < 1)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1)
    (him : |(Complex.log (1 - w * z) + Complex.log (1 - x * z) + Complex.log (1 - y * z) +
      Complex.log (1 - w * x * y * z) - Complex.log (1 - z) - Complex.log (1 - w * x * z) -
      Complex.log (1 - w * y * z) - Complex.log (1 - x * y * z)).im| < Real.pi) :
    (∏' p : {p : ℕ × ℕ × ℕ × ℕ // p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
        Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1},
        ((1 - w ^ p.1.1 * x ^ p.1.2.1 * y ^ p.1.2.2.1 * z ^ p.1.2.2.2)⁻¹) ^
          (p.1.2.2.2 : ℂ)⁻¹) =
      (((1 - w * z) * (1 - x * z) * (1 - y * z) * (1 - w * x * y * z)) /
        ((1 - z) * (1 - w * x * z) * (1 - w * y * z) * (1 - x * y * z))) ^
          ((1 - w) * (1 - x) * (1 - y))⁻¹ := by
  set s : ℂ := ((1 - w) * (1 - x) * (1 - y))⁻¹
  set L : ℂ := Complex.log (1 - w * z) + Complex.log (1 - x * z) + Complex.log (1 - y * z) +
    Complex.log (1 - w * x * y * z) - Complex.log (1 - z) - Complex.log (1 - w * x * z) -
    Complex.log (1 - w * y * z) - Complex.log (1 - x * y * z)
  have hwz := norm_mul_lt_one hw hz
  have hxz := norm_mul_lt_one hx hz
  have hyz := norm_mul_lt_one hy hz
  have hwxz := norm_mul_lt_one (norm_mul_lt_one hw hx) hz
  have hwyz := norm_mul_lt_one (norm_mul_lt_one hw hy) hz
  have hxyz := norm_mul_lt_one (norm_mul_lt_one hx hy) hz
  have hwxyz : ‖w * x * y * z‖ < 1 :=
    norm_mul_lt_one (norm_mul_lt_one (norm_mul_lt_one hw hx) hy) hz
  have hexpL : Complex.exp L =
      ((1 - w * z) * (1 - x * z) * (1 - y * z) * (1 - w * x * y * z)) /
        ((1 - z) * (1 - w * x * z) * (1 - w * y * z) * (1 - x * y * z)) := by
    simp only [L, Complex.exp_sub, Complex.exp_add,
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hwz),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hxz),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hyz),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hwxyz),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hz),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hwxz),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hwyz),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hxyz)]
    field_simp [one_sub_ne_zero_of_norm_lt_one hz, one_sub_ne_zero_of_norm_lt_one hwxz,
      one_sub_ne_zero_of_norm_lt_one hwyz, one_sub_ne_zero_of_norm_lt_one hxyz]
  rw [tprod_posNonnegStrict4D_eq_split_cpow hw hx hy hz]
  have hL_split : Complex.exp (L * s) =
      ((1 - w * z) ^ s * (1 - x * z) ^ s * (1 - y * z) ^ s * (1 - w * x * y * z) ^ s) /
        ((1 - z) ^ s * (1 - w * x * z) ^ s * (1 - w * y * z) ^ s * (1 - x * y * z) ^ s) := by
    simp only [L, add_mul, sub_mul, Complex.exp_add, Complex.exp_sub,
      cexp_log_one_sub_mul hwz, cexp_log_one_sub_mul hxz, cexp_log_one_sub_mul hyz,
      cexp_log_one_sub_mul hwxyz, cexp_log_one_sub_mul hz, cexp_log_one_sub_mul hwxz,
      cexp_log_one_sub_mul hwyz, cexp_log_one_sub_mul hxyz, div_eq_mul_inv, mul_inv]
    ring
  rw [← hL_split]
  have hne : ((1 - w * z) * (1 - x * z) * (1 - y * z) * (1 - w * x * y * z)) /
      ((1 - z) * (1 - w * x * z) * (1 - w * y * z) * (1 - x * y * z)) ≠ 0 :=
    hexpL ▸ Complex.exp_ne_zero L
  rw [Complex.cpow_def_of_ne_zero hne, ← hexpL,
    Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le]

private lemma abs_im_sum8_lt_pi {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℂ}
    (ha₁ : ‖a₁‖ ≤ 1 / 4) (ha₂ : ‖a₂‖ ≤ 1 / 4) (ha₃ : ‖a₃‖ ≤ 1 / 4) (ha₄ : ‖a₄‖ ≤ 1 / 4)
    (hb₁ : ‖b₁‖ ≤ 1 / 4) (hb₂ : ‖b₂‖ ≤ 1 / 4) (hb₃ : ‖b₃‖ ≤ 1 / 4) (hb₄ : ‖b₄‖ ≤ 1 / 4) :
    |(Complex.log (1 - a₁) + Complex.log (1 - a₂) + Complex.log (1 - a₃) +
      Complex.log (1 - a₄) - Complex.log (1 - b₁) - Complex.log (1 - b₂) -
      Complex.log (1 - b₃) - Complex.log (1 - b₄)).im| < Real.pi := by
  have htri : |(Complex.log (1 - a₁) + Complex.log (1 - a₂) + Complex.log (1 - a₃) +
      Complex.log (1 - a₄) - Complex.log (1 - b₁) - Complex.log (1 - b₂) -
      Complex.log (1 - b₃) - Complex.log (1 - b₄)).im| ≤
      |(Complex.log (1 - a₁)).im| + |(Complex.log (1 - a₂)).im| +
      |(Complex.log (1 - a₃)).im| + |(Complex.log (1 - a₄)).im| +
      |(Complex.log (1 - b₁)).im| + |(Complex.log (1 - b₂)).im| +
      |(Complex.log (1 - b₃)).im| + |(Complex.log (1 - b₄)).im| := by
    simp only [Complex.add_im, Complex.sub_im]
    have h8 := abs_add_le ((Complex.log (1 - a₁)).im + (Complex.log (1 - a₂)).im +
      (Complex.log (1 - a₃)).im + (Complex.log (1 - a₄)).im - (Complex.log (1 - b₁)).im -
      (Complex.log (1 - b₂)).im - (Complex.log (1 - b₃)).im) (-(Complex.log (1 - b₄)).im)
    have h7 := abs_add_le ((Complex.log (1 - a₁)).im + (Complex.log (1 - a₂)).im +
      (Complex.log (1 - a₃)).im + (Complex.log (1 - a₄)).im - (Complex.log (1 - b₁)).im -
      (Complex.log (1 - b₂)).im) (-(Complex.log (1 - b₃)).im)
    have h6 := abs_add_le ((Complex.log (1 - a₁)).im + (Complex.log (1 - a₂)).im +
      (Complex.log (1 - a₃)).im + (Complex.log (1 - a₄)).im - (Complex.log (1 - b₁)).im)
      (-(Complex.log (1 - b₂)).im)
    have h5 := abs_add_le ((Complex.log (1 - a₁)).im + (Complex.log (1 - a₂)).im +
      (Complex.log (1 - a₃)).im + (Complex.log (1 - a₄)).im) (-(Complex.log (1 - b₁)).im)
    have h4 := abs_add_le ((Complex.log (1 - a₁)).im + (Complex.log (1 - a₂)).im +
      (Complex.log (1 - a₃)).im) (Complex.log (1 - a₄)).im
    have h3 := abs_add_le ((Complex.log (1 - a₁)).im + (Complex.log (1 - a₂)).im)
      (Complex.log (1 - a₃)).im
    have h2 := abs_add_le (Complex.log (1 - a₁)).im (Complex.log (1 - a₂)).im
    simp only [abs_neg, ← sub_eq_add_neg] at h8 h7 h6 h5
    linarith
  have hb := fun {u : ℂ} hu ↦ abs_im_log_one_sub_lt_pi_div_eight (u := u) hu
  linarith [hb ha₁, hb ha₂, hb ha₃, hb ha₄, hb hb₁, hb hb₂, hb hb₃, hb hb₄]

/-- Combined single-quotient `4D` square-hyperpyramid VPV closed form on `‖w‖, ‖x‖, ‖y‖ < 1`,
`‖z‖ ≤ 1/4`. -/
theorem tprod_posNonnegStrict4D_eq_cpow_of_norm_le {w x y z : ℂ} (hw : ‖w‖ < 1) (hx : ‖x‖ < 1)
    (hy : ‖y‖ < 1) (hz : ‖z‖ ≤ 1 / 4) :
    (∏' p : {p : ℕ × ℕ × ℕ × ℕ // p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
        Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1},
        ((1 - w ^ p.1.1 * x ^ p.1.2.1 * y ^ p.1.2.2.1 * z ^ p.1.2.2.2)⁻¹) ^
          (p.1.2.2.2 : ℂ)⁻¹) =
      (((1 - w * z) * (1 - x * z) * (1 - y * z) * (1 - w * x * y * z)) /
        ((1 - z) * (1 - w * x * z) * (1 - w * y * z) * (1 - x * y * z))) ^
          ((1 - w) * (1 - x) * (1 - y))⁻¹ := by
  have hle1 : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖u * z‖ ≤ 1 / 4 := fun u hu ↦ by
    rw [norm_mul]
    calc ‖u‖ * ‖z‖ ≤ 1 * (1 / 4 : ℝ) := mul_le_mul hu hz (norm_nonneg z) zero_le_one
      _ = 1 / 4 := one_mul _
  have hm2 : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a * b‖ ≤ 1 := fun a b ha hb ↦ by
    rw [norm_mul]; exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h1 : ‖w * z‖ ≤ 1 / 4 := hle1 w hw.le
  have h2 : ‖x * z‖ ≤ 1 / 4 := hle1 x hx.le
  have h3 : ‖y * z‖ ≤ 1 / 4 := hle1 y hy.le
  have h4 : ‖w * x * y * z‖ ≤ 1 / 4 := hle1 (w * x * y) (hm2 _ _ (hm2 _ _ hw.le hx.le) hy.le)
  have h5 : ‖w * x * z‖ ≤ 1 / 4 := hle1 (w * x) (hm2 _ _ hw.le hx.le)
  have h6 : ‖w * y * z‖ ≤ 1 / 4 := hle1 (w * y) (hm2 _ _ hw.le hy.le)
  have h7 : ‖x * y * z‖ ≤ 1 / 4 := hle1 (x * y) (hm2 _ _ hx.le hy.le)
  exact tprod_posNonnegStrict4D_eq_cpow_of_abs_im hw hx hy (lt_of_le_of_lt hz (by norm_num))
    (abs_im_sum8_lt_pi h1 h2 h3 h4 hz h5 h6 h7)

/-- Combined single-quotient `4D` square-hyperpyramid VPV closed form on all real
`w, x, y, z ∈ (-1, 1)`. -/
theorem tprod_posNonnegStrict4D_eq_cpow_real {w x y z : ℝ} (hw : |w| < 1) (hx : |x| < 1)
    (hy : |y| < 1) (hz : |z| < 1) :
    (∏' p : {p : ℕ × ℕ × ℕ × ℕ // p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
        Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1},
        ((1 - (w : ℂ) ^ p.1.1 * (x : ℂ) ^ p.1.2.1 * (y : ℂ) ^ p.1.2.2.1 *
          (z : ℂ) ^ p.1.2.2.2)⁻¹) ^ (p.1.2.2.2 : ℂ)⁻¹) =
      (((1 - (w : ℂ) * z) * (1 - x * z) * (1 - y * z) * (1 - w * x * y * z)) /
        ((1 - z) * (1 - w * x * z) * (1 - w * y * z) * (1 - x * y * z))) ^
          ((1 - (w : ℂ)) * (1 - x) * (1 - y))⁻¹ := by
  have him0 : ∀ {r : ℝ}, |r| < 1 → (Complex.log (1 - (r : ℂ))).im = 0 := fun {r} hr ↦ by
    have hr1 : 0 < 1 - r := sub_pos.mpr (abs_lt.mp hr).2
    rw [Complex.log_im, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.arg_ofReal_of_nonneg hr1.le]
  have habs_mul : ∀ {a b : ℝ}, |a| < 1 → |b| < 1 → |a * b| < 1 := fun {a b} ha hb ↦ by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  refine tprod_posNonnegStrict4D_eq_cpow_of_abs_im (by simpa using hw) (by simpa using hx)
    (by simpa using hy) (by simpa using hz) ?_
  have him_zero : (Complex.log (1 - (w : ℂ) * z) + Complex.log (1 - x * z) +
      Complex.log (1 - y * z) + Complex.log (1 - w * x * y * z) - Complex.log (1 - z) -
      Complex.log (1 - w * x * z) - Complex.log (1 - w * y * z) -
      Complex.log (1 - x * y * z)).im = 0 := by
    simp only [Complex.add_im, Complex.sub_im, ← Complex.ofReal_mul]
    rw [him0 (habs_mul hw hz), him0 (habs_mul hx hz), him0 (habs_mul hy hz),
      him0 (habs_mul (habs_mul (habs_mul hw hx) hy) hz), him0 hz,
      him0 (habs_mul (habs_mul hw hx) hz), him0 (habs_mul (habs_mul hw hy) hz),
      him0 (habs_mul (habs_mul hx hy) hz)]
    ring
  rw [him_zero, abs_zero]
  exact Real.pi_pos

/-- For `‖w‖, ‖x‖, ‖y‖ ≤ 1`, `‖z‖ < 1`, `4D` square-hyperpyramid VPV product Hessenberg series
via `campbellExpMatrix`. -/
theorem tprod_posNonnegStrict4D_eq_tsum_campbellExp {w x y z : ℂ} (hw : ‖w‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (hz : ‖z‖ < 1) :
    (∏' p : {p : ℕ × ℕ × ℕ × ℕ // p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
        Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 p.2.2.2)) = 1},
        ((1 - w ^ p.1.1 * x ^ p.1.2.1 * y ^ p.1.2.2.1 * z ^ p.1.2.2.2)⁻¹) ^
          (p.1.2.2.2 : ℂ)⁻¹) =
      ∑' m : ℕ, (campbellExpMatrix (hyperpyramidKernel ![w, x, y]) m).det / (m ! : ℂ) * z ^ m := by
  have ht := tprod_posNonnegStrictPyramid_eq_tsum_campbellExp (n := 3) (q := ![w, x, y])
    (fun i ↦ by fin_cases i <;> assumption) hz
  rw [← posNonnegStrict4DVPVEquiv.symm.tprod_eq] at ht
  refine Eq.trans ?_ ht
  refine tprod_congr fun p ↦ ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    mul_assoc]
  rfl

/-- Full-polydisk split-factor closed form for the `5D` square-hyperpyramid VPV product
(`0 ≤ a, b, c, d < e`, `gcd = 1`) on `‖v‖, ‖w‖, ‖x‖, ‖y‖, ‖z‖ < 1`. -/
theorem tprod_posNonnegStrict5D_eq_split_cpow {v w x y z : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    let s : ℂ := ((1 - v) * (1 - w) * (1 - x) * (1 - y))⁻¹
    (∏' p : {p : ℕ × ℕ × ℕ × ℕ × ℕ //
        p.1 < p.2.2.2.2 ∧ p.2.1 < p.2.2.2.2 ∧ p.2.2.1 < p.2.2.2.2 ∧ p.2.2.2.1 < p.2.2.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 (Nat.gcd p.2.2.2.1 p.2.2.2.2))) = 1},
        ((1 - v ^ p.1.1 * w ^ p.1.2.1 * x ^ p.1.2.2.1 * y ^ p.1.2.2.2.1 *
          z ^ p.1.2.2.2.2)⁻¹) ^ (p.1.2.2.2.2 : ℂ)⁻¹) =
      (((1 - v * z) ^ s * (1 - w * z) ^ s * (1 - x * z) ^ s * (1 - y * z) ^ s) /
        ((1 - z) ^ s * (1 - v * w * z) ^ s * (1 - v * x * z) ^ s * (1 - v * y * z) ^ s)) *
      (((1 - v * w * x * z) ^ s * (1 - v * w * y * z) ^ s * (1 - v * x * y * z) ^ s *
          (1 - w * x * y * z) ^ s) /
        ((1 - w * x * z) ^ s * (1 - w * y * z) ^ s * (1 - x * y * z) ^ s *
          (1 - v * w * x * y * z) ^ s)) := by
  intro s
  have ht := tprod_posNonnegStrictPyramid_eq_prod_cpow (n := 4) (q := ![v, w, x, y])
    (fun i ↦ by fin_cases i <;> assumption) hz
  rw [← posNonnegStrict5DVPVEquiv.symm.tprod_eq] at ht
  refine (tprod_congr fun p ↦ ?_).trans (ht.trans ?_)
  · simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, mul_assoc]
    rfl
  · have hs_def : (∏ i : Fin 4, (1 - (![v, w, x, y] : Fin 4 → ℂ) i))⁻¹ = s := by
      simp [s, Fin.prod_univ_four, mul_assoc]
    have hprod_fin : ∀ S : Finset (Fin 4),
        (1 - (∏ i ∈ S, (![v, w, x, y] : Fin 4 → ℂ) i) * z) ^
          ((-1 : ℂ) ^ (#S + 1) * (∏ i : Fin 4, (1 - (![v, w, x, y] : Fin 4 → ℂ) i))⁻¹) =
        if Even (#S) then ((1 - (∏ i ∈ S, (![v, w, x, y] : Fin 4 → ℂ) i) * z) ^ s)⁻¹
        else (1 - (∏ i ∈ S, (![v, w, x, y] : Fin 4 → ℂ) i) * z) ^ s := by
      intro S; rw [hs_def]
      split_ifs with he
      · obtain ⟨k, hk⟩ := he
        have h1 : (-1 : ℂ) ^ (#S + 1) = -1 := by rw [hk, pow_succ, ← two_mul, pow_mul]; norm_num
        rw [h1, neg_one_mul]
        have hu : ‖(∏ i ∈ S, (![v, w, x, y] : Fin 4 → ℂ) i) * z‖ < 1 := by
          have hp : ‖∏ i ∈ S, (![v, w, x, y] : Fin 4 → ℂ) i‖ ≤ 1 :=
            norm_finset_prod_le_one S fun i ↦ by fin_cases i <;> exact le_of_lt ‹_›
          rw [norm_mul]
          calc
            ‖∏ i ∈ S, (![v, w, x, y] : Fin 4 → ℂ) i‖ * ‖z‖ ≤ 1 * ‖z‖ :=
              mul_le_mul_of_nonneg_right hp (norm_nonneg _)
            _ < 1 := by simpa using hz
        rw [Complex.cpow_def_of_ne_zero (one_sub_ne_zero_of_norm_lt_one hu),
          Complex.cpow_def_of_ne_zero (one_sub_ne_zero_of_norm_lt_one hu), mul_neg, Complex.exp_neg]
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
        have h1 : (-1 : ℂ) ^ (#S + 1) = 1 := by
          rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
        rw [h1, one_mul]
    simp_rw [hprod_fin]
    have hsplit : (Finset.univ : Finset (Finset (Fin 4))) =
        {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3},
          {1, 2}, {1, 3}, {2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by
      decide
    have h01 : (∏ i ∈ ({0, 1} : Finset (Fin 4)), (![v, w, x, y] : Fin 4 → ℂ) i) = v * w := by
      rw [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)]; simp
    have h02 : (∏ i ∈ ({0, 2} : Finset (Fin 4)), (![v, w, x, y] : Fin 4 → ℂ) i) = v * x := by
      rw [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2)]; simp
    have h03 : (∏ i ∈ ({0, 3} : Finset (Fin 4)), (![v, w, x, y] : Fin 4 → ℂ) i) = v * y := by
      rw [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3)]; simp
    have h12 : (∏ i ∈ ({1, 2} : Finset (Fin 4)), (![v, w, x, y] : Fin 4 → ℂ) i) = w * x := by
      rw [Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]; simp
    have h13 : (∏ i ∈ ({1, 3} : Finset (Fin 4)), (![v, w, x, y] : Fin 4 → ℂ) i) = w * y := by
      rw [Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3)]; simp
    have h23 : (∏ i ∈ ({2, 3} : Finset (Fin 4)), (![v, w, x, y] : Fin 4 → ℂ) i) = x * y := by
      rw [Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]; simp
    have h012 :
        (∏ i ∈ ({0, 1, 2} : Finset (Fin 4)), (![v, w, x, y] : Fin 4 → ℂ) i) = v * w * x := by
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; simp [mul_assoc]
    have h013 :
        (∏ i ∈ ({0, 1, 3} : Finset (Fin 4)), (![v, w, x, y] : Fin 4 → ℂ) i) = v * w * y := by
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; simp [mul_assoc]
    have h023 :
        (∏ i ∈ ({0, 2, 3} : Finset (Fin 4)), (![v, w, x, y] : Fin 4 → ℂ) i) = v * x * y := by
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; simp [mul_assoc]
    have h123 :
        (∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), (![v, w, x, y] : Fin 4 → ℂ) i) = w * x * y := by
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; simp [mul_assoc]
    have h0123 :
        (∏ i ∈ ({0, 1, 2, 3} : Finset (Fin 4)), (![v, w, x, y] : Fin 4 → ℂ) i) =
          v * w * x * y := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_pair (by decide)]
      simp [mul_assoc]
    set F : Finset (Fin 4) → ℂ := fun S ↦
      if Even (#S) then ((1 - (∏ i ∈ S, (![v, w, x, y] : Fin 4 → ℂ) i) * z) ^ s)⁻¹
      else (1 - (∏ i ∈ S, (![v, w, x, y] : Fin 4 → ℂ) i) * z) ^ s
    change (∏ S ∈ Finset.univ, F S) = _
    rw [hsplit]
    repeat' rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    dsimp only [F]
    rw [h01, h02, h03, h12, h13, h23, h012, h013, h023, h123, h0123]
    have hv0 : (![v, w, x, y] : Fin 4 → ℂ) 0 = v := rfl
    have hv1 : (![v, w, x, y] : Fin 4 → ℂ) 1 = w := rfl
    have hv2 : (![v, w, x, y] : Fin 4 → ℂ) 2 = x := rfl
    have hv3 : (![v, w, x, y] : Fin 4 → ℂ) 3 = y := rfl
    simp only [Finset.card_empty, Finset.card_singleton, Finset.prod_empty, Finset.prod_singleton,
      one_mul, show ({0, 1} : Finset (Fin 4)).card = 2 by decide,
      show ({0, 2} : Finset (Fin 4)).card = 2 by decide,
      show ({0, 3} : Finset (Fin 4)).card = 2 by decide,
      show ({1, 2} : Finset (Fin 4)).card = 2 by decide,
      show ({1, 3} : Finset (Fin 4)).card = 2 by decide,
      show ({2, 3} : Finset (Fin 4)).card = 2 by decide,
      show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide,
      show ({0, 1, 3} : Finset (Fin 4)).card = 3 by decide,
      show ({0, 2, 3} : Finset (Fin 4)).card = 3 by decide,
      show ({1, 2, 3} : Finset (Fin 4)).card = 3 by decide,
      show ({0, 1, 2, 3} : Finset (Fin 4)).card = 4 by decide,
      hv0, hv1, hv2, hv3,
      show Even 0 by decide, show Even 2 by decide, show Even 4 by decide,
      show ¬Even 1 by decide, show ¬Even 3 by decide, ite_true, ite_false,
      div_eq_mul_inv, mul_inv]
    ring

private lemma cpow_quotient_8_eq_split {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ s : ℂ}
    (ha₁ : ‖a₁‖ < 1) (ha₂ : ‖a₂‖ < 1) (ha₃ : ‖a₃‖ < 1) (ha₄ : ‖a₄‖ < 1)
    (hb₁ : ‖b₁‖ < 1) (hb₂ : ‖b₂‖ < 1) (hb₃ : ‖b₃‖ < 1) (hb₄ : ‖b₄‖ < 1)
    (him : |(Complex.log (1 - a₁) + Complex.log (1 - a₂) + Complex.log (1 - a₃) +
      Complex.log (1 - a₄) - Complex.log (1 - b₁) - Complex.log (1 - b₂) -
      Complex.log (1 - b₃) - Complex.log (1 - b₄)).im| < Real.pi) :
    (((1 - a₁) * (1 - a₂) * (1 - a₃) * (1 - a₄)) /
      ((1 - b₁) * (1 - b₂) * (1 - b₃) * (1 - b₄))) ^ s =
      ((1 - a₁) ^ s * (1 - a₂) ^ s * (1 - a₃) ^ s * (1 - a₄) ^ s) /
        ((1 - b₁) ^ s * (1 - b₂) ^ s * (1 - b₃) ^ s * (1 - b₄) ^ s) := by
  set L : ℂ := Complex.log (1 - a₁) + Complex.log (1 - a₂) + Complex.log (1 - a₃) +
    Complex.log (1 - a₄) - Complex.log (1 - b₁) - Complex.log (1 - b₂) -
    Complex.log (1 - b₃) - Complex.log (1 - b₄)
  have hexpL : Complex.exp L = ((1 - a₁) * (1 - a₂) * (1 - a₃) * (1 - a₄)) /
      ((1 - b₁) * (1 - b₂) * (1 - b₃) * (1 - b₄)) := by
    simp only [L, Complex.exp_sub, Complex.exp_add,
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one ha₁),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one ha₂),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one ha₃),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one ha₄),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hb₁),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hb₂),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hb₃),
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hb₄)]
    field_simp [one_sub_ne_zero_of_norm_lt_one hb₁, one_sub_ne_zero_of_norm_lt_one hb₂,
      one_sub_ne_zero_of_norm_lt_one hb₃, one_sub_ne_zero_of_norm_lt_one hb₄]
  have hne : ((1 - a₁) * (1 - a₂) * (1 - a₃) * (1 - a₄)) /
      ((1 - b₁) * (1 - b₂) * (1 - b₃) * (1 - b₄)) ≠ 0 := hexpL ▸ Complex.exp_ne_zero L
  rw [Complex.cpow_def_of_ne_zero hne, ← hexpL,
    Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le]
  simp only [L, add_mul, sub_mul, Complex.exp_add, Complex.exp_sub,
    cexp_log_one_sub_mul ha₁, cexp_log_one_sub_mul ha₂, cexp_log_one_sub_mul ha₃,
    cexp_log_one_sub_mul ha₄, cexp_log_one_sub_mul hb₁, cexp_log_one_sub_mul hb₂,
    cexp_log_one_sub_mul hb₃, cexp_log_one_sub_mul hb₄, div_eq_mul_inv, mul_inv]
  ring

/-- Combined two-quotient `5D` square-hyperpyramid VPV closed form on `‖v‖, ‖w‖, ‖x‖, ‖y‖ < 1`,
`‖z‖ ≤ 1/4`. -/
theorem tprod_posNonnegStrict5D_eq_cpow_of_norm_le {v w x y z : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ ≤ 1 / 4) :
    let s : ℂ := ((1 - v) * (1 - w) * (1 - x) * (1 - y))⁻¹
    (∏' p : {p : ℕ × ℕ × ℕ × ℕ × ℕ //
        p.1 < p.2.2.2.2 ∧ p.2.1 < p.2.2.2.2 ∧ p.2.2.1 < p.2.2.2.2 ∧ p.2.2.2.1 < p.2.2.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 (Nat.gcd p.2.2.2.1 p.2.2.2.2))) = 1},
        ((1 - v ^ p.1.1 * w ^ p.1.2.1 * x ^ p.1.2.2.1 * y ^ p.1.2.2.2.1 *
          z ^ p.1.2.2.2.2)⁻¹) ^ (p.1.2.2.2.2 : ℂ)⁻¹) =
      (((1 - v * z) * (1 - w * z) * (1 - x * z) * (1 - y * z)) /
        ((1 - z) * (1 - v * w * z) * (1 - v * x * z) * (1 - v * y * z))) ^ s *
      (((1 - v * w * x * z) * (1 - v * w * y * z) * (1 - v * x * y * z) *
          (1 - w * x * y * z)) /
        ((1 - w * x * z) * (1 - w * y * z) * (1 - x * y * z) *
          (1 - v * w * x * y * z))) ^ s := by
  intro s
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have hle1 : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖u * z‖ ≤ 1 / 4 := fun u hu ↦ by
    rw [norm_mul]; exact (mul_le_mul hu hz (norm_nonneg z) zero_le_one).trans_eq (one_mul _)
  have hm2 : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a * b‖ ≤ 1 := fun a b ha hb ↦ by
    rw [norm_mul]; exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hm3 : ∀ a b c : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖a * b * c‖ ≤ 1 :=
    fun a b c ha hb hc ↦ hm2 (a * b) c (hm2 a b ha hb) hc
  have hm4 : ‖v * w * x * y‖ ≤ 1 := hm2 (v * w * x) y (hm3 v w x hv.le hw.le hx.le) hy.le
  have hlt1 : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖u * z‖ < 1 := fun u hu ↦
    lt_of_le_of_lt (hle1 u hu) (by norm_num)
  rw [tprod_posNonnegStrict5D_eq_split_cpow hv hw hx hy hz1]
  rw [← cpow_quotient_8_eq_split (hlt1 v hv.le) (hlt1 w hw.le) (hlt1 x hx.le) (hlt1 y hy.le) hz1
    (hlt1 _ (hm2 v w hv.le hw.le)) (hlt1 _ (hm2 v x hv.le hx.le)) (hlt1 _ (hm2 v y hv.le hy.le))
    (abs_im_sum8_lt_pi (hle1 v hv.le) (hle1 w hw.le) (hle1 x hx.le) (hle1 y hy.le) hz
      (hle1 _ (hm2 v w hv.le hw.le)) (hle1 _ (hm2 v x hv.le hx.le))
      (hle1 _ (hm2 v y hv.le hy.le)))]
  rw [← cpow_quotient_8_eq_split (hlt1 _ (hm3 v w x hv.le hw.le hx.le))
    (hlt1 _ (hm3 v w y hv.le hw.le hy.le)) (hlt1 _ (hm3 v x y hv.le hx.le hy.le))
    (hlt1 _ (hm3 w x y hw.le hx.le hy.le)) (hlt1 _ (hm2 w x hw.le hx.le))
    (hlt1 _ (hm2 w y hw.le hy.le)) (hlt1 _ (hm2 x y hx.le hy.le)) (hlt1 _ hm4)
    (abs_im_sum8_lt_pi (hle1 _ (hm3 v w x hv.le hw.le hx.le))
      (hle1 _ (hm3 v w y hv.le hw.le hy.le)) (hle1 _ (hm3 v x y hv.le hx.le hy.le))
      (hle1 _ (hm3 w x y hw.le hx.le hy.le)) (hle1 _ (hm2 w x hw.le hx.le))
      (hle1 _ (hm2 w y hw.le hy.le)) (hle1 _ (hm2 x y hx.le hy.le)) (hle1 _ hm4))]

/-- Combined two-quotient `5D` square-hyperpyramid VPV closed form on all real
`v, w, x, y, z ∈ (-1, 1)`. -/
theorem tprod_posNonnegStrict5D_eq_cpow_real {v w x y z : ℝ} (hv : |v| < 1) (hw : |w| < 1)
    (hx : |x| < 1) (hy : |y| < 1) (hz : |z| < 1) :
    let s : ℂ := ((1 - (v : ℂ)) * (1 - w) * (1 - x) * (1 - y))⁻¹
    (∏' p : {p : ℕ × ℕ × ℕ × ℕ × ℕ //
        p.1 < p.2.2.2.2 ∧ p.2.1 < p.2.2.2.2 ∧ p.2.2.1 < p.2.2.2.2 ∧ p.2.2.2.1 < p.2.2.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 (Nat.gcd p.2.2.2.1 p.2.2.2.2))) = 1},
        ((1 - (v : ℂ) ^ p.1.1 * (w : ℂ) ^ p.1.2.1 * (x : ℂ) ^ p.1.2.2.1 *
          (y : ℂ) ^ p.1.2.2.2.1 * (z : ℂ) ^ p.1.2.2.2.2)⁻¹) ^ (p.1.2.2.2.2 : ℂ)⁻¹) =
      (((1 - (v : ℂ) * z) * (1 - w * z) * (1 - x * z) * (1 - y * z)) /
        ((1 - z) * (1 - v * w * z) * (1 - v * x * z) * (1 - v * y * z))) ^ s *
      (((1 - (v : ℂ) * w * x * z) * (1 - v * w * y * z) * (1 - v * x * y * z) *
          (1 - w * x * y * z)) /
        ((1 - w * x * z) * (1 - w * y * z) * (1 - x * y * z) *
          (1 - v * w * x * y * z))) ^ s := by
  intro s
  have him0 : ∀ {r : ℝ}, |r| < 1 → (Complex.log (1 - (r : ℂ))).im = 0 := fun {r} hr ↦ by
    have hr1 : 0 < 1 - r := sub_pos.mpr (abs_lt.mp hr).2
    rw [Complex.log_im, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.arg_ofReal_of_nonneg hr1.le]
  have habs_mul : ∀ {a b : ℝ}, |a| < 1 → |b| < 1 → |a * b| < 1 := fun {a b} ha hb ↦ by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have hnorm : ∀ {r : ℝ}, |r| < 1 → ‖(r : ℂ)‖ < 1 := fun hr ↦ by simpa using hr
  have hvz := habs_mul hv hz; have hwz := habs_mul hw hz; have hxz := habs_mul hx hz
  have hyz := habs_mul hy hz; have hvwz := habs_mul (habs_mul hv hw) hz
  have hvxz := habs_mul (habs_mul hv hx) hz; have hvyz := habs_mul (habs_mul hv hy) hz
  have hwxz := habs_mul (habs_mul hw hx) hz; have hwyz := habs_mul (habs_mul hw hy) hz
  have hxyz := habs_mul (habs_mul hx hy) hz
  have hvwxz := habs_mul (habs_mul (habs_mul hv hw) hx) hz
  have hvwyz := habs_mul (habs_mul (habs_mul hv hw) hy) hz
  have hvxyz := habs_mul (habs_mul (habs_mul hv hx) hy) hz
  have hwxyz := habs_mul (habs_mul (habs_mul hw hx) hy) hz
  have hvwxyz := habs_mul (habs_mul (habs_mul (habs_mul hv hw) hx) hy) hz
  rw [tprod_posNonnegStrict5D_eq_split_cpow (hnorm hv) (hnorm hw) (hnorm hx) (hnorm hy) (hnorm hz)]
  simp only [← Complex.ofReal_mul]
  rw [← cpow_quotient_8_eq_split (hnorm hvz) (hnorm hwz) (hnorm hxz) (hnorm hyz) (hnorm hz)
    (hnorm hvwz) (hnorm hvxz) (hnorm hvyz) (by
      have h0 : (Complex.log (1 - ((v * z : ℝ) : ℂ)) + Complex.log (1 - ((w * z : ℝ) : ℂ)) +
          Complex.log (1 - ((x * z : ℝ) : ℂ)) + Complex.log (1 - ((y * z : ℝ) : ℂ)) -
          Complex.log (1 - (z : ℂ)) - Complex.log (1 - ((v * w * z : ℝ) : ℂ)) -
          Complex.log (1 - ((v * x * z : ℝ) : ℂ)) -
          Complex.log (1 - ((v * y * z : ℝ) : ℂ))).im = 0 := by
        simp only [Complex.add_im, Complex.sub_im]
        rw [him0 hvz, him0 hwz, him0 hxz, him0 hyz, him0 hz, him0 hvwz, him0 hvxz, him0 hvyz]; ring
      rw [h0, abs_zero]; exact Real.pi_pos)]
  rw [← cpow_quotient_8_eq_split (hnorm hvwxz) (hnorm hvwyz) (hnorm hvxyz) (hnorm hwxyz)
    (hnorm hwxz) (hnorm hwyz) (hnorm hxyz) (hnorm hvwxyz) (by
      have h0 : (Complex.log (1 - ((v * w * x * z : ℝ) : ℂ)) +
          Complex.log (1 - ((v * w * y * z : ℝ) : ℂ)) +
          Complex.log (1 - ((v * x * y * z : ℝ) : ℂ)) +
          Complex.log (1 - ((w * x * y * z : ℝ) : ℂ)) -
          Complex.log (1 - ((w * x * z : ℝ) : ℂ)) - Complex.log (1 - ((w * y * z : ℝ) : ℂ)) -
          Complex.log (1 - ((x * y * z : ℝ) : ℂ)) -
          Complex.log (1 - ((v * w * x * y * z : ℝ) : ℂ))).im = 0 := by
        simp only [Complex.add_im, Complex.sub_im]
        rw [him0 hvwxz, him0 hvwyz, him0 hvxyz, him0 hwxyz, him0 hwxz, him0 hwyz, him0 hxyz,
          him0 hvwxyz]; ring
      rw [h0, abs_zero]; exact Real.pi_pos)]

/-- `5D` square-hyperpyramid VPV product Hessenberg determinant Taylor expansion via
`campbellExpMatrix` on `‖v‖, ‖w‖, ‖x‖, ‖y‖ ≤ 1`, `‖z‖ < 1`. -/
theorem tprod_posNonnegStrict5D_eq_tsum_campbellExp {v w x y z : ℂ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ < 1) :
    (∏' p : {p : ℕ × ℕ × ℕ × ℕ × ℕ //
        p.1 < p.2.2.2.2 ∧ p.2.1 < p.2.2.2.2 ∧ p.2.2.1 < p.2.2.2.2 ∧ p.2.2.2.1 < p.2.2.2.2 ∧
          Nat.gcd p.1 (Nat.gcd p.2.1 (Nat.gcd p.2.2.1 (Nat.gcd p.2.2.2.1 p.2.2.2.2))) = 1},
        ((1 - v ^ p.1.1 * w ^ p.1.2.1 * x ^ p.1.2.2.1 * y ^ p.1.2.2.2.1 *
          z ^ p.1.2.2.2.2)⁻¹) ^ (p.1.2.2.2.2 : ℂ)⁻¹) =
      ∑' m : ℕ,
        (campbellExpMatrix (hyperpyramidKernel ![v, w, x, y]) m).det / (m ! : ℂ) * z ^ m := by
  have ht := tprod_posNonnegStrictPyramid_eq_tsum_campbellExp (n := 4) (q := ![v, w, x, y])
    (fun i ↦ by fin_cases i <;> assumption) hz
  rw [← posNonnegStrict5DVPVEquiv.symm.tprod_eq] at ht
  refine Eq.trans ?_ ht
  refine tprod_congr fun p ↦ ?_
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, mul_assoc]
  rfl

end Section5_ND

end Papers.arxiv_2309_16094
