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

public import Papers.arxiv_2309_16094.AnalyticProductsPosCore

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# Positive-Triangle `y = 1/2` and `z = 1/2` Taylor Series Expansions

This module formalizes the compiled Taylor series expansions in Section 3 (and Section 6) of
Geoffrey B. Campbell's *Visible Point Vector Partition Identities for Hyperpyramid Lattices*
(`arXiv:2309.16094`), proved in Lean with standard Lean axioms:

* `posLe2DHalfAltKernel`, `hasSum_posLe2D_one_add_half_campbellExp`,
  `posLe2D_one_add_half_coeffs_0_to_5`, `tprod_posLe2D_one_add_half_eq_poly_add_tsum`:
  for `‖z‖ < 1`, the positive-sign `y = 1/2` triangle product (`main.tex` line 614)
  `∏_{1 ≤ j ≤ k, gcd(j,k)=1} (1 + z^k / 2^j)^{1/k}` equals
  `∑_{m ≥ 0} (campbellExpMatrix posLe2DHalfAltKernel m).det / m! * z^m`
  `= 1 + z/2 + z^2/4 + 3z^3/8 + z^4/4 + 5z^5/16 + ...`.
* `posLe2DHalfZAltKernel`, `hasSum_posLe2D_one_add_half_z_campbellExp`,
  `posLe2D_one_add_half_z_coeffs_0_to_5`, `tprod_posLe2D_one_add_half_z_eq_poly_add_tsum`:
  for `‖y‖ < 2`, the positive-sign `z = 1/2` `(j, k)`-product (`main.tex` lines 823, 1652)
  `∏_{1 ≤ j ≤ k, gcd(j,k)=1} (1 + y^j / 2^k)^{1/j}` equals
  `∑_{m ≥ 0} (campbellExpMatrix posLe2DHalfZAltKernel m).det / m! * y^m`
  `= 1 + y + 5y^2/12 + y^3/6 + 11y^4/144 + 5y^5/144 + ...`.
-/

@[expose] public section

namespace Papers.arxiv_2309_16094

open Finset Filter
open scoped BigOperators Nat Real Topology

section PosHalfTaylorSeries

private lemma posHalf_one_sub_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 - w).re := by
  have h := abs_le.mp (Complex.abs_re_le_norm w)
  linarith [h.1, h.2, Complex.sub_re 1 w, Complex.one_re]

private lemma posHalf_one_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := fun h0 ↦ by
  have h := posHalf_one_sub_re_pos hw
  rw [h0, Complex.zero_re] at h
  exact lt_irrefl 0 h

private lemma posHalf_cpow_div_eq_exp_sub {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (s : ℂ) :
    (a / b) ^ s = Complex.exp (s * (Complex.log a - Complex.log b)) := by
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha; exact lt_irrefl 0 ha
  have hb0 : b ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hb; exact lt_irrefl 0 hb
  have hq0 : a / b ≠ 0 := div_ne_zero ha0 hb0
  have ha_arg : |a.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have hb_arg : |b⁻¹.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl
      (Complex.inv_re b ▸ div_pos hb (Complex.normSq_pos.mpr hb0)))
  rw [Complex.cpow_def_of_ne_zero hq0, div_eq_mul_inv,
    Complex.log_mul ha0 (inv_ne_zero hb0) ⟨by linarith [abs_lt.mp ha_arg, abs_lt.mp hb_arg],
      by linarith [abs_lt.mp ha_arg, abs_lt.mp hb_arg]⟩,
    Complex.log_inv b (fun hpi ↦ by
      have := Complex.arg_eq_pi_iff.mp hpi; linarith [this.1]),
    ← sub_eq_add_neg, mul_comm]

/-- Campbell logarithmic kernel for the `y = 1/2` alternating positive-triangle product
`∏_{1 ≤ j ≤ k, gcd(j,k)=1} (1 + z^k / 2^j)^{1/k}`. -/
noncomputable def posLe2DHalfAltKernel (k : ℕ) : ℂ :=
  if k = 0 then 0
  else if k % 2 = 0 then (3⁻¹ : ℂ) * (1 - (1 / 2 : ℂ) ^ k)
  else 1 - (1 / 2 : ℂ) ^ k

theorem posLe2DHalfAltKernel_def (k : ℕ) :
    posLe2DHalfAltKernel k =
      if k = 0 then 0
      else if k % 2 = 0 then (3⁻¹ : ℂ) * (1 - (1 / 2 : ℂ) ^ k)
      else 1 - (1 / 2 : ℂ) ^ k := rfl

@[simp]
theorem posLe2DHalfAltKernel_zero : posLe2DHalfAltKernel 0 = 0 := rfl

@[simp]
theorem posLe2DHalfAltKernel_succ (k : ℕ) :
    posLe2DHalfAltKernel (k + 1) =
      if (k + 1) % 2 = 0 then (3⁻¹ : ℂ) * (1 - (1 / 2 : ℂ) ^ (k + 1))
      else 1 - (1 / 2 : ℂ) ^ (k + 1) := by
  rw [posLe2DHalfAltKernel_def, ite_eq_right (Nat.succ_ne_zero k)]

private lemma norm_posLe2DHalfAltKernel_le (k : ℕ) :
    ‖posLe2DHalfAltKernel (k + 1)‖ ≤ 2 * (1 : ℝ) ^ (k + 1) := by
  rw [one_pow, mul_one]
  have h12 : ‖1 - (1 / 2 : ℂ) ^ (k + 1)‖ ≤ 2 := by
    calc ‖1 - (1 / 2 : ℂ) ^ (k + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖(1 / 2 : ℂ) ^ (k + 1)‖ := norm_sub_le _ _
      _ = 1 + (1 / 2 : ℝ) ^ (k + 1) := by simp [norm_pow]
      _ ≤ 1 + 1 := add_le_add_right (pow_le_one₀ (by positivity) (by norm_num)) 1
      _ = 2 := by norm_num
  rw [posLe2DHalfAltKernel_succ]
  split_ifs
  · rw [norm_mul, show ‖(3⁻¹ : ℂ)‖ = (1 / 3 : ℝ) by norm_num]; linarith
  · exact h12

/-- **Campbell determinant Taylor series for `y = 1/2` (`main.tex` line 614).**
For `‖z‖ < 1`, `∏_{1 ≤ j ≤ k, gcd(j,k)=1} (1 + z^k / 2^j)^{1/k}` has convergent Taylor series
`∑_{m ≥ 0} (campbellExpMatrix posLe2DHalfAltKernel m).det / m! * z^m`. -/
theorem hasSum_posLe2D_one_add_half_campbellExp {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ (campbellExpMatrix posLe2DHalfAltKernel m).det / (m ! : ℂ) * z ^ m)
      (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 + z ^ p.1.2 / 2 ^ p.1.1) ^ (p.1.2 : ℂ)⁻¹) := by
  have hz2 : ‖z / 2‖ < 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have hzsq : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  have hzsq4 : ‖z ^ 2 / 4‖ < 1 := by
    rw [norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]; nlinarith [norm_nonneg z]
  have hcamp := hasSum_campbellExp_of_geom_bound (g := posLe2DHalfAltKernel) (C := 2) (B := 1)
    one_pos norm_posLe2DHalfAltKernel_le (by simpa using hz)
  have hs1 := Complex.hasSum_taylorSeries_neg_log' hz
  have hs2 := Complex.hasSum_taylorSeries_neg_log' hz2
  have hs3 := Complex.hasSum_taylorSeries_neg_log' hzsq
  have hs4 := Complex.hasSum_taylorSeries_neg_log' hzsq4
  let g_even : ℕ → ℂ := fun k ↦
    if (k + 1) % 2 = 0 then
      (3⁻¹ : ℂ) * (((z ^ 2) ^ ((k + 1) / 2) / (((k + 1) / 2 : ℕ) : ℂ)) -
        ((z ^ 2 / 4) ^ ((k + 1) / 2) / (((k + 1) / 2 : ℕ) : ℂ)))
    else 0
  have heven : HasSum g_even
      ((3⁻¹ : ℂ) * (-Complex.log (1 - z ^ 2) - -Complex.log (1 - z ^ 2 / 4))) := by
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by
      dsimp only at h; omega
    rw [← hinj.hasSum_iff (f := g_even) (fun k hk ↦ by
      rw [Set.mem_range, not_exists] at hk
      dsimp [g_even]; split_ifs with hmod
      · exact False.elim (hk ((k + 1) / 2 - 1) (by omega))
      · rfl)]
    refine ((hs3.sub hs4).mul_left (3⁻¹ : ℂ)).congr_fun fun m ↦ ?_
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    simp [g_even, hdiv, hmod, Nat.cast_add_one]
  have hterm : ∀ k : ℕ,
      posLe2DHalfAltKernel (k + 1) * z ^ (k + 1) / (k + 1 : ℂ) =
        (z ^ (k + 1) / (k + 1 : ℂ) - (z / 2) ^ (k + 1) / (k + 1 : ℂ)) - g_even k := by
    intro k
    rw [posLe2DHalfAltKernel_succ, div_pow, show (2 : ℂ) ^ (k + 1) = ((1 / 2 : ℂ) ^ (k + 1))⁻¹ by
      rw [one_div, inv_pow, inv_inv], div_inv_eq_mul]
    dsimp [g_even]
    split_ifs with hmod
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k + 1 = 2 * (m + 1) := ⟨(k + 1) / 2 - 1, by omega⟩
      have hdiv : (k + 1) / 2 = m + 1 := by omega
      have hmC : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [hdiv, ← Nat.cast_add_one (R := ℂ) k, hm]
      have hzpow : (z ^ 2) ^ (m + 1) = z ^ (2 * (m + 1)) := by rw [← pow_mul]
      have hz4pow : (z ^ 2 / 4) ^ (m + 1) = z ^ (2 * (m + 1)) * (1 / 2 : ℂ) ^ (2 * (m + 1)) := by
        rw [div_pow, hzpow, show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, one_div, inv_pow,
          div_eq_mul_inv]
      rw [hzpow, hz4pow]; push_cast
      field_simp [hmC]; ring
    · ring
  have htsum : (∑' k : ℕ, posLe2DHalfAltKernel (k + 1) * z ^ (k + 1) / (k + 1 : ℂ)) =
      (-Complex.log (1 - z) - -Complex.log (1 - z / 2)) -
        (3⁻¹ : ℂ) * (-Complex.log (1 - z ^ 2) - -Complex.log (1 - z ^ 2 / 4)) :=
    (((hs1.sub hs2).sub heven).congr_fun hterm).tsum_eq
  rw [tprod_posLe2D_one_add_half hz]
  rw [htsum] at hcamp
  refine hcamp.trans_eq ?_
  have hexp1 : Complex.exp (-Complex.log (1 - z) - -Complex.log (1 - z / 2)) =
      (1 - z / 2) / (1 - z) := by
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, Complex.exp_sub,
      Complex.exp_log (posHalf_one_sub_ne_zero hz2), Complex.exp_log (posHalf_one_sub_ne_zero hz)]
  have hexp2 : Complex.exp (-((3⁻¹ : ℂ) * (-Complex.log (1 - z ^ 2) -
        -Complex.log (1 - z ^ 2 / 4)))) =
      ((1 - z ^ 2) / (1 - z ^ 2 / 4)) ^ (3⁻¹ : ℂ) := by
    rw [posHalf_cpow_div_eq_exp_sub (posHalf_one_sub_re_pos hzsq) (posHalf_one_sub_re_pos hzsq4)]
    congr 1; ring
  rw [sub_eq_add_neg, Complex.exp_add, hexp1, hexp2]

/-- Exact degree-5 Campbell Taylor coefficients `1, 1/2, 1/4, 3/8, 1/4, 5/16` (`main.tex` line 614)
for `∏_{1 ≤ j ≤ k, gcd(j,k)=1} (1 + z^k / 2^j)^{1/k}`. -/
theorem posLe2D_one_add_half_coeffs_0_to_5 :
    let c : Fin 6 → ℂ := ![1, 1 / 2, 1 / 4, 3 / 8, 1 / 4, 5 / 16]
    ∀ m : Fin 6,
      (campbellExpMatrix posLe2DHalfAltKernel m.1).det / ((m.1)! : ℂ) = c m := by
  intro c m
  let cN : ℕ → ℂ := fun k ↦ if hk : k < 6 then c ⟨k, hk⟩ else 0
  let gV : Fin 5 → ℂ := ![1 / 2, 1 / 4, 7 / 8, 5 / 16, 31 / 32]
  have hg : ∀ k (hk : k < 5), posLe2DHalfAltKernel (k + 1) = gV ⟨k, hk⟩ := by
    intro k hk
    interval_cases k <;> (rw [posLe2DHalfAltKernel_succ]; dsimp [gV]; norm_num)
  have hrec : ∀ (j : ℕ), j < 5 →
      ((j : ℂ) + 1) * cN (j + 1) =
        ∑ i ∈ Finset.range (j + 1), posLe2DHalfAltKernel (j - i + 1) * cN i := by
    intro j hj
    interval_cases j <;>
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        repeat' rw [hg _ (by omega)]
        dsimp [cN, c, gV]; norm_num
  have hdet := det_campbellExpMatrix_eq_of_rec_one (g := posLe2DHalfAltKernel) (c := cN)
    (n := m.1) (by dsimp [cN, c]) (fun j hj ↦ hrec j (lt_of_lt_of_le hj (by omega)))
  have hfac : ((m.1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hdet, mul_div_cancel_left₀ _ hfac]
  simp [cN, m.2]

/-- Explicit degree-5 partial-sum Taylor expansion (`main.tex` line 614) for
`∏_{1 ≤ j ≤ k, gcd(j,k)=1} (1 + z^k / 2^j)^{1/k}` on `‖z‖ < 1`. -/
theorem tprod_posLe2D_one_add_half_eq_poly_add_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 + z ^ p.1.2 / 2 ^ p.1.1) ^ (p.1.2 : ℂ)⁻¹) =
      1 + z / 2 + z ^ 2 / 4 + 3 * z ^ 3 / 8 + z ^ 4 / 4 + 5 * z ^ 5 / 16 +
        ∑' m : ℕ, (campbellExpMatrix posLe2DHalfAltKernel (m + 6)).det / ((m + 6)! : ℂ) *
          z ^ (m + 6) := by
  have hs := hasSum_posLe2D_one_add_half_campbellExp hz
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add 6]
  have hc := posLe2D_one_add_half_coeffs_0_to_5
  have hc0 : (campbellExpMatrix posLe2DHalfAltKernel 0).det / ((0 : ℕ)! : ℂ) = 1 := hc 0
  have hc1 : (campbellExpMatrix posLe2DHalfAltKernel 1).det / ((1 : ℕ)! : ℂ) = 1 / 2 := hc 1
  have hc2 : (campbellExpMatrix posLe2DHalfAltKernel 2).det / ((2 : ℕ)! : ℂ) = 1 / 4 := hc 2
  have hc3 : (campbellExpMatrix posLe2DHalfAltKernel 3).det / ((3 : ℕ)! : ℂ) = 3 / 8 := hc 3
  have hc4 : (campbellExpMatrix posLe2DHalfAltKernel 4).det / ((4 : ℕ)! : ℂ) = 1 / 4 := hc 4
  have hc5 : (campbellExpMatrix posLe2DHalfAltKernel 5).det / ((5 : ℕ)! : ℂ) = 5 / 16 := hc 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hc0, hc1, hc2, hc3, hc4, hc5]
  ring

/-- Campbell logarithmic kernel for the `z = 1/2` alternating `(j, k)`-product
`∏_{1 ≤ j ≤ k, gcd(j,k)=1} (1 + y^j / 2^k)^{1/j}` (`main.tex` lines 823, 1652). -/
noncomputable def posLe2DHalfZAltKernel (k : ℕ) : ℂ :=
  if k = 0 then 0
  else if k % 2 = 0 then (-2 / 3 : ℂ) * (1 / 2 : ℂ) ^ k
  else 2 * (1 / 2 : ℂ) ^ k

theorem posLe2DHalfZAltKernel_def (k : ℕ) :
    posLe2DHalfZAltKernel k =
      if k = 0 then 0
      else if k % 2 = 0 then (-2 / 3 : ℂ) * (1 / 2 : ℂ) ^ k
      else 2 * (1 / 2 : ℂ) ^ k := rfl

@[simp]
theorem posLe2DHalfZAltKernel_zero : posLe2DHalfZAltKernel 0 = 0 := rfl

@[simp]
theorem posLe2DHalfZAltKernel_succ (k : ℕ) :
    posLe2DHalfZAltKernel (k + 1) =
      if (k + 1) % 2 = 0 then (-2 / 3 : ℂ) * (1 / 2 : ℂ) ^ (k + 1)
      else 2 * (1 / 2 : ℂ) ^ (k + 1) := by
  rw [posLe2DHalfZAltKernel_def, ite_eq_right (Nat.succ_ne_zero k)]

private lemma norm_posLe2DHalfZAltKernel_le (k : ℕ) :
    ‖posLe2DHalfZAltKernel (k + 1)‖ ≤ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
  rw [posLe2DHalfZAltKernel_succ]
  split_ifs
  · rw [norm_mul, norm_pow, show ‖(-2 / 3 : ℂ)‖ = (2 / 3 : ℝ) by norm_num,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]

/-- **Campbell determinant Taylor series for `z = 1/2` (`main.tex` lines 823, 1652).**
For `‖y‖ < 2`, `∏_{1 ≤ j ≤ k, gcd(j,k)=1} (1 + y^j / 2^k)^{1/j}` has convergent Taylor series
`∑_{m ≥ 0} (campbellExpMatrix posLe2DHalfZAltKernel m).det / m! * y^m`. -/
theorem hasSum_posLe2D_one_add_half_z_campbellExp {y : ℂ} (hy : ‖y‖ < 2) :
    HasSum (fun m : ℕ ↦ (campbellExpMatrix posLe2DHalfZAltKernel m).det / (m ! : ℂ) * y ^ m)
      (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 + y ^ p.1.1 / 2 ^ p.1.2) ^ (p.1.1 : ℂ)⁻¹) := by
  have hy2 : ‖y / 2‖ < 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have hysq4 : ‖y ^ 2 / 4‖ < 1 := by
    rw [norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]; nlinarith [norm_nonneg y]
  have hcamp := hasSum_campbellExp_of_geom_bound (g := posLe2DHalfZAltKernel) (C := 2)
    (B := 1 / 2) (by norm_num) norm_posLe2DHalfZAltKernel_le (by simpa using hy)
  have hs1 := (Complex.hasSum_taylorSeries_neg_log' hy2).mul_left (2 : ℂ)
  have hs2 := (Complex.hasSum_taylorSeries_neg_log' hysq4).mul_left (4 / 3 : ℂ)
  let g_even : ℕ → ℂ := fun k ↦
    if (k + 1) % 2 = 0 then
      (4 / 3 : ℂ) * ((y ^ 2 / 4) ^ ((k + 1) / 2) / (((k + 1) / 2 : ℕ) : ℂ))
    else 0
  have heven : HasSum g_even ((4 / 3 : ℂ) * -Complex.log (1 - y ^ 2 / 4)) := by
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by
      dsimp only at h; omega
    rw [← hinj.hasSum_iff (f := g_even) (fun k hk ↦ by
      rw [Set.mem_range, not_exists] at hk
      dsimp [g_even]; split_ifs with hmod
      · exact False.elim (hk ((k + 1) / 2 - 1) (by omega))
      · rfl)]
    refine hs2.congr_fun fun m ↦ ?_
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    simp [g_even, hdiv, hmod, Nat.cast_add_one]
  have hterm : ∀ k : ℕ,
      posLe2DHalfZAltKernel (k + 1) * y ^ (k + 1) / (k + 1 : ℂ) =
        2 * ((y / 2) ^ (k + 1) / (k + 1 : ℂ)) - g_even k := by
    intro k
    rw [posLe2DHalfZAltKernel_succ, div_pow, show (2 : ℂ) ^ (k + 1) = ((1 / 2 : ℂ) ^ (k + 1))⁻¹ by
      rw [one_div, inv_pow, inv_inv], div_inv_eq_mul]
    dsimp [g_even]
    split_ifs with hmod
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k + 1 = 2 * (m + 1) := ⟨(k + 1) / 2 - 1, by omega⟩
      have hdiv : (k + 1) / 2 = m + 1 := by omega
      have hmC : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [hdiv, ← Nat.cast_add_one (R := ℂ) k, hm]
      have hy4pow : (y ^ 2 / 4) ^ (m + 1) = y ^ (2 * (m + 1)) * (1 / 2 : ℂ) ^ (2 * (m + 1)) := by
        rw [div_pow, ← pow_mul, show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, one_div, inv_pow,
          div_eq_mul_inv]
      rw [hy4pow]; push_cast
      field_simp [hmC]; ring
    · ring
  have htsum : (∑' k : ℕ, posLe2DHalfZAltKernel (k + 1) * y ^ (k + 1) / (k + 1 : ℂ)) =
      2 * -Complex.log (1 - y / 2) - (4 / 3 : ℂ) * -Complex.log (1 - y ^ 2 / 4) :=
    ((hs1.sub heven).congr_fun hterm).tsum_eq
  rw [(tprod_posLe2D_one_add_half_z hy).1]
  rw [htsum] at hcamp
  have hexp1 : Complex.exp (-(2 * Complex.log (1 - y / 2))) = ((1 - y / 2) ^ 2)⁻¹ := by
    rw [Complex.exp_neg, show (2 : ℂ) * Complex.log (1 - y / 2) =
      Complex.log (1 - y / 2) + Complex.log (1 - y / 2) by ring, Complex.exp_add,
      Complex.exp_log (posHalf_one_sub_ne_zero hy2), sq]
  have hexp2 : Complex.exp ((4 / 3 : ℂ) * Complex.log (1 - y ^ 2 / 4)) =
      (1 - y ^ 2 / 4) ^ (4 / 3 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (posHalf_one_sub_ne_zero hysq4), mul_comm]
  have hsum_eq : Complex.exp (2 * -Complex.log (1 - y / 2) -
        (4 / 3 : ℂ) * -Complex.log (1 - y ^ 2 / 4)) =
      (1 - y ^ 2 / 4) ^ (4 / 3 : ℂ) / (1 - y / 2) ^ 2 := by
    rw [show 2 * -Complex.log (1 - y / 2) - (4 / 3 : ℂ) * -Complex.log (1 - y ^ 2 / 4) =
      (4 / 3 : ℂ) * Complex.log (1 - y ^ 2 / 4) + -(2 * Complex.log (1 - y / 2)) by ring,
      Complex.exp_add, hexp2, hexp1]
    exact (div_eq_mul_inv _ _).symm
  rwa [hsum_eq] at hcamp

/-- Exact degree-5 Campbell Taylor coefficients `1, 1, 5/12, 1/6, 11/144, 5/144`
(`main.tex` lines 823, 1652) for `∏_{1 ≤ j ≤ k, gcd(j,k)=1} (1 + y^j / 2^k)^{1/j}`. -/
theorem posLe2D_one_add_half_z_coeffs_0_to_5 :
    let c : Fin 6 → ℂ := ![1, 1, 5 / 12, 1 / 6, 11 / 144, 5 / 144]
    ∀ m : Fin 6,
      (campbellExpMatrix posLe2DHalfZAltKernel m.1).det / ((m.1)! : ℂ) = c m := by
  intro c m
  let cN : ℕ → ℂ := fun k ↦ if hk : k < 6 then c ⟨k, hk⟩ else 0
  let gV : Fin 5 → ℂ := ![1, -1 / 6, 1 / 4, -1 / 24, 1 / 16]
  have hg : ∀ k (hk : k < 5), posLe2DHalfZAltKernel (k + 1) = gV ⟨k, hk⟩ := by
    intro k hk
    interval_cases k <;> (rw [posLe2DHalfZAltKernel_succ]; dsimp [gV]; norm_num)
  have hrec : ∀ (j : ℕ), j < 5 →
      ((j : ℂ) + 1) * cN (j + 1) =
        ∑ i ∈ Finset.range (j + 1), posLe2DHalfZAltKernel (j - i + 1) * cN i := by
    intro j hj
    interval_cases j <;>
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        repeat' rw [hg _ (by omega)]
        dsimp [cN, c, gV]; norm_num
  have hdet := det_campbellExpMatrix_eq_of_rec_one (g := posLe2DHalfZAltKernel) (c := cN)
    (n := m.1) (by dsimp [cN, c]) (fun j hj ↦ hrec j (lt_of_lt_of_le hj (by omega)))
  have hfac : ((m.1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hdet, mul_div_cancel_left₀ _ hfac]
  simp [cN, m.2]

/-- Explicit degree-5 partial-sum Taylor expansion (`main.tex` lines 823, 1652) for
`∏_{1 ≤ j ≤ k, gcd(j,k)=1} (1 + y^j / 2^k)^{1/j}` on `‖y‖ < 2`. -/
theorem tprod_posLe2D_one_add_half_z_eq_poly_add_tsum {y : ℂ} (hy : ‖y‖ < 2) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 + y ^ p.1.1 / 2 ^ p.1.2) ^ (p.1.1 : ℂ)⁻¹) =
      1 + y + 5 * y ^ 2 / 12 + y ^ 3 / 6 + 11 * y ^ 4 / 144 + 5 * y ^ 5 / 144 +
        ∑' m : ℕ, (campbellExpMatrix posLe2DHalfZAltKernel (m + 6)).det / ((m + 6)! : ℂ) *
          y ^ (m + 6) := by
  have hs := hasSum_posLe2D_one_add_half_z_campbellExp hy
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add 6]
  have hc := posLe2D_one_add_half_z_coeffs_0_to_5
  have hc0 : (campbellExpMatrix posLe2DHalfZAltKernel 0).det / ((0 : ℕ)! : ℂ) = 1 := hc 0
  have hc1 : (campbellExpMatrix posLe2DHalfZAltKernel 1).det / ((1 : ℕ)! : ℂ) = 1 := hc 1
  have hc2 : (campbellExpMatrix posLe2DHalfZAltKernel 2).det / ((2 : ℕ)! : ℂ) = 5 / 12 := hc 2
  have hc3 : (campbellExpMatrix posLe2DHalfZAltKernel 3).det / ((3 : ℕ)! : ℂ) = 1 / 6 := hc 3
  have hc4 : (campbellExpMatrix posLe2DHalfZAltKernel 4).det / ((4 : ℕ)! : ℂ) = 11 / 144 := hc 4
  have hc5 : (campbellExpMatrix posLe2DHalfZAltKernel 5).det / ((5 : ℕ)! : ℂ) = 5 / 144 := hc 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hc0, hc1, hc2, hc3, hc4, hc5]
  ring

end PosHalfTaylorSeries

end Papers.arxiv_2309_16094
