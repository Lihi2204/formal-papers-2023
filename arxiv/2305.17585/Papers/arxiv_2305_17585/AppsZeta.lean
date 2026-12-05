module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, M. Milgram, "Curious
   multisection identities by index factorization", arXiv:2305.17585,
   https://arxiv.org/abs/2305.17585. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Papers.arxiv_2305_17585.AppsDieckmann
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8.4: Sums Involving `\zeta(k)`

Formalization of Section 8.4 (`main.tex:1396–1419`) of C. Vignat and M. Milgram,
*A curious multisection identity by index factorization* (`arXiv:2305.17585`), under standard Lean
axioms.

## Main declarations and source correspondence

- Master zeta–logarithm bridge: `hasSum_alt_pow_zeta_eq_log_tprod`.
- `\eqref{G1}` (`main.tex:1400–1403`): `hasSum_zeta_even_eq_log_prod_sin`.
- `\eqref{G2}` (`main.tex:1407–1410`): `hasSum_zeta_odd_eq_log_prod_sin_gamma`.
- `\eqref{St3x}` (`main.tex:1414–1417`): `hasSum_zeta_three_mul_of_cube`,
  `hasSum_zeta_three_mul`, `hasSum_zeta_three_mul_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_17585

open PaperLib

/-! ### Private Helpers -/

section Helpers

private lemma sum_range_odd (k : ℕ) : ∑ r ∈ Finset.range k, (2 * r + 1) = k ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma hasSum_log_one_add {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun p : ℕ ↦ (-1 : ℂ) ^ ((p + 1) + 1) * z ^ (p + 1) / ((p : ℂ) + 1))
      (Complex.log (1 + z)) := by
  have h2 := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_log hz)
  simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero] at h2
  exact h2.congr_fun fun p ↦ by push_cast; rfl

private lemma exp_two_pi_I_div_three_zeta :
    Complex.exp (2 * Complex.I * (Real.pi : ℂ) / 3) = -1 / 2 + Complex.I * Real.sqrt 3 / 2 ∧
    Complex.exp (4 * Complex.I * (Real.pi : ℂ) / 3) = -1 / 2 - Complex.I * Real.sqrt 3 / 2 := by
  constructor
  · rw [show 2 * Complex.I * (Real.pi : ℂ) / 3 = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  · rw [show 4 * Complex.I * (Real.pi : ℂ) / 3 = ((Real.pi / 3 + Real.pi : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring

end Helpers

/-! ### Section 8.4: A Sum Involving `\zeta(k)` -/

section Sec8_4

/-- Master zeta–logarithm bridge for `a(m) = 1 + x^n / m^n` (`n ≥ 2`, `‖x‖ < 1`):
`\sum_{j=1}^\infty (-1)^{j+1} x^{nj} \zeta(nj) / j = \ln(\prod_{m=1}^\infty (1 + x^n / m^n))`. -/
theorem hasSum_alt_pow_zeta_eq_log_tprod {n : ℕ} (hn : 2 ≤ n) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun j : ℕ ↦
      (-1 : ℂ) ^ ((j + 1) + 1) * x ^ (n * (j + 1)) *
        riemannZeta ((n * (j + 1) : ℕ) : ℂ) / ((j : ℂ) + 1))
      (Complex.log (∏' m : ℕ, (1 + x ^ n / ((m : ℂ) + 1) ^ n))) := by
  have hxn : ‖-(x ^ n)‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by omega)
  let F : ℕ × ℕ → ℂ := fun ⟨j, m⟩ ↦
    (-1 : ℂ) ^ ((j + 1) + 1) * (x ^ n / ((m : ℂ) + 1) ^ n) ^ (j + 1) / ((j : ℂ) + 1)
  have hsj : Summable (fun j : ℕ ↦ (‖x‖ ^ n) ^ (j + 1)) :=
    ((summable_geometric_of_lt_one (by positivity)
      (pow_lt_one₀ (n := n) (norm_nonneg x) hx (by omega))).mul_left (‖x‖ ^ n)).congr
      fun j ↦ by rw [pow_succ']
  have hsm : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2))).congr
      fun m ↦ by simp [Nat.cast_add, Nat.cast_one, one_div]
  have hF : Summable F := by
    refine (hsj.mul_of_nonneg hsm (fun _ ↦ by positivity) (fun _ ↦ by positivity)).of_norm_bounded
      fun ⟨j, m⟩ ↦ ?_
    dsimp only [F]
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
      norm_pow, norm_pow, show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hj1 : (1 : ℝ) ≤ ‖((j : ℂ) + 1)‖ := by
      rw [show ((j : ℂ) + 1) = (((j + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_pos j
    calc (‖x‖ ^ n / ((m : ℝ) + 1) ^ n) ^ (j + 1) / ‖((j : ℂ) + 1)‖
        ≤ (‖x‖ ^ n / ((m : ℝ) + 1) ^ n) ^ (j + 1) := div_le_self (by positivity) hj1
      _ = (‖x‖ ^ n) ^ (j + 1) * (1 / (((m : ℝ) + 1) ^ n) ^ (j + 1)) := by
          rw [div_pow, div_eq_mul_one_div]
      _ ≤ (‖x‖ ^ n) ^ (j + 1) * (1 / ((m : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by
            rw [← pow_mul]
            exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by nlinarith)))
            (by positivity)
  have hrow_m : ∀ m : ℕ, HasSum (fun j : ℕ ↦ F (j, m))
      (Complex.log (1 + x ^ n / ((m : ℂ) + 1) ^ n)) := fun m ↦
    hasSum_log_one_add (by
      rw [norm_div, norm_pow, norm_pow, show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_lt_one (by positivity)]
      exact lt_of_lt_of_le (pow_lt_one₀ (norm_nonneg x) hx (by omega))
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])))
  have hrow_j : ∀ j : ℕ, HasSum (fun m : ℕ ↦ F (j, m))
      ((-1 : ℂ) ^ ((j + 1) + 1) * x ^ (n * (j + 1)) *
        riemannZeta ((n * (j + 1) : ℕ) : ℂ) / ((j : ℂ) + 1)) := fun j ↦ by
    have hgt : 1 < n * (j + 1) := by nlinarith
    have hs_z : Summable (fun m : ℕ ↦ (1 : ℂ) / (m : ℂ) ^ (n * (j + 1))) :=
      Summable.of_norm ((Real.summable_nat_rpow_inv.mpr
        (show (1 : ℝ) < ((n * (j + 1) : ℕ) : ℝ) by exact_mod_cast hgt)).congr fun m ↦ by
          rw [norm_div, norm_one, norm_pow, Complex.norm_natCast, one_div, Real.rpow_natCast])
    have hzeta_shift : HasSum (fun m : ℕ ↦ (1 : ℂ) / ((m : ℂ) + 1) ^ (n * (j + 1)))
        (riemannZeta ((n * (j + 1) : ℕ) : ℂ)) := by
      have hs1 := (hasSum_nat_add_iff' 1).mpr hs_z.hasSum
      rw [← zeta_nat_eq_tsum_of_gt_one hgt] at hs1
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega : n * (j + 1) ≠ 0),
        div_zero, sub_zero] at hs1
      exact hs1.congr_fun fun m ↦ by push_cast; rfl
    have hmul := hzeta_shift.mul_left ((-1 : ℂ) ^ ((j + 1) + 1) * x ^ (n * (j + 1)) / ((j : ℂ) + 1))
    rw [show (-1 : ℂ) ^ ((j + 1) + 1) * x ^ (n * (j + 1)) / ((j : ℂ) + 1) *
        riemannZeta ((n * (j + 1) : ℕ) : ℂ) =
        (-1 : ℂ) ^ ((j + 1) + 1) * x ^ (n * (j + 1)) *
          riemannZeta ((n * (j + 1) : ℕ) : ℂ) / ((j : ℂ) + 1) by ring] at hmul
    exact hmul.congr_fun fun _ ↦ by dsimp only [F]; rw [div_pow, ← pow_mul, ← pow_mul]; ring
  have hS_prod := ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr
    ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF.hasSum)).sigma hrow_m
  have hS_zeta := ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr hF.hasSum).sigma hrow_j
  have hP := hasProd_one_add_div_pow_eq_gamma_one_sub hn x
  have hlog := tsum_log_one_sub_div_pow_eq_log hn hxn
    (show HasProd (fun m : ℕ ↦ 1 - (-(x ^ n)) / ((m : ℂ) + 1) ^ n)
        (∏' m : ℕ, (1 + x ^ n / ((m : ℂ) + 1) ^ n)) by
      rw [hP.tprod_eq]; exact hP.congr_fun fun _ ↦ by rw [neg_div, sub_neg_eq_add])
  have hlog' : ∑' t : ℕ × ℕ, F t =
      Complex.log (∏' m : ℕ, (1 + x ^ n / ((m : ℂ) + 1) ^ n)) := by
    rw [← hS_prod.tsum_eq, ← hlog]; exact tsum_congr fun _ ↦ by rw [neg_div, sub_neg_eq_add]
  rwa [hlog'] at hS_zeta

/-- Even-degree zeta–sine identity: for `k ≥ 1` and `x : ℂ` with `x ≠ 0` and `‖x‖ < 1`. -/
theorem hasSum_zeta_even_eq_log_prod_sin {k : ℕ} (hk : 1 ≤ k) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ‖x‖ < 1) :
    HasSum (fun j : ℕ ↦
      (-1 : ℂ) ^ ((j + 1) + 1) * x ^ (2 * (j + 1) * k) *
        riemannZeta ((2 * (j + 1) * k : ℕ) : ℂ) / ((j : ℂ) + 1))
      (Complex.log (((-Complex.I) ^ k / ((Real.pi : ℂ) ^ k * x ^ k)) *
        ∏ j ∈ Finset.Icc 1 k,
          Complex.sin ((-1 : ℂ) ^ (((2 * j - 1 : ℕ) : ℂ) / (2 * (k : ℂ))) *
            (Real.pi : ℂ) * x))) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := hasSum_alt_pow_zeta_eq_log_tprod (n := 2 * k) (by omega) hx
  rw [(hasProd_one_add_div_pow_eq_gamma_one_sub (k := 2 * k) (by omega) x).tprod_eq] at h
  let ω : ℕ → ℂ := fun r ↦
    Complex.exp (Complex.I * (Real.pi : ℂ) * (2 * (r : ℂ) + 1) / (2 * (k : ℂ)))
  have hω_shift : ∀ r : ℕ, ω (r + k) = -ω r := fun r ↦ by
    dsimp only [ω]
    rw [show Complex.I * (Real.pi : ℂ) * (2 * ((r + k : ℕ) : ℂ) + 1) / (2 * (k : ℂ)) =
        Complex.I * (Real.pi : ℂ) * (2 * (r : ℂ) + 1) / (2 * (k : ℂ)) +
          (Real.pi : ℂ) * Complex.I by push_cast; field_simp [hk0]; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hprod_ω : ∏ r ∈ Finset.range k, ω r = Complex.I ^ k := by
    dsimp only [ω]; rw [← Complex.exp_sum]
    have hodd : ∑ r ∈ Finset.range k, (2 * (r : ℂ) + 1) = (k : ℂ) ^ 2 := by
      exact_mod_cast sum_range_odd k
    rw [show ∑ r ∈ Finset.range k,
          Complex.I * (Real.pi : ℂ) * (2 * (r : ℂ) + 1) / (2 * (k : ℂ)) =
          (k : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
        rw [show ∑ r ∈ Finset.range k,
              Complex.I * (Real.pi : ℂ) * (2 * (r : ℂ) + 1) / (2 * (k : ℂ)) =
            (Complex.I * (Real.pi : ℂ) / (2 * (k : ℂ))) *
              ∑ r ∈ Finset.range k, (2 * (r : ℂ) + 1) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hodd]
        push_cast; field_simp [hk0],
      Complex.exp_nat_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hIcc : ∏ r ∈ Finset.range k, Complex.sin ((Real.pi : ℂ) * (x * ω r)) =
      ∏ j ∈ Finset.Icc 1 k,
        Complex.sin ((-1 : ℂ) ^ (((2 * j - 1 : ℕ) : ℂ) / (2 * (k : ℂ))) *
          (Real.pi : ℂ) * x) := by
    refine Finset.prod_nbij (· + 1)
      (fun r hr ↦ by
        simp only [Finset.mem_range] at hr
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ heq ↦ by dsimp only at heq; omega)
      (fun j hj ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
      fun r _ ↦ ?_
    congr 1
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), Complex.log_neg_one,
      show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
    dsimp only [ω]
    rw [show (Real.pi : ℂ) * Complex.I * (((2 * r + 1 : ℕ) : ℂ) / (2 * (k : ℂ))) =
        Complex.I * (Real.pi : ℂ) * (2 * (r : ℂ) + 1) / (2 * (k : ℂ)) by push_cast; ring]; ring
  have hcast : ∏ j ∈ Finset.range (2 * k), (Complex.Gamma (1 - x * Complex.exp
        (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / ((2 * k : ℕ) : ℂ))))⁻¹ =
      ∏ r ∈ Finset.range (2 * k), (Complex.Gamma (1 - x * ω r))⁻¹ :=
    Finset.prod_congr rfl fun _ _ ↦ by dsimp only [ω]; push_cast; rfl
  have hsplit : ∏ r ∈ Finset.range (2 * k), (Complex.Gamma (1 - x * ω r))⁻¹ =
      ∏ r ∈ Finset.range k,
        (Complex.sin ((Real.pi : ℂ) * (x * ω r)) / ((Real.pi : ℂ) * (x * ω r))) := by
    rw [show 2 * k = k + k by ring, Finset.prod_range_add, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [add_comm k r, hω_shift r, mul_neg, sub_neg_eq_add, ← mul_inv,
      mul_comm (Complex.Gamma (1 - x * ω r)),
      Complex.gamma_one_add_mul_gamma_one_sub (mul_ne_zero hx0 (Complex.exp_ne_zero _)), inv_div]
  have hprod_eq : ∏ j ∈ Finset.range (2 * k), (Complex.Gamma (1 - x * Complex.exp
        (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / ((2 * k : ℕ) : ℂ))))⁻¹ =
      ((-Complex.I) ^ k / ((Real.pi : ℂ) ^ k * x ^ k)) *
        ∏ j ∈ Finset.Icc 1 k, Complex.sin ((-1 : ℂ) ^ (((2 * j - 1 : ℕ) : ℂ) / (2 * (k : ℂ))) *
          (Real.pi : ℂ) * x) := by
    rw [hcast, hsplit, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, Finset.card_range, hprod_ω, hIcc,
      div_eq_mul_inv, mul_inv, mul_inv,
      show (Complex.I ^ k)⁻¹ = (-Complex.I) ^ k by rw [← inv_pow, Complex.inv_I]]; ring
  rw [hprod_eq] at h
  exact h.congr_fun fun j ↦ by rw [show 2 * k * (j + 1) = 2 * (j + 1) * k by ring]

/-- Odd-degree zeta–sine–Gamma identity: for `k ≥ 1` and `x : ℂ` with `x ≠ 0` and `‖x‖ < 1`. -/
theorem hasSum_zeta_odd_eq_log_prod_sin_gamma {k : ℕ} (hk : 1 ≤ k) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ‖x‖ < 1) :
    HasSum (fun j : ℕ ↦
      (-1 : ℂ) ^ ((j + 1) + 1) * x ^ ((2 * k + 1) * (j + 1)) *
        riemannZeta (((2 * k + 1) * (j + 1) : ℕ) : ℂ) / ((j : ℂ) + 1))
      (Complex.log ((1 / Complex.Gamma (x + 1)) *
        ∏ j ∈ Finset.Icc 1 (2 * k),
          (1 / (Real.pi : ℂ)) *
            Complex.sin ((Real.pi : ℂ) *
              (-1 : ℂ) ^ (((j * (2 + 2 * k) : ℕ) : ℂ) / (2 * (k : ℂ) + 1)) * x) *
            Complex.Gamma
              ((-1 : ℂ) ^ (((j * (2 + 2 * k) : ℕ) : ℂ) / (2 * (k : ℂ) + 1) + 1) * x))) := by
  have hm_pos : 0 < 2 * k + 1 := by omega
  have hm0 : (2 * (k : ℂ) + 1) ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_mul] using (Nat.cast_ne_zero.mpr (by omega : 2 * k + 1 ≠ 0) :
      ((2 * k + 1 : ℕ) : ℂ) ≠ 0)
  have h := hasSum_alt_pow_zeta_eq_log_tprod (n := 2 * k + 1) (by omega) hx
  rw [(hasProd_one_add_div_pow_eq_gamma_one_sub (k := 2 * k + 1) (by omega) x).tprod_eq] at h
  let ζ : ℕ → ℂ := fun t ↦
    Complex.exp (2 * Complex.I * (Real.pi : ℂ) * (t : ℂ) / (2 * (k : ℂ) + 1))
  have hζ_per : ∀ a b : ℕ, a % (2 * k + 1) = b % (2 * k + 1) → ζ a = ζ b := fun a b hab ↦ by
    have hmod : ∀ t : ℕ, ζ t = ζ (t % (2 * k + 1)) := fun t ↦ by
      dsimp only [ζ]
      have hdiv_c : (t : ℂ) = (2 * (k : ℂ) + 1) * ((t / (2 * k + 1) : ℕ) : ℂ) +
          ((t % (2 * k + 1) : ℕ) : ℂ) := by exact_mod_cast (Nat.div_add_mod t (2 * k + 1)).symm
      rw [show 2 * Complex.I * (Real.pi : ℂ) * (t : ℂ) / (2 * (k : ℂ) + 1) =
          2 * Complex.I * (Real.pi : ℂ) * ((t % (2 * k + 1) : ℕ) : ℂ) / (2 * (k : ℂ) + 1) +
            ((t / (2 * k + 1) : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          rw [hdiv_c]; field_simp [hm0]; ring,
        Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    rw [hmod a, hmod b, hab]
  have hdieck : ∏ r ∈ Finset.range (2 * k + 1), (Complex.Gamma (1 - x * Complex.exp
        (Complex.I * (Real.pi : ℂ) * (2 * (r : ℂ) + 1) / ((2 * k + 1 : ℕ) : ℂ))))⁻¹ =
      ∏ t ∈ Finset.range (2 * k + 1), (Complex.Gamma (1 + ζ t * x))⁻¹ := by
    refine Finset.prod_nbij (fun r ↦ (r + k + 1) % (2 * k + 1))
      (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hm_pos))
      (fun r₁ hr₁ r₂ hr₂ hmod ↦ by
        simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
        have h1 : r₁ + (k + 1) ≡ r₂ + (k + 1) [MOD 2 * k + 1] := by
          simpa only [Nat.ModEq, add_assoc] using hmod
        have h2 := Nat.ModEq.add_right_cancel' (k + 1) h1
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at h2)
      (fun t ht ↦ by
        simp only [Finset.mem_coe, Finset.mem_range] at ht
        refine ⟨(t + k) % (2 * k + 1),
          Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hm_pos)), ?_⟩
        dsimp only
        rw [show (t + k) % (2 * k + 1) + k + 1 = (t + k) % (2 * k + 1) + (k + 1) by omega,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show t + k + (k + 1) = t + (2 * k + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt ht])
      fun r _ ↦ by
        congr 2
        have hshift : -Complex.exp (Complex.I * (Real.pi : ℂ) * (2 * (r : ℂ) + 1) /
            ((2 * k + 1 : ℕ) : ℂ)) = ζ (r + k + 1) := by
          dsimp only [ζ]
          rw [show 2 * Complex.I * (Real.pi : ℂ) * ((r + k + 1 : ℕ) : ℂ) / (2 * (k : ℂ) + 1) =
              Complex.I * (Real.pi : ℂ) * (2 * (r : ℂ) + 1) / ((2 * k + 1 : ℕ) : ℂ) +
                (Real.pi : ℂ) * Complex.I by push_cast; field_simp [hm0]; ring,
            Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
        rw [hζ_per ((r + k + 1) % (2 * k + 1)) (r + k + 1) (Nat.mod_mod _ _), ← hshift]; ring
  have hsplit0 : ∏ t ∈ Finset.range (2 * k + 1), (Complex.Gamma (1 + ζ t * x))⁻¹ =
      (1 / Complex.Gamma (x + 1)) *
        ∏ j ∈ Finset.Icc 1 (2 * k), (Complex.Gamma (1 + ζ (j * (k + 1)) * x))⁻¹ := by
    rw [show Finset.range (2 * k + 1) = insert 0 (Finset.Icc 1 (2 * k)) by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.prod_insert (by simp), show ζ 0 = 1 by simp [ζ], one_mul, add_comm (1 : ℂ) x,
      ← one_div]
    congr 1
    refine (Finset.prod_nbij (fun j ↦ (j * (k + 1)) % (2 * k + 1))
      (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj ⊢
        have hlt := Nat.mod_lt (j * (k + 1)) hm_pos
        have hne0 : (j * (k + 1)) % (2 * k + 1) ≠ 0 := fun h0 ↦ by
          have hd2 : (2 * k + 1) ∣ 2 * (j * (k + 1)) :=
            dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) 2
          rw [show 2 * (j * (k + 1)) = j * (2 * k + 1) + j by ring] at hd2
          have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_left _ _)).mp hd2); omega
        omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
        have h2 : 2 * (j₁ * (k + 1)) ≡ 2 * (j₂ * (k + 1)) [MOD 2 * k + 1] :=
          Nat.ModEq.mul_left 2 heq
        rw [show 2 * (j₁ * (k + 1)) = j₁ * (2 * k + 1) + j₁ by ring,
          show 2 * (j₂ * (k + 1)) = j₂ * (2 * k + 1) + j₂ by ring] at h2
        have h3 : j₁ ≡ j₂ [MOD 2 * k + 1] := by
          simpa [Nat.ModEq, Nat.mul_add_mod_self_right] using h2
        rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3)
      (fun t ht ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at ht
        have hne0 : (2 * t) % (2 * k + 1) ≠ 0 := fun h0 ↦ by
          have hcop : Nat.Coprime (2 * k + 1) 2 := by
            rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr (by omega)
          have := Nat.le_of_dvd (by omega)
            (hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)); omega
        refine ⟨(2 * t) % (2 * k + 1), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by
          have := Nat.mod_lt (2 * t) hm_pos; omega⟩), ?_⟩
        dsimp only
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          show 2 * t * (k + 1) = t * (2 * k + 1) + t by ring,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)])
      fun j _ ↦ by
        rw [hζ_per (j * (k + 1)) ((j * (k + 1)) % (2 * k + 1)) (Nat.mod_mod _ _).symm]).symm
  have href_prod : ∏ j ∈ Finset.Icc 1 (2 * k), (Complex.Gamma (1 + ζ (j * (k + 1)) * x))⁻¹ =
      ∏ j ∈ Finset.Icc 1 (2 * k), ((1 / (Real.pi : ℂ)) *
        Complex.sin ((Real.pi : ℂ) *
          (-1 : ℂ) ^ (((j * (2 + 2 * k) : ℕ) : ℂ) / (2 * (k : ℂ) + 1)) * x) *
        Complex.Gamma
          ((-1 : ℂ) ^ (((j * (2 + 2 * k) : ℕ) : ℂ) / (2 * (k : ℂ) + 1) + 1) * x)) := by
    have hfactor : ∀ j ∈ Finset.Icc 1 (2 * k),
        ((1 / (Real.pi : ℂ)) * Complex.sin ((Real.pi : ℂ) *
          (-1 : ℂ) ^ (((j * (2 + 2 * k) : ℕ) : ℂ) / (2 * (k : ℂ) + 1)) * x) *
          Complex.Gamma
            ((-1 : ℂ) ^ (((j * (2 + 2 * k) : ℕ) : ℂ) / (2 * (k : ℂ) + 1) + 1) * x)) =
        -(Complex.Gamma (1 + ζ (j * (k + 1)) * x))⁻¹ := fun j _ ↦ by
      have hη : (-1 : ℂ) ^ (((j * (2 + 2 * k) : ℕ) : ℂ) / (2 * (k : ℂ) + 1)) =
          ζ (j * (k + 1)) := by
        rw [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), Complex.log_neg_one]
        dsimp only [ζ]; congr 1; push_cast; ring
      rw [Complex.cpow_add _ _ (by norm_num : (-1 : ℂ) ≠ 0), Complex.cpow_one, hη, mul_neg_one,
        neg_mul, mul_assoc (Real.pi : ℂ)]
      let z : ℂ := ζ (j * (k + 1)) * x
      have hz_norm : ‖z‖ < 1 := by
        dsimp only [z, ζ]
        rw [norm_mul, show 2 * Complex.I * (Real.pi : ℂ) * ((j * (k + 1) : ℕ) : ℂ) /
            (2 * (k : ℂ) + 1) =
            ((2 * Real.pi * ((j * (k + 1) : ℕ) : ℝ) / (2 * (k : ℝ) + 1) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hx
      have hG_ne : Complex.Gamma (1 + z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
        simp only [Complex.add_re, Complex.one_re]
        linarith [neg_le.mp (by simpa using Complex.re_le_norm (-z))])
      have href := Complex.Gamma_mul_Gamma_one_sub (1 + z)
      rw [show (1 : ℂ) - (1 + z) = -z by ring,
        show (Real.pi : ℂ) * (1 + z) = (Real.pi : ℂ) * z + (Real.pi : ℂ) by ring,
        Complex.sin_add_pi] at href
      have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := fun hs0 ↦ by
        rw [hs0, neg_zero, div_zero] at href
        rcases mul_eq_zero.mp href with hG0 | hGm0
        · exact hG_ne hG0
        · refine Complex.Gamma_ne_zero (fun m hm ↦ ?_) hGm0
          have hz_eq : z = (m : ℂ) := neg_inj.mp hm
          cases m with
          | zero => exact hx0 (by simpa [z, ζ] using hz_eq)
          | succ m' =>
            have h1 : (1 : ℝ) ≤ ‖z‖ := by
              rw [hz_eq, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m'
            linarith
      have hGneg0 : Complex.Gamma (-z) =
          ((Real.pi : ℂ) / -Complex.sin ((Real.pi : ℂ) * z)) / Complex.Gamma (1 + z) :=
        (eq_div_iff hG_ne).mpr (by rw [mul_comm]; exact href)
      have hGneg : Complex.Gamma (-z) =
          -((Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 + z))) := by
        rw [hGneg0, div_neg, neg_div, div_div]
      change (1 / (Real.pi : ℂ)) * Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (-z) =
        -(Complex.Gamma (1 + z))⁻¹
      rw [hGneg]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hsin_ne, hG_ne]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_neg, Nat.card_Icc]
    simp only [show 2 * k + 1 - 1 = 2 * k by omega,
      show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul]
  rwa [hdieck, hsplit0, href_prod] at h

/-- Cubic zeta–Gamma identity for any cube root `r : ℂ` of `x : ℂ` with `‖x‖ < 1`
(including `x = 0` and negative real `x ∈ (-1, 0)`). -/
theorem hasSum_zeta_three_mul_of_cube {x r : ℂ} (hr : r ^ 3 = x) (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦
      x ^ (k + 1) * riemannZeta ((3 * (k + 1) : ℕ) : ℂ) / ((k : ℂ) + 1))
      (Complex.log (Complex.Gamma (1 - r) *
        Complex.Gamma (1 + r * (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
        Complex.Gamma (1 + r * (1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2))) := by
  have hr_norm : ‖r‖ < 1 := by
    by_contra hge; push Not at hge
    linarith [show 1 ≤ ‖x‖ by rw [← hr, norm_pow]; exact one_le_pow₀ hge]
  have hneg := (hasSum_alt_pow_zeta_eq_log_tprod (n := 3) (by decide)
    (x := -r) (by rwa [norm_neg])).neg
  have hP0 := hasProd_one_sub_div_pow_eq_gamma_one_sub (k := 3) (by decide) r
  have hgamma3 : ∏ j ∈ Finset.range 3, (Complex.Gamma (1 - r * Complex.exp
        (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℕ))))⁻¹ =
      (Complex.Gamma (1 - r) *
        Complex.Gamma (1 + r * (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
        Complex.Gamma (1 + r * (1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2))⁻¹ := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, Nat.cast_one,
      Nat.cast_ofNat]
    have ⟨he1, he2⟩ := exp_two_pi_I_div_three_zeta
    rw [show 2 * Complex.I * (Real.pi : ℂ) * 2 / 3 = 4 * Complex.I * (Real.pi : ℂ) / 3 by ring,
      he1, he2, ← mul_inv, ← mul_inv]
    congr 1
    rw [show 1 - r * (-1 / 2 + Complex.I * (Real.sqrt 3 : ℂ) / 2) =
          1 + r * (1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 by ring,
      show 1 - r * (-1 / 2 - Complex.I * (Real.sqrt 3 : ℂ) / 2) =
          1 + r * (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 by ring]; ring
  rw [hgamma3] at hP0
  have hcongr : (fun m : ℕ ↦ 1 + (-r) ^ 3 / ((m : ℂ) + 1) ^ 3) =
      (fun m : ℕ ↦ 1 - r ^ 3 / ((m : ℂ) + 1) ^ 3) := by
    funext m; rw [show (-r) ^ 3 = -(r ^ 3) by ring, neg_div, sub_eq_add_neg]
  have hlog_pos := tsum_log_one_sub_div_pow_eq_log (k := 3) (by decide) (w := r ^ 3)
    (by rwa [hr]) hP0
  have hlog_neg := neg_tsum_log_one_sub_div_pow_eq_log_inv (k := 3) (by decide) (w := r ^ 3)
    (by rwa [hr]) hP0
  rw [inv_inv] at hlog_neg
  rw [hcongr, hP0.tprod_eq, ← hlog_pos, hlog_neg] at hneg
  refine hneg.congr_fun fun k ↦ ?_
  rw [← neg_div, ← neg_mul,
    show -((-1 : ℂ) ^ ((k + 1) + 1) * (-r) ^ (3 * (k + 1))) = x ^ (k + 1) by
      rw [pow_mul, show (-r) ^ 3 = -x by rw [← hr]; ring, neg_eq_neg_one_mul x, mul_pow,
        ← mul_assoc, ← pow_add, show (k + 1) + 1 + (k + 1) = 2 * (k + 1) + 1 by ring,
        pow_succ, pow_mul]; norm_num]

/-- Cubic zeta–Gamma identity with principal complex cube root `x ^ (1 / 3 : ℂ)` for all `x : ℂ`
with `‖x‖ < 1`. -/
theorem hasSum_zeta_three_mul {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦
      x ^ (k + 1) * riemannZeta ((3 * (k + 1) : ℕ) : ℂ) / ((k : ℂ) + 1))
      (Complex.log (Complex.Gamma (1 - x ^ ((1 : ℂ) / 3)) *
        Complex.Gamma (1 + x ^ ((1 : ℂ) / 3) * (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
        Complex.Gamma (1 + x ^ ((1 : ℂ) / 3) * (1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2))) := by
  have hcube : (x ^ ((1 : ℂ) / 3)) ^ 3 = x := by
    by_cases hx0 : x = 0
    · subst hx0; rw [Complex.zero_cpow (by norm_num), zero_pow (by decide)]
    · rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.exp_nat_mul,
        show ((3 : ℕ) : ℂ) * (Complex.log x * ((1 : ℂ) / 3)) = Complex.log x by push_cast; ring,
        Complex.exp_log hx0]
  exact hasSum_zeta_three_mul_of_cube hcube hx

/-- Real cube-root form of the cubic zeta–Gamma identity for `0 ≤ x < 1`. -/
theorem hasSum_zeta_three_mul_real {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k : ℕ ↦
      (x : ℂ) ^ (k + 1) * riemannZeta ((3 * (k + 1) : ℕ) : ℂ) / ((k : ℂ) + 1))
      (Complex.log (Complex.Gamma (1 - ((x ^ (1 / 3 : ℝ) : ℝ) : ℂ)) *
        Complex.Gamma
          (1 + ((x ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
        Complex.Gamma
          (1 + ((x ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2))) := by
  have hcube : (((x ^ (1 / 3 : ℝ) : ℝ) : ℂ)) ^ 3 = (x : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  exact hasSum_zeta_three_mul_of_cube hcube
    (by rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact hx1)

end Sec8_4

end Papers.arxiv_2305_17585
