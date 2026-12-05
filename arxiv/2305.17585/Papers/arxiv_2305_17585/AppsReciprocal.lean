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

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Analysis.SpecialFunctions.GammaFactorization.Basic
import Papers.arxiv_2305_17585.AppsDieckmann
import Papers.arxiv_2305_17585.GeneralMultisection
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Section 8.6: Applications of the Reciprocal-Weight Multisection Identity

Formalization of Section 8.6 (`main.tex:1493–1555`) of C. Vignat and M. Milgram,
*A curious multisection identity by index factorization* (`arXiv:2305.17585`), under standard Lean
axioms.

## Main declarations and source correspondence

- `\eqref{Math1}` (`main.tex:1506–1509`): `hasProd_one_add_sq_div_odd_two_pow`,
  `hasProd_one_add_inv_odd_two_pow`.
- `\eqref{Math1a}` (`main.tex:1512–1515`): `hasProd_one_add_sq_div_four_two_pow`,
  `hasProd_one_add_inv_four_two_pow`.
- `\eqref{T2}` (`main.tex:1499–1503`): `hasProd_sinh_div_pi_reciprocal_double`,
  `hasProd_sinh_pi_div_pi_reciprocal_double`.
- `\eqref{T2a}` (`main.tex:1518–1521`): `hasProd_cosh_sinh_reciprocal`.
- `\eqref{T2B}` (`main.tex:1524–1528`): `hasSum_log_cosh_sinh_reciprocal`.
- `\eqref{T2c}` (`main.tex:1531–1534`): `hasSum_tanh_coth_reciprocal`.
- `\eqref{T2d}` (`main.tex:1537–1540`): `hasSum_sech_sq_sub_csch_sq_reciprocal`.
- `\eqref{T2x}` (`main.tex:1543–1546`): `hasProd_two_cos_sin_reciprocal_real` (`|x| < 2`) and
  `hasProd_two_cos_sin_reciprocal_complex` (`|x| < 4`).
- `\eqref{t2a}` (`main.tex:1548–1554`): `hasProd_one_add_cube_div_eq_gamma`,
  `hasProd_one_add_cube_div_odd_eq_gamma`, `hasProd_gamma_cubic_reciprocal`.
-/

public section

namespace Papers.arxiv_2305_17585

open Filter PaperLib Topology
open scoped Real

/-! ### Private analytic and multisection helpers -/

private lemma hasSum_log_of_hasProd {ι : Type*} {f : ι → ℝ} {P : ℝ}
    (hf : ∀ i, 0 < f i) (hP : 0 < P) (h : HasProd f P) :
    HasSum (fun i ↦ Real.log (f i)) (Real.log P) :=
  ((Real.continuousAt_log hP.ne').tendsto.comp h).congr fun _ ↦
    Real.log_prod fun i _ ↦ (hf i).ne'

private lemma hasProd_rpow_const {ι : Type*} {f : ι → ℝ} {P : ℝ}
    (hf : ∀ i, 0 < f i) (hP : 0 < P) (h : HasProd f P) (r : ℝ) :
    HasProd (fun i ↦ f i ^ r) (P ^ r) := by
  have hlog : HasSum (fun i ↦ Real.log (f i ^ r)) (r * Real.log P) :=
    ((hasSum_log_of_hasProd hf hP h).mul_left r).congr_fun fun i ↦ Real.log_rpow (hf i) r
  have hp := Real.hasProd_of_hasSum_log (fun i ↦ Real.rpow_pos_of_pos (hf i) r) hlog
  rwa [show Real.exp (r * Real.log P) = P ^ r by rw [Real.rpow_def_of_pos hP, mul_comm]] at hp

private lemma summable_one_div_succ_sq :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) :=
  ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).congr
    fun n ↦ by simp [one_div]

private lemma summable_one_div_succ_sq_mul_two_pow :
    Summable (fun p : ℕ × ℕ ↦ (1 : ℝ) / (((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ p.1)) := by
  have h1 : Summable (fun j : ℕ ↦ ((1 / 2 : ℝ)) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h := h1.mul_of_nonneg summable_one_div_succ_sq
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  exact h.congr fun p ↦ by simp only [one_div, inv_pow, mul_inv, mul_comm]

private lemma summable_ex3_2_2_of_log_le {a : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ m, 1 ≤ m → |Real.log (a m)| ≤ C / (m : ℝ) ^ 2) :
    Summable (fun p : ℕ × ℕ ↦
      (1 / ((p.1 : ℝ) + 1)) * Real.log (a ((2 * p.2 + 1) * 2 ^ p.1))) ∧
    Summable (fun p : ℕ × ℕ ↦
      (1 / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2))) * Real.log (a ((2 * p.2 + 2) * 2 ^ p.1))) := by
  have hden : ∀ (p : ℕ × ℕ) (c : ℕ), 1 ≤ c →
      ((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ p.1 ≤ (((2 * p.2 + c) * 2 ^ p.1 : ℕ) : ℝ) ^ 2 := by
    intro p c hc
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hp2 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
    push_cast
    rw [mul_pow]
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ p.1 := one_le_pow₀ (by norm_num)
    exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
  refine ⟨Summable.of_norm_bounded (summable_one_div_succ_sq_mul_two_pow.mul_left C) fun p ↦ ?_,
    Summable.of_norm_bounded (summable_one_div_succ_sq_mul_two_pow.mul_left C) fun p ↦ ?_⟩
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((p.1 : ℝ) + 1))]
    have hm := hbound ((2 * p.2 + 1) * 2 ^ p.1) (Nat.mul_pos (by omega) (by positivity))
    calc 1 / ((p.1 : ℝ) + 1) * |Real.log (a ((2 * p.2 + 1) * 2 ^ p.1))|
        ≤ 1 * (C / (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) ^ 2) := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = C / (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) ^ 2 := one_mul _
      _ ≤ C / (((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ p.1) :=
          div_le_div_of_nonneg_left hC (by positivity) (hden p 1 le_rfl)
      _ = C * (1 / (((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ p.1)) := by ring
  · rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2)))]
    have hm := hbound ((2 * p.2 + 2) * 2 ^ p.1) (Nat.mul_pos (by omega) (by positivity))
    calc 1 / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2)) * |Real.log (a ((2 * p.2 + 2) * 2 ^ p.1))|
        ≤ 1 * (C / (((2 * p.2 + 2) * 2 ^ p.1 : ℕ) : ℝ) ^ 2) := by
          gcongr; rw [div_le_one (by positivity)]; nlinarith
      _ = C / (((2 * p.2 + 2) * 2 ^ p.1 : ℕ) : ℝ) ^ 2 := one_mul _
      _ ≤ C / (((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ p.1) :=
          div_le_div_of_nonneg_left hC (by positivity) (hden p 2 (by omega))
      _ = C * (1 / (((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ p.1)) := by ring

private lemma hasProd_ex3_2_2_fiberwise (a : ℕ → ℝ) (ha : ∀ m, 1 ≤ m → 0 < a m)
    (g h : ℕ → ℝ) (hg : ∀ j, 0 < g j) (hh : ∀ j, 0 < h j) {P C : ℝ} (hC0 : 0 ≤ C)
    (hodd : ∀ j, HasProd (fun n : ℕ ↦ a ((2 * n + 1) * 2 ^ j)) (g j))
    (heven : ∀ j, HasProd (fun n : ℕ ↦ a ((2 * n + 2) * 2 ^ j)) (h j))
    (hfull : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (hbound : ∀ m, 1 ≤ m → |Real.log (a m)| ≤ C / (m : ℝ) ^ 2) :
    HasProd (fun p : ℕ × ℕ ↦
      a ((2 * p.2 + 1) * 2 ^ p.1) ^ ((1 : ℝ) / ((p.1 : ℝ) + 1)) *
      a ((2 * p.2 + 2) * 2 ^ p.1) ^ ((1 : ℝ) / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2)))) P ∧
    HasProd (fun j : ℕ ↦
      g j ^ ((1 : ℝ) / ((j : ℝ) + 1)) *
      h j ^ ((1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))) P := by
  obtain ⟨hsumC, hsumD⟩ := summable_ex3_2_2_of_log_le hC0 hbound
  have ha_odd : ∀ p : ℕ × ℕ, 0 < a ((2 * p.2 + 1) * 2 ^ p.1) := fun p ↦
    ha _ (Nat.mul_pos (by omega) (by positivity))
  have ha_even : ∀ p : ℕ × ℕ, 0 < a ((2 * p.2 + 2) * 2 ^ p.1) := fun p ↦
    ha _ (Nat.mul_pos (by omega) (by positivity))
  let S₁ : ℝ := ∑' p : ℕ × ℕ, (1 / ((p.1 : ℝ) + 1)) * Real.log (a ((2 * p.2 + 1) * 2 ^ p.1))
  let S₂ : ℝ := ∑' p : ℕ × ℕ,
    (1 / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2))) * Real.log (a ((2 * p.2 + 2) * 2 ^ p.1))
  have hC : HasProd (fun p : ℕ × ℕ ↦
      a ((2 * p.2 + 1) * 2 ^ p.1) ^ ((1 : ℝ) / ((p.1 : ℝ) + 1))) (Real.exp S₁) :=
    Real.hasProd_of_hasSum_log (fun p ↦ Real.rpow_pos_of_pos (ha_odd p) _)
      (hsumC.hasSum.congr_fun fun p ↦ by rw [Real.log_rpow (ha_odd p)])
  have hD : HasProd (fun p : ℕ × ℕ ↦
      a ((2 * p.2 + 2) * 2 ^ p.1) ^ ((1 : ℝ) / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2))))
      (Real.exp S₂) :=
    Real.hasProd_of_hasSum_log (fun p ↦ Real.rpow_pos_of_pos (ha_even p) _)
      (hsumD.hasSum.congr_fun fun p ↦ by rw [Real.log_rpow (ha_even p)])
  have hex := ex3_2_2_prod_posReal a ha (Real.exp_pos S₁) (Real.exp_pos S₂) hC hD
  have hPeq : Real.exp S₁ * Real.exp S₂ = P := hex.2.unique hfull
  have hC_fib : HasProd (fun j : ℕ ↦ g j ^ ((1 : ℝ) / ((j : ℝ) + 1))) (Real.exp S₁) :=
    hC.prod_fiberwise fun j ↦
      hasProd_rpow_const (fun n ↦ ha_odd (j, n)) (hg j) (hodd j) _
  have hD_fib : HasProd (fun j : ℕ ↦
      h j ^ ((1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))) (Real.exp S₂) :=
    hD.prod_fiberwise fun j ↦
      hasProd_rpow_const (fun n ↦ ha_even (j, n)) (hh j) (heven j) _
  exact ⟨hPeq ▸ hex.1, by simpa only [hPeq] using hC_fib.mul hD_fib⟩

private lemma abs_log_one_add_le {t δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : δ ≤ 1 + t) :
    |Real.log (1 + t)| ≤ |t| / δ := by
  have h1t : 0 < 1 + t := lt_of_lt_of_le hδ0 ht
  rw [abs_le]
  constructor
  · have hlog : Real.log ((1 + t)⁻¹) ≤ (1 + t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
    rw [Real.log_inv, show (1 + t)⁻¹ - 1 = -t / (1 + t) by field_simp [h1t.ne']; ring] at hlog
    have h1 : -t / (1 + t) ≤ |t| / (1 + t) := div_le_div_of_nonneg_right (neg_le_abs t) h1t.le
    have h2 : |t| / (1 + t) ≤ |t| / δ := div_le_div_of_nonneg_left (abs_nonneg t) hδ0 ht
    linarith
  · have hle : |t| ≤ |t| / δ := by rw [le_div_iff₀ hδ0]; nlinarith [abs_nonneg t]
    linarith [Real.log_le_sub_one_of_pos h1t, le_abs_self t]

private lemma sinh_div_pos {x : ℝ} (hx : x ≠ 0) : 0 < Real.sinh (π * x) / (π * x) := by
  rcases lt_or_gt_of_ne hx with hxn | hxp
  · have hpx : π * x < 0 := mul_neg_of_pos_of_neg Real.pi_pos hxn
    exact div_pos_of_neg_of_neg (Real.sinh_neg_iff.mpr hpx) hpx
  · have hpx : 0 < π * x := mul_pos Real.pi_pos hxp
    exact div_pos (Real.sinh_pos_iff.mpr hpx) hpx

private lemma tendsto_two_zpow_neg_sub_one :
    Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ (-(N : ℤ) - 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ N) atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at h
  exact h.congr fun N ↦ by
    simp only [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast,
      one_div, inv_pow, mul_comm]
    norm_num

/-! ### Hyperbolic products and logarithm series -/

/-- Infinite product evaluation for odd denominators scaled by `2 ^ j` in terms of `cosh`. -/
theorem hasProd_one_add_sq_div_odd_two_pow (x : ℝ) (j : ℕ) :
    HasProd (fun n : ℕ ↦ 1 + x ^ 2 / ((2 * (n : ℝ) + 1) ^ 2 * (2 ^ j : ℝ) ^ 2))
      (Real.cosh (π * x / 2 ^ (j + 1))) := by
  have h := Real.hasProd_one_add_sq_div_odd_eq_cosh (x / (2 : ℝ) ^ j)
  rw [show π * (x / (2 : ℝ) ^ j) / 2 = π * x / 2 ^ (j + 1) by rw [pow_succ]; ring] at h
  exact h.congr_fun fun n ↦ by congr 1; rw [div_pow, div_div, mul_comm]

/-- Unit specialization of `hasProd_one_add_sq_div_odd_two_pow` at `x = 1`. -/
theorem hasProd_one_add_inv_odd_two_pow (j : ℕ) :
    HasProd (fun n : ℕ ↦ 1 + 1 / ((2 * (n : ℝ) + 1) ^ 2 * (2 ^ j : ℝ) ^ 2))
      (Real.cosh (π / 2 ^ (j + 1))) := by
  simpa using hasProd_one_add_sq_div_odd_two_pow 1 j

/-- Infinite product evaluation for even denominators scaled by `2 ^ j` in terms of `sinh`. -/
theorem hasProd_one_add_sq_div_four_two_pow {x : ℝ} (hx : x ≠ 0) (j : ℕ) :
    HasProd (fun n : ℕ ↦ 1 + x ^ 2 / (4 * ((n : ℝ) + 1) ^ 2 * (2 ^ j : ℝ) ^ 2))
      (2 ^ (j + 1) / (π * x) * Real.sinh (π * x / 2 ^ (j + 1))) := by
  have h := Real.hasProd_one_add_sq_div_eq_sinh_div
    (div_ne_zero hx (by positivity : (2 : ℝ) ^ (j + 1) ≠ 0))
  have hlim : Real.sinh (π * (x / (2 : ℝ) ^ (j + 1))) / (π * (x / (2 : ℝ) ^ (j + 1))) =
      2 ^ (j + 1) / (π * x) * Real.sinh (π * x / 2 ^ (j + 1)) := by
    rw [show π * (x / (2 : ℝ) ^ (j + 1)) = π * x / 2 ^ (j + 1) by ring]
    have h2 : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    have hpx : π * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
    field_simp [h2, hpx]
  rw [hlim] at h
  exact h.congr_fun fun n ↦ by
    congr 1; rw [div_pow, div_div]; congr 1; rw [pow_succ]; ring

/-- Unit specialization of `hasProd_one_add_sq_div_four_two_pow` at `x = 1`. -/
theorem hasProd_one_add_inv_four_two_pow (j : ℕ) :
    HasProd (fun n : ℕ ↦ 1 + 1 / (4 * ((n : ℝ) + 1) ^ 2 * (2 ^ j : ℝ) ^ 2))
      (2 ^ (j + 1) / π * Real.sinh (π / 2 ^ (j + 1))) := by
  simpa using hasProd_one_add_sq_div_four_two_pow one_ne_zero j

private lemma hasProd_sinh_div_pi_reciprocal_both {x : ℝ} (hx : x ≠ 0) :
    HasProd (fun p : ℕ × ℕ ↦
      (1 + x ^ 2 / ((2 * (p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * p.1))) ^ ((1 : ℝ) / ((p.1 : ℝ) + 1)) *
      (1 + x ^ 2 / (4 * ((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * p.1))) ^
        ((1 : ℝ) / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2))))
      (Real.sinh (π * x) / (π * x)) ∧
    HasProd (fun j : ℕ ↦
      Real.cosh (π * x / 2 ^ (j + 1)) ^ ((1 : ℝ) / ((j : ℝ) + 1)) *
      (Real.sinh (π * x / 2 ^ (j + 1)) * 2 ^ (j + 1) / (π * x)) ^
        ((1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2))))
      (Real.sinh (π * x) / (π * x)) := by
  let a : ℕ → ℝ := fun m ↦ 1 + x ^ 2 / (m : ℝ) ^ 2
  have ha : ∀ m, 1 ≤ m → 0 < a m := fun m _ ↦ by dsimp only [a]; positivity
  let g : ℕ → ℝ := fun j ↦ Real.cosh (π * x / 2 ^ (j + 1))
  let h : ℕ → ℝ := fun j ↦ Real.sinh (π * x / 2 ^ (j + 1)) * 2 ^ (j + 1) / (π * x)
  have hh : ∀ j, 0 < h j := fun j ↦ by
    have hp := sinh_div_pos (div_ne_zero hx (by positivity : (2 : ℝ) ^ (j + 1) ≠ 0))
    have hpx : π * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
    have h2 : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    convert hp using 1
    dsimp only [h]
    rw [show π * (x / (2 : ℝ) ^ (j + 1)) = π * x / 2 ^ (j + 1) by ring]
    field_simp [h2, hpx]
  have hodd : ∀ j, HasProd (fun n : ℕ ↦ a ((2 * n + 1) * 2 ^ j)) (g j) := fun j ↦
    (hasProd_one_add_sq_div_odd_two_pow x j).congr_fun fun n ↦ by
      dsimp only [a]; push_cast; rw [mul_pow]
  have heven : ∀ j, HasProd (fun n : ℕ ↦ a ((2 * n + 2) * 2 ^ j)) (h j) := fun j ↦ by
    have h1 := hasProd_one_add_sq_div_four_two_pow hx j
    rw [show 2 ^ (j + 1) / (π * x) * Real.sinh (π * x / 2 ^ (j + 1)) = h j by dsimp only [h]; ring]
      at h1
    exact h1.congr_fun fun n ↦ by dsimp only [a]; push_cast; congr 2; ring
  have hfull : HasProd (fun m : ℕ ↦ a (m + 1)) (Real.sinh (π * x) / (π * x)) :=
    (Real.hasProd_one_add_sq_div_eq_sinh_div hx).congr_fun fun m ↦ by dsimp only [a]; push_cast; rfl
  have hbound : ∀ m, 1 ≤ m → |Real.log (a m)| ≤ x ^ 2 / (m : ℝ) ^ 2 := fun m hm ↦ by
    dsimp only [a]
    have h1 : 1 ≤ 1 + x ^ 2 / (m : ℝ) ^ 2 := by
      linarith [div_nonneg (sq_nonneg x) (sq_nonneg (m : ℝ))]
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    linarith [Real.log_le_sub_one_of_pos (ha m hm)]
  have hres := hasProd_ex3_2_2_fiberwise a ha g h (fun _ ↦ Real.cosh_pos _) hh
    (sq_nonneg x) hodd heven hfull hbound
  refine ⟨hres.1.congr_fun fun p ↦ ?_, hres.2⟩
  dsimp only [a]; push_cast
  rw [mul_pow, mul_pow, show ((2 : ℝ) ^ p.1) ^ 2 = (2 : ℝ) ^ (2 * p.1) by rw [← pow_mul, mul_comm]]
  congr 3; ring

/-- Double infinite product for `sinh (π * x) / (π * x)` via reciprocal multisection weights. -/
theorem hasProd_sinh_div_pi_reciprocal_double {x : ℝ} (hx : x ≠ 0) :
    HasProd (fun p : ℕ × ℕ ↦
      (1 + x ^ 2 / ((2 * (p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * p.1))) ^ ((1 : ℝ) / ((p.1 : ℝ) + 1)) *
      (1 + x ^ 2 / (4 * ((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * p.1))) ^
        ((1 : ℝ) / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2))))
      (Real.sinh (π * x) / (π * x)) :=
  (hasProd_sinh_div_pi_reciprocal_both hx).1

/-- Double infinite product for `sinh π / π` via reciprocal multisection weights. -/
theorem hasProd_sinh_pi_div_pi_reciprocal_double :
    HasProd (fun p : ℕ × ℕ ↦
      (1 + 1 / ((2 * (p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * p.1))) ^ ((1 : ℝ) / ((p.1 : ℝ) + 1)) *
      (1 + 1 / (4 * ((p.2 : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * p.1))) ^
        ((1 : ℝ) / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2))))
      (Real.sinh π / π) := by
  simpa using hasProd_sinh_div_pi_reciprocal_double one_ne_zero

/-- Collapsed hyperbolic product identity for `sinh (π * x) / (π * x)`. -/
theorem hasProd_cosh_sinh_reciprocal {x : ℝ} (hx : x ≠ 0) :
    HasProd (fun j : ℕ ↦
      (Real.cosh (π * x / 2 ^ (j + 1))) ^ ((1 : ℝ) / ((j : ℝ) + 1)) *
      (Real.sinh (π * x / 2 ^ (j + 1)) * 2 ^ (j + 1) / (π * x)) ^
        ((1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2))))
      (Real.sinh (π * x) / (π * x)) :=
  (hasProd_sinh_div_pi_reciprocal_both hx).2

/-- Logarithmic series equivalent of the collapsed hyperbolic product, shifted to `j ≥ 1`. -/
theorem hasSum_log_cosh_sinh_reciprocal {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun j : ℕ ↦
      (Real.log (Real.cosh (π * x / 2 ^ (j + 2))) +
        Real.log (2 ^ (j + 2) / (π * x) * Real.sinh (π * x / 2 ^ (j + 2))) / ((j : ℝ) + 3)) /
        ((j : ℝ) + 2))
      ((1 / 2 : ℝ) * Real.log (2 / (π * x) * Real.sinh (π * x / 2))) := by
  have hpx : π * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
  have hsinh_pos : ∀ j : ℕ, 0 < Real.sinh (π * x / 2 ^ (j + 1)) * 2 ^ (j + 1) / (π * x) :=
    fun j ↦ by
      have hp := sinh_div_pos (div_ne_zero hx (by positivity : (2 : ℝ) ^ (j + 1) ≠ 0))
      have h2 : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
      convert hp using 1
      rw [show π * (x / (2 : ℝ) ^ (j + 1)) = π * x / 2 ^ (j + 1) by ring]
      field_simp [h2, hpx]
  have hlog : HasSum (fun j : ℕ ↦
      Real.log ((Real.cosh (π * x / 2 ^ (j + 1))) ^ ((1 : ℝ) / ((j : ℝ) + 1)) *
        (Real.sinh (π * x / 2 ^ (j + 1)) * 2 ^ (j + 1) / (π * x)) ^
          ((1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)))))
      (Real.log (Real.sinh (π * x) / (π * x))) :=
    hasSum_log_of_hasProd
      (fun j ↦ mul_pos (Real.rpow_pos_of_pos (Real.cosh_pos _) _)
        (Real.rpow_pos_of_pos (hsinh_pos j) _))
      (sinh_div_pos hx) (hasProd_cosh_sinh_reciprocal hx)
  have hshift := (hasSum_nat_add_iff' 1).mpr hlog
  have h0eq : Real.sinh (π * x / 2 ^ (0 + 1)) * 2 ^ (0 + 1) / (π * x) =
      2 / (π * x) * Real.sinh (π * x / 2) := by
    rw [zero_add, pow_one]; ring
  have h0_pos : 0 < 2 / (π * x) * Real.sinh (π * x / 2) := h0eq ▸ hsinh_pos 0
  have hdup : Real.sinh (π * x) / (π * x) =
      Real.cosh (π * x / 2) * (2 / (π * x) * Real.sinh (π * x / 2)) := by
    conv_lhs => rw [show π * x = 2 * (π * x / 2) by ring]
    rw [Real.sinh_two_mul]; field_simp [hpx]
  have hlim : Real.log (Real.sinh (π * x) / (π * x)) -
      ∑ i ∈ Finset.range 1,
        Real.log ((Real.cosh (π * x / 2 ^ (i + 1))) ^ ((1 : ℝ) / ((i : ℝ) + 1)) *
          (Real.sinh (π * x / 2 ^ (i + 1)) * 2 ^ (i + 1) / (π * x)) ^
            ((1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)))) =
      (1 / 2 : ℝ) * Real.log (2 / (π * x) * Real.sinh (π * x / 2)) := by
    rw [Finset.sum_range_one]
    rw [hdup, Real.log_mul (Real.cosh_pos _).ne' h0_pos.ne', h0eq,
      Real.log_mul (Real.rpow_pos_of_pos (Real.cosh_pos _) _).ne'
        (Real.rpow_pos_of_pos h0_pos _).ne',
      Real.log_rpow (Real.cosh_pos _), Real.log_rpow h0_pos]
    norm_num; ring
  rw [hlim] at hshift
  exact hshift.congr_fun fun j ↦ by
    have hjeq : Real.sinh (π * x / 2 ^ (j + 1 + 1)) * 2 ^ (j + 1 + 1) / (π * x) =
        2 ^ (j + 2) / (π * x) * Real.sinh (π * x / 2 ^ (j + 2)) := by ring
    have hjpos : 0 < 2 ^ (j + 2) / (π * x) * Real.sinh (π * x / 2 ^ (j + 2)) := by
      rw [← hjeq]; exact hsinh_pos (j + 1)
    rw [hjeq,
      Real.log_mul (Real.rpow_pos_of_pos (Real.cosh_pos _) _).ne'
        (Real.rpow_pos_of_pos hjpos _).ne',
      Real.log_rpow (Real.cosh_pos _), Real.log_rpow hjpos]
    have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
    have hj3 : (j : ℝ) + 3 ≠ 0 := by positivity
    push_cast; field_simp [hj2, hj3]; ring

/-! ### Differentiated hyperbolic series (`tanh`/`coth` and `sech²`/`csch²`) -/

private lemma tanh_eq_two_mul_coth_two_mul_sub_coth {u : ℝ} (hu : u ≠ 0) :
    Real.tanh u = 2 * Real.coth (2 * u) - Real.coth u := by
  have hsh : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
  have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.coth_def, Real.coth_def, Real.sinh_two_mul,
    Real.cosh_two_mul]
  field_simp [hsh, hch]; ring

private lemma hasSum_tanh_coth_reciprocal_of_pos {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ ↦
      (2 : ℝ) ^ (-(j : ℤ) - 2) / ((j : ℝ) + 2) *
        (Real.tanh (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) +
          (1 / ((j : ℝ) + 3)) * Real.coth (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2))))
      (Real.coth (π * x / 2) / 4) := by
  let C : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ (-(k : ℤ) - 1) * Real.coth (π * x * (2 : ℝ) ^ (-(k : ℤ) - 1))
  have hterm : ∀ j : ℕ,
      (2 : ℝ) ^ (-(j : ℤ) - 2) / ((j : ℝ) + 2) *
        (Real.tanh (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) +
          (1 / ((j : ℝ) + 3)) * Real.coth (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2))) =
      C j / ((j : ℝ) + 2) - C (j + 1) / (((j + 1 : ℕ) : ℝ) + 2) := fun j ↦ by
    have hu : π * x * (2 : ℝ) ^ (-(j : ℤ) - 2) ≠ 0 := by positivity
    have h2z : (2 : ℝ) ^ (-(j : ℤ) - 2) * 2 = (2 : ℝ) ^ (-(j : ℤ) - 1) := by
      rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    have h2u : 2 * (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) = π * x * (2 : ℝ) ^ (-(j : ℤ) - 1) := by
      rw [← h2z]; ring
    have hidx : (-((j + 1 : ℕ) : ℤ) - 1 : ℤ) = -(j : ℤ) - 2 := by push_cast; omega
    rw [tanh_eq_two_mul_coth_two_mul_sub_coth hu, h2u]
    dsimp only [C]; rw [hidx]
    have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
    have hj3 : (j : ℝ) + 3 ≠ 0 := by positivity
    push_cast; field_simp [hj2, hj3]
    rw [← h2z]; ring
  have hnonneg : ∀ j : ℕ, 0 ≤
      (2 : ℝ) ^ (-(j : ℤ) - 2) / ((j : ℝ) + 2) *
        (Real.tanh (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) +
          (1 / ((j : ℝ) + 3)) * Real.coth (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2))) := fun j ↦ by
    have hu : 0 < π * x * (2 : ℝ) ^ (-(j : ℤ) - 2) := by positivity
    have ht : 0 < Real.tanh (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos _)
    have hc : 0 < Real.coth (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) := Real.coth_pos_of_pos hu
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hC0 : C 0 / 2 = Real.coth (π * x / 2) / 4 := by
    dsimp only [C]
    simp only [Nat.cast_zero, neg_zero, zero_sub, zpow_neg_one]
    rw [show π * x * (2 : ℝ)⁻¹ = π * x / 2 by ring]; ring
  have hC_tendsto : Tendsto C atTop (𝓝 ((π * x)⁻¹)) := by
    have h0 : Tendsto (fun N : ℕ ↦ π * x * (2 : ℝ) ^ (-(N : ℤ) - 1)) atTop (𝓝 0) := by
      simpa using tendsto_two_zpow_neg_sub_one.const_mul (π * x)
    have hmc : Tendsto (fun N : ℕ ↦ Real.mulCoth (π * x * (2 : ℝ) ^ (-(N : ℤ) - 1)))
        atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.mulCoth_zero] using (Real.continuous_mulCoth.tendsto 0).comp h0
    have hmul : Tendsto (fun N : ℕ ↦ (π * x)⁻¹ *
        Real.mulCoth (π * x * (2 : ℝ) ^ (-(N : ℤ) - 1))) atTop (𝓝 ((π * x)⁻¹)) := by
      simpa using hmc.const_mul (π * x)⁻¹
    exact hmul.congr fun N ↦ by
      dsimp only [C]
      rw [Real.mulCoth_of_ne_zero (by positivity)]
      have hpx : π * x ≠ 0 := by positivity
      field_simp [hpx]
  have htail : Tendsto (fun N : ℕ ↦ C N / ((N : ℝ) + 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using hC_tendsto.mul hinv
  have hsub : Tendsto (fun N : ℕ ↦ C 0 / 2 - C N / ((N : ℝ) + 2)) atTop
      (𝓝 (Real.coth (π * x / 2) / 4)) := by
    simpa [hC0] using tendsto_const_nhds.sub htail
  exact hsub.congr fun N ↦ by
    simp_rw [hterm]
    simpa using (Finset.sum_range_sub' (fun k : ℕ ↦ C k / ((k : ℝ) + 2)) N).symm

/-- Hyperbolic tangent and cotangent reciprocal series. -/
theorem hasSum_tanh_coth_reciprocal {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun j : ℕ ↦
      (2 : ℝ) ^ (-(j : ℤ) - 2) / ((j : ℝ) + 2) *
        (Real.tanh (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) +
          (1 / ((j : ℝ) + 3)) * Real.coth (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2))))
      (Real.coth (π * x / 2) / 4) := by
  rcases lt_or_gt_of_ne hx with hxn | hxp
  · have hpos := (hasSum_tanh_coth_reciprocal_of_pos (neg_pos.mpr hxn)).neg
    have hlim : -(Real.coth (π * -x / 2) / 4) = Real.coth (π * x / 2) / 4 := by
      rw [show π * -x / 2 = -(π * x / 2) by ring, Real.coth_neg]; ring
    rw [hlim] at hpos
    exact hpos.congr_fun fun j ↦ by
      rw [show π * -x * (2 : ℝ) ^ (-(j : ℤ) - 2) = -(π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) by ring,
        Real.tanh_neg, Real.coth_neg]; ring
  · exact hasSum_tanh_coth_reciprocal_of_pos hxp

private lemma inv_cosh_sq_eq_inv_sinh_sq_sub {u : ℝ} (hu : u ≠ 0) :
    1 / Real.cosh u ^ 2 = 1 / Real.sinh u ^ 2 - 4 / Real.sinh (2 * u) ^ 2 := by
  have hsh : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
  have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [Real.sinh_two_mul]; field_simp [hsh, hch]
  nlinarith [Real.cosh_sq_sub_sinh_sq u]

private lemma sq_le_sinh_sq (u : ℝ) : u ^ 2 ≤ Real.sinh u ^ 2 := by
  rcases le_total 0 u with hu | hu
  · nlinarith [Real.self_le_sinh_iff.mpr hu]
  · have h := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr hu)
    rw [Real.sinh_neg] at h; nlinarith

/-- Squared hyperbolic secant and cosecant reciprocal series. -/
theorem hasSum_sech_sq_sub_csch_sq_reciprocal {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun j : ℕ ↦
      (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) / ((j : ℝ) + 2) *
        ((1 / Real.cosh (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) ^ 2) -
          (1 / ((j : ℝ) + 3)) * (1 / Real.sinh (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) ^ 2)))
      (-(1 / Real.sinh (π * x / 2) ^ 2) / 8) := by
  let D : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ (-(2 * (k : ℤ)) - 2) / Real.sinh (π * x * (2 : ℝ) ^ (-(k : ℤ) - 1)) ^ 2
  have hpx : π * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
  have hterm : ∀ j : ℕ,
      (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) / ((j : ℝ) + 2) *
        ((1 / Real.cosh (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) ^ 2) -
          (1 / ((j : ℝ) + 3)) * (1 / Real.sinh (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) ^ 2)) =
      D (j + 1) / (((j + 1 : ℕ) : ℝ) + 2) - D j / ((j : ℝ) + 2) := fun j ↦ by
    have hu : π * x * (2 : ℝ) ^ (-(j : ℤ) - 2) ≠ 0 :=
      mul_ne_zero hpx (zpow_ne_zero _ (by norm_num))
    have h2u : 2 * (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) = π * x * (2 : ℝ) ^ (-(j : ℤ) - 1) := by
      rw [show (-(j : ℤ) - 1 : ℤ) = (-(j : ℤ) - 2) + 1 by omega,
        zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    have h4z : (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) * 4 = (2 : ℝ) ^ (-(2 * (j : ℤ)) - 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    have hidx1 : (-(2 * ((j + 1 : ℕ) : ℤ)) - 2 : ℤ) = -(2 * (j : ℤ)) - 4 := by push_cast; omega
    have hidx2 : (-((j + 1 : ℕ) : ℤ) - 1 : ℤ) = -(j : ℤ) - 2 := by push_cast; omega
    rw [inv_cosh_sq_eq_inv_sinh_sq_sub hu, h2u]
    dsimp only [D]; rw [hidx1, hidx2]
    have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
    have hj3 : (j : ℝ) + 3 ≠ 0 := by positivity
    have hsh1 : Real.sinh (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) ≠ 0 := Real.sinh_ne_zero.mpr hu
    have hsh0 : Real.sinh (π * x * (2 : ℝ) ^ (-(j : ℤ) - 1)) ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_ne_zero hpx (zpow_ne_zero _ (by norm_num)))
    push_cast; field_simp [hj2, hj3, hsh1, hsh0]
    rw [← h4z]; ring
  have hsum_norm : Summable (fun j : ℕ ↦
      ‖(2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) / ((j : ℝ) + 2) *
        ((1 / Real.cosh (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) ^ 2) -
          (1 / ((j : ℝ) + 3)) * (1 / Real.sinh (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) ^ 2))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).add
        (summable_one_div_succ_sq.mul_left ((π * x)⁻¹ ^ 2)))
    rw [Real.norm_eq_abs]
    set u := π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)
    set t1 := (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) / ((j : ℝ) + 2) * (1 / Real.cosh u ^ 2)
    set t2 := (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) / ((j : ℝ) + 2) *
      ((1 / ((j : ℝ) + 3)) * (1 / Real.sinh u ^ 2))
    have ht1_nn : 0 ≤ t1 := by positivity
    have ht2_nn : 0 ≤ t2 := by positivity
    rw [show (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) / ((j : ℝ) + 2) *
        ((1 / Real.cosh u ^ 2) - (1 / ((j : ℝ) + 3)) * (1 / Real.sinh u ^ 2)) = t1 - t2 by
          dsimp only [t1, t2]; ring]
    have habs : |t1 - t2| ≤ t1 + t2 := by rw [abs_le]; constructor <;> linarith
    have ht1_le : t1 ≤ (1 / 4 : ℝ) ^ j := by
      dsimp only [t1]
      have hch' : 1 / Real.cosh u ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [Real.one_le_cosh u]
      have h2pow : (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) ≤ (1 / 4 : ℝ) ^ j := by
        have heq : (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ j := by
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_neg,
            show (2 * (j : ℤ)) = ((2 * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
            pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, one_div_pow, one_div]
          norm_num; ring
        rw [heq]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) j]
      calc (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) / ((j : ℝ) + 2) * (1 / Real.cosh u ^ 2)
          ≤ (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) / 1 * 1 := by gcongr; linarith
        _ ≤ (1 / 4 : ℝ) ^ j := by simpa using h2pow
    have ht2_le : t2 ≤ (π * x)⁻¹ ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
      dsimp only [t2]
      have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hpx (zpow_ne_zero _ (by norm_num)))
      have hsinh_le : 1 / Real.sinh u ^ 2 ≤ 1 / u ^ 2 :=
        one_div_le_one_div_of_le hu2 (sq_le_sinh_sq u)
      have h2eq : (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) * (1 / u ^ 2) = (π * x)⁻¹ ^ 2 := by
        dsimp only [u]
        rw [mul_pow, show ((2 : ℝ) ^ (-(j : ℤ) - 2)) ^ 2 = (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) by
          rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; omega]
        have h2z : (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) ≠ 0 := zpow_ne_zero _ (by norm_num)
        field_simp [hpx, h2z]
      have hden : ((j : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 2) * ((j : ℝ) + 3) := by nlinarith
      have hrew : (2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) / ((j : ℝ) + 2) *
            ((1 / ((j : ℝ) + 3)) * (1 / Real.sinh u ^ 2)) =
          ((2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) * (1 / Real.sinh u ^ 2)) *
            (1 / (((j : ℝ) + 2) * ((j : ℝ) + 3))) := by
        have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
        have hj3 : (j : ℝ) + 3 ≠ 0 := by positivity
        field_simp [hj2, hj3]
      rw [hrew]
      calc ((2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) * (1 / Real.sinh u ^ 2)) *
            (1 / (((j : ℝ) + 2) * ((j : ℝ) + 3)))
          ≤ ((2 : ℝ) ^ (-(2 * (j : ℤ)) - 4) * (1 / u ^ 2)) * (1 / ((j : ℝ) + 1) ^ 2) := by
            gcongr
        _ = (π * x)⁻¹ ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by rw [h2eq]
    exact habs.trans (add_le_add ht1_le ht2_le)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm]
  have hD0 : -(D 0 / 2) = -(1 / Real.sinh (π * x / 2) ^ 2) / 8 := by
    dsimp only [D]
    simp only [Nat.cast_zero, mul_zero, neg_zero, zero_sub, zpow_neg_one]
    rw [show π * x * (2 : ℝ)⁻¹ = π * x / 2 by ring]; norm_num; ring
  have hD_tendsto : Tendsto D atTop (𝓝 ((π * x)⁻¹ ^ 2)) := by
    have h0 : Tendsto (fun N : ℕ ↦ π * x * (2 : ℝ) ^ (-(N : ℤ) - 1)) atTop (𝓝 0) := by
      simpa using tendsto_two_zpow_neg_sub_one.const_mul (π * x)
    have hmc : Tendsto (fun N : ℕ ↦ Real.mulCoth (π * x * (2 : ℝ) ^ (-(N : ℤ) - 1)))
        atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.mulCoth_zero] using (Real.continuous_mulCoth.tendsto 0).comp h0
    have hch : Tendsto (fun N : ℕ ↦ Real.cosh (π * x * (2 : ℝ) ^ (-(N : ℤ) - 1)))
        atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.cosh_zero] using (Real.continuous_cosh.tendsto 0).comp h0
    have hquot : Tendsto (fun N : ℕ ↦ (π * x)⁻¹ ^ 2 *
        (Real.mulCoth (π * x * (2 : ℝ) ^ (-(N : ℤ) - 1)) /
          Real.cosh (π * x * (2 : ℝ) ^ (-(N : ℤ) - 1))) ^ 2)
        atTop (𝓝 ((π * x)⁻¹ ^ 2)) := by
      simpa using ((hmc.div hch one_ne_zero).pow 2).const_mul ((π * x)⁻¹ ^ 2)
    exact hquot.congr fun N ↦ by
      dsimp only [D]
      set u := π * x * (2 : ℝ) ^ (-(N : ℤ) - 1)
      have hu : u ≠ 0 := mul_ne_zero hpx (zpow_ne_zero _ (by norm_num))
      rw [Real.mulCoth_of_ne_zero hu, Real.coth_def]
      have hch_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
      have hsh_ne : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
      rw [show u * (Real.cosh u / Real.sinh u) / Real.cosh u = u / Real.sinh u by
        field_simp [hch_ne, hsh_ne], div_pow]
      dsimp only [u]
      rw [mul_pow, show ((2 : ℝ) ^ (-(N : ℤ) - 1)) ^ 2 = (2 : ℝ) ^ (-(2 * (N : ℤ)) - 2) by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; omega]
      field_simp [hpx, hsh_ne]
  have htail : Tendsto (fun N : ℕ ↦ D N / ((N : ℝ) + 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using hD_tendsto.mul hinv
  have hsub : Tendsto (fun N : ℕ ↦ D N / ((N : ℝ) + 2) - D 0 / 2) atTop
      (𝓝 (-(1 / Real.sinh (π * x / 2) ^ 2) / 8)) := by
    have h1 := htail.sub (tendsto_const_nhds (x := D 0 / 2))
    rwa [zero_sub, hD0] at h1
  exact hsub.congr fun N ↦ by
    simp_rw [hterm]
    simpa using (Finset.sum_range_sub (fun k : ℕ ↦ D k / ((k : ℝ) + 2)) N).symm

/-! ### Trigonometric products (`|x| < 2` real and `|x| < 4` complex) -/

private lemma sin_div_pos_of_abs_lt_pi {u : ℝ} (hu0 : u ≠ 0) (hu : |u| < π) :
    0 < Real.sin u / u := by
  rcases lt_or_gt_of_ne hu0 with hun | hup
  · have hs : 0 < Real.sin (-u) :=
      Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hun) (by rwa [abs_of_neg hun] at hu)
    rw [Real.sin_neg] at hs
    exact div_pos_of_neg_of_neg (by linarith) hun
  · exact div_pos (Real.sin_pos_of_pos_of_lt_pi hup (by rwa [abs_of_pos hup] at hu)) hup

private lemma sin_div_le_one {u : ℝ} (hu0 : u ≠ 0) : Real.sin u / u ≤ 1 := by
  have h : |Real.sin u / u| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.mpr hu0)]; exact Real.abs_sin_le_abs
  exact (le_abs_self _).trans h

private lemma tendsto_sin_div_nhdsWithin_zero :
    Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
  simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using
    (Real.hasDerivAt_sin 0).tendsto_slope_zero

private lemma abs_pi_mul_two_zpow_lt {x : ℝ} {k₀ k : ℕ} (hk₀ : |x| < (2 : ℝ) ^ (k₀ + 1))
    (hk : k₀ ≤ k) : |π * x * (2 : ℝ) ^ (-(k : ℤ) - 1)| < π := by
  rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
  have h2 : (2 : ℝ) ^ (-(k : ℤ) - 1) ≤ ((2 : ℝ) ^ (k₀ + 1))⁻¹ := by
    rw [show (-(k : ℤ) - 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; omega, zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  calc π * |x| * (2 : ℝ) ^ (-(k : ℤ) - 1)
      ≤ π * |x| * ((2 : ℝ) ^ (k₀ + 1))⁻¹ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ < π * (2 : ℝ) ^ (k₀ + 1) * ((2 : ℝ) ^ (k₀ + 1))⁻¹ :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hk₀ Real.pi_pos) (by positivity)
    _ = π := by field_simp [pow_ne_zero (k₀ + 1) (by norm_num : (2 : ℝ) ≠ 0)]

private lemma abs_pi_mul_two_zpow_lt_half {x : ℝ} {k₀ k : ℕ} (hk₀ : |x| < (2 : ℝ) ^ (k₀ + 1))
    (hk : k₀ + 1 ≤ k) : |π * x * (2 : ℝ) ^ (-(k : ℤ) - 1)| < π / 2 := by
  have h := abs_pi_mul_two_zpow_lt (k := k - 1) hk₀ (by omega)
  have h2 : (2 : ℝ) ^ (-(k : ℤ) - 1) = (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ) - 1) / 2 := by
    rw [show (-((k - 1 : ℕ) : ℤ) - 1 : ℤ) = (-(k : ℤ) - 1) + 1 by omega,
      zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  rw [h2, ← mul_div_assoc, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma hasProd_two_cos_sin_tail {x : ℝ} (hx0 : x ≠ 0) (k₀ : ℕ)
    (hk₀ : |x| < (2 : ℝ) ^ (k₀ + 1)) :
    HasProd (fun j : ℕ ↦
      (2 * Real.cos (π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2))) ^
          ((1 : ℝ) / (((k₀ + j : ℕ) : ℝ) + 2)) *
        (Real.sin (π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2)) / (2 * π * x)) ^
          ((1 : ℝ) / ((((k₀ + j : ℕ) : ℝ) + 2) * (((k₀ + j : ℕ) : ℝ) + 3))))
      ((Real.sin (π * x * (2 : ℝ) ^ (-(k₀ : ℤ) - 1)) /
        (π * x * (2 : ℝ) ^ (-(k₀ : ℤ) - 1))) ^ ((1 : ℝ) / ((k₀ : ℝ) + 2))) := by
  let θ : ℕ → ℝ := fun k ↦ π * x * (2 : ℝ) ^ (-(k : ℤ) - 1)
  let B : ℕ → ℝ := fun k ↦ Real.sin (θ k) / θ k
  have hpx : π * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx0
  have hθ_ne : ∀ k, θ k ≠ 0 := fun k ↦ mul_ne_zero hpx (zpow_ne_zero _ (by norm_num))
  have hB_pos : ∀ k, k₀ ≤ k → 0 < B k := fun k hk ↦
    sin_div_pos_of_abs_lt_pi (hθ_ne k) (abs_pi_mul_two_zpow_lt hk₀ hk)
  have hcos_pos : ∀ k, k₀ + 1 ≤ k → 0 < Real.cos (θ k) := fun k hk ↦ by
    have hlt := abs_lt.mp (abs_pi_mul_two_zpow_lt_half hk₀ hk)
    exact Real.cos_pos_of_mem_Ioo ⟨hlt.1, hlt.2⟩
  have hsin_div_pos : ∀ k, k₀ ≤ k → 0 < Real.sin (θ k) / (2 * π * x) := fun k hk ↦ by
    have heq : Real.sin (θ k) / (2 * π * x) = B k * ((2 : ℝ) ^ (-(k : ℤ) - 1) / 2) := by
      dsimp only [B, θ]; field_simp [hpx, zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [heq]; exact mul_pos (hB_pos k hk) (by positivity)
  have hB_rec : ∀ k : ℕ, B k = Real.cos (θ (k + 1)) * B (k + 1) := fun k ↦ by
    have h2θ : θ k = 2 * θ (k + 1) := by
      dsimp only [θ]
      rw [show (-(k : ℤ) - 1 : ℤ) = (-((k + 1 : ℕ) : ℤ) - 1) + 1 by push_cast; omega,
        zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    dsimp only [B]; rw [h2θ, Real.sin_two_mul]; field_simp [hθ_ne (k + 1)]
  have hidx_θ : ∀ j : ℕ,
      π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2) = θ (k₀ + j + 1) := fun j ↦ by
    dsimp only [θ]; congr 2; push_cast; omega
  have hlog_eq : ∀ j : ℕ,
      Real.log ((2 * Real.cos (θ (k₀ + j + 1))) ^ ((1 : ℝ) / (((k₀ + j : ℕ) : ℝ) + 2)) *
        (Real.sin (θ (k₀ + j + 1)) / (2 * π * x)) ^
          ((1 : ℝ) / ((((k₀ + j : ℕ) : ℝ) + 2) * (((k₀ + j : ℕ) : ℝ) + 3)))) =
      Real.log (Real.cos (θ (k₀ + j + 1))) / (((k₀ + j : ℕ) : ℝ) + 2) +
        Real.log (B (k₀ + j + 1)) / ((((k₀ + j : ℕ) : ℝ) + 2) * (((k₀ + j : ℕ) : ℝ) + 3)) :=
    fun j ↦ by
      have hc := hcos_pos (k₀ + j + 1) (by omega)
      have hs := hsin_div_pos (k₀ + j + 1) (by omega)
      have hBp := hB_pos (k₀ + j + 1) (by omega)
      have hsin_eq : Real.sin (θ (k₀ + j + 1)) / (2 * π * x) =
          B (k₀ + j + 1) / (2 : ℝ) ^ (k₀ + j + 3) := by
        dsimp only [B, θ]
        have h2 : (2 : ℝ) ^ (-((k₀ + j + 1 : ℕ) : ℤ) - 1) = ((2 : ℝ) ^ (k₀ + j + 2))⁻¹ := by
          rw [show (-((k₀ + j + 1 : ℕ) : ℤ) - 1 : ℤ) = -((k₀ + j + 2 : ℕ) : ℤ) by
            push_cast; omega, zpow_neg, zpow_natCast]
        have h3 : (2 : ℝ) ^ (k₀ + j + 3) = (2 : ℝ) ^ (k₀ + j + 2) * 2 := by
          rw [show k₀ + j + 3 = (k₀ + j + 2) + 1 by omega, pow_succ]
        rw [h2, h3]
        field_simp [hpx, pow_ne_zero (k₀ + j + 2) (by norm_num : (2 : ℝ) ≠ 0)]
      rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
          (Real.rpow_pos_of_pos hs _).ne',
        Real.log_rpow (by positivity), Real.log_rpow hs,
        Real.log_mul (by norm_num) hc.ne', hsin_eq,
        Real.log_div hBp.ne' (by positivity), Real.log_pow]
      have hk2 : (((k₀ + j : ℕ) : ℝ) + 2) ≠ 0 := by positivity
      have hk3 : (((k₀ + j : ℕ) : ℝ) + 3) ≠ 0 := by positivity
      push_cast; field_simp [hk2, hk3]; ring
  have hlog_tel : ∀ j : ℕ,
      Real.log (Real.cos (θ (k₀ + j + 1))) / (((k₀ + j : ℕ) : ℝ) + 2) +
        Real.log (B (k₀ + j + 1)) / ((((k₀ + j : ℕ) : ℝ) + 2) * (((k₀ + j : ℕ) : ℝ) + 3)) =
      Real.log (B (k₀ + j)) / (((k₀ + j : ℕ) : ℝ) + 2) -
        Real.log (B (k₀ + j + 1)) / (((k₀ + j : ℕ) : ℝ) + 3) := fun j ↦ by
    have hlogc : Real.log (B (k₀ + j)) =
        Real.log (Real.cos (θ (k₀ + j + 1))) + Real.log (B (k₀ + j + 1)) := by
      rw [hB_rec (k₀ + j),
        Real.log_mul (hcos_pos (k₀ + j + 1) (by omega)).ne' (hB_pos (k₀ + j + 1) (by omega)).ne']
    rw [hlogc]
    have hk2 : (((k₀ + j : ℕ) : ℝ) + 2) ≠ 0 := by positivity
    have hk3 : (((k₀ + j : ℕ) : ℝ) + 3) ≠ 0 := by positivity
    field_simp [hk2, hk3]; ring
  have hneg_nonneg : ∀ j : ℕ, 0 ≤
      -(Real.log (Real.cos (θ (k₀ + j + 1))) / (((k₀ + j : ℕ) : ℝ) + 2) +
        Real.log (B (k₀ + j + 1)) / ((((k₀ + j : ℕ) : ℝ) + 2) * (((k₀ + j : ℕ) : ℝ) + 3))) :=
    fun j ↦ by
      have h1 : Real.log (Real.cos (θ (k₀ + j + 1))) ≤ 0 :=
        Real.log_nonpos (hcos_pos _ (by omega)).le (Real.cos_le_one _)
      have h2 : Real.log (B (k₀ + j + 1)) ≤ 0 :=
        Real.log_nonpos (hB_pos _ (by omega)).le (sin_div_le_one (hθ_ne _))
      have hd1 := div_nonpos_of_nonpos_of_nonneg h1
        (by positivity : (0 : ℝ) ≤ ((k₀ + j : ℕ) : ℝ) + 2)
      have hd2 := div_nonpos_of_nonpos_of_nonneg h2
        (by positivity : (0 : ℝ) ≤ (((k₀ + j : ℕ) : ℝ) + 2) * (((k₀ + j : ℕ) : ℝ) + 3))
      linarith
  have hsum_neg : HasSum (fun j : ℕ ↦
      -(Real.log (Real.cos (θ (k₀ + j + 1))) / (((k₀ + j : ℕ) : ℝ) + 2) +
        Real.log (B (k₀ + j + 1)) / ((((k₀ + j : ℕ) : ℝ) + 2) * (((k₀ + j : ℕ) : ℝ) + 3))))
      (-(Real.log (B k₀) / ((k₀ : ℝ) + 2))) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hneg_nonneg]
    have hθ_tendsto : Tendsto (fun N : ℕ ↦ θ (k₀ + N)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun N ↦ hθ_ne (k₀ + N)⟩
      have h2 : Tendsto (fun N : ℕ ↦ π * x * ((2 : ℝ) ^ (-(k₀ : ℤ)) *
          (2 : ℝ) ^ (-(N : ℤ) - 1))) atTop (𝓝 0) := by
        simpa using (tendsto_two_zpow_neg_sub_one.const_mul _).const_mul (π * x)
      exact h2.congr fun N ↦ by
        dsimp only [θ]
        congr 1
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; ring
    have hlogB_tendsto : Tendsto (fun N : ℕ ↦ Real.log (B (k₀ + N))) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp
          (tendsto_sin_div_nhdsWithin_zero.comp hθ_tendsto)
    have hinv_tendsto : Tendsto (fun N : ℕ ↦ (((k₀ + N : ℕ) : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have hnat : Tendsto (fun N : ℕ ↦ (N : ℝ) + ((k₀ : ℝ) + 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_inv_atTop_zero.comp hnat).congr fun N ↦ by
        simp only [Function.comp_apply, Nat.cast_add]; congr 1; ring
    have htail : Tendsto (fun N : ℕ ↦ Real.log (B (k₀ + N)) / (((k₀ + N : ℕ) : ℝ) + 2))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hlogB_tendsto.mul hinv_tendsto
    have hlim : Tendsto (fun N : ℕ ↦
        Real.log (B (k₀ + N)) / (((k₀ + N : ℕ) : ℝ) + 2) - Real.log (B k₀) / ((k₀ : ℝ) + 2))
        atTop (𝓝 (-(Real.log (B k₀) / ((k₀ : ℝ) + 2)))) := by
      simpa using htail.sub tendsto_const_nhds
    exact hlim.congr fun N ↦ by
      have htel := Finset.sum_range_sub (fun m : ℕ ↦
        Real.log (B (k₀ + m)) / (((k₀ + m : ℕ) : ℝ) + 2)) N
      have hcongr : ∑ j ∈ Finset.range N,
          -(Real.log (Real.cos (θ (k₀ + j + 1))) / (((k₀ + j : ℕ) : ℝ) + 2) +
            Real.log (B (k₀ + j + 1)) /
              ((((k₀ + j : ℕ) : ℝ) + 2) * (((k₀ + j : ℕ) : ℝ) + 3))) =
          ∑ j ∈ Finset.range N,
            (Real.log (B (k₀ + (j + 1))) / (((k₀ + (j + 1) : ℕ) : ℝ) + 2) -
              Real.log (B (k₀ + j)) / (((k₀ + j : ℕ) : ℝ) + 2)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hlog_tel j, show k₀ + (j + 1) = k₀ + j + 1 by omega]; push_cast; ring
      rw [hcongr, htel]; simp
  have hsum : HasSum (fun j : ℕ ↦
      Real.log ((2 * Real.cos (π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2))) ^
          ((1 : ℝ) / (((k₀ + j : ℕ) : ℝ) + 2)) *
        (Real.sin (π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2)) / (2 * π * x)) ^
          ((1 : ℝ) / ((((k₀ + j : ℕ) : ℝ) + 2) * (((k₀ + j : ℕ) : ℝ) + 3)))))
      (Real.log (B k₀) / ((k₀ : ℝ) + 2)) := by
    have h1 := hsum_neg.neg
    rw [neg_neg] at h1
    exact h1.congr_fun fun j ↦ by rw [hidx_θ j, hlog_eq j, neg_neg]
  have hprod := Real.hasProd_of_hasSum_log (fun j ↦ by
    rw [hidx_θ j]
    exact mul_pos (Real.rpow_pos_of_pos (by linarith [hcos_pos (k₀ + j + 1) (by omega)]) _)
      (Real.rpow_pos_of_pos (hsin_div_pos (k₀ + j + 1) (by omega)) _)) hsum
  have hexp : Real.exp (Real.log (B k₀) / ((k₀ : ℝ) + 2)) =
      B k₀ ^ ((1 : ℝ) / ((k₀ : ℝ) + 2)) := by
    rw [Real.rpow_def_of_pos (hB_pos k₀ le_rfl)]; congr 1; ring
  rwa [hexp] at hprod

private lemma hasProd_two_cos_sin_tail_complex {x : ℝ} (hx0 : x ≠ 0) (k₀ : ℕ)
    (hk₀ : |x| < (2 : ℝ) ^ (k₀ + 1)) :
    HasProd (fun j : ℕ ↦
      ((2 * Real.cos (π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2)) : ℝ) : ℂ) ^
          ((1 : ℂ) / (((k₀ + j : ℕ) : ℂ) + 2)) *
        ((Real.sin (π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2)) / (2 * π * x) : ℝ) : ℂ) ^
          ((1 : ℂ) / ((((k₀ + j : ℕ) : ℂ) + 2) * (((k₀ + j : ℕ) : ℂ) + 3))))
      ((((Real.sin (π * x * (2 : ℝ) ^ (-(k₀ : ℤ) - 1)) /
        (π * x * (2 : ℝ) ^ (-(k₀ : ℤ) - 1))) ^ ((1 : ℝ) / ((k₀ : ℝ) + 2)) : ℝ) : ℂ)) := by
  have hpx : π * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx0
  have ht := (Complex.continuous_ofReal.tendsto _).comp (hasProd_two_cos_sin_tail hx0 k₀ hk₀)
  have hc : HasProd (fun j : ℕ ↦
      (((2 * Real.cos (π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2))) ^
          ((1 : ℝ) / (((k₀ + j : ℕ) : ℝ) + 2)) *
        (Real.sin (π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2)) / (2 * π * x)) ^
          ((1 : ℝ) / ((((k₀ + j : ℕ) : ℝ) + 2) * (((k₀ + j : ℕ) : ℝ) + 3))) : ℝ) : ℂ))
      ((((Real.sin (π * x * (2 : ℝ) ^ (-(k₀ : ℤ) - 1)) /
        (π * x * (2 : ℝ) ^ (-(k₀ : ℤ) - 1))) ^ ((1 : ℝ) / ((k₀ : ℝ) + 2)) : ℝ) : ℂ)) :=
    ht.congr fun s ↦ by simp only [Function.comp_apply, Complex.ofReal_prod]
  refine hc.congr_fun fun j ↦ ?_
  have hidx : (-((k₀ + j : ℕ) : ℤ) - 2 : ℤ) = -((k₀ + j + 1 : ℕ) : ℤ) - 1 := by push_cast; omega
  have hθ : |π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2)| < π / 2 := by
    rw [hidx]; exact abs_pi_mul_two_zpow_lt_half hk₀ (by omega)
  have hc_nn : 0 ≤ 2 * Real.cos (π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2)) := by
    have h1 := abs_lt.mp hθ; linarith [Real.cos_pos_of_mem_Ioo ⟨h1.1, h1.2⟩]
  have hs_nn : 0 ≤ Real.sin (π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2)) / (2 * π * x) := by
    have hu_ne : π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2) ≠ 0 :=
      mul_ne_zero hpx (zpow_ne_zero _ (by norm_num))
    have hp := sin_div_pos_of_abs_lt_pi hu_ne (lt_trans hθ (by linarith [Real.pi_pos]))
    have heq : Real.sin (π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2)) / (2 * π * x) =
        (Real.sin (π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2)) /
          (π * x * (2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2))) *
          ((2 : ℝ) ^ (-((k₀ + j : ℕ) : ℤ) - 2) / 2) := by
      field_simp [hpx, zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [heq]; exact mul_nonneg hp.le (by positivity)
  symm
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hc_nn, Complex.ofReal_cpow hs_nn]
  push_cast; rfl

/-- Real-valued trigonometric infinite product identity for `0 < |x| < 2`. -/
theorem hasProd_two_cos_sin_reciprocal_real {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2) :
    HasProd (fun j : ℕ ↦
      (2 * Real.cos (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2))) ^ ((1 : ℝ) / ((j : ℝ) + 2)) *
      (Real.sin (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) / (2 * π * x)) ^
        ((1 : ℝ) / (((j : ℝ) + 2) * ((j : ℝ) + 3))))
      (Real.sqrt (2 / (π * x) * Real.sin (π * x / 2))) := by
  have h := hasProd_two_cos_sin_tail hx0 0 (by simpa using hx)
  simp only [Nat.cast_zero, zero_add, neg_zero, zero_sub, zpow_neg_one] at h
  have hlim : (Real.sin (π * x * (2 : ℝ)⁻¹) / (π * x * (2 : ℝ)⁻¹)) ^ ((1 : ℝ) / 2) =
      Real.sqrt (2 / (π * x) * Real.sin (π * x / 2)) := by
    rw [Real.sqrt_eq_rpow, show π * x * (2 : ℝ)⁻¹ = π * x / 2 by ring]
    congr 1; ring
  rwa [hlim] at h

private lemma hasProd_nat_cons {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    {f : ℕ → M} {P : M} (h : HasProd (fun j : ℕ ↦ f (j + 1)) P) :
    HasProd f (f 0 * P) := by
  have hmul : Tendsto (fun s : Finset ℕ ↦ f 0 * ∏ j ∈ s, f (j + 1)) atTop (𝓝 (f 0 * P)) :=
    tendsto_const_nhds.mul h
  have hcomp : Tendsto (fun s : Finset ℕ ↦
      f 0 * ∏ j ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), f (j + 1))
      atTop (𝓝 (f 0 * P)) := by
    refine hmul.comp (tendsto_atTop_atTop.mpr fun b ↦
      ⟨b.map ⟨Nat.succ, Nat.succ_injective⟩, fun s hs x hx ↦ ?_⟩)
    exact Finset.mem_preimage.mpr (hs (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
  rw [HasProd]
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop ({0} : Finset ℕ)] with s hs
  rw [← Finset.mul_prod_erase s f (hs (Finset.mem_singleton_self 0))]
  congr 1
  refine Finset.prod_bij (fun j _ ↦ Nat.succ j)
    (fun j hj ↦ Finset.mem_erase.mpr ⟨Nat.succ_ne_zero j, Finset.mem_preimage.mp hj⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_erase.mp hk).1
  exact ⟨j, Finset.mem_preimage.mpr (Finset.mem_erase.mp hk).2, rfl⟩

private lemma hasProd_zero_of_eq_zero {R : Type*} [CommMonoidWithZero R] [TopologicalSpace R]
    {f : ℕ → R} (h0 : f 0 = 0) : HasProd f 0 := by
  rw [HasProd]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop ({0} : Finset ℕ)] with s hs
  exact (Finset.prod_eq_zero (hs (Finset.mem_singleton_self 0)) h0).symm

/-- Complex principal-branch trigonometric infinite product identity for `0 < |x| < 4`. -/
theorem hasProd_two_cos_sin_reciprocal_complex {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 4) :
    HasProd (fun j : ℕ ↦
      ((2 * Real.cos (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) : ℝ) : ℂ) ^ ((1 : ℂ) / ((j : ℂ) + 2)) *
      ((Real.sin (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) / (2 * π * x) : ℝ) : ℂ) ^
        ((1 : ℂ) / (((j : ℂ) + 2) * ((j : ℂ) + 3))))
      (((2 / (π * x) * Real.sin (π * x / 2) : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) := by
  have hpx : π * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx0
  rcases lt_trichotomy |x| 2 with hlt | heq | hgt
  · have hc := hasProd_two_cos_sin_tail_complex hx0 0 (by simpa using hlt)
    simp only [Nat.cast_zero, zero_add, neg_zero, zero_sub, zpow_neg_one] at hc
    have hB0_nn : 0 ≤ 2 / (π * x) * Real.sin (π * x / 2) := by
      have hp := sin_div_pos_of_abs_lt_pi (u := π * x / 2) (div_ne_zero hpx (by norm_num)) (by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.pi_pos])
      have heq0 : Real.sin (π * x / 2) / (π * x / 2) = 2 / (π * x) * Real.sin (π * x / 2) := by
        field_simp [hpx]
      linarith [heq0 ▸ hp]
    have hlim : (((Real.sin (π * x * (2 : ℝ)⁻¹) / (π * x * (2 : ℝ)⁻¹)) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) =
        (((2 / (π * x) * Real.sin (π * x / 2) : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) := by
      rw [show π * x * (2 : ℝ)⁻¹ = π * x / 2 by ring,
        show Real.sin (π * x / 2) / (π * x / 2) = 2 / (π * x) * Real.sin (π * x / 2) by
          field_simp [hpx],
        Complex.ofReal_cpow hB0_nn]
      push_cast; rfl
    rwa [hlim] at hc
  · have hcos0 : Real.cos (π * x * (2 : ℝ) ^ (-(0 : ℤ) - 2)) = 0 := by
      rw [show (2 : ℝ) ^ (-(0 : ℤ) - 2) = 1 / 4 by norm_num]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp heq with rfl | rfl
      · rw [show π * 2 * (1 / 4 : ℝ) = π / 2 by ring]; exact Real.cos_pi_div_two
      · rw [show π * -2 * (1 / 4 : ℝ) = -(π / 2) by ring, Real.cos_neg]; exact Real.cos_pi_div_two
    have hsin0 : Real.sin (π * x / 2) = 0 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp heq with rfl | rfl
      · rw [show π * 2 / 2 = π by ring]; exact Real.sin_pi
      · rw [show π * -2 / 2 = -π by ring, Real.sin_neg, Real.sin_pi, neg_zero]
    rw [hsin0, mul_zero, Complex.ofReal_zero, Complex.zero_cpow (by norm_num)]
    refine hasProd_zero_of_eq_zero ?_
    have h0 : ((2 * Real.cos (π * x * (2 : ℝ) ^ (-((0 : ℕ) : ℤ) - 2)) : ℝ) : ℂ) = 0 := by
      simp only [Nat.cast_zero, hcos0, mul_zero, Complex.ofReal_zero]
    rw [h0, Complex.zero_cpow (by norm_num), zero_mul]
  · let θ₁ : ℝ := π * x * (2 : ℝ) ^ (-(1 : ℤ) - 1)
    let B₁ : ℝ := Real.sin θ₁ / θ₁
    have hθ₁_eq : θ₁ = π * x / 4 := by dsimp only [θ₁]; norm_num; ring
    have hθ₁_gt : π / 2 < |θ₁| := by
      rw [hθ₁_eq, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [Real.pi_pos]
    have hθ₁_lt : |θ₁| < π := by
      rw [hθ₁_eq, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [Real.pi_pos]
    have hB₁_pos : 0 < B₁ :=
      sin_div_pos_of_abs_lt_pi (by rw [hθ₁_eq]; exact div_ne_zero hpx (by norm_num)) hθ₁_lt
    have hcos₁_neg : Real.cos θ₁ < 0 := by
      rcases lt_or_gt_of_ne hx0 with hxn | hxp
      · have hθn : θ₁ < 0 := by rw [hθ₁_eq]; nlinarith [Real.pi_pos]
        rw [← Real.cos_neg]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by rwa [abs_of_neg hθn] at hθ₁_gt)
          (by linarith [abs_of_neg hθn ▸ hθ₁_lt, Real.pi_pos])
      · have hθp : 0 < θ₁ := by rw [hθ₁_eq]; nlinarith [Real.pi_pos]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by rwa [abs_of_pos hθp] at hθ₁_gt)
          (by linarith [abs_of_pos hθp ▸ hθ₁_lt, Real.pi_pos])
    have htail_c := hasProd_two_cos_sin_tail_complex hx0 1 (by
      have h22 : (2 : ℝ) ^ (1 + 1) = 4 := by norm_num
      linarith)
    have htail_c' : HasProd (fun j : ℕ ↦
        ((2 * Real.cos (π * x * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ) - 2)) : ℝ) : ℂ) ^
            ((1 : ℂ) / (((j + 1 : ℕ) : ℂ) + 2)) *
          ((Real.sin (π * x * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ) - 2)) / (2 * π * x) : ℝ) : ℂ) ^
            ((1 : ℂ) / ((((j + 1 : ℕ) : ℂ) + 2) * (((j + 1 : ℕ) : ℂ) + 3))))
        ((B₁ ^ ((1 : ℝ) / 3) : ℝ) : ℂ) := by
      have hlim1 : ((((Real.sin (π * x * (2 : ℝ) ^ (-((1 : ℕ) : ℤ) - 1)) /
          (π * x * (2 : ℝ) ^ (-((1 : ℕ) : ℤ) - 1))) ^ ((1 : ℝ) / (((1 : ℕ) : ℝ) + 2)) : ℝ) : ℂ)) =
          ((B₁ ^ ((1 : ℝ) / 3) : ℝ) : ℂ) := by
        dsimp only [B₁, θ₁]; norm_num
      rw [hlim1] at htail_c
      exact htail_c.congr_fun fun j ↦ by rw [Nat.add_comm 1 j]
    have hfull := hasProd_nat_cons (f := fun j : ℕ ↦
      ((2 * Real.cos (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) : ℝ) : ℂ) ^ ((1 : ℂ) / ((j : ℂ) + 2)) *
      ((Real.sin (π * x * (2 : ℝ) ^ (-(j : ℤ) - 2)) / (2 * π * x) : ℝ) : ℂ) ^
        ((1 : ℂ) / (((j : ℂ) + 2) * ((j : ℂ) + 3)))) htail_c'
    have h0_eq :
        (((2 * Real.cos (π * x * (2 : ℝ) ^ (-((0 : ℕ) : ℤ) - 2)) : ℝ) : ℂ) ^
            ((1 : ℂ) / (((0 : ℕ) : ℂ) + 2)) *
          ((Real.sin (π * x * (2 : ℝ) ^ (-((0 : ℕ) : ℤ) - 2)) / (2 * π * x) : ℝ) : ℂ) ^
            ((1 : ℂ) / ((((0 : ℕ) : ℂ) + 2) * (((0 : ℕ) : ℂ) + 3)))) *
          ((B₁ ^ ((1 : ℝ) / 3) : ℝ) : ℂ) =
        (((2 / (π * x) * Real.sin (π * x / 2) : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) := by
      have harg0 : π * x * (2 : ℝ) ^ (-((0 : ℕ) : ℤ) - 2) = θ₁ := by
        rw [hθ₁_eq]; norm_num; ring
      have hsin1 : Real.sin θ₁ / (2 * π * x) = B₁ / 8 := by
        dsimp only [B₁]; rw [hθ₁_eq]; field_simp [hpx]; ring
      have hB0_eq : 2 / (π * x) * Real.sin (π * x / 2) = Real.cos θ₁ * B₁ := by
        dsimp only [B₁]
        rw [show π * x / 2 = 2 * θ₁ by rw [hθ₁_eq]; ring, Real.sin_two_mul, hθ₁_eq]
        field_simp [hpx]; ring
      have hB0_nonpos : 2 / (π * x) * Real.sin (π * x / 2) ≤ 0 := by
        rw [hB0_eq]; exact mul_nonpos_of_nonpos_of_nonneg hcos₁_neg.le hB₁_pos.le
      have hexp1 : ((1 : ℂ) / (((0 : ℕ) : ℂ) + 2)) = (1 : ℂ) / 2 := by norm_num
      have hexp2 : ((1 : ℂ) / ((((0 : ℕ) : ℂ) + 2) * (((0 : ℕ) : ℂ) + 3))) = ((1 / 6 : ℝ) : ℂ) := by
        norm_num
      rw [harg0, hsin1, hexp1, hexp2,
        Complex.ofReal_cpow_of_nonpos (by linarith : 2 * Real.cos θ₁ ≤ 0),
        Complex.ofReal_cpow_of_nonpos hB0_nonpos,
        ← Complex.ofReal_cpow (by positivity : 0 ≤ B₁ / 8)]
      have hneg2 : (-((2 * Real.cos θ₁ : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) =
          (((-(2 * Real.cos θ₁)) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, Complex.ofReal_cpow (by linarith)]; push_cast; rfl
      have hnegB0 : (-((2 / (π * x) * Real.sin (π * x / 2) : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) =
          (((-(2 / (π * x) * Real.sin (π * x / 2))) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, Complex.ofReal_cpow (by linarith)]; push_cast; rfl
      rw [hneg2, hnegB0]
      have hreal_eq : (-(2 * Real.cos θ₁)) ^ ((1 : ℝ) / 2) *
          (B₁ / 8) ^ ((1 : ℝ) / 6) * B₁ ^ ((1 : ℝ) / 3) =
          (-(2 / (π * x) * Real.sin (π * x / 2))) ^ ((1 : ℝ) / 2) := by
        have hnc : 0 < -Real.cos θ₁ := neg_pos.mpr hcos₁_neg
        have h8 : (8 : ℝ) ^ ((1 : ℝ) / 6) = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [show -(2 * Real.cos θ₁) = 2 * (-Real.cos θ₁) by ring,
          Real.mul_rpow (by norm_num) hnc.le, Real.div_rpow hB₁_pos.le (by norm_num), h8,
          hB0_eq, show -(Real.cos θ₁ * B₁) = (-Real.cos θ₁) * B₁ by ring,
          Real.mul_rpow hnc.le hB₁_pos.le]
        have hBpow : B₁ ^ ((1 : ℝ) / 6) * B₁ ^ ((1 : ℝ) / 3) = B₁ ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hB₁_pos]; norm_num
        have h2ne : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
        calc (2 : ℝ) ^ ((1 : ℝ) / 2) * (-Real.cos θ₁) ^ ((1 : ℝ) / 2) *
              (B₁ ^ ((1 : ℝ) / 6) / (2 : ℝ) ^ ((1 : ℝ) / 2)) * B₁ ^ ((1 : ℝ) / 3)
            = (-Real.cos θ₁) ^ ((1 : ℝ) / 2) * (B₁ ^ ((1 : ℝ) / 6) * B₁ ^ ((1 : ℝ) / 3)) := by
              field_simp [h2ne]
          _ = (-Real.cos θ₁) ^ ((1 : ℝ) / 2) * B₁ ^ ((1 : ℝ) / 2) := by rw [hBpow]
      calc (((-(2 * Real.cos θ₁)) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (↑π * Complex.I * (1 / 2)) *
            (((B₁ / 8) ^ ((1 : ℝ) / 6) : ℝ) : ℂ) * ((B₁ ^ ((1 : ℝ) / 3) : ℝ) : ℂ)
          = ((((-(2 * Real.cos θ₁)) ^ ((1 : ℝ) / 2) *
              (B₁ / 8) ^ ((1 : ℝ) / 6) * B₁ ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) *
              Complex.exp (↑π * Complex.I * (1 / 2)) := by push_cast; ring
        _ = (((-(2 / (π * x) * Real.sin (π * x / 2))) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (↑π * Complex.I * (1 / 2)) := by rw [hreal_eq]
    rwa [h0_eq] at hfull

/-! ### Cubic Gamma product identities -/

private lemma exp_pi_div_three_I :
    Complex.exp (Complex.I * (π : ℂ) / 3) =
      ((1 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
  rw [show Complex.I * (π : ℂ) / 3 = ((π / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private lemma exp_five_pi_div_three_I :
    Complex.exp (Complex.I * (π : ℂ) * 5 / 3) =
      ((1 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
  rw [show Complex.I * (π : ℂ) * 5 / 3 =
      2 * (π : ℂ) * Complex.I + ((-(π / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private lemma gamma_complex_cubic_ne_zero {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Complex.Gamma ((a : ℂ) - (b : ℂ) * (1 - Complex.I * (Real.sqrt 3 : ℂ))) ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m hm ↦ ?_
  by_cases hb : b = 0
  · subst hb
    have hre : a = -(m : ℝ) := by simpa using congr_arg Complex.re hm
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · have him : b * Real.sqrt 3 = 0 := by simpa using congr_arg Complex.im hm
    exact hb ((mul_eq_zero.mp him).resolve_right (Real.sqrt_ne_zero'.mpr (by norm_num)))

private lemma gamma_conj_mul_eq_norm_sq (z : ℂ) :
    Complex.Gamma (starRingEnd ℂ z) * Complex.Gamma z = ((‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.Gamma_conj, Complex.conj_mul']; push_cast; rfl

private lemma prod_gamma_cubic_roots (a y : ℝ) :
    ∏ j : Fin 3, (Complex.Gamma ((a : ℂ) - (y : ℂ) *
      Complex.exp (Complex.I * (π : ℂ) * (2 * (j : ℂ) + 1) / 3)))⁻¹ =
    ((Real.Gamma (a + y) * ‖Complex.Gamma ((a : ℂ) - ((y / 2 : ℝ) : ℂ) *
      (1 - Complex.I * (Real.sqrt 3 : ℂ)))‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
  let z : ℂ := (a : ℂ) - ((y / 2 : ℝ) : ℂ) * (1 - Complex.I * (Real.sqrt 3 : ℂ))
  rw [Fin.prod_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  rw [show Complex.I * (π : ℂ) * (2 * 0 + 1) / 3 = Complex.I * (π : ℂ) / 3 by ring,
    show Complex.I * (π : ℂ) * (2 * 1 + 1) / 3 = (π : ℂ) * Complex.I by ring,
    show Complex.I * (π : ℂ) * (2 * 2 + 1) / 3 = Complex.I * (π : ℂ) * 5 / 3 by ring,
    exp_pi_div_three_I, Complex.exp_pi_mul_I, exp_five_pi_div_three_I]
  have ha0 : (a : ℂ) - (y : ℂ) *
      (((1 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) = starRingEnd ℂ z := by
    dsimp only [z]
    simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have ha1 : (a : ℂ) - (y : ℂ) * (-1) = ((a + y : ℝ) : ℂ) := by push_cast; ring
  have ha2 : (a : ℂ) - (y : ℂ) *
      (((1 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) = z := by
    dsimp only [z]; push_cast; ring
  rw [ha0, ha1, ha2, Complex.Gamma_ofReal,
    show (Complex.Gamma (starRingEnd ℂ z))⁻¹ * ((Real.Gamma (a + y) : ℂ))⁻¹ *
        (Complex.Gamma z)⁻¹ =
      ((Real.Gamma (a + y) : ℂ) * (Complex.Gamma (starRingEnd ℂ z) * Complex.Gamma z))⁻¹ by
        rw [mul_inv, mul_inv]; ring,
    gamma_conj_mul_eq_norm_sq]
  dsimp only [z]; rw [Complex.ofReal_mul]

/-- Cubic Euler product evaluation in terms of `Real.Gamma` and `Complex.Gamma`. -/
theorem hasProd_one_add_cube_div_eq_gamma (x : ℝ) :
    HasProd (fun m : ℕ ↦ 1 + x ^ 3 / ((m : ℝ) + 1) ^ 3)
      (1 / (Real.Gamma (x + 1) *
        ‖Complex.Gamma ((1 : ℂ) - ((x / 2 : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sqrt 3 : ℂ)))‖ ^ 2)) := by
  have hc := hasProd_one_add_div_pow_eq_gamma_one_sub (by omega : 2 ≤ 3) (x : ℂ)
  simp only [Nat.cast_ofNat] at hc
  let z : ℂ := (1 : ℂ) - ((x / 2 : ℝ) : ℂ) * (1 - Complex.I * (Real.sqrt 3 : ℂ))
  have hprod3 : ∏ j ∈ Finset.range 3,
      (Complex.Gamma (1 - (x : ℂ) * Complex.exp
        (Complex.I * (π : ℂ) * (2 * (j : ℂ) + 1) / 3)))⁻¹ =
      ((1 / (Real.Gamma (x + 1) * ‖Complex.Gamma z‖ ^ 2) : ℝ) : ℂ) := by
    rw [← Fin.prod_univ_eq_prod_range
      (fun j : ℕ ↦ (Complex.Gamma (1 - (x : ℂ) * Complex.exp
        (Complex.I * (π : ℂ) * (2 * (j : ℂ) + 1) / 3)))⁻¹) 3]
    have h := prod_gamma_cubic_roots 1 x
    rw [show (1 : ℝ) + x = x + 1 by ring] at h
    simpa only [Complex.ofReal_one, one_div, Complex.ofReal_inv] using h
  rw [hprod3] at hc
  have hre : Tendsto (fun s : Finset ℕ ↦
      Complex.re (∏ m ∈ s, (1 + (x : ℂ) ^ 3 / ((m : ℂ) + 1) ^ 3)))
      atTop (𝓝 (Complex.re ((1 / (Real.Gamma (x + 1) * ‖Complex.Gamma z‖ ^ 2) : ℝ) : ℂ))) :=
    (Complex.continuous_re.tendsto _).comp hc
  rw [Complex.ofReal_re] at hre
  exact hre.congr fun s ↦ by
    have heq : (∏ m ∈ s, (1 + (x : ℂ) ^ 3 / ((m : ℂ) + 1) ^ 3)) =
        ((∏ m ∈ s, (1 + x ^ 3 / ((m : ℝ) + 1) ^ 3) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun m _ ↦ by push_cast; rfl
    rw [heq, Complex.ofReal_re]

/-- Odd-index cubic Euler product evaluation in terms of `Real.Gamma` and `Complex.Gamma`. -/
theorem hasProd_one_add_cube_div_odd_eq_gamma (x : ℝ) :
    HasProd (fun n : ℕ ↦ 1 + x ^ 3 / (2 * (n : ℝ) + 1) ^ 3)
      (π ^ ((3 : ℝ) / 2) / (Real.Gamma (1 / 2 + x / 2) *
        ‖Complex.Gamma ((1 / 2 : ℂ) - ((x / 4 : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sqrt 3 : ℂ)))‖ ^ 2)) := by
  by_cases hx : x = -1
  · subst hx
    rw [show (1 / 2 : ℝ) + (-1 : ℝ) / 2 = 0 by norm_num, Real.Gamma_zero, zero_mul, div_zero]
    exact hasProd_zero_of_eq_zero (by norm_num)
  have hx3_ne : 1 + x ^ 3 ≠ 0 := fun h0 ↦ by
    have hfac : (x + 1) * (x ^ 2 - x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hx (by linarith)
    · nlinarith [sq_nonneg (x - 1 / 2)]
  have hb : ∀ m : ℕ, (m : ℂ) + 1 + (1 / 2 : ℂ) ≠ 0 := fun m hm ↦ by
    have hre : (m : ℝ) + 1 + (1 / 2 : ℝ) = 0 := by simpa using congr_arg Complex.re hm
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hbx : (1 / 2 : ℂ) ^ 3 + ((x / 2 : ℝ) : ℂ) ^ 3 ≠ 0 := fun h0 ↦ by
    have hre : (1 / 2 : ℝ) ^ 3 + (x / 2) ^ 3 = 0 := by
      simpa [pow_three] using congr_arg Complex.re h0
    exact hx3_ne (by linarith)
  have hc := Complex.hasProd_one_add_div_pow_eq_gamma (by omega : 2 ≤ 3) hb hbx
  simp only [Nat.cast_ofNat] at hc
  let z : ℂ := (1 / 2 : ℂ) - ((x / 4 : ℝ) : ℂ) * (1 - Complex.I * (Real.sqrt 3 : ℂ))
  let G : ℝ := Real.Gamma (1 / 2 + x / 2) * ‖Complex.Gamma z‖ ^ 2
  have hprod3 : ∏ j : Fin 3,
      (Complex.Gamma ((1 / 2 : ℂ) - ((x / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (π : ℂ) * (2 * (j : ℂ) + 1) / 3)))⁻¹ = ((G : ℂ))⁻¹ := by
    have h := prod_gamma_cubic_roots (1 / 2) (x / 2)
    have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    have hx4 : ((x / 2 / 2 : ℝ) : ℂ) = ((x / 4 : ℝ) : ℂ) := by congr 1; ring
    rwa [h12, hx4] at h
  have hlim : Complex.Gamma (1 + (1 / 2 : ℂ)) ^ 3 /
        ((1 / 2 : ℂ) ^ 3 + ((x / 2 : ℝ) : ℂ) ^ 3) *
      ∏ j : Fin 3,
        (Complex.Gamma ((1 / 2 : ℂ) - ((x / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (π : ℂ) * (2 * (j : ℂ) + 1) / 3)))⁻¹ =
      ((π ^ ((3 : ℝ) / 2) / ((1 + x ^ 3) * G) : ℝ) : ℂ) := by
    rw [hprod3, add_comm (1 : ℂ) (1 / 2 : ℂ), Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num),
      Complex.Gamma_one_half_eq, mul_pow]
    have hpi3 : ((π : ℂ) ^ ((1 : ℂ) / 2)) ^ 3 = ((π ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ), ← Complex.ofReal_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      norm_num
    have hden : (1 / 2 : ℂ) ^ 3 + ((x / 2 : ℝ) : ℂ) ^ 3 =
        (1 / 2 : ℂ) ^ 3 * ((1 + x ^ 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hpi3, hden, mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℂ) ^ 3 ≠ 0),
      div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv, ← Complex.ofReal_mul,
      ← Complex.ofReal_div]
  rw [hlim] at hc
  have hre : Tendsto (fun s : Finset ℕ ↦
      Complex.re (∏ m ∈ s, (1 + (((x / 2 : ℝ) : ℂ) / ((m : ℂ) + 1 + (1 / 2 : ℂ))) ^ 3)))
      atTop (𝓝 (Complex.re ((π ^ ((3 : ℝ) / 2) / ((1 + x ^ 3) * G) : ℝ) : ℂ))) :=
    (Complex.continuous_re.tendsto _).comp hc
  rw [Complex.ofReal_re] at hre
  have htail : HasProd (fun m : ℕ ↦ 1 + x ^ 3 / (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 3)
      (π ^ ((3 : ℝ) / 2) / ((1 + x ^ 3) * G)) :=
    hre.congr fun s ↦ by
      have heq : (∏ m ∈ s, (1 + (((x / 2 : ℝ) : ℂ) / ((m : ℂ) + 1 + (1 / 2 : ℂ))) ^ 3)) =
          ((∏ m ∈ s, (1 + x ^ 3 / (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 3) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        push_cast; congr 1
        have hbase : ((x : ℂ) / 2) / ((m : ℂ) + 1 + (1 / 2 : ℂ)) =
            (x : ℂ) / (2 * ((m : ℂ) + 1) + 1) := by
          have h1 : (m : ℂ) + 1 + (1 / 2 : ℂ) = (2 * ((m : ℂ) + 1) + 1) / 2 := by ring
          rw [h1, div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0)]
        rw [hbase, div_pow]
      rw [heq, Complex.ofReal_re]
  have hfull := hasProd_nat_cons (f := fun n : ℕ ↦ 1 + x ^ 3 / (2 * (n : ℝ) + 1) ^ 3) htail
  have h0eq : (1 + x ^ 3 / (2 * ((0 : ℕ) : ℝ) + 1) ^ 3) *
      (π ^ ((3 : ℝ) / 2) / ((1 + x ^ 3) * G)) = π ^ ((3 : ℝ) / 2) / G := by
    have h0 : 1 + x ^ 3 / (2 * ((0 : ℕ) : ℝ) + 1) ^ 3 = 1 + x ^ 3 := by norm_num
    rw [h0, ← mul_div_assoc, mul_div_mul_left _ _ hx3_ne]
  rwa [h0eq] at hfull

/-- Cubic Gamma reciprocal-weight multisection product identity for `x > -1`. -/
theorem hasProd_gamma_cubic_reciprocal {x : ℝ} (hx : -1 < x) :
    HasProd (fun j : ℕ ↦
      (π ^ ((3 : ℝ) / 2) / (Real.Gamma (1 / 2 + (2 : ℝ) ^ (-(j : ℤ) - 1) * x) *
        ‖Complex.Gamma ((1 / 2 : ℂ) - ((2 : ℝ) ^ (-(j : ℤ) - 2) * x : ℂ) *
          (1 - Complex.I * (Real.sqrt 3 : ℂ)))‖ ^ 2)) ^ ((1 : ℝ) / ((j : ℝ) + 1)) *
      (1 / (Real.Gamma (1 + (2 : ℝ) ^ (-(j : ℤ) - 1) * x) *
        ‖Complex.Gamma ((1 : ℂ) - ((2 : ℝ) ^ (-(j : ℤ) - 2) * x : ℂ) *
          (1 - Complex.I * (Real.sqrt 3 : ℂ)))‖ ^ 2)) ^
        ((1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2))))
      (1 / (Real.Gamma (x + 1) *
        ‖Complex.Gamma ((1 : ℂ) - ((x / 2 : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sqrt 3 : ℂ)))‖ ^ 2)) := by
  have hx3 : -1 < x ^ 3 := by
    rcases le_total 0 x with h0 | h0
    · nlinarith [pow_nonneg h0 3]
    · nlinarith [sq_nonneg x]
  let a : ℕ → ℝ := fun m ↦ 1 + x ^ 3 / (m : ℝ) ^ 3
  let δ : ℝ := min 1 (1 + x ^ 3)
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hle_δ : ∀ m, 1 ≤ m → δ ≤ a m := fun m hm ↦ by
    dsimp only [a]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
    rcases le_total 0 (x ^ 3) with h0 | h0
    · exact hδ1.trans (by linarith [div_nonneg h0 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3)])
    · have hle : x ^ 3 ≤ x ^ 3 / (m : ℝ) ^ 3 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      exact (min_le_right _ _).trans (by linarith)
  let g : ℕ → ℝ := fun j ↦
    π ^ ((3 : ℝ) / 2) / (Real.Gamma (1 / 2 + (2 : ℝ) ^ (-(j : ℤ) - 1) * x) *
      ‖Complex.Gamma ((1 / 2 : ℂ) - ((2 : ℝ) ^ (-(j : ℤ) - 2) * x : ℂ) *
        (1 - Complex.I * (Real.sqrt 3 : ℂ)))‖ ^ 2)
  let h : ℕ → ℝ := fun j ↦
    1 / (Real.Gamma (1 + (2 : ℝ) ^ (-(j : ℤ) - 1) * x) *
      ‖Complex.Gamma ((1 : ℂ) - ((2 : ℝ) ^ (-(j : ℤ) - 2) * x : ℂ) *
        (1 - Complex.I * (Real.sqrt 3 : ℂ)))‖ ^ 2)
  let P : ℝ := 1 / (Real.Gamma (x + 1) *
    ‖Complex.Gamma ((1 : ℂ) - ((x / 2 : ℝ) : ℂ) * (1 - Complex.I * (Real.sqrt 3 : ℂ)))‖ ^ 2)
  have hshift_gt : ∀ j : ℕ, -1 / 2 < (2 : ℝ) ^ (-(j : ℤ) - 1) * x := fun j ↦ by
    have h2le : (2 : ℝ) ^ (-(j : ℤ) - 1) ≤ 1 / 2 := by
      rw [show (-(j : ℤ) - 1 : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; omega,
        zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by norm_num) (by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ j + 1)))
    rcases le_total 0 x with h0 | h0
    · linarith [mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(j : ℤ) - 1)) h0]
    · nlinarith
  have hg : ∀ j, 0 < g j := fun j ↦ by
    dsimp only [g]
    have hG : 0 < Real.Gamma (1 / 2 + (2 : ℝ) ^ (-(j : ℤ) - 1) * x) :=
      Real.Gamma_pos_of_pos (by linarith [hshift_gt j])
    have hne := gamma_complex_cubic_ne_zero (a := 1 / 2) (by norm_num)
      ((2 : ℝ) ^ (-(j : ℤ) - 2) * x)
    exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
      (mul_pos hG (sq_pos_of_pos (norm_pos_iff.mpr (by push_cast at hne ⊢; exact hne))))
  have hh : ∀ j, 0 < h j := fun j ↦ by
    dsimp only [h]
    have hG : 0 < Real.Gamma (1 + (2 : ℝ) ^ (-(j : ℤ) - 1) * x) :=
      Real.Gamma_pos_of_pos (by linarith [hshift_gt j])
    have hne := gamma_complex_cubic_ne_zero (a := 1) one_pos ((2 : ℝ) ^ (-(j : ℤ) - 2) * x)
    exact div_pos one_pos
      (mul_pos hG (sq_pos_of_pos (norm_pos_iff.mpr (by push_cast at hne ⊢; exact hne))))
  have hodd : ∀ j, HasProd (fun n : ℕ ↦ a ((2 * n + 1) * 2 ^ j)) (g j) := fun j ↦ by
    have h1 := hasProd_one_add_cube_div_odd_eq_gamma ((2 : ℝ) ^ (-(j : ℤ)) * x)
    have hlim : π ^ ((3 : ℝ) / 2) /
        (Real.Gamma (1 / 2 + (2 : ℝ) ^ (-(j : ℤ)) * x / 2) *
          ‖Complex.Gamma ((1 / 2 : ℂ) - (((2 : ℝ) ^ (-(j : ℤ)) * x / 4 : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sqrt 3 : ℂ)))‖ ^ 2) = g j := by
      dsimp only [g]
      have h12 : (2 : ℝ) ^ (-(j : ℤ)) * x / 2 = (2 : ℝ) ^ (-(j : ℤ) - 1) * x := by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
      have h14 : (((2 : ℝ) ^ (-(j : ℤ)) * x / 4 : ℝ) : ℂ) =
          ((2 : ℝ) ^ (-(j : ℤ) - 2) * x : ℂ) := by
        rw [show (2 : ℝ) ^ (-(j : ℤ)) * x / 4 = (2 : ℝ) ^ (-(j : ℤ) - 2) * x by
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring]
        push_cast; rfl
      rw [h12, h14]
    rw [hlim] at h1
    exact h1.congr_fun fun n ↦ by
      dsimp only [a]; push_cast
      rw [zpow_neg, zpow_natCast]
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      have h2n : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h2j, h2n]
  have heven : ∀ j, HasProd (fun n : ℕ ↦ a ((2 * n + 2) * 2 ^ j)) (h j) := fun j ↦ by
    have h1 := hasProd_one_add_cube_div_eq_gamma ((2 : ℝ) ^ (-(j : ℤ) - 1) * x)
    have hlim : 1 / (Real.Gamma ((2 : ℝ) ^ (-(j : ℤ) - 1) * x + 1) *
        ‖Complex.Gamma ((1 : ℂ) - (((2 : ℝ) ^ (-(j : ℤ) - 1) * x / 2 : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sqrt 3 : ℂ)))‖ ^ 2) = h j := by
      dsimp only [h]
      have h12 : (((2 : ℝ) ^ (-(j : ℤ) - 1) * x / 2 : ℝ) : ℂ) =
          ((2 : ℝ) ^ (-(j : ℤ) - 2) * x : ℂ) := by
        rw [show (2 : ℝ) ^ (-(j : ℤ) - 1) * x / 2 = (2 : ℝ) ^ (-(j : ℤ) - 2) * x by
          rw [show (-(j : ℤ) - 2 : ℤ) = (-(j : ℤ) - 1) + (-1) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring]
        push_cast; rfl
      rw [add_comm ((2 : ℝ) ^ (-(j : ℤ) - 1) * x) 1, h12]
    rw [hlim] at h1
    exact h1.congr_fun fun n ↦ by
      dsimp only [a]; push_cast
      rw [show (-(j : ℤ) - 1 : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; omega,
        zpow_neg, zpow_natCast, pow_succ]
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2n : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h2j, hn1, h2n]; ring
  have hfull : HasProd (fun m : ℕ ↦ a (m + 1)) P :=
    (hasProd_one_add_cube_div_eq_gamma x).congr_fun fun m ↦ by dsimp only [a]; push_cast; rfl
  have hbound : ∀ m, 1 ≤ m → |Real.log (a m)| ≤ (|x ^ 3| / δ) / (m : ℝ) ^ 2 := fun m hm ↦ by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm23 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
    calc |Real.log (a m)|
        ≤ |x ^ 3 / (m : ℝ) ^ 3| / δ := abs_log_one_add_le hδ0 hδ1 (hle_δ m hm)
      _ = (|x ^ 3| / δ) / (m : ℝ) ^ 3 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) ^ 3)]; ring
      _ ≤ (|x ^ 3| / δ) / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hm23
  exact (hasProd_ex3_2_2_fiberwise a (fun m hm ↦ lt_of_lt_of_le hδ0 (hle_δ m hm)) g h hg hh
    (by positivity) hodd heven hfull hbound).2

end Papers.arxiv_2305_17585
