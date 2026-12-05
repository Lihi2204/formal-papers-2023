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

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_16094.ConeVPV
public import Papers.arxiv_2309_16094.HessenbergExp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Right-Hyperpyramid VPV Engine and 2D Identities

This module formalizes Campbell's general `n`-dimensional right-hyperpyramid visible point vector
(VPV) product engine (`RightPyramidNonzero n` for general `∑ b_i + c = 1` and `RightPyramidAll n`
at unit weights `b_i = 0, c = 1`), the Campbell lower-Hessenberg determinant Taylor expansion, and
the core Section 6 2D identities (`\eqref{21.01r}`–`\eqref{21.04r}`, `y = 1/2` regular, reciprocal,
and alternating products, and the `y = 1/2` alternating determinant series) from
*Visible Point Vector Partition Identities for Hyperpyramid Lattices* (`arXiv:2309.16094`),
in Lean with standard Lean axioms.

## Main declarations

* `rightNonzeroLayerSum`, `rightAllUnitLayerSum`, `rightAllKernel`: symmetric layer sums along
  `[-k, k] \ {0}` and `[-k, k]` and their multi-dimensional products.
* `summable_rightNonzeroLayerSum_prod`, `hasProd_rightPyramidNonzero_vpv`,
  `multipliable_rightPyramidNonzero_vpv`, `rightPyramidNonzero_vpv_tprod_eq_exp_tsum`,
  `hasProd_rightPyramidNonzero_vpv_rec`, `rightPyramidNonzero_vpv_rec_tprod_eq_exp_neg_tsum`:
  general `(n + 1)`-dimensional right-hyperpyramid VPV product identity on
  `RightPyramidNonzero n` under sharp corner-monomial convergence conditions.
* `summable_rightAllUnitLayerSum_prod`, `hasProd_rightPyramidAll_unit_vpv`,
  `multipliable_rightPyramidAll_unit_vpv`, `rightPyramidAll_unit_vpv_tprod_eq_exp_tsum`,
  `hasProd_rightPyramidAll_unit_vpv_rec`, `rightPyramidAll_unit_vpv_rec_tprod_eq_exp_neg_tsum`,
  `rightAll_hasSum_campbellExp`, `rightAll_tsum_campbellExp`: full `RightPyramidAll n` unit-weight
  (`b_i = 0, c = 1`) identities (including zero-coordinate axis VPVs) and Campbell determinant
  series.
* `rightPyramidNonzero2D_tprod_eq_exp_tsum`, `rightPyramidAll2D_unit_tprod_eq_exp_tsum`,
  `rightPyramidAll2D_unit_tprod_eq_mul_nonzero`: 2D right-hyperpyramid VPV identities and the
  explicit `(1 - z)⁻¹` factor separating `RightPyramidAll 1` from `RightPyramidNonzero 1`.
* `rightPyramidAll2D_unit_tprod_eq_exp_log`, `rightPyramidAll2D_unit_rec_tprod_eq_exp_log`,
  `rightPyramidAll2D_unit_alt_tprod_eq_exp_log`, `rightPyramidNonzero2D_unit_tprod_eq_exp_log`,
  `rightPyramidAll2D_unit_tprod_eq_cpow`, `rightPyramidAll2D_unit_rec_tprod_eq_cpow`,
  `rightPyramidAll2D_unit_real_rpow`: 2D closed forms (`a = 0, b = 1`).
* `rightPyramidAll2D_half_tprod`, `rightPyramidAll2D_half_rec_tprod`,
  `rightPyramidAll2D_half_alt_tprod`, `rightAll2DAltKernel`,
  `rightAll2D_half_alt_hasSum_campbellExp`: exact `y = 1/2` evaluations and Campbell determinant
  series for the alternating product.

## Source correspondence

* Section 6 (`\eqref{21.01r}`–`\eqref{21.04r}` and `y = 1/2`): 2D theorems and `y = 1/2`
  specializations.
* Section 8 (Theorem `\eqref{21.13r}` and determinant series): general `n`-dimensional right
  square hyperpyramid identities and `campbellExpMatrix` expansions.

## Formalization Notes

* Section 6 & Section 8 (`\eqref{21.01r}`, `\eqref{21.13r}`): the product indices exclude zero
  coordinates (`RightPyramidNonzero`) while the inner sums include the `m = 0` term `+ 1`
  (`RightPyramidAll`). For `b_i = 0 (i < n), c = 1`, `RightPyramidAll` matches the closed forms;
  for general exponents `∑ b_i + c = 1`, `RightPyramidNonzero` holds with `m ≠ 0` inner sums.
* Section 6 (`y = 1/2`): the source pairs `(1 - z^k / 2^j)^{-1/k}` with the Taylor series of the
  `RightPyramidAll 1` alternating product `∏ (1 + z^k / 2^j)^{1/k}`, swaps `^{4/3}` to `^{3/4}`,
  and omits `(1 - z)` / `(1 + z)` / `(1 - 2z)` in the expanded factorizations.
* Section 8 (`\eqref{21.13r}`): `|x_i| < 1` diverges on negative exponents (requiring `x_i ≠ 0`
  and the `2^n` corner bounds `‖x_n * ∏ x_i^{±1}‖ < 1`).
-/

@[expose] public section

namespace Papers.arxiv_2309_16094

open Finset
open scoped BigOperators Nat Real Topology

/-! ### 1. Complex Power/Log Helpers and General n-Dimensional Theorems -/

section Helpers

private lemma one_sub_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 - w).re := by
  have h := abs_le.mp (Complex.abs_re_le_norm w)
  linarith [h.1, h.2, Complex.sub_re 1 w, Complex.one_re]

private lemma one_add_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 + w).re := by
  have h := abs_le.mp (Complex.abs_re_le_norm w)
  linarith [h.1, h.2, Complex.add_re 1 w, Complex.one_re]

private lemma one_sub_slitPlane {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane := by
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (z := -w) (by simpa)

private lemma one_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_slitPlane hw)

private lemma cpow_of_real_pos_mul {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ≠ 0) (s : ℂ) :
    ((r : ℂ) * x) ^ s = (r : ℂ) ^ s * x ^ s := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hx), Complex.log_ofReal_mul hr hx,
    Complex.ofReal_log hr.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hrC, ← Complex.cpow_def_of_ne_zero hx]

private lemma inv_one_sub_cpow_eq_exp {w : ℂ} (hw : ‖w‖ < 1) (c : ℂ) :
    (1 / (1 - w)) ^ c = Complex.exp (c * (-Complex.log (1 - w))) := by
  have hslit := one_sub_slitPlane hw
  rw [one_div, Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hslit),
    Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hslit), ← Complex.exp_neg]
  congr 1; ring

private lemma one_sub_cpow_eq_exp {w : ℂ} (hw : ‖w‖ < 1) (c : ℂ) :
    (1 - w) ^ c = Complex.exp (-c * (-Complex.log (1 - w))) := by
  rw [Complex.cpow_def_of_ne_zero (one_sub_ne_zero hw)]
  congr 1; ring

private lemma one_add_cpow_eq_one_sub_sq_mul_inv {w : ℂ} (hw : ‖w‖ < 1) (c : ℂ) :
    (1 + w) ^ c = (1 - w ^ 2) ^ c * (1 / (1 - w)) ^ c := by
  have hp1 : 1 + w ∈ Complex.slitPlane := Complex.mem_slitPlane_of_norm_lt_one hw
  have hw2 : ‖w ^ 2‖ < 1 := by simpa [norm_pow] using pow_lt_one₀ (norm_nonneg w) hw two_ne_zero
  have harg1 : |(1 + w).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_add_re_pos hw))
  have harg2 : |(1 - w).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_re_pos hw))
  have hlog : Complex.log (1 - w ^ 2) = Complex.log (1 - w) + Complex.log (1 + w) := by
    rw [show (1 - w ^ 2 : ℂ) = (1 - w) * (1 + w) by ring]
    refine Complex.log_mul (one_sub_ne_zero hw) (Complex.slitPlane_ne_zero hp1) ⟨?_, ?_⟩ <;>
      linarith [abs_lt.mp harg1, abs_lt.mp harg2]
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hp1),
    Complex.cpow_def_of_ne_zero (one_sub_ne_zero hw2), inv_one_sub_cpow_eq_exp hw,
    ← Complex.exp_add]
  congr 1; rw [hlog]; ring

private lemma norm_cpow_neg_int_le {j : ℤ} (hj : j ≠ 0) {k : ℕ} (hjk : |j| ≤ k) (s : ℂ) :
    ‖((j : ℤ) : ℂ) ^ (-s)‖ ≤ Real.exp (Real.pi * |s.im|) * (k : ℝ) ^ ⌈max 0 (-s.re)⌉₊ := by
  have hjC : ((j : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hj
  have hnorm_j : 1 ≤ ‖((j : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hj
  have hjkR : ‖((j : ℤ) : ℂ)‖ ≤ (k : ℝ) := by
    rw [Complex.norm_intCast]; exact_mod_cast hjk
  have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans hnorm_j hjkR)
  rw [Complex.cpow_def_of_ne_zero hjC, Complex.norm_exp, Complex.mul_re, Complex.log_re,
    Complex.log_im, Complex.neg_re, Complex.neg_im]
  have him : -(((j : ℤ) : ℂ).arg * (-s.im)) ≤ Real.pi * |s.im| :=
    calc -(((j : ℤ) : ℂ).arg * (-s.im)) ≤ |((j : ℤ) : ℂ).arg * s.im| := by
          simpa using le_abs_self (((j : ℤ) : ℂ).arg * s.im)
      _ = |((j : ℤ) : ℂ).arg| * |s.im| := abs_mul _ _
      _ ≤ Real.pi * |s.im| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)
  have hre : Real.log ‖((j : ℤ) : ℂ)‖ * (-s.re) ≤ Real.log (k : ℝ) * ⌈max 0 (-s.re)⌉₊ := by
    calc Real.log ‖((j : ℤ) : ℂ)‖ * (-s.re)
        ≤ Real.log ‖((j : ℤ) : ℂ)‖ * max 0 (-s.re) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.log_nonneg hnorm_j)
      _ ≤ Real.log (k : ℝ) * max 0 (-s.re) :=
          mul_le_mul_of_nonneg_right (Real.log_le_log (lt_of_lt_of_le zero_lt_one hnorm_j) hjkR)
            (le_max_left _ _)
      _ ≤ Real.log (k : ℝ) * ⌈max 0 (-s.re)⌉₊ :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Real.log_nonneg (le_trans hnorm_j hjkR))
  calc Real.exp (Real.log ‖((j : ℤ) : ℂ)‖ * (-s.re) - ((j : ℤ) : ℂ).arg * (-s.im))
      = Real.exp (Real.log ‖((j : ℤ) : ℂ)‖ * (-s.re) + -(((j : ℤ) : ℂ).arg * (-s.im))) := by
        ring_nf
    _ ≤ Real.exp (Real.log (k : ℝ) * ⌈max 0 (-s.re)⌉₊ + Real.pi * |s.im|) :=
        Real.exp_le_exp.mpr (add_le_add hre him)
    _ = Real.exp (Real.pi * |s.im|) * (k : ℝ) ^ ⌈max 0 (-s.re)⌉₊ := by
        rw [Real.exp_add, mul_comm, ← Real.rpow_natCast (k : ℝ), Real.rpow_def_of_pos hkpos]

private noncomputable def cornerRho {n : ℕ} (x : Fin n → ℂ) (z : ℂ) : ℝ :=
  ‖z‖ * ∏ i : Fin n, max ‖x i‖ ‖x i‖⁻¹

private lemma cornerRho_nonneg {n : ℕ} (x : Fin n → ℂ) (z : ℂ) : 0 ≤ cornerRho x z :=
  mul_nonneg (norm_nonneg z)
    (Finset.prod_nonneg fun _ _ ↦ le_trans (norm_nonneg _) (le_max_left _ _))

private lemma one_le_max_norm_inv {w : ℂ} (hw : w ≠ 0) : (1 : ℝ) ≤ max ‖w‖ ‖w‖⁻¹ := by
  by_cases h1 : 1 ≤ ‖w‖
  · exact le_trans h1 (le_max_left _ _)
  · push Not at h1
    exact le_trans (one_le_inv₀ (norm_pos_iff.mpr hw) |>.mpr h1.le) (le_max_right _ _)

private lemma cornerRho_lt_one {n : ℕ} {x : Fin n → ℂ} {z : ℂ} (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    cornerRho x z < 1 := by
  let ε : Fin n → ℤ := fun i ↦ if 1 ≤ ‖x i‖ then 1 else -1
  have hlt := hcorner ε fun i ↦ by dsimp [ε]; split_ifs <;> simp
  rw [norm_mul, norm_prod] at hlt
  have hprod : ∏ i : Fin n, max ‖x i‖ ‖x i‖⁻¹ = ∏ i : Fin n, ‖x i ^ ε i‖ := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [ε]; split_ifs with h1
    · rw [zpow_one, max_eq_left (le_trans (inv_le_one_of_one_le₀ h1) h1)]
    · push Not at h1
      rw [zpow_neg_one, norm_inv,
        max_eq_right (le_trans h1.le (one_le_inv₀ (norm_pos_iff.mpr (hx0 i)) |>.mpr h1.le))]
  simpa [cornerRho, hprod] using hlt

private lemma norm_lt_one_of_corner {n : ℕ} {x : Fin n → ℂ} {z : ℂ} (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    ‖z‖ ≤ cornerRho x z ∧ cornerRho x z < 1 := by
  refine ⟨?_, cornerRho_lt_one hx0 hcorner⟩
  have hprod : 1 ≤ ∏ i : Fin n, max ‖x i‖ ‖x i‖⁻¹ :=
    Finset.one_le_prod₀ fun i _ ↦ one_le_max_norm_inv (hx0 i)
  simpa [cornerRho] using le_mul_of_one_le_right (norm_nonneg z) hprod

private lemma norm_zpow_le_max_pow {w : ℂ} (hw : w ≠ 0) {j : ℤ} {k : ℕ} (hjk : |j| ≤ k) :
    ‖w ^ j‖ ≤ (max ‖w‖ ‖w‖⁻¹) ^ k := by
  have hjnat : j.natAbs ≤ k := by have := Int.natCast_natAbs j; omega
  have hstep : ‖w ^ j‖ ≤ (max ‖w‖ ‖w‖⁻¹) ^ j.natAbs := by
    rcases Int.natAbs_eq j with hj | hj
    · conv_lhs => rw [hj]
      rw [zpow_natCast, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg w) (le_max_left _ _) _
    · conv_lhs => rw [hj]
      rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg w)) (le_max_right _ _) _
  exact hstep.trans (pow_le_pow_right₀ (one_le_max_norm_inv hw) hjnat)

private lemma norm_monomial_le_cornerRho {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    (hx0 : ∀ i : Fin n, x i ≠ 0) {a : Fin (n + 1) → ℤ} (ha : a ∈ RightPyramidAll n) :
    ‖(∏ i : Fin n, x i ^ a i.castSucc) * z ^ a (Fin.last n)‖ ≤
      cornerRho x z ^ (a (Fin.last n)).natAbs := by
  set k := (a (Fin.last n)).natAbs
  have hk_eq : a (Fin.last n) = (k : ℤ) := by have := ha.2; omega
  rw [norm_mul, norm_prod, hk_eq, zpow_natCast, norm_pow, cornerRho, mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg z) k)
  calc ∏ i : Fin n, ‖x i ^ a i.castSucc‖
      ≤ ∏ _i : Fin n, (max ‖x _i‖ ‖x _i‖⁻¹) ^ k :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun i _ ↦ norm_zpow_le_max_pow (hx0 i) (by have := ha.1 i; have := ha.2; omega)
    _ = (∏ i : Fin n, max ‖x i‖ ‖x i‖⁻¹) ^ k := by rw [← Finset.prod_pow]

private lemma norm_monomial_lt_one {n : ℕ} {x : Fin n → ℂ} {z : ℂ} (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1)
    {a : Fin (n + 1) → ℤ} (ha : a ∈ RightPyramidAll n) :
    ‖(∏ i : Fin n, x i ^ a i.castSucc) * z ^ a (Fin.last n)‖ < 1 := by
  have hkpos : 0 < (a (Fin.last n)).natAbs := by have := ha.2; omega
  exact (norm_monomial_le_cornerRho hx0 ha).trans_lt
    (pow_lt_one₀ (cornerRho_nonneg x z) (cornerRho_lt_one hx0 hcorner) hkpos.ne')

private def posNatEquiv : ℕ ≃ {h : ℕ // 1 ≤ h} where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun h := h.1 - 1
  left_inv _ := rfl
  right_inv h := Subtype.ext (Nat.sub_add_cancel h.2)

private lemma hasSum_posNat_taylor_neg_log {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun h : {h : ℕ // 1 ≤ h} ↦ w ^ h.1 / (h.1 : ℂ)) (-Complex.log (1 - w)) := by
  refine (posNatEquiv.hasSum_iff (f := fun h : {h : ℕ // 1 ≤ h} ↦ w ^ h.1 / (h.1 : ℂ))).mp ?_
  refine (Complex.hasSum_taylorSeries_neg_log' hw).congr_fun fun k ↦ ?_
  simp [posNatEquiv, Nat.cast_add_one]

private lemma summable_pos_mul_geom {d : ℕ} {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ d * M ^ (k + 1) := by
  have hbase := summable_norm_pow_mul_geometric_of_norm_lt_one d (r := M)
    (by simpa [Real.norm_of_nonneg hM0] using hM1)
  refine (hbase.comp_injective Nat.succ_injective).congr fun k ↦ ?_
  simp only [Function.comp_apply, Nat.succ_eq_add_one, norm_mul, norm_pow, Real.norm_natCast,
    Real.norm_of_nonneg hM0, Nat.cast_add_one]

private lemma exp_log_eq_cpow_of_im {a b d : ℂ}
    (hexp : a = Complex.exp b) (him : b.im ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.exp (b / d) = a ^ ((1 : ℂ) / d) := by
  rw [hexp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp him.1 him.2, mul_one_div]

private lemma real_hasProd_of_complex {ι : Type*} {f : ι → ℝ} {a : ℝ}
    (hf : HasProd (fun i ↦ (f i : ℂ)) (a : ℂ)) : HasProd f a := by
  have ht := (Complex.continuous_re.tendsto (a : ℂ)).comp hf
  simpa [HasProd, Function.comp_def, ← Complex.ofReal_prod] using ht

theorem rightOneSubRePos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 - w).re := one_sub_re_pos hw
theorem rightOneAddRePos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 + w).re := one_add_re_pos hw
theorem rightOneSubSlitPlane {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane :=
  one_sub_slitPlane hw
theorem rightOneSubNeZero {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := one_sub_ne_zero hw
theorem rightOneAddCpowEq {w : ℂ} (hw : ‖w‖ < 1) (c : ℂ) :
    (1 + w) ^ c = (1 - w ^ 2) ^ c * (1 / (1 - w)) ^ c :=
  one_add_cpow_eq_one_sub_sq_mul_inv hw c
theorem rightNormLtOneOfCorner {n : ℕ} {x : Fin n → ℂ} {z : ℂ} (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    ‖z‖ < 1 :=
  let h := norm_lt_one_of_corner hx0 hcorner
  lt_of_le_of_lt h.1 h.2
theorem rightNormMonomialLtOne {n : ℕ} {x : Fin n → ℂ} {z : ℂ} (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1)
    {a : Fin (n + 1) → ℤ} (ha : a ∈ RightPyramidAll n) :
    ‖(∏ i : Fin n, x i ^ a i.castSucc) * z ^ a (Fin.last n)‖ < 1 :=
  norm_monomial_lt_one hx0 hcorner ha
theorem rightExpLogEqCpowOfIm {a b d : ℂ}
    (hexp : a = Complex.exp b) (him : b.im ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.exp (b / d) = a ^ ((1 : ℂ) / d) :=
  exp_log_eq_cpow_of_im hexp him
theorem rightRealHasProdOfComplex {ι : Type*} {f : ι → ℝ} {a : ℝ}
    (hf : HasProd (fun i ↦ (f i : ℂ)) (a : ℂ)) : HasProd f a :=
  real_hasProd_of_complex hf

end Helpers

section LayerKernels

/-- Symmetric nonzero-index `k`-th layer sum `∑_{j ∈ [-k, k] \ {0}} x^j / j^b`. -/
noncomputable def rightNonzeroLayerSum (b x : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0, x ^ j / (j : ℂ) ^ b

theorem rightNonzeroLayerSum_def (b x : ℂ) (k : ℕ) :
    rightNonzeroLayerSum b x k =
      ∑ j ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0, x ^ j / (j : ℂ) ^ b := rfl

@[simp] theorem rightNonzeroLayerSum_zero (b x : ℂ) : rightNonzeroLayerSum b x 0 = 0 := by
  simp [rightNonzeroLayerSum]

/-- Full symmetric unit-weight `k`-th layer sum `∑_{j = -k}^k x^j`. -/
noncomputable def rightAllUnitLayerSum (x : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), x ^ j

theorem rightAllUnitLayerSum_def (x : ℂ) (k : ℕ) :
    rightAllUnitLayerSum x k = ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), x ^ j := rfl

@[simp] theorem rightAllUnitLayerSum_zero (x : ℂ) : rightAllUnitLayerSum x 0 = 1 := by
  simp [rightAllUnitLayerSum]

@[simp] theorem rightAllUnitLayerSum_one (k : ℕ) :
    rightAllUnitLayerSum (1 : ℂ) k = (2 * k + 1 : ℂ) := by
  simp only [rightAllUnitLayerSum, one_zpow, Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
    mul_one]
  rw [show (k : ℤ) + 1 - -(k : ℤ) = ((2 * k + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
  push_cast; ring

theorem rightAllUnitLayerSum_eq_one_add (x : ℂ) (k : ℕ) :
    rightAllUnitLayerSum x k = 1 + rightNonzeroLayerSum 0 x k := by
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by simp
  rw [rightAllUnitLayerSum, rightNonzeroLayerSum, ← Finset.add_sum_erase _ _ hmem]
  simp

theorem rightAllUnitLayerSum_mul_x_sub_one {x : ℂ} (hx0 : x ≠ 0) (k : ℕ) :
    (x - 1) * x ^ k * rightAllUnitLayerSum x k = x ^ (2 * k + 1) - 1 := by
  have hbij : rightAllUnitLayerSum x k = (x ^ k)⁻¹ * ∑ m ∈ range (2 * k + 1), x ^ m := by
    rw [rightAllUnitLayerSum, Finset.mul_sum]
    refine (Finset.sum_bij (fun (m : ℕ) _ ↦ (m : ℤ) - k) ?_ ?_ ?_ ?_).symm
    · intro m hm; rw [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
    · intro _ _ _ _ h; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨(j + k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _; rw [zpow_sub₀ hx0, zpow_natCast, zpow_natCast, div_eq_inv_mul]
  rw [hbij, mul_assoc, ← mul_assoc (x ^ k), mul_inv_cancel₀ (pow_ne_zero k hx0), one_mul]
  exact mul_geom_sum x (2 * k + 1)

theorem rightAllUnitLayerSum_eq_div {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (k : ℕ) :
    rightAllUnitLayerSum x k = (x ^ (2 * k + 1) - 1) / (x ^ k * (x - 1)) := by
  have hden : x ^ k * (x - 1) ≠ 0 := mul_ne_zero (pow_ne_zero k hx0) (sub_ne_zero.mpr hx1)
  rw [eq_div_iff hden, show rightAllUnitLayerSum x k * (x ^ k * (x - 1)) =
    (x - 1) * x ^ k * rightAllUnitLayerSum x k by ring]
  exact rightAllUnitLayerSum_mul_x_sub_one hx0 k

/-- Campbell kernel `g k = ∏_{i < n} rightAllUnitLayerSum (x i) k` (`0` at `k = 0`) for the
`(n + 1)`-dimensional unit-weight right hyperpyramid. -/
noncomputable def rightAllKernel {n : ℕ} (x : Fin n → ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else ∏ i : Fin n, rightAllUnitLayerSum (x i) k

theorem rightAllKernel_def {n : ℕ} (x : Fin n → ℂ) (k : ℕ) :
    rightAllKernel x k = if k = 0 then 0 else ∏ i : Fin n, rightAllUnitLayerSum (x i) k := rfl

@[simp] theorem rightAllKernel_zero {n : ℕ} (x : Fin n → ℂ) : rightAllKernel x 0 = 0 := rfl

@[simp] theorem rightAllKernel_succ {n : ℕ} (x : Fin n → ℂ) (k : ℕ) :
    rightAllKernel x (k + 1) = ∏ i : Fin n, rightAllUnitLayerSum (x i) (k + 1) := rfl

theorem rightAllKernel_eq_prod_div {n : ℕ} {x : Fin n → ℂ}
    (hx0 : ∀ i, x i ≠ 0) (hx1 : ∀ i, x i ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    rightAllKernel x k =
      ∏ i : Fin n, (x i ^ (2 * k + 1) - 1) / (x i ^ k * (x i - 1)) := by
  rw [rightAllKernel, ite_eq_right (by omega)]
  exact Finset.prod_congr rfl fun i _ ↦ rightAllUnitLayerSum_eq_div (hx0 i) (hx1 i) k

end LayerKernels

section GeneralTheorem

private noncomputable def rightNonzeroTerm {n : ℕ} (x : Fin n → ℂ) (z : ℂ)
    (b : Fin n → ℂ) (c : ℂ) (a : Fin (n + 1) → ℤ) : ℂ :=
  ((∏ i : Fin n, (a i.castSucc : ℂ) ^ (-b i)) * (a (Fin.last n) : ℂ) ^ (-c)) *
    ((∏ i : Fin n, x i ^ a i.castSucc) * z ^ a (Fin.last n))

private noncomputable def rightAllUnitTerm {n : ℕ} (x : Fin n → ℂ) (z : ℂ)
    (a : Fin (n + 1) → ℤ) : ℂ :=
  (a (Fin.last n) : ℂ)⁻¹ * ((∏ i : Fin n, x i ^ a i.castSucc) * z ^ a (Fin.last n))

private def rightNonzeroLayerEquiv (n : ℕ) :
    (Σ k : ℕ, {a : Fin (n + 1) → ℤ // a ∈ rightNonzeroLayer n (k + 1)}) ≃
      {a : Fin (n + 1) → ℤ // a ∈ RightPyramidNonzero n} where
  toFun p := ⟨p.2.1, (mem_rightNonzeroLayer.mp p.2.2).1⟩
  invFun a := ⟨(a.1 (Fin.last n)).natAbs - 1, ⟨a.1, mem_rightNonzeroLayer.mpr ⟨a.2, by
    have := a.2.2; omega⟩⟩⟩
  left_inv p := by
    rcases p with ⟨k, ⟨a, ha⟩⟩
    have hlast : a (Fin.last n) = ((k + 1 : ℕ) : ℤ) := (mem_rightNonzeroLayer.mp ha).2
    have hk : (a (Fin.last n)).natAbs - 1 = k := by omega
    refine Sigma.ext hk ?_; subst hk; rfl
  right_inv _ := rfl

private def rightAllLayerEquiv (n : ℕ) :
    (Σ k : ℕ, {a : Fin (n + 1) → ℤ // a ∈ rightAllLayer n (k + 1)}) ≃
      {a : Fin (n + 1) → ℤ // a ∈ RightPyramidAll n} where
  toFun p := ⟨p.2.1, (mem_rightAllLayer.mp p.2.2).1⟩
  invFun a := ⟨(a.1 (Fin.last n)).natAbs - 1, ⟨a.1, mem_rightAllLayer.mpr ⟨a.2, by
    have := a.2.2; omega⟩⟩⟩
  left_inv p := by
    rcases p with ⟨k, ⟨a, ha⟩⟩
    have hlast : a (Fin.last n) = ((k + 1 : ℕ) : ℤ) := (mem_rightAllLayer.mp ha).2
    have hk : (a (Fin.last n)).natAbs - 1 = k := by omega
    refine Sigma.ext hk ?_; subst hk; rfl
  right_inv _ := rfl

private lemma summable_rightNonzeroTerm {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    {b : Fin n → ℂ} {c : ℂ} (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    Summable fun a : {a : Fin (n + 1) → ℤ // a ∈ RightPyramidNonzero n} ↦
      ‖rightNonzeroTerm x z b c a.1‖ := by
  rw [← (rightNonzeroLayerEquiv n).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun _ ↦ Summable.of_finite, ?_⟩
  set D : ℕ := (∑ i : Fin n, ⌈max 0 (-(b i).re)⌉₊) + ⌈max 0 (-c.re)⌉₊
  set C : ℝ := (∏ i : Fin n, Real.exp (Real.pi * |(b i).im|)) * Real.exp (Real.pi * |c.im|)
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_pos_mul_geom (d := n + D) (cornerRho_nonneg x z)
      (cornerRho_lt_one hx0 hcorner)).mul_left (2 ^ n * C))
  rw [tsum_fintype]
  dsimp only [Function.comp_apply, rightNonzeroLayerEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_coe_sort (rightNonzeroLayer n (k + 1)) (fun a ↦ ‖rightNonzeroTerm x z b c a‖)]
  have hterm_le : ∀ a ∈ rightNonzeroLayer n (k + 1),
      ‖rightNonzeroTerm x z b c a‖ ≤ C * ((k : ℝ) + 1) ^ D * cornerRho x z ^ (k + 1) := by
    intro a ha; obtain ⟨haNz, hlast⟩ := mem_rightNonzeroLayer.mp ha
    have haAll := rightPyramidNonzero_subset_rightPyramidAll n haNz
    have hnat : (a (Fin.last n)).natAbs = k + 1 := by omega
    have hmono : ‖(∏ i : Fin n, x i ^ a i.castSucc) * z ^ a (Fin.last n)‖ ≤
        cornerRho x z ^ (k + 1) := by
      simpa [hnat] using norm_monomial_le_cornerRho hx0 haAll
    have hw_i : ∀ i : Fin n, ‖((a i.castSucc : ℤ) : ℂ) ^ (-b i)‖ ≤
        Real.exp (Real.pi * |(b i).im|) * ((k : ℝ) + 1) ^ ⌈max 0 (-(b i).re)⌉₊ := by
      intro i; have hi := ((mem_rightPyramidNonzero_iff.mp haNz).1 i).1
      have hne : a i.castSucc ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hi)
      have hbd : |a i.castSucc| ≤ ((k + 1 : ℕ) : ℤ) := by
        rw [← hlast]; exact haAll.1 i
      simpa [Nat.cast_add, Nat.cast_one] using norm_cpow_neg_int_le hne hbd (b i)
    have hw_c : ‖((a (Fin.last n) : ℤ) : ℂ) ^ (-c)‖ ≤
        Real.exp (Real.pi * |c.im|) * ((k : ℝ) + 1) ^ ⌈max 0 (-c.re)⌉₊ := by
      have hne : a (Fin.last n) ≠ 0 := by
        rw [hlast]; exact Int.natCast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hbd : |a (Fin.last n)| ≤ ((k + 1 : ℕ) : ℤ) := by
        rw [hlast]; exact le_of_eq (abs_of_nonneg (by positivity))
      simpa [Nat.cast_add, Nat.cast_one] using norm_cpow_neg_int_le hne hbd c
    have hw : ‖(∏ i : Fin n, (a i.castSucc : ℂ) ^ (-b i)) * (a (Fin.last n) : ℂ) ^ (-c)‖ ≤
        C * ((k : ℝ) + 1) ^ D := by
      rw [norm_mul, norm_prod]
      have hp : ∏ i : Fin n, ‖((a i.castSucc : ℤ) : ℂ) ^ (-b i)‖ ≤
          (∏ i : Fin n, Real.exp (Real.pi * |(b i).im|)) *
            ((k : ℝ) + 1) ^ (∑ i : Fin n, ⌈max 0 (-(b i).re)⌉₊) := by
        calc ∏ i : Fin n, ‖((a i.castSucc : ℤ) : ℂ) ^ (-b i)‖
            ≤ ∏ i : Fin n,
                (Real.exp (Real.pi * |(b i).im|) * ((k : ℝ) + 1) ^ ⌈max 0 (-(b i).re)⌉₊) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hw_i i
          _ = (∏ i : Fin n, Real.exp (Real.pi * |(b i).im|)) *
                ((k : ℝ) + 1) ^ (∑ i : Fin n, ⌈max 0 (-(b i).re)⌉₊) := by
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      calc (∏ i : Fin n, ‖((a i.castSucc : ℤ) : ℂ) ^ (-b i)‖) * ‖(a (Fin.last n) : ℂ) ^ (-c)‖
          ≤ ((∏ i : Fin n, Real.exp (Real.pi * |(b i).im|)) *
                ((k : ℝ) + 1) ^ (∑ i : Fin n, ⌈max 0 (-(b i).re)⌉₊)) *
              (Real.exp (Real.pi * |c.im|) * ((k : ℝ) + 1) ^ ⌈max 0 (-c.re)⌉₊) :=
            mul_le_mul hp hw_c (norm_nonneg _) (by positivity)
        _ = C * ((k : ℝ) + 1) ^ D := by rw [pow_add]; simp only [C]; ring
    rw [rightNonzeroTerm, norm_mul]
    calc ‖_‖ * ‖_‖ ≤ (C * ((k : ℝ) + 1) ^ D) * cornerRho x z ^ (k + 1) :=
          mul_le_mul hw hmono (norm_nonneg _) (by positivity)
      _ = C * ((k : ℝ) + 1) ^ D * cornerRho x z ^ (k + 1) := by ring
  calc ∑ a ∈ rightNonzeroLayer n (k + 1), ‖rightNonzeroTerm x z b c a‖
      ≤ ∑ _a ∈ rightNonzeroLayer n (k + 1),
          (C * ((k : ℝ) + 1) ^ D * cornerRho x z ^ (k + 1)) := Finset.sum_le_sum hterm_le
    _ = ((2 * (k + 1) : ℕ) ^ n : ℝ) * (C * ((k : ℝ) + 1) ^ D * cornerRho x z ^ (k + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_rightNonzeroLayer n (Nat.succ_pos k), Nat.cast_pow]
    _ = 2 ^ n * C * (((k : ℝ) + 1) ^ (n + D) * cornerRho x z ^ (k + 1)) := by
        push_cast; rw [mul_pow, pow_add]; ring

private lemma summable_rightAllUnitTerm {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    Summable fun a : {a : Fin (n + 1) → ℤ // a ∈ RightPyramidAll n} ↦
      ‖rightAllUnitTerm x z a.1‖ := by
  rw [← (rightAllLayerEquiv n).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun _ ↦ Summable.of_finite, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_pos_mul_geom (d := n) (cornerRho_nonneg x z)
      (cornerRho_lt_one hx0 hcorner)).mul_left (3 ^ n))
  rw [tsum_fintype]
  dsimp only [Function.comp_apply, rightAllLayerEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_coe_sort (rightAllLayer n (k + 1)) (fun a ↦ ‖rightAllUnitTerm x z a‖)]
  have hterm_le : ∀ a ∈ rightAllLayer n (k + 1),
      ‖rightAllUnitTerm x z a‖ ≤ cornerRho x z ^ (k + 1) := by
    intro a ha; obtain ⟨haAll, hlast⟩ := mem_rightAllLayer.mp ha
    have hnat : (a (Fin.last n)).natAbs = k + 1 := by omega
    have hmono : ‖(∏ i : Fin n, x i ^ a i.castSucc) * z ^ a (Fin.last n)‖ ≤
        cornerRho x z ^ (k + 1) := by simpa [hnat] using norm_monomial_le_cornerRho hx0 haAll
    have hinv : ‖(a (Fin.last n) : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, hlast, Int.cast_natCast, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [rightAllUnitTerm, norm_mul]
    exact (mul_le_mul hinv hmono (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hcard : (2 * ((k : ℝ) + 1) + 1 : ℝ) ≤ 3 * ((k : ℝ) + 1) := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcr : 0 ≤ cornerRho x z := cornerRho_nonneg x z
  calc ∑ a ∈ rightAllLayer n (k + 1), ‖rightAllUnitTerm x z a‖
      ≤ ∑ _a ∈ rightAllLayer n (k + 1), cornerRho x z ^ (k + 1) := Finset.sum_le_sum hterm_le
    _ = (2 * ((k : ℝ) + 1) + 1) ^ n * cornerRho x z ^ (k + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_rightAllLayer n (Nat.succ_pos k), Nat.cast_pow]
        push_cast; ring
    _ ≤ (3 * ((k : ℝ) + 1)) ^ n * cornerRho x z ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard n) (by positivity)
    _ = 3 ^ n * (((k : ℝ) + 1) ^ n * cornerRho x z ^ (k + 1)) := by rw [mul_pow]; ring

private lemma mem_map_snocEmbedding {n : ℕ} {α : Type*}
    (s : Finset α) (k : α) (a : Fin (n + 1) → α) :
    a ∈ (Fintype.piFinset fun _ : Fin n ↦ s).map (snocEmbedding k) ↔
      (∀ i : Fin n, a i.castSucc ∈ s) ∧ a (Fin.last n) = k := by
  simp only [Finset.mem_map, Fintype.mem_piFinset, snocEmbedding_apply]
  refine ⟨fun ⟨f, hf, hfa⟩ ↦ ⟨fun i ↦ by rw [← hfa]; simpa using hf i, by rw [← hfa]; simp⟩,
    fun ⟨ha, hlast⟩ ↦ ⟨Fin.init a, fun i ↦ ha i, by rw [← hlast, Fin.snoc_init_self]⟩⟩

private lemma sum_rightNonzeroLayer {n : ℕ} (x : Fin n → ℂ) (z : ℂ) (b : Fin n → ℂ) (c : ℂ)
    (k : ℕ) :
    ∑ a ∈ rightNonzeroLayer n (k + 1), rightNonzeroTerm x z b c a =
      (∏ i : Fin n, rightNonzeroLayerSum (b i) (x i) (k + 1)) *
        (z ^ (k + 1) / (k + 1 : ℂ) ^ c) := by
  let s : Finset ℤ := (Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)).erase 0
  have hsnoc : rightNonzeroLayer n (k + 1) =
      (Fintype.piFinset fun _ : Fin n ↦ s).map (snocEmbedding ((k + 1 : ℕ) : ℤ)) := by
    ext a
    rw [mem_rightNonzeroLayer, mem_rightPyramidNonzero_iff, mem_map_snocEmbedding]
    simp only [s, Finset.mem_erase, Finset.mem_Icc, ← abs_le]
    refine ⟨fun ⟨⟨hle, _⟩, hl⟩ ↦ ⟨fun i ↦ ⟨abs_pos.mp (by have := (hle i).1; omega),
        hl ▸ (hle i).2⟩, hl⟩,
      fun ⟨ha, hl⟩ ↦ ⟨⟨fun i ↦ ⟨Int.one_le_abs (ha i).1, hl ▸ (ha i).2⟩, by rw [hl]; omega⟩, hl⟩⟩
  rw [hsnoc, Finset.sum_map]
  have hterm : ∀ f : Fin n → ℤ, rightNonzeroTerm x z b c (snocEmbedding ((k + 1 : ℕ) : ℤ) f) =
      (∏ i : Fin n, x i ^ f i / (f i : ℂ) ^ b i) * (z ^ (k + 1) / (k + 1 : ℂ) ^ c) := by
    intro f; simp only [rightNonzeroTerm, snocEmbedding_apply, Fin.snoc_last, Fin.snoc_castSucc]
    rw [Int.cast_natCast, zpow_natCast, Nat.cast_add_one]
    simp_rw [Complex.cpow_neg, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    ring
  simp_rw [hterm, ← Finset.sum_mul,
    Finset.sum_prod_piFinset (s := s) (g := fun i j ↦ x i ^ j / (j : ℂ) ^ b i),
    rightNonzeroLayerSum, s]

private lemma sum_rightAllLayer {n : ℕ} (x : Fin n → ℂ) (z : ℂ) (k : ℕ) :
    ∑ a ∈ rightAllLayer n (k + 1), rightAllUnitTerm x z a =
      (∏ i : Fin n, rightAllUnitLayerSum (x i) (k + 1)) * (z ^ (k + 1) / (k + 1 : ℂ)) := by
  let s : Finset ℤ := Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)
  have hsnoc : rightAllLayer n (k + 1) =
      (Fintype.piFinset fun _ : Fin n ↦ s).map (snocEmbedding ((k + 1 : ℕ) : ℤ)) := by
    ext a
    rw [mem_rightAllLayer, mem_rightPyramidAll_iff, mem_map_snocEmbedding]
    simp only [s, Finset.mem_Icc, ← abs_le]
    exact ⟨fun ⟨⟨hle, _⟩, hl⟩ ↦ ⟨fun i ↦ hl ▸ hle i, hl⟩,
      fun ⟨ha, hl⟩ ↦ ⟨⟨fun i ↦ hl ▸ ha i, by rw [hl]; omega⟩, hl⟩⟩
  rw [hsnoc, Finset.sum_map]
  have hterm : ∀ f : Fin n → ℤ, rightAllUnitTerm x z (snocEmbedding ((k + 1 : ℕ) : ℤ) f) =
      (∏ i : Fin n, x i ^ f i) * (z ^ (k + 1) / (k + 1 : ℂ)) := by
    intro f; simp only [rightAllUnitTerm, snocEmbedding_apply, Fin.snoc_last, Fin.snoc_castSucc]
    rw [Int.cast_natCast, zpow_natCast, Nat.cast_add_one, div_eq_inv_mul]
    ring
  simp_rw [hterm, ← Finset.sum_mul,
    Finset.sum_prod_piFinset (s := s) (g := fun i j ↦ x i ^ j), rightAllUnitLayerSum, s]

private lemma rightNonzeroTerm_factor {n : ℕ} (x : Fin n → ℂ) (z : ℂ) {b : Fin n → ℂ} {c : ℂ}
    (hsum : (∑ i : Fin n, b i) + c = 1)
    (v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidNonzero n ∧ IsVPV v}) (h : {h : ℕ // 1 ≤ h}) :
    rightNonzeroTerm x z b c ((rightPyramidNonzeroFactorEquiv n).symm (v, h)).1 =
      ((1 : ℂ) / ((∏ i : Fin n, (v.1 i.castSucc : ℂ) ^ b i) * (v.1 (Fin.last n) : ℂ) ^ c)) *
        (((∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n)) ^ h.1 / (h.1 : ℂ)) := by
  have hhpos : (0 : ℝ) < (h.1 : ℝ) := Nat.cast_pos.mpr h.2
  have hhC : (h.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.2)
  have hmul_b : ∀ i : Fin n, (((h.1 : ℤ) * v.1 i.castSucc : ℤ) : ℂ) ^ (-b i) =
      (h.1 : ℂ) ^ (-b i) * (v.1 i.castSucc : ℂ) ^ (-b i) := by
    intro i; have hi := ((mem_rightPyramidNonzero_iff.mp v.2.1).1 i).1
    have hvi : (v.1 i.castSucc : ℂ) ≠ 0 :=
      Int.cast_ne_zero.mpr (abs_pos.mp (lt_of_lt_of_le zero_lt_one hi))
    rw [Int.cast_mul, Int.cast_natCast]; exact cpow_of_real_pos_mul hhpos hvi (-b i)
  have hmul_c : (((h.1 : ℤ) * v.1 (Fin.last n) : ℤ) : ℂ) ^ (-c) =
      (h.1 : ℂ) ^ (-c) * (v.1 (Fin.last n) : ℂ) ^ (-c) := by
    have hc := (mem_rightPyramidNonzero_iff.mp v.2.1).2
    have hvn : (v.1 (Fin.last n) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    rw [Int.cast_mul, Int.cast_natCast]; exact cpow_of_real_pos_mul hhpos hvn (-c)
  have hpow_h : (∏ i : Fin n, (h.1 : ℂ) ^ (-b i)) * (h.1 : ℂ) ^ (-c) = (h.1 : ℂ)⁻¹ := by
    have hps : ∀ s : Finset (Fin n),
        ∏ i ∈ s, (h.1 : ℂ) ^ (-b i) = (h.1 : ℂ) ^ (∑ i ∈ s, -b i) := by
      intro s; induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Complex.cpow_add _ _ hhC]
    rw [hps Finset.univ, ← Complex.cpow_add _ _ hhC, Finset.sum_neg_distrib, ← neg_add, hsum,
      Complex.cpow_neg_one]
  have hmono : (∏ i : Fin n, x i ^ ((h.1 : ℤ) * v.1 i.castSucc)) *
      z ^ ((h.1 : ℤ) * v.1 (Fin.last n)) =
      ((∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n)) ^ h.1 := by
    simp_rw [mul_comm (h.1 : ℤ), zpow_mul, zpow_natCast]
    rw [Finset.prod_pow Finset.univ h.1 (fun i : Fin n ↦ x i ^ v.1 i.castSucc), ← mul_pow]
  simp only [rightNonzeroTerm, rightPyramidNonzeroFactorEquiv_symm_apply_coe]
  rw [hmono]; simp_rw [hmul_b, hmul_c, Finset.prod_mul_distrib]
  calc ((∏ i : Fin n, (h.1 : ℂ) ^ (-b i)) * ∏ i : Fin n, (v.1 i.castSucc : ℂ) ^ (-b i)) *
          ((h.1 : ℂ) ^ (-c) * (v.1 (Fin.last n) : ℂ) ^ (-c)) *
        ((∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n)) ^ h.1
      = ((∏ i : Fin n, (h.1 : ℂ) ^ (-b i)) * (h.1 : ℂ) ^ (-c)) *
          ((∏ i : Fin n, (v.1 i.castSucc : ℂ) ^ (-b i)) * (v.1 (Fin.last n) : ℂ) ^ (-c)) *
          ((∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n)) ^ h.1 := by ring
    _ = ((1 : ℂ) / ((∏ i : Fin n, (v.1 i.castSucc : ℂ) ^ b i) * (v.1 (Fin.last n) : ℂ) ^ c)) *
          (((∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n)) ^ h.1 / (h.1 : ℂ)) := by
        rw [hpow_h]; simp_rw [Complex.cpow_neg, Finset.prod_inv_distrib]; ring

private lemma rightAllUnitTerm_factor {n : ℕ} (x : Fin n → ℂ) (z : ℂ)
    (v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidAll n ∧ IsVPV v}) (h : {h : ℕ // 1 ≤ h}) :
    rightAllUnitTerm x z ((rightPyramidAllFactorEquiv n).symm (v, h)).1 =
      ((1 : ℂ) / (v.1 (Fin.last n) : ℂ)) *
        (((∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n)) ^ h.1 / (h.1 : ℂ)) := by
  have hmono : (∏ i : Fin n, x i ^ ((h.1 : ℤ) * v.1 i.castSucc)) *
      z ^ ((h.1 : ℤ) * v.1 (Fin.last n)) =
      ((∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n)) ^ h.1 := by
    simp_rw [mul_comm (h.1 : ℤ), zpow_mul, zpow_natCast]
    rw [Finset.prod_pow Finset.univ h.1 (fun i : Fin n ↦ x i ^ v.1 i.castSucc), ← mul_pow]
  simp only [rightAllUnitTerm, rightPyramidAllFactorEquiv_symm_apply_coe]
  rw [hmono, Int.cast_mul, Int.cast_natCast, mul_inv]; ring

/-- Normal summability of the `n`-dimensional right-hyperpyramid layer series. -/
theorem summable_rightNonzeroLayerSum_prod {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    {b : Fin n → ℂ} {c : ℂ} (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    Summable fun k : ℕ ↦
      (∏ i : Fin n, rightNonzeroLayerSum (b i) (x i) (k + 1)) *
        (z ^ (k + 1) / (k + 1 : ℂ) ^ c) := by
  have hs := (summable_rightNonzeroTerm (b := b) (c := c) hx0 hcorner).of_norm
  refine (((rightNonzeroLayerEquiv n).summable_iff.mpr hs).sigma).congr fun k ↦ ?_
  dsimp only [Function.comp_apply, rightNonzeroLayerEquiv, Equiv.coe_fn_mk]
  rw [tsum_fintype,
    Finset.sum_coe_sort (rightNonzeroLayer n (k + 1)) (fun a ↦ rightNonzeroTerm x z b c a)]
  exact sum_rightNonzeroLayer x z b c k

/-- **Theorem 8.1 (`RightPyramidNonzero`, `HasProd` form).** Under `x_i ≠ 0`, corner-monomial
contraction `‖z * ∏ x_i^{±1}‖ < 1`, and `(∑ b_i) + c = 1`, the infinite VPV product over
`RightPyramidNonzero n` converges to the exponential of the symmetric layer series. -/
theorem hasProd_rightPyramidNonzero_vpv {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    {b : Fin n → ℂ} {c : ℂ} (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1)
    (hsum : (∑ i : Fin n, b i) + c = 1) :
    HasProd
      (fun v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidNonzero n ∧ IsVPV v} ↦
        (1 / (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n))) ^
          ((1 : ℂ) / ((∏ i : Fin n, (v.1 i.castSucc : ℂ) ^ b i) *
            (v.1 (Fin.last n) : ℂ) ^ c)))
      (Complex.exp (∑' k : ℕ,
        (∏ i : Fin n, rightNonzeroLayerSum (b i) (x i) (k + 1)) *
          (z ^ (k + 1) / (k + 1 : ℂ) ^ c))) := by
  have hs := (summable_rightNonzeroTerm (b := b) (c := c) hx0 hcorner).of_norm
  have hL := ((rightNonzeroLayerEquiv n).hasSum_iff.mpr hs.hasSum).sigma
    (fun k ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl)
  have hlayer : ∑' a : {a : Fin (n + 1) → ℤ // a ∈ RightPyramidNonzero n},
      rightNonzeroTerm x z b c a.1 =
      ∑' k : ℕ, (∏ i : Fin n, rightNonzeroLayerSum (b i) (x i) (k + 1)) *
        (z ^ (k + 1) / (k + 1 : ℂ) ^ c) := by
    rw [← hL.tsum_eq]; refine tsum_congr fun k ↦ ?_
    dsimp only [Function.comp_apply, rightNonzeroLayerEquiv, Equiv.coe_fn_mk]
    rw [Finset.sum_coe_sort (rightNonzeroLayer n (k + 1)) (fun a ↦ rightNonzeroTerm x z b c a)]
    exact sum_rightNonzeroLayer x z b c k
  have hfac := (rightPyramidNonzeroFactorEquiv n).symm.hasSum_iff.mpr hs.hasSum
  have hfib : ∀ v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidNonzero n ∧ IsVPV v},
      HasSum (fun h : {h : ℕ // 1 ≤ h} ↦
          rightNonzeroTerm x z b c ((rightPyramidNonzeroFactorEquiv n).symm (v, h)).1)
        (((1 : ℂ) / ((∏ i : Fin n, (v.1 i.castSucc : ℂ) ^ b i) *
            (v.1 (Fin.last n) : ℂ) ^ c)) *
          (-Complex.log (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n)))) := by
    intro v
    have hlt :=
      norm_monomial_lt_one hx0 hcorner (rightPyramidNonzero_subset_rightPyramidAll n v.2.1)
    have ht := (hasSum_posNat_taylor_neg_log hlt).mul_left
      ((1 : ℂ) / ((∏ i : Fin n, (v.1 i.castSucc : ℂ) ^ b i) * (v.1 (Fin.last n) : ℂ) ^ c))
    exact ht.congr_fun fun h ↦ rightNonzeroTerm_factor x z hsum v h
  have hsum_log := hfac.prod_fiberwise hfib
  rw [hlayer] at hsum_log
  refine hsum_log.cexp.congr_fun fun v ↦ ?_
  exact inv_one_sub_cpow_eq_exp
    (norm_monomial_lt_one hx0 hcorner (rightPyramidNonzero_subset_rightPyramidAll n v.2.1)) _

theorem multipliable_rightPyramidNonzero_vpv {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    {b : Fin n → ℂ} {c : ℂ} (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1)
    (hsum : (∑ i : Fin n, b i) + c = 1) :
    Multipliable fun v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidNonzero n ∧ IsVPV v} ↦
      (1 / (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n))) ^
        ((1 : ℂ) / ((∏ i : Fin n, (v.1 i.castSucc : ℂ) ^ b i) *
          (v.1 (Fin.last n) : ℂ) ^ c)) :=
  (hasProd_rightPyramidNonzero_vpv hx0 hcorner hsum).multipliable

theorem rightPyramidNonzero_vpv_tprod_eq_exp_tsum {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    {b : Fin n → ℂ} {c : ℂ} (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1)
    (hsum : (∑ i : Fin n, b i) + c = 1) :
    ∏' v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidNonzero n ∧ IsVPV v},
        (1 / (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n))) ^
          ((1 : ℂ) / ((∏ i : Fin n, (v.1 i.castSucc : ℂ) ^ b i) *
            (v.1 (Fin.last n) : ℂ) ^ c)) =
      Complex.exp (∑' k : ℕ,
        (∏ i : Fin n, rightNonzeroLayerSum (b i) (x i) (k + 1)) *
          (z ^ (k + 1) / (k + 1 : ℂ) ^ c)) :=
  (hasProd_rightPyramidNonzero_vpv hx0 hcorner hsum).tprod_eq

theorem hasProd_rightPyramidNonzero_vpv_rec {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    {b : Fin n → ℂ} {c : ℂ} (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1)
    (hsum : (∑ i : Fin n, b i) + c = 1) :
    HasProd
      (fun v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidNonzero n ∧ IsVPV v} ↦
        (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n)) ^
          ((1 : ℂ) / ((∏ i : Fin n, (v.1 i.castSucc : ℂ) ^ b i) *
            (v.1 (Fin.last n) : ℂ) ^ c)))
      (Complex.exp (-(∑' k : ℕ,
        (∏ i : Fin n, rightNonzeroLayerSum (b i) (x i) (k + 1)) *
          (z ^ (k + 1) / (k + 1 : ℂ) ^ c)))) := by
  have hp := (hasProd_rightPyramidNonzero_vpv hx0 hcorner hsum).inv₀ (Complex.exp_ne_zero _)
  rw [← Complex.exp_neg] at hp
  refine hp.congr_fun fun v ↦ ?_
  have hlt := norm_monomial_lt_one hx0 hcorner (rightPyramidNonzero_subset_rightPyramidAll n v.2.1)
  rw [inv_one_sub_cpow_eq_exp hlt, one_sub_cpow_eq_exp hlt, ← Complex.exp_neg]
  congr 1; ring

theorem rightPyramidNonzero_vpv_rec_tprod_eq_exp_neg_tsum {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    {b : Fin n → ℂ} {c : ℂ} (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1)
    (hsum : (∑ i : Fin n, b i) + c = 1) :
    ∏' v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidNonzero n ∧ IsVPV v},
        (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n)) ^
          ((1 : ℂ) / ((∏ i : Fin n, (v.1 i.castSucc : ℂ) ^ b i) *
            (v.1 (Fin.last n) : ℂ) ^ c)) =
      Complex.exp (-(∑' k : ℕ,
        (∏ i : Fin n, rightNonzeroLayerSum (b i) (x i) (k + 1)) *
          (z ^ (k + 1) / (k + 1 : ℂ) ^ c))) :=
  (hasProd_rightPyramidNonzero_vpv_rec hx0 hcorner hsum).tprod_eq

/-- Summability of the full unit-weight right-hyperpyramid layer series. -/
theorem summable_rightAllUnitLayerSum_prod {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    Summable fun k : ℕ ↦
      (∏ i : Fin n, rightAllUnitLayerSum (x i) (k + 1)) * (z ^ (k + 1) / (k + 1 : ℂ)) := by
  have hs := (summable_rightAllUnitTerm hx0 hcorner).of_norm
  refine (((rightAllLayerEquiv n).summable_iff.mpr hs).sigma).congr fun k ↦ ?_
  dsimp only [Function.comp_apply, rightAllLayerEquiv, Equiv.coe_fn_mk]
  rw [tsum_fintype,
    Finset.sum_coe_sort (rightAllLayer n (k + 1)) (fun a ↦ rightAllUnitTerm x z a)]
  exact sum_rightAllLayer x z k

/-- **Unit-weight full `RightPyramidAll` VPV product (`HasProd` form).** Includes all
zero-coordinate axis VPVs (`centerAxisVec`, etc.). -/
theorem hasProd_rightPyramidAll_unit_vpv {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    HasProd
      (fun v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidAll n ∧ IsVPV v} ↦
        (1 / (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n))) ^
          ((1 : ℂ) / (v.1 (Fin.last n) : ℂ)))
      (Complex.exp (∑' k : ℕ,
        (∏ i : Fin n, rightAllUnitLayerSum (x i) (k + 1)) * (z ^ (k + 1) / (k + 1 : ℂ)))) := by
  have hs := (summable_rightAllUnitTerm hx0 hcorner).of_norm
  have hL := ((rightAllLayerEquiv n).hasSum_iff.mpr hs.hasSum).sigma
    (fun k ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl)
  have hlayer : ∑' a : {a : Fin (n + 1) → ℤ // a ∈ RightPyramidAll n},
      rightAllUnitTerm x z a.1 =
      ∑' k : ℕ, (∏ i : Fin n, rightAllUnitLayerSum (x i) (k + 1)) *
        (z ^ (k + 1) / (k + 1 : ℂ)) := by
    rw [← hL.tsum_eq]; refine tsum_congr fun k ↦ ?_
    dsimp only [Function.comp_apply, rightAllLayerEquiv, Equiv.coe_fn_mk]
    rw [Finset.sum_coe_sort (rightAllLayer n (k + 1)) (fun a ↦ rightAllUnitTerm x z a)]
    exact sum_rightAllLayer x z k
  have hfac := (rightPyramidAllFactorEquiv n).symm.hasSum_iff.mpr hs.hasSum
  have hfib : ∀ v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidAll n ∧ IsVPV v},
      HasSum (fun h : {h : ℕ // 1 ≤ h} ↦
          rightAllUnitTerm x z ((rightPyramidAllFactorEquiv n).symm (v, h)).1)
        (((1 : ℂ) / (v.1 (Fin.last n) : ℂ)) *
          (-Complex.log (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n)))) := by
    intro v
    have ht := (hasSum_posNat_taylor_neg_log (norm_monomial_lt_one hx0 hcorner v.2.1)).mul_left
      ((1 : ℂ) / (v.1 (Fin.last n) : ℂ))
    exact ht.congr_fun fun h ↦ rightAllUnitTerm_factor x z v h
  have hsum_log := hfac.prod_fiberwise hfib
  rw [hlayer] at hsum_log
  refine hsum_log.cexp.congr_fun fun v ↦ ?_
  exact inv_one_sub_cpow_eq_exp (norm_monomial_lt_one hx0 hcorner v.2.1) _

theorem multipliable_rightPyramidAll_unit_vpv {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    Multipliable fun v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidAll n ∧ IsVPV v} ↦
      (1 / (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n))) ^
        ((1 : ℂ) / (v.1 (Fin.last n) : ℂ)) :=
  (hasProd_rightPyramidAll_unit_vpv hx0 hcorner).multipliable

theorem rightPyramidAll_unit_vpv_tprod_eq_exp_tsum {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    ∏' v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidAll n ∧ IsVPV v},
        (1 / (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n))) ^
          ((1 : ℂ) / (v.1 (Fin.last n) : ℂ)) =
      Complex.exp (∑' k : ℕ,
        (∏ i : Fin n, rightAllUnitLayerSum (x i) (k + 1)) * (z ^ (k + 1) / (k + 1 : ℂ))) :=
  (hasProd_rightPyramidAll_unit_vpv hx0 hcorner).tprod_eq

theorem hasProd_rightPyramidAll_unit_vpv_rec {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    HasProd
      (fun v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidAll n ∧ IsVPV v} ↦
        (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n)) ^
          ((1 : ℂ) / (v.1 (Fin.last n) : ℂ)))
      (Complex.exp (-(∑' k : ℕ,
        (∏ i : Fin n, rightAllUnitLayerSum (x i) (k + 1)) * (z ^ (k + 1) / (k + 1 : ℂ))))) := by
  have hp := (hasProd_rightPyramidAll_unit_vpv hx0 hcorner).inv₀ (Complex.exp_ne_zero _)
  rw [← Complex.exp_neg] at hp
  refine hp.congr_fun fun v ↦ ?_
  have hlt := norm_monomial_lt_one hx0 hcorner v.2.1
  rw [inv_one_sub_cpow_eq_exp hlt, one_sub_cpow_eq_exp hlt, ← Complex.exp_neg]
  congr 1; ring

theorem rightPyramidAll_unit_vpv_rec_tprod_eq_exp_neg_tsum {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    ∏' v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidAll n ∧ IsVPV v},
        (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n)) ^
          ((1 : ℂ) / (v.1 (Fin.last n) : ℂ)) =
      Complex.exp (-(∑' k : ℕ,
        (∏ i : Fin n, rightAllUnitLayerSum (x i) (k + 1)) * (z ^ (k + 1) / (k + 1 : ℂ)))) :=
  (hasProd_rightPyramidAll_unit_vpv_rec hx0 hcorner).tprod_eq

/-- **General `n`-dimensional Campbell determinant series for `RightPyramidAll`.** -/
theorem rightAll_hasSum_campbellExp {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    HasSum (fun m : ℕ ↦ (campbellExpMatrix (rightAllKernel x) m).det / (m ! : ℂ) * z ^ m)
      (∏' v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidAll n ∧ IsVPV v},
        (1 / (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n))) ^
          ((1 : ℂ) / (v.1 (Fin.last n) : ℂ))) := by
  let B : ℝ := ∏ i : Fin n, max ‖x i‖ ‖x i‖⁻¹
  have hB : 0 < B :=
    Finset.prod_pos fun i _ ↦ lt_of_lt_of_le zero_lt_one (one_le_max_norm_inv (hx0 i))
  have hz : ‖z‖ < B⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ hB]
    simpa [cornerRho, B] using cornerRho_lt_one hx0 hcorner
  have hg : ∀ k : ℕ, ‖rightAllKernel x (k + 1)‖ ≤ 3 ^ n * ((k : ℝ) + 1) ^ n * B ^ (k + 1) := by
    intro k; rw [rightAllKernel_succ, norm_prod]
    have hterm : ∀ i : Fin n, ‖rightAllUnitLayerSum (x i) (k + 1)‖ ≤
        3 * ((k : ℝ) + 1) * (max ‖x i‖ ‖x i‖⁻¹) ^ (k + 1) := by
      intro i; rw [rightAllUnitLayerSum]
      calc ‖∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ), x i ^ j‖
          ≤ ∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ), ‖x i ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
              (max ‖x i‖ ‖x i‖⁻¹) ^ (k + 1) := Finset.sum_le_sum fun j hj ↦
              norm_zpow_le_max_pow (hx0 i) (abs_le.mpr (by simpa using Finset.mem_Icc.mp hj))
        _ = (2 * ((k : ℝ) + 1) + 1) * (max ‖x i‖ ‖x i‖⁻¹) ^ (k + 1) := by
              rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
              rw [show ((k + 1 : ℕ) : ℤ) + 1 - -((k + 1 : ℕ) : ℤ) =
                ((2 * (k + 1) + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
              push_cast; ring
        _ ≤ 3 * ((k : ℝ) + 1) * (max ‖x i‖ ‖x i‖⁻¹) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    calc ∏ i : Fin n, ‖rightAllUnitLayerSum (x i) (k + 1)‖
        ≤ ∏ i : Fin n, (3 * ((k : ℝ) + 1) * (max ‖x i‖ ‖x i‖⁻¹) ^ (k + 1)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hterm i
      _ = 3 ^ n * ((k : ℝ) + 1) ^ n * B ^ (k + 1) := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            B, Finset.prod_pow]
  rw [rightPyramidAll_unit_vpv_tprod_eq_exp_tsum hx0 hcorner]
  simpa [rightAllKernel_succ, mul_div_assoc'] using
    hasSum_campbellExp_of_poly_mul_pow_bound (d := n) hB hg hz

theorem rightAll_tsum_campbellExp {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    (hx0 : ∀ i : Fin n, x i ≠ 0)
    (hcorner : ∀ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin n, x i ^ ε i‖ < 1) :
    ∑' m : ℕ, (campbellExpMatrix (rightAllKernel x) m).det / (m ! : ℂ) * z ^ m =
      ∏' v : {v : Fin (n + 1) → ℤ // v ∈ RightPyramidAll n ∧ IsVPV v},
        (1 / (1 - (∏ i : Fin n, x i ^ v.1 i.castSucc) * z ^ v.1 (Fin.last n))) ^
          ((1 : ℂ) / (v.1 (Fin.last n) : ℂ)) :=
  (rightAll_hasSum_campbellExp hx0 hcorner).tsum_eq

end GeneralTheorem

/-! ### 2. 2D Right-Hyperpyramid VPV Identities (Section 6) -/

section Dim2

theorem corner2D_of {y z : ℂ} (hyz : ‖y * z‖ < 1) (hzy : ‖z / y‖ < 1) :
    ∀ ε : Fin 1 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → ‖z * ∏ i : Fin 1, (![y] i) ^ ε i‖ < 1 := by
  intro ε hε; rcases hε 0 with h1 | h1
  · simpa [Fin.prod_univ_one, h1, mul_comm] using hyz
  · simpa [Fin.prod_univ_one, h1, div_eq_mul_inv] using hzy

theorem norm_lt_one_of_mul_and_div {y z : ℂ} (hy0 : y ≠ 0) (hyz : ‖y * z‖ < 1)
    (hzy : ‖z / y‖ < 1) : ‖z‖ < 1 := by
  have h1 := norm_lt_one_of_corner (x := ![y]) (z := z) (fun i ↦ by fin_cases i; exact hy0)
    (corner2D_of hyz hzy)
  exact lt_of_le_of_lt h1.1 h1.2

/-- **Theorem 6.1 (`RightPyramidNonzero 1`, `\eqref{21.01r}`).** General `a + b = 1` 2D VPV
identity on `RightPyramidNonzero 1`. -/
theorem rightPyramidNonzero2D_tprod_eq_exp_tsum {y z a b : ℂ} (hy0 : y ≠ 0)
    (hyz : ‖y * z‖ < 1) (hzy : ‖z / y‖ < 1) (hab : a + b = 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / ((v.1 0 : ℂ) ^ a * (v.1 1 : ℂ) ^ b)) =
      Complex.exp (∑' k : ℕ,
        rightNonzeroLayerSum a y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ) ^ b)) := by
  have h := rightPyramidNonzero_vpv_tprod_eq_exp_tsum (x := ![y]) (z := z) (b := ![a]) (c := b)
    (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy) (by simpa using hab)
  simpa [Fin.prod_univ_one] using h

/-- Full `RightPyramidAll 1` 2D identity for `a = 0, b = 1`. -/
theorem rightPyramidAll2D_unit_tprod_eq_exp_tsum {y z : ℂ} (hy0 : y ≠ 0)
    (hyz : ‖y * z‖ < 1) (hzy : ‖z / y‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      Complex.exp (∑' k : ℕ, rightAllUnitLayerSum y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ))) := by
  have h := rightPyramidAll_unit_vpv_tprod_eq_exp_tsum (x := ![y]) (z := z)
    (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy)
  simpa [Fin.prod_univ_one] using h

theorem rightPyramidAll2D_unit_tprod_eq_mul_nonzero {y z : ℂ} (hy0 : y ≠ 0)
    (hyz : ‖y * z‖ < 1) (hzy : ‖z / y‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      (1 / (1 - z)) *
        ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
          (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) := by
  have hz1 : ‖z‖ < 1 := norm_lt_one_of_mul_and_div hy0 hyz hzy
  have hs1 := Complex.hasSum_taylorSeries_neg_log' hz1
  have hs2 : Summable fun k : ℕ ↦
      rightNonzeroLayerSum 0 y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)) := by
    simpa [Fin.prod_univ_one] using summable_rightNonzeroLayerSum_prod (x := ![y]) (z := z)
      (b := ![0]) (c := 1) (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy)
  have hts : ∑' k : ℕ, rightAllUnitLayerSum y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)) =
      -Complex.log (1 - z) +
        ∑' k : ℕ, rightNonzeroLayerSum 0 y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)) := by
    rw [← hs1.tsum_eq, ← hs1.summable.tsum_add hs2]
    refine tsum_congr fun k ↦ ?_
    rw [rightAllUnitLayerSum_eq_one_add y (k + 1)]; ring
  rw [rightPyramidAll2D_unit_tprod_eq_exp_tsum hy0 hyz hzy, hts, Complex.exp_add,
    Complex.exp_neg, Complex.exp_log (one_sub_ne_zero hz1), one_div]
  have hnz := rightPyramidNonzero2D_tprod_eq_exp_tsum (y := y) (z := z) (a := 0) (b := 1)
    hy0 hyz hzy (by ring)
  simp only [Complex.cpow_zero, one_mul, Complex.cpow_one] at hnz
  rw [hnz]

theorem tsum_2D_unit_closed {y z : ℂ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hyz : ‖y * z‖ < 1) (hzy : ‖z / y‖ < 1) :
    ∑' k : ℕ, rightAllUnitLayerSum y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)) =
      (y * Complex.log (1 - y * z) - Complex.log (1 - z / y)) / (1 - y) := by
  have h1 := (Complex.hasSum_taylorSeries_neg_log' hzy).mul_left (1 / (1 - y))
  have h2 := (Complex.hasSum_taylorSeries_neg_log' hyz).mul_left (y / (1 - y))
  have hcongr : ∀ k : ℕ,
      rightAllUnitLayerSum y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)) =
        (1 / (1 - y)) * ((z / y) ^ (k + 1) / (k + 1 : ℂ)) -
          (y / (1 - y)) * ((y * z) ^ (k + 1) / (k + 1 : ℂ)) := by
    intro k; rw [rightAllUnitLayerSum_eq_div hy0 hy1 (k + 1), div_pow, mul_pow]
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
    have hyk : y ^ (k + 1) ≠ 0 := pow_ne_zero _ hy0
    field_simp [h1y, hyk]
    rw [show 2 * (k + 1) + 1 = (k + 1) + (k + 1) + 1 by omega, pow_add, pow_add, pow_one]; ring
  rw [((h1.sub h2).congr_fun hcongr).tsum_eq]
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  field_simp [h1y]; ring

/-- **2D closed form `\eqref{21.02r}` (`RightPyramidAll 1`, exponential log-quotient form).** -/
theorem rightPyramidAll2D_unit_tprod_eq_exp_log {y z : ℂ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hyz : ‖y * z‖ < 1) (hzy : ‖z / y‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      Complex.exp ((y * Complex.log (1 - y * z) - Complex.log (1 - z / y)) / (1 - y)) := by
  rw [rightPyramidAll2D_unit_tprod_eq_exp_tsum hy0 hyz hzy, tsum_2D_unit_closed hy0 hy1 hyz hzy]

/-- **2D reciprocal closed form `\eqref{21.03r}` (`RightPyramidAll 1`, exponential form).** -/
theorem rightPyramidAll2D_unit_rec_tprod_eq_exp_log {y z : ℂ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hyz : ‖y * z‖ < 1) (hzy : ‖z / y‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 - y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      Complex.exp ((Complex.log (1 - z / y) - y * Complex.log (1 - y * z)) / (1 - y)) := by
  have h := rightPyramidAll_unit_vpv_rec_tprod_eq_exp_neg_tsum (x := ![y]) (z := z)
    (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy)
  have h' : ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
      (1 - y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      Complex.exp (-(∑' k : ℕ, rightAllUnitLayerSum y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)))) := by
    simpa [Fin.prod_univ_one] using h
  rw [h', tsum_2D_unit_closed hy0 hy1 hyz hzy]; congr 1; ring

/-- **2D alternating closed form `\eqref{21.04r}` (`RightPyramidAll 1`, exponential form).** -/
theorem rightPyramidAll2D_unit_alt_tprod_eq_exp_log {y z : ℂ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hy1' : y ≠ -1) (hyz : ‖y * z‖ < 1) (hzy : ‖z / y‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 + y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      Complex.exp ((y * Complex.log (1 - y * z) - Complex.log (1 - z / y)) / (1 - y)) *
        Complex.exp ((Complex.log (1 - (z / y) ^ 2) - y ^ 2 * Complex.log (1 - (y * z) ^ 2)) /
          (1 - y ^ 2)) := by
  have hy20 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0
  have hy21 : y ^ 2 ≠ 1 := fun h ↦ (sq_eq_one_iff.mp h).elim hy1 hy1'
  have hy2z2 : ‖y ^ 2 * z ^ 2‖ < 1 := by
    simpa [mul_pow, norm_pow] using pow_lt_one₀ (norm_nonneg _) hyz two_ne_zero
  have hz2y2 : ‖z ^ 2 / y ^ 2‖ < 1 := by
    rw [← div_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hzy two_ne_zero
  have hp1 : HasProd
      (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v} ↦
        (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)))
      (Complex.exp (∑' k : ℕ, rightAllUnitLayerSum y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)))) := by
    simpa [Fin.prod_univ_one] using hasProd_rightPyramidAll_unit_vpv (x := ![y]) (z := z)
      (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy)
  have hp2 : HasProd
      (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v} ↦
        (1 - (y ^ 2) ^ v.1 0 * (z ^ 2) ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)))
      (Complex.exp (-(∑' k : ℕ,
        rightAllUnitLayerSum (y ^ 2) (k + 1) * ((z ^ 2) ^ (k + 1) / (k + 1 : ℂ))))) := by
    simpa [Fin.prod_univ_one] using hasProd_rightPyramidAll_unit_vpv_rec (x := ![y ^ 2])
      (z := z ^ 2) (fun i ↦ by fin_cases i; exact hy20) (corner2D_of hy2z2 hz2y2)
  have hterm : ∀ v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
      (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) *
        (1 - (y ^ 2) ^ v.1 0 * (z ^ 2) ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
        (1 + y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) := by
    intro v
    have hlt : ‖y ^ v.1 0 * z ^ v.1 1‖ < 1 := by
      simpa [Fin.prod_univ_one] using norm_monomial_lt_one (x := ![y]) (z := z)
        (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy) v.2.1
    rw [one_add_cpow_eq_one_sub_sq_mul_inv hlt, mul_comm]
    congr 2; rw [mul_pow, ← zpow_natCast (y ^ v.1 0) 2, ← zpow_natCast (z ^ v.1 1) 2,
      ← zpow_mul, ← zpow_mul, mul_comm (v.1 0), mul_comm (v.1 1),
      zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  have hres := ((hp1.mul hp2).congr_fun fun v ↦ (hterm v).symm).tprod_eq.symm
  rw [tsum_2D_unit_closed hy0 hy1 hyz hzy, tsum_2D_unit_closed hy20 hy21 hy2z2 hz2y2] at hres
  rw [← hres, show y ^ 2 * z ^ 2 = (y * z) ^ 2 by ring, show z ^ 2 / y ^ 2 = (z / y) ^ 2 by ring]
  congr 2; ring

/-- `RightPyramidNonzero 1` closed form at `a = 0, b = 1` (`\eqref{21.02r}` with axis removed). -/
theorem rightPyramidNonzero2D_unit_tprod_eq_exp_log {y z : ℂ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hyz : ‖y * z‖ < 1) (hzy : ‖z / y‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      (1 - z) *
        Complex.exp ((y * Complex.log (1 - y * z) - Complex.log (1 - z / y)) / (1 - y)) := by
  have hz1 : 1 - z ≠ 0 := one_sub_ne_zero (norm_lt_one_of_mul_and_div hy0 hyz hzy)
  have h := rightPyramidAll2D_unit_tprod_eq_mul_nonzero hy0 hyz hzy
  rw [rightPyramidAll2D_unit_tprod_eq_exp_log hy0 hy1 hyz hzy] at h
  simpa [hz1] using congrArg (fun w ↦ (1 - z) * w) h.symm

/-- Branch-safe `cpow` closed form for `\eqref{21.02r}` (`RightPyramidAll 1`). -/
theorem rightPyramidAll2D_unit_tprod_eq_cpow {y z : ℂ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hyz : ‖y * z‖ < 1) (hzy : ‖z / y‖ < 1)
    (him : (y * Complex.log (1 - y * z) - Complex.log (1 - z / y)).im ∈
      Set.Ioc (-Real.pi) Real.pi) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      ((1 - y * z) ^ y / (1 - z / y)) ^ ((1 : ℂ) / (1 - y)) := by
  rw [rightPyramidAll2D_unit_tprod_eq_exp_log hy0 hy1 hyz hzy]
  refine exp_log_eq_cpow_of_im (d := 1 - y) ?_ him
  rw [Complex.cpow_def_of_ne_zero (one_sub_ne_zero hyz), Complex.exp_sub,
    Complex.exp_log (one_sub_ne_zero hzy), mul_comm (Complex.log _)]

/-- Branch-safe `cpow` closed form for `\eqref{21.03r}` (`RightPyramidAll 1`). -/
theorem rightPyramidAll2D_unit_rec_tprod_eq_cpow {y z : ℂ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hyz : ‖y * z‖ < 1) (hzy : ‖z / y‖ < 1)
    (him : (Complex.log (1 - z / y) - y * Complex.log (1 - y * z)).im ∈
      Set.Ioc (-Real.pi) Real.pi) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 - y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      ((1 - z / y) / (1 - y * z) ^ y) ^ ((1 : ℂ) / (1 - y)) := by
  rw [rightPyramidAll2D_unit_rec_tprod_eq_exp_log hy0 hy1 hyz hzy]
  refine exp_log_eq_cpow_of_im (d := 1 - y) ?_ him
  rw [Complex.cpow_def_of_ne_zero (one_sub_ne_zero hyz), Complex.exp_sub,
    Complex.exp_log (one_sub_ne_zero hzy), mul_comm (Complex.log _)]

/-- Real `Real.rpow` closed form for `\eqref{21.02r}` (`RightPyramidAll 1`). -/
theorem rightPyramidAll2D_unit_real_rpow {y z : ℝ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hyz : |y * z| < 1) (hzy : |z / y| < 1) :
    HasProd
      (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v} ↦
        (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℝ) / (v.1 1 : ℝ)))
      (((1 - y * z) ^ y / (1 - z / y)) ^ ((1 : ℝ) / (1 - y))) := by
  have hyzC : ‖(y : ℂ) * (z : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_mul, Complex.norm_real]; exact hyz
  have hzyC : ‖(z : ℂ) / (y : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_div, Complex.norm_real]; exact hzy
  have hyz_pos : 0 < 1 - y * z := by linarith [abs_lt.mp hyz]
  have hzy_pos : 0 < 1 - z / y := by linarith [abs_lt.mp hzy]
  have him : ((y : ℂ) * Complex.log (1 - (y : ℂ) * z) - Complex.log (1 - (z : ℂ) / y)).im ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [show (1 - (y : ℂ) * z) = ((1 - y * z : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (z : ℂ) / y) = ((1 - z / y : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hyz_pos.le, ← Complex.ofReal_log hzy_pos.le,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_im]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  have hC := rightPyramidAll2D_unit_tprod_eq_cpow (Complex.ofReal_ne_zero.mpr hy0)
    (by exact_mod_cast hy1) hyzC hzyC him
  have hmC : HasProd
      (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v} ↦
        (1 / (1 - (y : ℂ) ^ v.1 0 * (z : ℂ) ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)))
      (Complex.exp (∑' k : ℕ,
        rightAllUnitLayerSum (y : ℂ) (k + 1) * ((z : ℂ) ^ (k + 1) / (k + 1 : ℂ)))) := by
    simpa [Fin.prod_univ_one] using hasProd_rightPyramidAll_unit_vpv (x := ![(y : ℂ)]) (z := z)
      (fun i ↦ by fin_cases i; exact Complex.ofReal_ne_zero.mpr hy0) (corner2D_of hyzC hzyC)
  have hpC : HasProd
      (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v} ↦
        (1 / (1 - (y : ℂ) ^ v.1 0 * (z : ℂ) ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)))
      (((1 - (y : ℂ) * z) ^ (y : ℂ) / (1 - (z : ℂ) / y)) ^ ((1 : ℂ) / (1 - y))) := by
    rw [← hC, hmC.tprod_eq]
    exact hmC
  have hreal_rhs : (((((1 - y * z) ^ y / (1 - z / y)) ^ ((1 : ℝ) / (1 - y)) : ℝ) : ℂ)) =
      ((1 - (y : ℂ) * z) ^ (y : ℂ) / (1 - (z : ℂ) / y)) ^ ((1 : ℂ) / (1 - y)) := by
    rw [Complex.ofReal_cpow (div_pos (Real.rpow_pos_of_pos hyz_pos _) hzy_pos).le,
      Complex.ofReal_div, Complex.ofReal_cpow hyz_pos.le]
    simp
  have hreal_term : ∀ v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
      ((((1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℝ) / (v.1 1 : ℝ)) : ℝ) : ℂ)) =
        (1 / (1 - (y : ℂ) ^ v.1 0 * (z : ℂ) ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) := by
    intro v
    have hlt : |y ^ v.1 0 * z ^ v.1 1| < 1 := by
      simpa [Fin.prod_univ_one, ← Complex.ofReal_zpow, ← Complex.ofReal_mul,
        Complex.norm_real] using norm_monomial_lt_one (x := ![(y : ℂ)]) (z := (z : ℂ))
          (fun i ↦ by fin_cases i; exact Complex.ofReal_ne_zero.mpr hy0)
          (corner2D_of hyzC hzyC) v.2.1
    have hpos : 0 < 1 - y ^ v.1 0 * z ^ v.1 1 := by linarith [abs_lt.mp hlt]
    rw [Complex.ofReal_cpow (div_nonneg zero_le_one hpos.le)]
    simp
  rw [← hreal_rhs] at hpC
  exact real_hasProd_of_complex (hpC.congr_fun fun v ↦ hreal_term v)

private lemma half_log_im_bounds {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ((1 / 2 : ℂ) * Complex.log (1 - (1 / 2 : ℂ) * z) - Complex.log (1 - z / (1 / 2 : ℂ))).im ∈
      Set.Ioo (-Real.pi) Real.pi := by
  have hz2 : ‖(1 / 2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have h2z : ‖z / (1 / 2 : ℂ)‖ < 1 := by
    rw [norm_div, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have ha1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_re_pos hz2)))
  have ha2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_re_pos h2z)))
  have him : ((1 / 2 : ℂ) * Complex.log (1 - (1 / 2 : ℂ) * z) -
      Complex.log (1 - z / (1 / 2 : ℂ))).im =
      (1 / 2 : ℝ) * (1 - (1 / 2 : ℂ) * z).arg - (1 - z / (1 / 2 : ℂ)).arg := by
    simp [Complex.log_im]
  rw [him]; constructor <;> linarith [Real.pi_pos]

/-- **2D `y = 1/2` evaluation (`RightPyramidAll 1`).** For `‖z‖ < 1/2`,
`∏ (1 / (1 - z^k / 2^j))^{1/k} = (1 - z/2) / (1 - 2z)^2`. -/
theorem rightPyramidAll2D_half_tprod {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      (1 - z / 2) / (1 - 2 * z) ^ 2 := by
  have hyz : ‖(1 / 2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have hzy : ‖z / (1 / 2 : ℂ)‖ < 1 := by
    rw [norm_div, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have hz2ne : 1 - z / 2 ≠ 0 := one_sub_ne_zero (by simpa [div_eq_inv_mul] using hyz)
  rw [rightPyramidAll2D_unit_tprod_eq_cpow (by norm_num) (by norm_num) hyz hzy
    (Set.Ioo_subset_Ioc_self (half_log_im_bounds hz)),
    show (1 : ℂ) / (1 - (1 / 2 : ℂ)) = (2 : ℂ) by norm_num,
    show (1 / 2 : ℂ) * z = z / 2 by ring, show z / (1 / 2 : ℂ) = 2 * z by ring,
    Complex.cpow_two, div_pow, Complex.cpow_def_of_ne_zero hz2ne, ← Complex.exp_nat_mul]
  have hhalf : ((2 : ℕ) : ℂ) * (Complex.log (1 - z / 2) * (1 / 2 : ℂ)) =
      Complex.log (1 - z / 2) := by push_cast; ring
  rw [hhalf, Complex.exp_log hz2ne]

/-- **2D `y = 1/2` reciprocal evaluation (`RightPyramidAll 1`).** -/
theorem rightPyramidAll2D_half_rec_tprod {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 - (1 / 2 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      (1 - 2 * z) ^ 2 / (1 - z / 2) := by
  have hyz : ‖(1 / 2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have hzy : ‖z / (1 / 2 : ℂ)‖ < 1 := by
    rw [norm_div, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have h1 : ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
      (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      Complex.exp (∑' k : ℕ,
        rightAllUnitLayerSum (1 / 2) (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ))) := by
    simpa [Fin.prod_univ_one] using rightPyramidAll_unit_vpv_tprod_eq_exp_tsum
      (x := ![(1 / 2 : ℂ)]) (z := z) (fun i ↦ by fin_cases i; norm_num) (corner2D_of hyz hzy)
  have h2 : ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
      (1 - (1 / 2 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      Complex.exp (-(∑' k : ℕ,
        rightAllUnitLayerSum (1 / 2) (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)))) := by
    simpa [Fin.prod_univ_one] using rightPyramidAll_unit_vpv_rec_tprod_eq_exp_neg_tsum
      (x := ![(1 / 2 : ℂ)]) (z := z) (fun i ↦ by fin_cases i; norm_num) (corner2D_of hyz hzy)
  rw [h2, Complex.exp_neg, ← h1, rightPyramidAll2D_half_tprod hz, inv_div]

/-- **2D `y = 1/2` alternating evaluation (`RightPyramidAll 1`).** -/
theorem rightPyramidAll2D_half_alt_tprod {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 + (1 / 2 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      ((1 - z / 2) / (1 - 2 * z) ^ 2) *
        ((1 - 4 * z ^ 2) / (1 - z ^ 2 / 4) ^ (1 / 4 : ℂ)) ^ (4 / 3 : ℂ) := by
  have hyz : ‖(1 / 2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have hzy : ‖z / (1 / 2 : ℂ)‖ < 1 := by
    rw [norm_div, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have hz24 : ‖(1 / 4 : ℂ) * z ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]; nlinarith [norm_nonneg z]
  have h4z2 : ‖z ^ 2 / (1 / 4 : ℂ)‖ < 1 := by
    rw [norm_div, norm_pow, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]; nlinarith [norm_nonneg z]
  have him2 : (Complex.log (1 - z ^ 2 / (1 / 4 : ℂ)) -
      (1 / 4 : ℂ) * Complex.log (1 - (1 / 4 : ℂ) * z ^ 2)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    have ha1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_re_pos hz24)))
    have ha2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_re_pos h4z2)))
    have him : (Complex.log (1 - z ^ 2 / (1 / 4 : ℂ)) -
        (1 / 4 : ℂ) * Complex.log (1 - (1 / 4 : ℂ) * z ^ 2)).im =
        (1 - z ^ 2 / (1 / 4 : ℂ)).arg - (1 / 4 : ℝ) * (1 - (1 / 4 : ℂ) * z ^ 2).arg := by
      simp [Complex.log_im]
    rw [him]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [rightPyramidAll2D_unit_alt_tprod_eq_exp_log (by norm_num) (by norm_num) (by norm_num) hyz hzy]
  have hf1 : Complex.exp (((1 / 2 : ℂ) * Complex.log (1 - (1 / 2 : ℂ) * z) -
      Complex.log (1 - z / (1 / 2 : ℂ))) / (1 - (1 / 2 : ℂ))) = (1 - z / 2) / (1 - 2 * z) ^ 2 := by
    rw [← rightPyramidAll2D_unit_tprod_eq_exp_log (by norm_num) (by norm_num) hyz hzy,
      rightPyramidAll2D_half_tprod hz]
  have hf2 : Complex.exp ((Complex.log (1 - (z / (1 / 2 : ℂ)) ^ 2) -
      (1 / 2 : ℂ) ^ 2 * Complex.log (1 - ((1 / 2 : ℂ) * z) ^ 2)) / (1 - (1 / 2 : ℂ) ^ 2)) =
      ((1 - 4 * z ^ 2) / (1 - z ^ 2 / 4) ^ (1 / 4 : ℂ)) ^ (4 / 3 : ℂ) := by
    have hpow : (1 - z ^ 2 / (1 / 4 : ℂ)) / (1 - (1 / 4 : ℂ) * z ^ 2) ^ (1 / 4 : ℂ) =
        Complex.exp (Complex.log (1 - z ^ 2 / (1 / 4 : ℂ)) -
          (1 / 4 : ℂ) * Complex.log (1 - (1 / 4 : ℂ) * z ^ 2)) := by
      rw [Complex.cpow_def_of_ne_zero (one_sub_ne_zero hz24), Complex.exp_sub,
        Complex.exp_log (one_sub_ne_zero h4z2), mul_comm (Complex.log _)]
    have hlog := exp_log_eq_cpow_of_im (d := 1 - (1 / 4 : ℂ)) hpow him2
    rw [show (1 / 2 : ℂ) ^ 2 = (1 / 4 : ℂ) by norm_num,
      show (z / (1 / 2 : ℂ)) ^ 2 = z ^ 2 / (1 / 4 : ℂ) by ring,
      show ((1 / 2 : ℂ) * z) ^ 2 = (1 / 4 : ℂ) * z ^ 2 by ring, hlog,
      show (1 : ℂ) / (1 - (1 / 4 : ℂ)) = (4 / 3 : ℂ) by norm_num,
      show (1 / 4 : ℂ) * z ^ 2 = z ^ 2 / 4 by ring,
      show z ^ 2 / (1 / 4 : ℂ) = 4 * z ^ 2 by ring]
  rw [hf1, hf2]

/-- Campbell kernel for the alternating 2D `RightPyramidAll 1` product `∏ (1 + y^j z^k)^{1/k}`. -/
noncomputable def rightAll2DAltKernel (y : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0
  else if k % 2 = 0 then rightAllUnitLayerSum y k - 2 * rightAllUnitLayerSum (y ^ 2) (k / 2)
  else rightAllUnitLayerSum y k

theorem rightAll2DAltKernel_def (y : ℂ) (k : ℕ) :
    rightAll2DAltKernel y k =
      if k = 0 then 0
      else if k % 2 = 0 then rightAllUnitLayerSum y k - 2 * rightAllUnitLayerSum (y ^ 2) (k / 2)
      else rightAllUnitLayerSum y k := rfl

@[simp] theorem rightAll2DAltKernel_zero (y : ℂ) : rightAll2DAltKernel y 0 = 0 := rfl

@[simp] theorem rightAll2DAltKernel_succ (y : ℂ) (k : ℕ) :
    rightAll2DAltKernel y (k + 1) =
      if (k + 1) % 2 = 0 then
        rightAllUnitLayerSum y (k + 1) - 2 * rightAllUnitLayerSum (y ^ 2) ((k + 1) / 2)
      else rightAllUnitLayerSum y (k + 1) := by
  rw [rightAll2DAltKernel_def, ite_eq_right (Nat.succ_ne_zero k)]

private lemma norm_rightAllUnitLayerSum_le {x : ℂ} (hx0 : x ≠ 0) (k : ℕ) :
    ‖rightAllUnitLayerSum x (k + 1)‖ ≤
      3 * ((k : ℝ) + 1) * (max ‖x‖ ‖x‖⁻¹) ^ (k + 1) := by
  rw [rightAllUnitLayerSum]
  calc ‖∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ), x ^ j‖
      ≤ ∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ), ‖x ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
          (max ‖x‖ ‖x‖⁻¹) ^ (k + 1) := Finset.sum_le_sum fun j hj ↦
          norm_zpow_le_max_pow hx0 (abs_le.mpr (by
            have h := Finset.mem_Icc.mp hj; constructor <;> omega))
    _ = (2 * ((k : ℝ) + 1) + 1) * (max ‖x‖ ‖x‖⁻¹) ^ (k + 1) := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          rw [show ((k + 1 : ℕ) : ℤ) + 1 - -((k + 1 : ℕ) : ℤ) =
            ((2 * (k + 1) + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
          push_cast; ring
    _ ≤ 3 * ((k : ℝ) + 1) * (max ‖x‖ ‖x‖⁻¹) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)

/-- Campbell determinant Taylor series for `rightPyramidAll2D_half_alt_tprod` on `‖z‖ < 1/2`. -/
theorem rightAll2D_half_alt_hasSum_campbellExp {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum (fun m : ℕ ↦ (campbellExpMatrix (rightAll2DAltKernel (1 / 2)) m).det / (m ! : ℂ) * z ^ m)
      (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 + (1 / 2 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ))) := by
  have hyz : ‖(1 / 2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have hzy : ‖z / (1 / 2 : ℂ)‖ < 1 := by
    rw [norm_div, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have hy2z2 : ‖(1 / 2 : ℂ) ^ 2 * z ^ 2‖ < 1 := by
    simpa [mul_pow, norm_pow] using pow_lt_one₀ (norm_nonneg _) hyz two_ne_zero
  have hz2y2 : ‖z ^ 2 / (1 / 2 : ℂ) ^ 2‖ < 1 := by
    rw [← div_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hzy two_ne_zero
  have hsum1 : Summable fun k : ℕ ↦
      rightAllUnitLayerSum (1 / 2) (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)) := by
    simpa [Fin.prod_univ_one] using summable_rightAllUnitLayerSum_prod (x := ![(1 / 2 : ℂ)])
      (z := z) (fun i ↦ by fin_cases i; norm_num) (corner2D_of hyz hzy)
  have hsum2 : Summable fun k : ℕ ↦
      rightAllUnitLayerSum ((1 / 2 : ℂ) ^ 2) (k + 1) * ((z ^ 2) ^ (k + 1) / (k + 1 : ℂ)) := by
    simpa [Fin.prod_univ_one] using summable_rightAllUnitLayerSum_prod (x := ![(1 / 2 : ℂ) ^ 2])
      (z := z ^ 2) (fun i ↦ by fin_cases i; norm_num) (corner2D_of hy2z2 hz2y2)
  have hnorm_half : ∀ k : ℕ, ‖rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1)‖ ≤
      3 * ((k : ℝ) + 1) * 2 ^ (k + 1) := fun k ↦ by
    convert norm_rightAllUnitLayerSum_le (x := (1 / 2 : ℂ)) (by norm_num) k using 2; norm_num
  have hg : ∀ k : ℕ, ‖rightAll2DAltKernel (1 / 2) (k + 1)‖ ≤
      9 * ((k : ℝ) + 1) * 2 ^ (k + 1) := by
    intro k; rw [rightAll2DAltKernel, ite_eq_right (Nat.succ_ne_zero k)]
    split_ifs with heven
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k + 1 = 2 * (m + 1) := ⟨(k + 1) / 2 - 1, by omega⟩
      have hnorm_q : ‖rightAllUnitLayerSum ((1 / 2 : ℂ) ^ 2) (m + 1)‖ ≤
          3 * ((m : ℝ) + 1) * 4 ^ (m + 1) := by
        convert norm_rightAllUnitLayerSum_le (x := (1 / 2 : ℂ) ^ 2) (by norm_num) m using 2
        norm_num
      have hmdiv : (k + 1) / 2 = m + 1 := by omega
      have h4eq : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (k + 1) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← hm]
      have hm_le : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : m + 1 ≤ k + 1)
      have hsub := norm_sub_le (rightAllUnitLayerSum (1 / 2) (k + 1))
        (2 * rightAllUnitLayerSum ((1 / 2 : ℂ) ^ 2) (m + 1))
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hsub
      rw [hmdiv]
      calc ‖rightAllUnitLayerSum (1 / 2) (k + 1) -
              2 * rightAllUnitLayerSum ((1 / 2 : ℂ) ^ 2) (m + 1)‖
          ≤ ‖rightAllUnitLayerSum (1 / 2) (k + 1)‖ +
              2 * ‖rightAllUnitLayerSum ((1 / 2 : ℂ) ^ 2) (m + 1)‖ := hsub
        _ ≤ 3 * ((k : ℝ) + 1) * 2 ^ (k + 1) + 2 * (3 * ((m : ℝ) + 1) * 4 ^ (m + 1)) :=
            add_le_add (hnorm_half k) (mul_le_mul_of_nonneg_left hnorm_q zero_le_two)
        _ ≤ 3 * ((k : ℝ) + 1) * 2 ^ (k + 1) + 2 * (3 * ((k : ℝ) + 1) * 2 ^ (k + 1)) := by
            rw [h4eq]; gcongr
        _ = 9 * ((k : ℝ) + 1) * 2 ^ (k + 1) := by ring
    · exact (hnorm_half k).trans (by gcongr; norm_num)
  have hcamp := hasSum_campbellExp_of_poly_mul_pow_bound (d := 1) two_pos
    (fun k ↦ by simpa only [pow_one] using hg k) (by simpa using hz)
  let g2 : ℕ → ℂ := fun k ↦
    if (k + 1) % 2 = 0 then
      rightAllUnitLayerSum ((1 / 2 : ℂ) ^ 2) ((k + 1) / 2) *
        ((z ^ 2) ^ ((k + 1) / 2) / (((k + 1) / 2 : ℕ) : ℂ))
    else 0
  have heven : HasSum g2 (∑' m : ℕ,
      rightAllUnitLayerSum ((1 / 2 : ℂ) ^ 2) (m + 1) * ((z ^ 2) ^ (m + 1) / (m + 1 : ℂ))) := by
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by
      dsimp only at h; omega
    rw [← hinj.hasSum_iff (f := g2) (fun k hk ↦ by
      rw [Set.mem_range, not_exists] at hk
      dsimp [g2]; split_ifs with hmod
      · exact False.elim (hk ((k + 1) / 2 - 1) (by omega))
      · rfl)]
    refine hsum2.hasSum.congr_fun fun m ↦ ?_
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    simp [g2, hdiv, hmod, Nat.cast_add_one]
  have hterm_eq : ∀ k : ℕ, rightAll2DAltKernel (1 / 2) (k + 1) * z ^ (k + 1) / (k + 1 : ℂ) =
      rightAllUnitLayerSum (1 / 2) (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)) - g2 k := by
    intro k; rw [rightAll2DAltKernel, ite_eq_right (Nat.succ_ne_zero k)]; dsimp [g2]
    split_ifs with hmod
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k + 1 = 2 * (m + 1) := ⟨(k + 1) / 2 - 1, by omega⟩
      have hdiv : (k + 1) / 2 = m + 1 := by omega
      rw [hdiv, ← Nat.cast_add_one (R := ℂ) k, hm]; push_cast
      have hmC : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [show (z ^ 2) ^ (m + 1) = z ^ (2 * (m + 1)) by rw [← pow_mul]]
      field_simp [hmC]
    · ring
  have hlog_eq : ∑' k : ℕ, rightAll2DAltKernel (1 / 2) (k + 1) * z ^ (k + 1) / (k + 1 : ℂ) =
      (∑' k : ℕ, rightAllUnitLayerSum (1 / 2) (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ))) -
        (∑' m : ℕ, rightAllUnitLayerSum ((1 / 2 : ℂ) ^ 2) (m + 1) *
          ((z ^ 2) ^ (m + 1) / (m + 1 : ℂ))) := by
    rw [tsum_congr hterm_eq, hsum1.tsum_sub heven.summable, heven.tsum_eq]
  rw [hlog_eq, Complex.exp_sub, div_eq_mul_inv (Complex.exp _), ← Complex.exp_neg] at hcamp
  have h1 : Complex.exp (∑' k : ℕ, rightAllUnitLayerSum (1 / 2) (k + 1) *
      (z ^ (k + 1) / (k + 1 : ℂ))) =
      ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) := by
    simpa [Fin.prod_univ_one] using (rightPyramidAll_unit_vpv_tprod_eq_exp_tsum
      (x := ![(1 / 2 : ℂ)]) (z := z) (fun i ↦ by fin_cases i; norm_num) (corner2D_of hyz hzy)).symm
  have h2 : Complex.exp (-(∑' m : ℕ, rightAllUnitLayerSum ((1 / 2 : ℂ) ^ 2) (m + 1) *
      ((z ^ 2) ^ (m + 1) / (m + 1 : ℂ)))) =
      ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 - ((1 / 2 : ℂ) ^ 2) ^ v.1 0 * (z ^ 2) ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) := by
    simpa [Fin.prod_univ_one] using (rightPyramidAll_unit_vpv_rec_tprod_eq_exp_neg_tsum
      (x := ![(1 / 2 : ℂ) ^ 2]) (z := z ^ 2) (fun i ↦ by fin_cases i; norm_num)
      (corner2D_of hy2z2 hz2y2)).symm
  have h1' : Complex.exp (∑' k : ℕ, rightAllUnitLayerSum (1 / 2) (k + 1) *
      (z ^ (k + 1) / (k + 1 : ℂ))) =
      Complex.exp (((1 / 2 : ℂ) * Complex.log (1 - (1 / 2 : ℂ) * z) -
        Complex.log (1 - z / (1 / 2 : ℂ))) / (1 - (1 / 2 : ℂ))) := by
    rw [h1, rightPyramidAll2D_unit_tprod_eq_exp_log (by norm_num) (by norm_num) hyz hzy]
  have h2' : Complex.exp (-(∑' m : ℕ, rightAllUnitLayerSum ((1 / 2 : ℂ) ^ 2) (m + 1) *
      ((z ^ 2) ^ (m + 1) / (m + 1 : ℂ)))) =
      Complex.exp ((Complex.log (1 - (z / (1 / 2 : ℂ)) ^ 2) -
        (1 / 2 : ℂ) ^ 2 * Complex.log (1 - ((1 / 2 : ℂ) * z) ^ 2)) / (1 - (1 / 2 : ℂ) ^ 2)) := by
    rw [h2, rightPyramidAll2D_unit_rec_tprod_eq_exp_log (y := (1 / 2 : ℂ) ^ 2) (z := z ^ 2)
      (by norm_num) (by norm_num) hy2z2 hz2y2,
      show (1 / 2 : ℂ) ^ 2 * z ^ 2 = ((1 / 2 : ℂ) * z) ^ 2 by ring,
      show z ^ 2 / (1 / 2 : ℂ) ^ 2 = (z / (1 / 2 : ℂ)) ^ 2 by ring]
  rw [h1', h2', ← rightPyramidAll2D_unit_alt_tprod_eq_exp_log (by norm_num) (by norm_num)
    (by norm_num) hyz hzy] at hcamp
  exact hcamp

end Dim2

end Papers.arxiv_2309_16094
