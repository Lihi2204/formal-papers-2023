module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v4, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Dougall
import PaperLib.NumberTheory.Harmonic.WeierstrassProduct
import Mathlib.FieldTheory.KummerExtension
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Gamma Function Products and Mellin--Barnes Density Approximations

Formalization of Section 5 ("Gamma Function Products") of N. S. Witte, *"An Infinite Product of
the Incomplete Beta Function-type Hypergeometric Function and its Probabilistic Origins"*
(`arXiv:2306.10655v4`, `2f1_products_v-4.tex`, lines 1410--1590),
independent of `Basic` and `PowerProduct`.

## Main declarations

- **Lemma 5.1 (`\label{GammaProducts}`, Eqs. (5.1)--(5.2))**: `omegaRoot`,
  `omegaRoot_pow_eq_one`, `sum_omegaRoot_eq_zero`,
  `prod_sub_omegaRoot_mul`, `tendsto_prod_pow_div_pow_sub_eq_prod_Gamma`,
  `prod_Gamma_one_sub_omegaRoot_eq_exp_tsum_zeta`.
- **Corollary 5.1 (`\label{GammaProd}`, Eq. (5.3))**: `halfOmegaRoot`,
  `halfOmegaRoot_pow_eq_neg_one`, `sum_halfOmegaRoot_eq_zero`,
  `prod_sub_halfOmegaRoot_mul`, `tendsto_prod_ppe_ratio_one`,
  `tendsto_prod_one_add_div_pow`, `tendsto_prod_ppe_ratio_of_two_le`,
  `tendsto_prod_ppe_ratio_eq_prod_Gamma`, `tendsto_prod_ppe_ratio_alpha_one`,
  `tendsto_prod_ppe_ratio_alpha_two`.
- **Proposition 5.1 (`\label{1stApproxDensity}`, Eqs. (5.4)--(5.6))**:
  `approxDensity1`, `mbIntegral1`, `mbIntegral1_eq_approxDensity1`,
  `hasSum_approxDensity1_residues`, `integral_Ioi_approxDensity1_eq_one`,
  `mbIntegrand2`, `mbIntegral2`, `approxDensity2Term1`,
  `approxDensity2Term2`, `approxDensity2Term3`, `approxDensity2`,
  `approxDensity2Asymp`, `approxDensity2Asymp_eq_approxDensity1_div`,
  `residue2Pole1`, `residue2Pole2`, `residue2Pole3`, `tendsto_neg_sub_mul_mbIntegrand2_pole1`,
  `tendsto_neg_sub_mul_mbIntegrand2_pole2`, `tendsto_neg_sub_mul_mbIntegrand2_pole3`,
  `residue2_pole1_eq_hypergeom`, `residue2_pole2_eq_hypergeom`,
  `residue2_pole3_eq_hypergeom`, `approxDensity2_eq_tsum_residues`.

## Formalization Notes

None for the formalized statements; routine non-pole and non-overlap hypotheses tacit in
Section 5 are made explicit.
-/

@[expose] public section

namespace Papers.arxiv_2306_10655

open Complex Real Filter Set Topology MeasureTheory
open scoped Nat

/-! ### 1. Roots of Unity and Lemma 5.1 (`GammaProducts`, Eqs. (5.1)--(5.2)) -/

section Lemma51

/-- The `j`-th `m`-th root of unity `ω_m^j = exp(2πi j / m)`. -/
noncomputable def omegaRoot (m j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))

/-- Definitional expansion of `omegaRoot`. -/
theorem omegaRoot_def (m j : ℕ) :
    omegaRoot m j = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) := rfl

/-- At `j = 0`, `omegaRoot m 0 = 1`. -/
@[simp, grind =]
theorem omegaRoot_zero (m : ℕ) : omegaRoot m 0 = 1 := by simp [omegaRoot_def]

private lemma omegaRoot_eq_pow (m j : ℕ) : omegaRoot m j = omegaRoot m 1 ^ j := by
  rw [omegaRoot_def, omegaRoot_def, ← Complex.exp_nat_mul]; congr 1; simp; ring

private lemma norm_omegaRoot (m j : ℕ) : ‖omegaRoot m j‖ = 1 := by
  rw [omegaRoot_def, show 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (m : ℂ) =
      (((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

/-- Every `omegaRoot m j` satisfies `(omegaRoot m j)^m = 1`. -/
theorem omegaRoot_pow_eq_one (m j : ℕ) : omegaRoot m j ^ m = 1 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [omegaRoot_def, ← Complex.exp_nat_mul,
      show ((m + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / ((m + 1 : ℕ) : ℂ)) =
        (j : ℂ) * (2 * Real.pi * Complex.I) by
          field_simp [(Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) : ((m + 1 : ℕ) : ℂ) ≠ 0)],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- Orthogonality of powers of `m`-th roots of unity: when `¬ m ∣ p`,
`∑ j ∈ Finset.range m, (omegaRoot m j)^p = 0`. -/
theorem sum_omegaRoot_pow_eq_zero {m p : ℕ} (hndiv : ¬ m ∣ p) :
    ∑ j ∈ Finset.range m, omegaRoot m j ^ p = 0 := by
  rcases m with _ | _ | m
  · simp
  · exact absurd (one_dvd p) hndiv
  · set M : ℕ := m + 2
    have hζ : IsPrimitiveRoot (omegaRoot M 1) M := by
      simpa [omegaRoot_def] using Complex.isPrimitiveRoot_exp M (by dsimp [M]; omega)
    rw [Finset.sum_congr rfl fun j _ ↦ by
        rw [omegaRoot_eq_pow, ← pow_mul, mul_comm, pow_mul],
      geom_sum_eq (fun h1 ↦ hndiv (hζ.dvd_of_pow_eq_one p h1)),
      ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

/-- For `2 ≤ m`, `∑ j ∈ Finset.range m, omegaRoot m j = 0`. -/
theorem sum_omegaRoot_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range m, omegaRoot m j = 0 := by
  simpa using sum_omegaRoot_pow_eq_zero (Nat.not_dvd_of_pos_of_lt Nat.one_pos (by omega))

/-- Root-of-unity factorization for `1 ≤ m`:
`∏ j ∈ Finset.range m, (a - omegaRoot m j * z) = a^m - z^m`. -/
theorem prod_sub_omegaRoot_mul {m : ℕ} (hm : 1 ≤ m) (a z : ℂ) :
    ∏ j ∈ Finset.range m, (a - omegaRoot m j * z) = a ^ m - z ^ m := by
  have hm_ne : m ≠ 0 := by omega
  by_cases hz : z = 0
  · subst hz; simp [zero_pow hm_ne]
  · have hζ : IsPrimitiveRoot (omegaRoot m 1) m := by
      simpa [omegaRoot_def] using Complex.isPrimitiveRoot_exp m hm_ne
    have heval := congr_arg (Polynomial.eval (a / z)) (X_pow_sub_C_eq_prod hζ hm (one_pow m))
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod] at heval
    have hmul : z ^ m * ((a / z) ^ m - 1) = a ^ m - z ^ m := by
      rw [div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero m hz), mul_one]
    have hpow : z ^ m = ∏ _ ∈ Finset.range m, z := by rw [Finset.prod_const, Finset.card_range]
    rw [← hmul, heval, hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [omegaRoot_eq_pow, mul_one, mul_sub, mul_div_cancel₀ _ hz, mul_comm z]

private lemma tendsto_gamma_ratio_div_cpow (a b : ℂ) :
    Tendsto (fun N : ℕ ↦
        Complex.Gamma ((N : ℂ) + a) / Complex.Gamma ((N : ℂ) + b) / ((N : ℂ) ^ (a - b)))
      atTop (𝓝 1) := by
  set R : ℝ := max ‖a‖ ‖b‖
  have hR : 0 ≤ R := le_trans (norm_nonneg a) (le_max_left _ _)
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖Complex.Gamma ((N : ℂ) + a) / Complex.Gamma ((N : ℂ) + b) / ((N : ℂ) ^ (a - b)) - 1‖ ≤
        (16 + 12 * R ^ 2 + 4 * R) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (⌈8 + 6 * R ^ 2 + 2 * R⌉₊)] with N hN
    exact PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le hR
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)) (le_max_left _ _) (le_max_right _ _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
    (by simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

private lemma prod_cpow_eq_cpow_sum {ι : Type*} (s : Finset ι) {x : ℂ} (hx : x ≠ 0)
    (e : ι → ℂ) : ∏ i ∈ s, x ^ (e i) = x ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← Complex.cpow_add _ _ hx]

private lemma tendsto_prod_finset_one_sub_div {r : ℕ} (w : ℕ → ℂ) (z : ℂ)
    (hsum : ∑ k ∈ Finset.range r, w k = 0) (hz : ∀ n : ℕ, (n : ℂ) + z ≠ 0)
    (hzw : ∀ n : ℕ, ∀ k : Fin r, (n : ℂ) + z - w k.1 ≠ 0) :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range r, ∏ n ∈ Finset.range N, (1 - w k / ((n : ℂ) + z)))
      atTop (𝓝 (∏ k ∈ Finset.range r, (Complex.Gamma z / Complex.Gamma (z - w k)))) := by
  have hratio_lim : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range r,
      (Complex.Gamma ((N : ℂ) + (z - w k)) / Complex.Gamma ((N : ℂ) + z) /
        ((N : ℂ) ^ ((z - w k) - z)))) atTop (𝓝 1) := by
    simpa only [Finset.prod_const_one] using
      tendsto_finsetProd (Finset.range r) fun k _ ↦ tendsto_gamma_ratio_div_cpow (z - w k) z
  have htarget :=
    hratio_lim.mul_const (∏ k ∈ Finset.range r, (Complex.Gamma z / Complex.Gamma (z - w k)))
  rw [one_mul] at htarget
  refine htarget.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbridge : ∀ k ∈ Finset.range r, (∏ n ∈ Finset.range N, (1 - w k / ((n : ℂ) + z))) =
      (Complex.Gamma ((N : ℂ) + (z - w k)) / Complex.Gamma ((N : ℂ) + z)) *
        (Complex.Gamma z / Complex.Gamma (z - w k)) := fun k hk ↦ by
    have hb := PaperLib.Complex.prod_one_sub_div_eq_gamma_ratio_of_ne_neg_nat N
      (z := z) (w := w k)
      (fun n hn ↦ hz n (by linear_combination hn))
      (fun n hn ↦ hzw n ⟨k, Finset.mem_range.mp hk⟩ (by linear_combination hn))
    rw [hb, show (N : ℂ) + z - w k = (N : ℂ) + (z - w k) by ring,
      ← div_eq_mul_inv (Complex.Gamma z) (Complex.Gamma (z - w k))]
  rw [Finset.prod_congr rfl hbridge, Finset.prod_mul_distrib]
  have hpow_one : ∏ k ∈ Finset.range r, (N : ℂ) ^ ((z - w k) - z) = 1 := by
    rw [prod_cpow_eq_cpow_sum _ hN_ne]
    rw [show ∑ k ∈ Finset.range r, ((z - w k) - z) = 0 by
      simp_rw [show ∀ k, (z - w k) - z = -w k from fun _ ↦ by ring,
        Finset.sum_neg_distrib, hsum, neg_zero], Complex.cpow_zero]
  rw [Finset.prod_div_distrib (f := fun k ↦
      Complex.Gamma ((N : ℂ) + (z - w k)) / Complex.Gamma ((N : ℂ) + z))
    (g := fun k ↦ (N : ℂ) ^ ((z - w k) - z)), hpow_one, div_one]

/-- Root-of-unity Gamma product identity: for `m ≥ 2` and `z : ℂ` avoiding `(n + 1) * ω_m^(-j)`
(`n ∈ ℕ`, `j < m`), `∏_{n=1}^N (n^m / (n^m - z^m)) → ∏_{j=0}^{m-1} Γ(1 - ω_m^j z)` as `N → ∞`. -/
theorem tendsto_prod_pow_div_pow_sub_eq_prod_Gamma {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : ∀ n : ℕ, ∀ j : Fin m, (n + 1 : ℂ) ≠ omegaRoot m j.1 * z) :
    Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, ((n + 1 : ℂ) ^ m / ((n + 1 : ℂ) ^ m - z ^ m)))
      atTop (𝓝 (∏ j ∈ Finset.range m, Complex.Gamma (1 - omegaRoot m j * z))) := by
  have hm1 : 1 ≤ m := by omega
  let w : ℕ → ℂ := fun j ↦ omegaRoot m j * z
  have hsum : ∑ j ∈ Finset.range m, w j = 0 := by
    dsimp [w]; rw [← Finset.sum_mul, sum_omegaRoot_eq_zero hm, zero_mul]
  have h1_nz : ∀ n : ℕ, (n : ℂ) + 1 ≠ 0 := fun n ↦ by exact_mod_cast Nat.succ_ne_zero n
  have hzw : ∀ n : ℕ, ∀ j : Fin m, (n : ℂ) + 1 - w j.1 ≠ 0 := fun n j h0 ↦
    hz n j (by dsimp [w] at h0; linear_combination h0)
  have hbase_ne : ∏ j ∈ Finset.range m, (Complex.Gamma 1 / Complex.Gamma (1 - w j)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    refine fun j hj ↦ div_ne_zero (by simp) (Complex.Gamma_ne_zero fun n hn ↦ ?_)
    exact hzw n ⟨j, Finset.mem_range.mp hj⟩ (by linear_combination hn)
  have hlim := (tendsto_prod_finset_one_sub_div w 1 hsum h1_nz hzw).inv₀ hbase_ne
  rw [show (∏ j ∈ Finset.range m, (Complex.Gamma 1 / Complex.Gamma (1 - w j)))⁻¹ =
      ∏ j ∈ Finset.range m, Complex.Gamma (1 - omegaRoot m j * z) by
    rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by simp [w]] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [Finset.prod_comm, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hn_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hprod_inv : (∏ j ∈ Finset.range m, (1 - w j / ((n : ℂ) + 1)))⁻¹ =
      ∏ j ∈ Finset.range m, ((n + 1 : ℂ) / ((n + 1 : ℂ) - w j)) := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : (n + 1 : ℂ) - w j ≠ 0 := by
      simpa [add_comm] using hzw n ⟨j, Finset.mem_range.mp hj⟩
    field_simp [hn_ne, hne]
  rw [hprod_inv, Finset.prod_div_distrib, prod_sub_omegaRoot_mul hm1 (n + 1 : ℂ) z,
    Finset.prod_const, Finset.card_range]

/-- Zeta-series expansion of the cyclic Gamma product: for `m ≥ 2` and `‖z‖ < 1`,
`∏_{j=0}^{m-1} Γ(1 - ω_m^j z) = exp(∑_{k=1}^∞ (ζ(m k) / k) z^{m k})`. -/
theorem prod_Gamma_one_sub_omegaRoot_eq_exp_tsum_zeta {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ∏ j ∈ Finset.range m, Complex.Gamma (1 - omegaRoot m j * z) =
      Complex.exp (∑' k : ℕ,
        riemannZeta ((m * (k + 1) : ℕ) : ℂ) / ((k + 1 : ℕ) : ℂ) * z ^ (m * (k + 1))) := by
  let C : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2
  have h1_sum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hsum_base : ∀ j : ℕ, Summable (fun n : ℕ ↦
      riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * (omegaRoot m j * z) ^ (n + 2)) := fun j ↦ by
    have hgeom : Summable (fun n : ℕ ↦ C * ‖z‖ ^ (n + 2)) :=
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C).comp_injective
        (fun _ _ h ↦ Nat.add_right_cancel h)
    refine hgeom.of_norm_bounded fun n ↦ ?_
    have hre : 1 < ((n : ℂ) + 2).re := by
      simp only [add_re, natCast_re, re_ofNat]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hre2 : (2 : ℝ) ≤ ((n : ℂ) + 2).re := by
      simp only [add_re, natCast_re, re_ofNat]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hzeta : ‖riemannZeta ((n : ℂ) + 2)‖ ≤ C := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
      have hle : ∀ k : ℕ, ‖(1 : ℂ) / ((k : ℂ) + 1) ^ ((n : ℂ) + 2)‖ ≤
          (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
        rw [norm_div, norm_one, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          norm_cpow_eq_rpow_re_of_pos (by positivity)]
        have hrpow := Real.rpow_le_rpow_of_exponent_le (x := (k : ℝ) + 1)
          (by linarith [Nat.cast_nonneg (α := ℝ) k]) hre2
        rw [Real.rpow_two] at hrpow
        exact one_div_le_one_div_of_le (by positivity) hrpow
      exact (norm_tsum_le_tsum_norm (h1_sum.of_norm_bounded hle).norm).trans
        (Summable.tsum_le_tsum hle (h1_sum.of_norm_bounded hle).norm h1_sum)
    rw [mul_pow, norm_mul, norm_mul, norm_pow, norm_omegaRoot, one_pow, one_mul, norm_div, norm_pow,
      show ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 by
        simpa [Nat.cast_add, Nat.cast_ofNat] using Complex.norm_natCast (n + 2)]
    exact mul_le_mul_of_nonneg_right ((div_le_self (norm_nonneg _) (by linarith)).trans hzeta)
      (pow_nonneg (norm_nonneg z) _)
  rw [show ∏ j ∈ Finset.range m, Complex.Gamma (1 - omegaRoot m j * z) =
      Complex.exp (∑ j ∈ Finset.range m, (Real.eulerMascheroniConstant * (omegaRoot m j * z) +
        ∑' n : ℕ, riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * (omegaRoot m j * z) ^ (n + 2))) by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ Complex.Gamma_one_sub_eq_exp_tsum_riemannZeta ?_
    simpa [norm_mul, norm_omegaRoot] using hz]
  congr 1; rw [Finset.sum_add_distrib, show ∑ j ∈ Finset.range m,
      (Real.eulerMascheroniConstant : ℂ) * (omegaRoot m j * z) = 0 by
    rw [Finset.sum_congr rfl fun j _ ↦ show (Real.eulerMascheroniConstant : ℂ) *
        (omegaRoot m j * z) = ((Real.eulerMascheroniConstant : ℂ) * z) * omegaRoot m j by ring,
      ← Finset.mul_sum, sum_omegaRoot_eq_zero hm, mul_zero], zero_add,
    ← Summable.tsum_finsetSum (fun j _ ↦ hsum_base j)]
  rw [show (fun n : ℕ ↦ ∑ j ∈ Finset.range m,
        riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * (omegaRoot m j * z) ^ (n + 2)) =
      fun n : ℕ ↦ (riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * z ^ (n + 2)) *
        ∑ j ∈ Finset.range m, omegaRoot m j ^ (n + 2) by
    ext n; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring]
  let f : ℕ → ℕ := fun k ↦ m * (k + 1) - 2
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have hk1 : 2 ≤ m * (k₁ + 1) := by nlinarith
    have hk2 : 2 ≤ m * (k₂ + 1) := by nlinarith
    have h1 : f k₁ + 2 = m * (k₁ + 1) := by dsimp [f]; omega
    have h2 : f k₂ + 2 = m * (k₂ + 1) := by dsimp [f]; omega
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (by omega : 0 < m)
      (h1.symm.trans ((congrArg (· + 2) hk).trans h2)))
  have hzero_off : ∀ n : ℕ, n ∉ Set.range f →
      (riemannZeta ((n : ℂ) + 2) / ((n : ℂ) + 2) * z ^ (n + 2)) *
        ∑ j ∈ Finset.range m, omegaRoot m j ^ (n + 2) = 0 := fun n hn ↦ by
    have hndiv : ¬ m ∣ n + 2 := fun ⟨q, hq⟩ ↦ by
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq; omega
      refine hn ⟨q - 1, ?_⟩; dsimp [f]; rw [Nat.sub_add_cancel hq_pos, ← hq]; omega
    rw [sum_omegaRoot_pow_eq_zero hndiv, mul_zero]
  rw [← Function.Injective.tsum_eq hf_inj (fun n hn ↦ by_contra fun hn' ↦ hn (hzero_off n hn'))]
  refine tsum_congr fun k ↦ ?_
  have hk_ge : 2 ≤ m * (k + 1) := by nlinarith
  have hf_add : f k + 2 = m * (k + 1) := by dsimp [f]; omega
  rw [show ∑ j ∈ Finset.range m, omegaRoot m j ^ (f k + 2) = (m : ℂ) by
      rw [hf_add, Finset.sum_congr rfl fun j _ ↦ by
        rw [pow_mul, omegaRoot_pow_eq_one, one_pow], Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one],
    hf_add, show ((f k : ℂ) + 2) = ((m * (k + 1) : ℕ) : ℂ) by exact_mod_cast hf_add,
    show ((m * (k + 1) : ℕ) : ℂ) = (m : ℂ) * ((k + 1 : ℕ) : ℂ) by push_cast; ring]
  field_simp [(by exact_mod_cast (by omega : m ≠ 0) : (m : ℂ) ≠ 0),
    (by exact_mod_cast Nat.succ_ne_zero k : ((k + 1 : ℕ) : ℂ) ≠ 0)]

end Lemma51

/-! ### 2. Half-Shifted Roots of Unity and Corollary 5.1 (`GammaProd`, Eq. (5.3)) -/

section Corollary51

/-- The `k`-th half-shifted `m`-th root of unity `ω_m^(k + 1/2) = exp(2πi (k + 1/2) / m)`. -/
noncomputable def halfOmegaRoot (m k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) / (m : ℂ))

/-- Definitional expansion of `halfOmegaRoot`. -/
theorem halfOmegaRoot_def (m k : ℕ) :
    halfOmegaRoot m k = Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) / (m : ℂ)) := rfl

private lemma halfOmegaRoot_eq_negOneRoot (m k : ℕ) :
    halfOmegaRoot m k = Complex.negOneRoot m (k + 1) := by
  rw [halfOmegaRoot_def, Complex.negOneRoot_succ]; congr 1; ring

/-- Every `halfOmegaRoot m k` (`1 ≤ m`) is an `m`-th root of `-1`. -/
theorem halfOmegaRoot_pow_eq_neg_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    halfOmegaRoot m k ^ m = -1 := by
  rw [halfOmegaRoot_eq_negOneRoot]; exact Complex.negOneRoot_pow_eq_neg_one hm (k + 1)

/-- For `2 ≤ m`, `∑ k ∈ Finset.range m, halfOmegaRoot m k = 0`. -/
theorem sum_halfOmegaRoot_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.range m, halfOmegaRoot m k = 0 := by
  have hsum := Complex.sum_negOneRoot_pow_eq_zero (m₁ := m) (p := 1) le_rfl hm
  have hind : ∀ n : ℕ, ∑ k ∈ Finset.range n, Complex.negOneRoot m (k + 1) =
      ∑ l ∈ Finset.Icc 1 n, Complex.negOneRoot m l := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
  simpa only [halfOmegaRoot_eq_negOneRoot, hind m, pow_one] using hsum

/-- Root-of-`-1` factorization for `1 ≤ m`:
`∏ k ∈ Finset.range m, (a - c * halfOmegaRoot m k) = a^m + c^m`. -/
theorem prod_sub_halfOmegaRoot_mul {m : ℕ} (hm : 1 ≤ m) (a c : ℂ) :
    ∏ k ∈ Finset.range m, (a - c * halfOmegaRoot m k) = a ^ m + c ^ m := by
  have hm_ne : m ≠ 0 := by omega
  by_cases hc : c = 0
  · subst hc; simp [zero_pow hm_ne]
  · let α : ℂ := Complex.exp (Real.pi * Complex.I / (m : ℂ))
    have hα : α ^ m = -1 := by
      rw [← Complex.exp_nat_mul, show (m : ℂ) * (Real.pi * Complex.I / (m : ℂ)) =
        Real.pi * Complex.I by field_simp [Nat.cast_ne_zero.mpr hm_ne], Complex.exp_pi_mul_I]
    have heval := congr_arg (Polynomial.eval (a / c))
      (X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp m hm_ne) hm hα)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod] at heval
    rw [← show c ^ m * ((a / c) ^ m - (-1)) = a ^ m + c ^ m by
        rw [div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero m hc)]; ring,
      heval, show c ^ m = ∏ _ ∈ Finset.range m, c by rw [Finset.prod_const, Finset.card_range],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ k * α = halfOmegaRoot m k by
        rw [halfOmegaRoot_def]; simp only [α, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; field_simp [Nat.cast_ne_zero.mpr hm_ne],
      mul_sub, mul_div_cancel₀ _ hc]

/-- First-order (`m = 1`) power-product ratio limit:
`∏_{j=1}^J ((1 + f₁ / j) / (1 + f₁ / (j - t))) → Γ(1 - t + f₁) / (Γ(1 - t) Γ(1 + f₁))`. -/
theorem tendsto_prod_ppe_ratio_one {f₁ t : ℂ}
    (ht : ∀ j : ℕ, (j + 1 : ℂ) - t ≠ 0) (hf : ∀ j : ℕ, (j + 1 : ℂ) + f₁ ≠ 0)
    (htf : ∀ j : ℕ, (j + 1 : ℂ) - t + f₁ ≠ 0) :
    Tendsto
      (fun J : ℕ ↦ ∏ j ∈ Finset.range J, (1 + f₁ / (j + 1 : ℂ)) / (1 + f₁ / ((j + 1 : ℂ) - t)))
      atTop
      (𝓝 (Complex.Gamma (1 - t + f₁) / (Complex.Gamma (1 - t) * Complex.Gamma (1 + f₁)))) := by
  have h1_np : ∀ k : ℕ, (1 : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk; simp only [one_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hf_np : ∀ k : ℕ, (1 : ℂ) - (-f₁) ≠ -(k : ℂ) := fun k hk ↦ hf k (by linear_combination hk)
  have ht_np : ∀ k : ℕ, (1 - t) ≠ -(k : ℂ) := fun k hk ↦ ht k (by linear_combination hk)
  have htf_np : ∀ k : ℕ, (1 - t) - (-f₁) ≠ -(k : ℂ) := fun k hk ↦ htf k (by linear_combination hk)
  have hlim_ratio : Tendsto (fun J : ℕ ↦
      (Complex.Gamma ((J : ℂ) + (1 + f₁)) / Complex.Gamma ((J : ℂ) + 1) /
          ((J : ℂ) ^ ((1 + f₁) - 1))) /
        (Complex.Gamma ((J : ℂ) + (1 - t + f₁)) / Complex.Gamma ((J : ℂ) + (1 - t)) /
          ((J : ℂ) ^ ((1 - t + f₁) - (1 - t))))) atTop (𝓝 1) := by
    have hd := (tendsto_gamma_ratio_div_cpow (1 + f₁) 1).div
      (tendsto_gamma_ratio_div_cpow (1 - t + f₁) (1 - t)) one_ne_zero
    rw [div_one] at hd; exact hd.congr fun _ ↦ rfl
  have hlim := hlim_ratio.mul_const
    (Complex.Gamma (1 - t + f₁) / (Complex.Gamma (1 - t) * Complex.Gamma (1 + f₁)))
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with J hJ
  have hcpow_ne : (J : ℂ) ^ f₁ ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
    exact Complex.exp_ne_zero _
  rw [show (∏ j ∈ Finset.range J, (1 + f₁ / (j + 1 : ℂ)) / (1 + f₁ / ((j + 1 : ℂ) - t))) =
      (∏ j ∈ Finset.range J, (1 - (-f₁) / ((j : ℂ) + 1))) /
        (∏ j ∈ Finset.range J, (1 - (-f₁) / ((j : ℂ) + (1 - t)))) by
      rw [Finset.prod_div_distrib]; congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ by ring_nf,
    PaperLib.Complex.prod_one_sub_div_eq_gamma_ratio_of_ne_neg_nat J h1_np hf_np,
    PaperLib.Complex.prod_one_sub_div_eq_gamma_ratio_of_ne_neg_nat J ht_np htf_np,
    Complex.Gamma_one, one_mul, show (1 : ℂ) - (-f₁) = 1 + f₁ by ring,
    show (J : ℂ) + 1 - (-f₁) = (J : ℂ) + (1 + f₁) by ring,
    show (1 - t) - (-f₁) = 1 - t + f₁ by ring,
    show (J : ℂ) + (1 - t) - (-f₁) = (J : ℂ) + (1 - t + f₁) by ring,
    show (1 + f₁) - 1 = f₁ by ring, show (1 - t + f₁) - (1 - t) = f₁ by ring]
  have hG1t : Complex.Gamma (1 - t) ≠ 0 := Complex.Gamma_ne_zero ht_np
  have hG1f : Complex.Gamma (1 + f₁) ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hf_np k (by linear_combination hk)
  have hG1tf : Complex.Gamma (1 - t + f₁) ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ htf_np k (by linear_combination hk)
  have hG_den : Complex.Gamma ((J : ℂ) + (1 - t)) ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ ht (J + k) (by push_cast; linear_combination hk)
  have hG_nd : Complex.Gamma ((J : ℂ) + (1 - t + f₁)) ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ htf (J + k) (by push_cast; linear_combination hk)
  have hG_J1 : Complex.Gamma ((J : ℂ) + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [add_re, natCast_re, one_re]; positivity)
  field_simp [hcpow_ne, hG1t, hG1f, hG1tf, hG_den, hG_nd, hG_J1]

/-- Single-order (`r ≥ 2`) infinite product evaluation:
`∏_{j=0}^{J-1} (1 + c^r / (j + z)^r) → ∏_{k=0}^{r-1} Γ(z) / Γ(z - c ω_r^{k+1/2})` as `J → ∞`. -/
theorem tendsto_prod_one_add_div_pow {r : ℕ} (hr : 2 ≤ r) {c z : ℂ}
    (hz : ∀ j : ℕ, (j : ℂ) + z ≠ 0)
    (hzc : ∀ j : ℕ, ∀ k : Fin r, (j : ℂ) + z - c * halfOmegaRoot r k.1 ≠ 0) :
    Tendsto (fun J : ℕ ↦ ∏ j ∈ Finset.range J, (1 + c ^ r / ((j : ℂ) + z) ^ r)) atTop
      (𝓝 (∏ k ∈ Finset.range r,
        (Complex.Gamma z / Complex.Gamma (z - c * halfOmegaRoot r k)))) := by
  have hr1 : 1 ≤ r := by omega
  let w : ℕ → ℂ := fun k ↦ c * halfOmegaRoot r k
  have hsum : ∑ k ∈ Finset.range r, w k = 0 := by
    dsimp [w]; rw [← Finset.mul_sum, sum_halfOmegaRoot_eq_zero hr, mul_zero]
  refine (tendsto_prod_finset_one_sub_div w z hsum hz hzc).congr fun J ↦ ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hjz : (j : ℂ) + z ≠ 0 := hz j
  have hfac : ((j : ℂ) + z) ^ r + c ^ r = ∏ k ∈ Finset.range r, (((j : ℂ) + z) - w k) :=
    (prod_sub_halfOmegaRoot_mul hr1 ((j : ℂ) + z) c).symm
  have hden : ((j : ℂ) + z) ^ r = ∏ _k ∈ Finset.range r, ((j : ℂ) + z) := by
    rw [Finset.prod_const, Finset.card_range]
  have hstep : ∏ k ∈ Finset.range r, (1 - w k / ((j : ℂ) + z)) =
      ∏ k ∈ Finset.range r, (((j : ℂ) + z) - w k) / ((j : ℂ) + z) :=
    Finset.prod_congr rfl fun k _ ↦ by field_simp [hjz]
  rw [hstep, Finset.prod_div_distrib, ← hfac, ← hden]
  field_simp [pow_ne_zero r hjz]

/-- Single-order (`r ≥ 2`) power-product ratio limit:
`∏_{j=1}^J ((1 + c^r / j^r) / (1 + c^r / (j - t)^r))` tends to
`∏_{k=0}^{r-1} Γ(1 - t - c ω_r^{k+1/2}) / (Γ(1 - t) Γ(1 - c ω_r^{k+1/2}))`. -/
theorem tendsto_prod_ppe_ratio_of_two_le {r : ℕ} (hr : 2 ≤ r) {c t : ℂ}
    (ht : ∀ j : ℕ, (j + 1 : ℂ) - t ≠ 0)
    (hc : ∀ j : ℕ, ∀ k : Fin r, (j + 1 : ℂ) - c * halfOmegaRoot r k.1 ≠ 0)
    (htc : ∀ j : ℕ, ∀ k : Fin r, (j + 1 : ℂ) - t - c * halfOmegaRoot r k.1 ≠ 0) :
    Tendsto (fun J : ℕ ↦ ∏ j ∈ Finset.range J,
        (1 + c ^ r / (j + 1 : ℂ) ^ r) / (1 + c ^ r / ((j + 1 : ℂ) - t) ^ r)) atTop
      (𝓝 (∏ k ∈ Finset.range r, Complex.Gamma (1 - t - c * halfOmegaRoot r k) /
          (Complex.Gamma (1 - t) * Complex.Gamma (1 - c * halfOmegaRoot r k)))) := by
  have h1_nz : ∀ j : ℕ, (j : ℂ) + 1 ≠ 0 := fun j ↦ by exact_mod_cast Nat.succ_ne_zero j
  have hnum := tendsto_prod_one_add_div_pow hr (c := c) (z := 1) h1_nz
    (fun j k ↦ by simpa [add_comm] using hc j k)
  have hden := tendsto_prod_one_add_div_pow hr (c := c) (z := 1 - t)
    (fun j ↦ by simpa only [show (j : ℂ) + (1 - t) = (j + 1 : ℂ) - t by ring] using ht j)
    (fun j k ↦ by
      simpa only [show (j : ℂ) + (1 - t) - c * halfOmegaRoot r k.1 =
        (j + 1 : ℂ) - t - c * halfOmegaRoot r k.1 by ring] using htc j k)
  have hden_ne : ∏ k ∈ Finset.range r,
      (Complex.Gamma (1 - t) / Complex.Gamma (1 - t - c * halfOmegaRoot r k)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    refine fun k hk ↦ div_ne_zero
      (Complex.Gamma_ne_zero fun j hj ↦ ht j (by linear_combination hj))
      (Complex.Gamma_ne_zero fun j hj ↦
        htc j ⟨k, Finset.mem_range.mp hk⟩ (by linear_combination hj))
  have hratio := hnum.div hden hden_ne
  change Tendsto (fun J : ℕ ↦
      (∏ j ∈ Finset.range J, (1 + c ^ r / ((j : ℂ) + 1) ^ r)) /
        (∏ j ∈ Finset.range J, (1 + c ^ r / ((j : ℂ) + (1 - t)) ^ r))) atTop
    (𝓝 ((∏ k ∈ Finset.range r, (Complex.Gamma 1 / Complex.Gamma (1 - c * halfOmegaRoot r k))) /
      (∏ k ∈ Finset.range r,
        (Complex.Gamma (1 - t) / Complex.Gamma (1 - t - c * halfOmegaRoot r k))))) at hratio
  have hrew_fun :
      (fun J : ℕ ↦ (∏ j ∈ Finset.range J, (1 + c ^ r / ((j : ℂ) + 1) ^ r)) /
          (∏ j ∈ Finset.range J, (1 + c ^ r / ((j : ℂ) + (1 - t)) ^ r))) =
      fun J : ℕ ↦ ∏ j ∈ Finset.range J,
        (1 + c ^ r / (j + 1 : ℂ) ^ r) / (1 + c ^ r / ((j + 1 : ℂ) - t) ^ r) := by
    ext J; rw [Finset.prod_div_distrib]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ by ring_nf
  have hrew_lim :
      (∏ k ∈ Finset.range r, (Complex.Gamma 1 / Complex.Gamma (1 - c * halfOmegaRoot r k))) /
          (∏ k ∈ Finset.range r,
            (Complex.Gamma (1 - t) / Complex.Gamma (1 - t - c * halfOmegaRoot r k))) =
        ∏ k ∈ Finset.range r, Complex.Gamma (1 - t - c * halfOmegaRoot r k) /
          (Complex.Gamma (1 - t) * Complex.Gamma (1 - c * halfOmegaRoot r k)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Complex.Gamma_one, div_div_div_eq, one_mul,
      mul_comm (Complex.Gamma (1 - c * halfOmegaRoot r k))]
  rw [hrew_fun, hrew_lim] at hratio
  exact hratio

/-- Truncated power-product Gamma ratio identity: for `1 ≤ m`, coefficients `f, c : ℕ → ℂ` with
`(c r)^r = f r` for `2 ≤ r ≤ m`, and `t : ℂ` avoiding all Gamma poles, the truncated power
product ratio converges to the `m`-order product of Gamma quotients. -/
theorem tendsto_prod_ppe_ratio_eq_prod_Gamma {m : ℕ} (hm : 1 ≤ m) (f c : ℕ → ℂ) {t : ℂ}
    (hcf : ∀ r ∈ Finset.Icc 2 m, c r ^ r = f r) (ht : ∀ j : ℕ, (j + 1 : ℂ) - t ≠ 0)
    (hf1 : ∀ j : ℕ, (j + 1 : ℂ) + f 1 ≠ 0) (htf1 : ∀ j : ℕ, (j + 1 : ℂ) - t + f 1 ≠ 0)
    (hc : ∀ r ∈ Finset.Icc 2 m, ∀ j : ℕ, ∀ k : Fin r,
      (j + 1 : ℂ) - c r * halfOmegaRoot r k.1 ≠ 0)
    (htc : ∀ r ∈ Finset.Icc 2 m, ∀ j : ℕ, ∀ k : Fin r,
      (j + 1 : ℂ) - t - c r * halfOmegaRoot r k.1 ≠ 0) :
    Tendsto (fun J : ℕ ↦ ∏ j ∈ Finset.range J, ∏ r ∈ Finset.Icc 1 m,
        ((1 + f r / (j + 1 : ℂ) ^ r) / (1 + f r / ((j + 1 : ℂ) - t) ^ r))) atTop
      (𝓝 ((Complex.Gamma (1 - t + f 1) / (Complex.Gamma (1 - t) * Complex.Gamma (1 + f 1))) *
        ∏ r ∈ Finset.Icc 2 m, ∏ k ∈ Finset.range r,
          Complex.Gamma (1 - t - c r * halfOmegaRoot r k) /
            (Complex.Gamma (1 - t) * Complex.Gamma (1 - c r * halfOmegaRoot r k)))) := by
  have hlim1 := tendsto_prod_ppe_ratio_one ht hf1 htf1
  have hlim2 : Tendsto (fun J : ℕ ↦ ∏ r ∈ Finset.Icc 2 m, ∏ j ∈ Finset.range J,
      ((1 + f r / (j + 1 : ℂ) ^ r) / (1 + f r / ((j + 1 : ℂ) - t) ^ r))) atTop
      (𝓝 (∏ r ∈ Finset.Icc 2 m, ∏ k ∈ Finset.range r,
        Complex.Gamma (1 - t - c r * halfOmegaRoot r k) /
          (Complex.Gamma (1 - t) * Complex.Gamma (1 - c r * halfOmegaRoot r k)))) := by
    refine tendsto_finsetProd (Finset.Icc 2 m) fun r hr ↦ ?_
    simpa only [hcf r hr] using
      tendsto_prod_ppe_ratio_of_two_le (Finset.mem_Icc.mp hr).1 ht (hc r hr) (htc r hr)
  refine (hlim1.mul hlim2).congr fun J ↦ ?_
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  conv_rhs => rw [Finset.prod_comm, hsplit, Finset.prod_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 m)]
  simp only [pow_one]

/-- First-order (`m = 1`) Gamma-ratio product specialization with `f₁ = α / (1 - α)`:
`∏_{j=1}^J ((1 + f₁ / j) / (1 + f₁ / (j - t))) → Γ((1 - α)⁻¹ - t) / (Γ(1 - t) Γ((1 - α)⁻¹))`. -/
theorem tendsto_prod_ppe_ratio_alpha_one {α : ℝ} (hα1 : α < 1) {t : ℂ}
    (ht : ∀ j : ℕ, (j + 1 : ℂ) - t ≠ 0)
    (hta : ∀ j : ℕ, (j : ℂ) + (((1 - α)⁻¹ : ℝ) : ℂ) - t ≠ 0) :
    let f₁ : ℂ := (α : ℂ) / (1 - (α : ℂ))
    Tendsto
      (fun J : ℕ ↦ ∏ j ∈ Finset.range J, (1 + f₁ / (j + 1 : ℂ)) / (1 + f₁ / ((j + 1 : ℂ) - t)))
      atTop (𝓝 (Complex.Gamma (((1 - α)⁻¹ : ℝ) - t) /
        (Complex.Gamma (1 - t) * Complex.Gamma (((1 - α)⁻¹ : ℝ))))) := by
  intro f₁
  have h1αc : (1 - (α : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hα1.ne'
  have hf1_eq : (1 : ℂ) + f₁ = (((1 - α)⁻¹ : ℝ) : ℂ) := by
    dsimp [f₁]; push_cast; field_simp [h1αc]; ring
  have hf : ∀ j : ℕ, (j + 1 : ℂ) + f₁ ≠ 0 := fun j h0 ↦ by
    have heq : (j + 1 : ℂ) + f₁ = ((j : ℝ) + (1 - α)⁻¹ : ℝ) := by
      rw [show (j + 1 : ℂ) + f₁ = (j : ℂ) + (1 + f₁) by ring, hf1_eq]; push_cast; rfl
    rw [heq, Complex.ofReal_eq_zero] at h0
    have hpos : 0 < (j : ℝ) + (1 - α)⁻¹ := by
      have := inv_pos.mpr (sub_pos.mpr hα1); linarith [Nat.cast_nonneg (α := ℝ) j]
    exact hpos.ne' h0
  have htf : ∀ j : ℕ, (j + 1 : ℂ) - t + f₁ ≠ 0 := fun j ↦ by
    rw [show (j + 1 : ℂ) - t + f₁ = (j : ℂ) + (1 + f₁) - t by ring, hf1_eq]; exact hta j
  have hlim := tendsto_prod_ppe_ratio_one ht hf htf
  rwa [show 1 - t + f₁ = (1 + f₁) - t by ring, hf1_eq] at hlim

/-- Second-order (`m = 2`) Gamma-ratio product specialization with `f₁ = α / (1 - α)` and
`f₂ = -α / ((1 - α)^2 γ)` (with `a = (1 - α)⁻¹`, `b = √α / ((1 - α) √γ)`): the product converges to
`Γ(a - t) Γ(1 + b - t) Γ(1 - b - t) / (Γ(1 - t)^3 Γ(a) Γ(1 + b) Γ(1 - b))`. -/
theorem tendsto_prod_ppe_ratio_alpha_two {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {t : ℂ}
    (hb : ∀ j : ℕ, (j + 1 : ℂ) - ((Real.sqrt α / ((1 - α) * Real.sqrt γ) : ℝ) : ℂ) ≠ 0)
    (ht : ∀ j : ℕ, (j + 1 : ℂ) - t ≠ 0)
    (hta : ∀ j : ℕ, (j : ℂ) + (((1 - α)⁻¹ : ℝ) : ℂ) - t ≠ 0)
    (htbp : ∀ j : ℕ,
      (j + 1 : ℂ) + ((Real.sqrt α / ((1 - α) * Real.sqrt γ) : ℝ) : ℂ) - t ≠ 0)
    (htbm : ∀ j : ℕ,
      (j + 1 : ℂ) - ((Real.sqrt α / ((1 - α) * Real.sqrt γ) : ℝ) : ℂ) - t ≠ 0) :
    let a : ℝ := (1 - α)⁻¹
    let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
    let f₁ : ℂ := (α : ℂ) / (1 - (α : ℂ))
    let f₂ : ℂ := -(α : ℂ) / ((1 - (α : ℂ)) ^ 2 * (γ : ℂ))
    Tendsto (fun J : ℕ ↦ ∏ j ∈ Finset.range J,
        (((1 + f₁ / (j + 1 : ℂ)) / (1 + f₁ / ((j + 1 : ℂ) - t))) *
          ((1 + f₂ / (j + 1 : ℂ) ^ 2) / (1 + f₂ / ((j + 1 : ℂ) - t) ^ 2)))) atTop
      (𝓝 (Complex.Gamma ((a : ℂ) - t) * Complex.Gamma (1 + (b : ℂ) - t) *
        Complex.Gamma (1 - (b : ℂ) - t) / (Complex.Gamma (1 - t) ^ 3 * Complex.Gamma (a : ℂ) *
            Complex.Gamma (1 + (b : ℂ)) * Complex.Gamma (1 - (b : ℂ))))) := by
  intro a b f₁ f₂
  let f : ℕ → ℂ := fun r ↦ if r = 1 then f₁ else if r = 2 then f₂ else 0
  let c : ℕ → ℂ := fun r ↦ if r = 2 then Complex.I * (b : ℂ) else 0
  have h1αc : (1 - (α : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hα1.ne'
  have hf1_eq : (1 : ℂ) + f₁ = (a : ℂ) := by dsimp [a, f₁]; push_cast; field_simp [h1αc]; ring
  have hI0 : Complex.I * (b : ℂ) * halfOmegaRoot 2 0 = -(b : ℂ) := by
    rw [halfOmegaRoot_def, show 2 * (Real.pi : ℂ) * Complex.I * ((0 : ℕ) + 1 / 2) / (2 : ℕ) =
      Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
    linear_combination (b : ℂ) * Complex.I_sq
  have hI1 : Complex.I * (b : ℂ) * halfOmegaRoot 2 1 = (b : ℂ) := by
    rw [halfOmegaRoot_def, show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) + 1 / 2) / (2 : ℕ) =
      Real.pi * Complex.I + Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I, neg_one_mul]
    linear_combination -(b : ℂ) * Complex.I_sq
  have hcf : ∀ r ∈ Finset.Icc 2 2, c r ^ r = f r := fun r hr ↦ by
    have hr2 : r = 2 := by rw [Finset.mem_Icc] at hr; omega
    subst hr2; dsimp [c, f, b, f₂]
    rw [mul_pow, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow, div_pow, mul_pow,
      Real.sq_sqrt hα0, Real.sq_sqrt hγ.le]; push_cast; ring
  have hf1_np : ∀ j : ℕ, (j + 1 : ℂ) + f 1 ≠ 0 := fun j h0 ↦ by
    have heq : (j + 1 : ℂ) + f 1 = ((j : ℝ) + a : ℝ) := by
      simp only [f, ↓reduceIte]; rw [show (j + 1 : ℂ) + f₁ = (j : ℂ) + (1 + f₁) by ring, hf1_eq]
      push_cast; rfl
    rw [heq, Complex.ofReal_eq_zero] at h0
    have := inv_pos.mpr (sub_pos.mpr hα1); linarith [Nat.cast_nonneg (α := ℝ) j]
  have htf1_np : ∀ j : ℕ, (j + 1 : ℂ) - t + f 1 ≠ 0 := fun j ↦ by
    simp only [f, ↓reduceIte]
    rw [show (j + 1 : ℂ) - t + f₁ = (j : ℂ) + (1 + f₁) - t by ring, hf1_eq]; exact hta j
  have hc_np : ∀ r ∈ Finset.Icc 2 2, ∀ j : ℕ, ∀ k : Fin r,
      (j + 1 : ℂ) - c r * halfOmegaRoot r k.1 ≠ 0 := fun r hr j k ↦ by
    have hr2 : r = 2 := by rw [Finset.mem_Icc] at hr; omega
    subst hr2; fin_cases k
    · simp only [c, ↓reduceIte, hI0, sub_neg_eq_add]
      have hb_nn : 0 ≤ b := div_nonneg (Real.sqrt_nonneg α)
        (mul_nonneg (sub_pos.mpr hα1).le (Real.sqrt_nonneg γ))
      rw [show (j + 1 : ℂ) + (b : ℂ) = (((j : ℝ) + 1 + b : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    · simp only [c, ↓reduceIte, hI1]; exact hb j
  have htc_np : ∀ r ∈ Finset.Icc 2 2, ∀ j : ℕ, ∀ k : Fin r,
      (j + 1 : ℂ) - t - c r * halfOmegaRoot r k.1 ≠ 0 := fun r hr j k ↦ by
    have hr2 : r = 2 := by rw [Finset.mem_Icc] at hr; omega
    subst hr2; fin_cases k
    · simp only [c, ↓reduceIte, hI0, sub_neg_eq_add]
      rw [show (j + 1 : ℂ) - t + (b : ℂ) = (j + 1 : ℂ) + (b : ℂ) - t by ring]; exact htbp j
    · simp only [c, ↓reduceIte, hI1]; simpa only [sub_right_comm] using htbm j
  have hmain := tendsto_prod_ppe_ratio_eq_prod_Gamma (m := 2) (by omega) f c hcf ht hf1_np htf1_np
    hc_np htc_np
  rw [show (fun J : ℕ ↦ ∏ j ∈ Finset.range J, ∏ r ∈ Finset.Icc 1 2,
        ((1 + f r / (j + 1 : ℂ) ^ r) / (1 + f r / ((j + 1 : ℂ) - t) ^ r))) =
      fun J : ℕ ↦ ∏ j ∈ Finset.range J,
        (((1 + f₁ / (j + 1 : ℂ)) / (1 + f₁ / ((j + 1 : ℂ) - t))) *
          ((1 + f₂ / (j + 1 : ℂ) ^ 2) / (1 + f₂ / ((j + 1 : ℂ) - t) ^ 2))) by
      ext J; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by decide)]; simp [f],
    show (Complex.Gamma (1 - t + f 1) / (Complex.Gamma (1 - t) * Complex.Gamma (1 + f 1))) *
        ∏ r ∈ Finset.Icc 2 2, ∏ k ∈ Finset.range r,
          Complex.Gamma (1 - t - c r * halfOmegaRoot r k) /
            (Complex.Gamma (1 - t) * Complex.Gamma (1 - c r * halfOmegaRoot r k)) =
      Complex.Gamma ((a : ℂ) - t) * Complex.Gamma (1 + (b : ℂ) - t) *
        Complex.Gamma (1 - (b : ℂ) - t) / (Complex.Gamma (1 - t) ^ 3 * Complex.Gamma (a : ℂ) *
          Complex.Gamma (1 + (b : ℂ)) * Complex.Gamma (1 - (b : ℂ))) by
      rw [show Finset.Icc 2 2 = {2} by decide, Finset.prod_singleton, Finset.prod_range_succ,
        Finset.prod_range_one]
      simp only [f, c, ↓reduceIte, hI0, hI1, sub_neg_eq_add]
      rw [show 1 - t + f₁ = (a : ℂ) - t by rw [← hf1_eq]; ring, hf1_eq,
        show 1 - t + (b : ℂ) = 1 + (b : ℂ) - t by ring,
        show 1 - t - (b : ℂ) = 1 - (b : ℂ) - t by ring]; ring] at hmain
  exact hmain

end Corollary51

/-! ### 3. First-Order Mellin--Barnes Density (`1stApproxDensity`, Eq. (5.4)) and Normalization -/

section Proposition51FirstOrder

/-- First-order approximate density `approxDensity1 α γ x`:
`γ (1 - α)^(-γ (1 - α)⁻¹) / Γ((1 - α)⁻¹) * x^(-1 - γ / (1 - α)) * exp(-(1 - α)^(-γ) x^(-γ))`. -/
noncomputable def approxDensity1 (α γ x : ℝ) : ℝ :=
  γ * (1 - α) ^ (-γ * (1 - α)⁻¹) / Real.Gamma (1 - α)⁻¹ * x ^ (-1 - γ / (1 - α)) *
    Real.exp (-(1 - α) ^ (-γ) * x ^ (-γ))

/-- Definitional expansion of `approxDensity1`. -/
theorem approxDensity1_def (α γ x : ℝ) :
    approxDensity1 α γ x =
      γ * (1 - α) ^ (-γ * (1 - α)⁻¹) / Real.Gamma (1 - α)⁻¹ * x ^ (-1 - γ / (1 - α)) *
        Real.exp (-(1 - α) ^ (-γ) * x ^ (-γ)) := rfl

/-- First-order Mellin--Barnes contour integral along `Re t = c` (`mbIntegral1 α γ c x`):
`((γ : ℂ) / (2πi x)) * (i ∫_ℝ ((1 - α) x)^(-γ (c + i y)) *`
`Γ((1 - α)⁻¹ - (c + i y)) / Γ((1 - α)⁻¹) dy)`. -/
noncomputable def mbIntegral1 (α γ c x : ℝ) : ℂ :=
  ((γ : ℂ) / (2 * Real.pi * Complex.I * (x : ℂ))) *
    (Complex.I * ∫ y : ℝ,
      (((1 - α) * x : ℝ) : ℂ) ^ (-(γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) *
        (Complex.Gamma (((1 - α)⁻¹ : ℝ) - ((c : ℂ) + (y : ℂ) * Complex.I)) /
          Complex.Gamma (((1 - α)⁻¹ : ℝ))))

/-- Definitional expansion of `mbIntegral1`. -/
theorem mbIntegral1_def (α γ c x : ℝ) :
    mbIntegral1 α γ c x =
      ((γ : ℂ) / (2 * Real.pi * Complex.I * (x : ℂ))) *
        (Complex.I * ∫ y : ℝ,
          (((1 - α) * x : ℝ) : ℂ) ^ (-(γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) *
            (Complex.Gamma (((1 - α)⁻¹ : ℝ) - ((c : ℂ) + (y : ℂ) * Complex.I)) /
              Complex.Gamma (((1 - α)⁻¹ : ℝ)))) := rfl

/-- Exact evaluation of the first-order Mellin--Barnes integral via `Complex.mellinInv_Gamma`
(`α < 1`, `0 < x`, and `c < (1 - α)⁻¹`): `mbIntegral1 α γ c x = approxDensity1 α γ x`. -/
theorem mbIntegral1_eq_approxDensity1 {α γ c x : ℝ} (hα1 : α < 1)
    (hx : 0 < x) (hc : c < (1 - α)⁻¹) :
    mbIntegral1 α γ c x = (approxDensity1 α γ x : ℂ) := by
  let a : ℝ := (1 - α)⁻¹; let σ : ℝ := a - c; let p : ℝ := (1 - α) * x; let Y : ℝ := p ^ (-γ)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have ha_pos : 0 < a := inv_pos.mpr h1α_pos
  have hp_pos : 0 < p := mul_pos h1α_pos hx
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hp_pos (-γ)
  have hneg :
      (∫ y : ℝ, (Y : ℂ) ^ (-((σ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)) *
          Complex.Gamma ((σ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)) = 2 * Real.pi * Real.exp (-Y) := by
    rw [← Complex.integral_cpow_neg_mul_Gamma (σ := σ) (sub_pos.mpr hc) hY_pos,
      ← integral_neg_eq_self]
    simp only [neg_neg]
  have hint_rew :
      (∫ y : ℝ, (p : ℂ) ^ (-(γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.Gamma ((a : ℂ) - ((c : ℂ) + (y : ℂ) * Complex.I)) / Complex.Gamma (a : ℂ))) =
      ((p : ℂ) ^ (-(γ : ℂ) * (a : ℂ)) / Complex.Gamma (a : ℂ)) *
        ∫ y : ℝ, (Y : ℂ) ^ (-((σ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)) *
          Complex.Gamma ((σ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    have hY_ne : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
    have harg : ((σ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) =
        (a : ℂ) - ((c : ℂ) + (y : ℂ) * Complex.I) := by dsimp [σ]; push_cast; ring
    have hpow : (p : ℂ) ^ (-(γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) =
        (p : ℂ) ^ (-(γ : ℂ) * (a : ℂ)) *
          (Y : ℂ) ^ (-((σ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)) := by
      rw [harg, Complex.cpow_def_of_ne_zero hp_ne, Complex.cpow_def_of_ne_zero hp_ne,
        Complex.cpow_def_of_ne_zero hY_ne, ← Complex.exp_add]
      congr 1
      rw [← Complex.ofReal_log hp_pos.le, ← Complex.ofReal_log hY_pos.le,
        show Real.log Y = -γ * Real.log p from Real.log_rpow hp_pos (-γ)]
      push_cast; ring
    rw [← harg, hpow]; ring
  rw [mbIntegral1_def]
  change ((γ : ℂ) / (2 * Real.pi * Complex.I * (x : ℂ))) *
      (Complex.I * ∫ y : ℝ, (p : ℂ) ^ (-(γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.Gamma ((a : ℂ) - ((c : ℂ) + (y : ℂ) * Complex.I)) / Complex.Gamma (a : ℂ))) = _
  rw [hint_rew, hneg, Complex.Gamma_ofReal]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
  rw [show ((γ : ℂ) / (2 * Real.pi * Complex.I * (x : ℂ))) * (Complex.I *
      (((p : ℂ) ^ (-(γ : ℂ) * (a : ℂ)) / (Real.Gamma a : ℂ)) * (2 * Real.pi * Real.exp (-Y)))) =
      ((γ : ℂ) / (x : ℂ)) * ((p : ℂ) ^ (-(γ : ℂ) * (a : ℂ)) / (Real.Gamma a : ℂ)) *
        (Real.exp (-Y) : ℂ) by
    field_simp [Complex.I_ne_zero, hpi_ne, Complex.ofReal_ne_zero.mpr hx.ne',
      Complex.ofReal_ne_zero.mpr hGa_ne],
    show -(γ : ℂ) * (a : ℂ) = ((-γ * a : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hp_pos.le, approxDensity1_def, ← Complex.ofReal_div,
    ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [show p ^ (-γ * a) = (1 - α) ^ (-γ * a) * x ^ (-γ * a) from Real.mul_rpow h1α_pos.le hx.le,
    show Y = (1 - α) ^ (-γ) * x ^ (-γ) from Real.mul_rpow h1α_pos.le hx.le,
    show -((1 - α) ^ (-γ) * x ^ (-γ)) = -(1 - α) ^ (-γ) * x ^ (-γ) by rw [neg_mul],
    show (γ / x) * ((1 - α) ^ (-γ * a) * x ^ (-γ * a) / Real.Gamma a) =
      γ * (1 - α) ^ (-γ * a) / Real.Gamma a * (x⁻¹ * x ^ (-γ * a)) by ring,
    show x⁻¹ * x ^ (-γ * a) = x ^ (-1 - γ / (1 - α)) by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1; dsimp [a]; ring]

/-- Residue series identity for the first-order density (`α < 1`, `0 < x`, lines 1546--1548):
`∑_{l=0}^∞ (γ x⁻¹ / Γ((1 - α)⁻¹)) * ((-1)^l / l! * ((1 - α) x)^(-γ (l + (1 - α)⁻¹)))`
converges to `approxDensity1 α γ x`. -/
theorem hasSum_approxDensity1_residues {α γ x : ℝ} (hα1 : α < 1) (hx : 0 < x) :
    HasSum (fun l : ℕ ↦ (γ * x⁻¹ / Real.Gamma (1 - α)⁻¹) *
        ((-1 : ℝ) ^ l / (l.factorial : ℝ) * ((1 - α) * x) ^ (-γ * ((l : ℝ) + (1 - α)⁻¹))))
      (approxDensity1 α γ x) := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hp_pos : 0 < (1 - α) * x := mul_pos h1α_pos hx
  let a : ℝ := (1 - α)⁻¹; let z : ℝ := -((1 - α) * x) ^ (-γ)
  have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) z
  rw [← Real.exp_eq_exp_ℝ] at hexp
  have hmul := hexp.mul_left ((γ * x⁻¹ / Real.Gamma a) * ((1 - α) * x) ^ (-γ * a))
  have hsum_eq : (γ * x⁻¹ / Real.Gamma a) * ((1 - α) * x) ^ (-γ * a) * Real.exp z =
      approxDensity1 α γ x := by
    rw [approxDensity1_def, Real.mul_rpow h1α_pos.le hx.le,
      show z = -(1 - α) ^ (-γ) * x ^ (-γ) by
        dsimp [z]; rw [Real.mul_rpow h1α_pos.le hx.le]; ring]
    have hx_comb : x⁻¹ * x ^ (-γ * a) = x ^ (-1 - γ / (1 - α)) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1; dsimp [a]; ring
    rw [show (γ * x⁻¹ / Real.Gamma a) * ((1 - α) ^ (-γ * a) * x ^ (-γ * a)) =
        γ * (1 - α) ^ (-γ * a) / Real.Gamma a * (x⁻¹ * x ^ (-γ * a)) by ring, hx_comb]
  rw [hsum_eq] at hmul
  refine hmul.congr_fun fun l ↦ ?_
  have hpow : ((1 - α) * x) ^ (-γ * ((l : ℝ) + a)) =
      (((1 - α) * x) ^ (-γ)) ^ l * ((1 - α) * x) ^ (-γ * a) := by
    rw [show -γ * ((l : ℝ) + a) = -γ * (l : ℝ) + (-γ * a) by ring,
      Real.rpow_add hp_pos, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  have hneg_l : ((-1 : ℝ) ^ l * (((1 - α) * x) ^ (-γ)) ^ l) = z ^ l := by
    dsimp [z]; rw [← mul_pow]; congr 1; ring
  rw [hpow, show (γ * x⁻¹ / Real.Gamma (1 - α)⁻¹) *
        ((-1 : ℝ) ^ l / (l.factorial : ℝ) *
          ((((1 - α) * x) ^ (-γ)) ^ l * ((1 - α) * x) ^ (-γ * a))) =
      (γ * x⁻¹ / Real.Gamma a) * ((1 - α) * x) ^ (-γ * a) *
        (((-1 : ℝ) ^ l * (((1 - α) * x) ^ (-γ)) ^ l) / (l.factorial : ℝ)) by ring, hneg_l]

/-- Probability-density normalization of `approxDensity1` on `(0, ∞)` (line 1582): for
`α < 1` and `0 < γ`, `∫ x in Set.Ioi (0 : ℝ), approxDensity1 α γ x = 1`. -/
theorem integral_Ioi_approxDensity1_eq_one {α γ : ℝ} (hα1 : α < 1) (hγ : 0 < γ) :
    ∫ x in Set.Ioi (0 : ℝ), approxDensity1 α γ x = 1 := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  let a : ℝ := (1 - α)⁻¹; let b : ℝ := (1 - α) ^ (-γ)
  have ha_pos : 0 < a := inv_pos.mpr h1α_pos
  have hsub := integral_comp_rpow_Ioi (g := approxDensity1 α γ) (p := (-1 : ℝ)) (by norm_num)
  have hcongr : (∫ x in Set.Ioi (0 : ℝ),
        (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • approxDensity1 α γ (x ^ (-1 : ℝ))) =
      (γ * (1 - α) ^ (-γ * a) / Real.Gamma a) *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (γ * a - 1) * Real.exp (-b * x ^ γ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    rw [abs_neg, abs_one, one_mul, smul_eq_mul, approxDensity1_def,
      show (x ^ (-1 : ℝ)) ^ (-1 - γ / (1 - α)) = x ^ (1 + γ * a) by
        rw [← Real.rpow_mul hx_pos.le]; congr 1; dsimp [a]; ring,
      show (x ^ (-1 : ℝ)) ^ (-γ) = x ^ γ by rw [← Real.rpow_mul hx_pos.le]; simp]
    rw [show x ^ (-1 - 1 : ℝ) * (γ * (1 - α) ^ (-γ * a) / Real.Gamma a * x ^ (1 + γ * a) *
          Real.exp (-b * x ^ γ)) =
        (γ * (1 - α) ^ (-γ * a) / Real.Gamma a) *
          ((x ^ (-1 - 1 : ℝ) * x ^ (1 + γ * a)) * Real.exp (-b * x ^ γ)) by ring,
      show x ^ (-1 - 1 : ℝ) * x ^ (1 + γ * a) = x ^ (γ * a - 1) by
        rw [← Real.rpow_add hx_pos]; congr 1; ring]
  rw [← hsub, hcongr, integral_rpow_mul_exp_neg_mul_rpow hγ
      (by linarith [mul_pos hγ ha_pos] : -1 < γ * a - 1) (Real.rpow_pos_of_pos h1α_pos (-γ)),
    show b ^ (-(γ * a - 1 + 1) / γ) = (1 - α) ^ (γ * a) by
      dsimp [b]; rw [← Real.rpow_mul h1α_pos.le]; congr 1; field_simp [hγ.ne']; ring,
    show (γ * a - 1 + 1) / γ = a by field_simp [hγ.ne']; ring]
  have hcancel : (1 - α) ^ (-γ * a) * (1 - α) ^ (γ * a) = 1 := by
    rw [← Real.rpow_add h1α_pos, show -γ * a + γ * a = 0 by ring, Real.rpow_zero]
  rw [show (γ * (1 - α) ^ (-γ * a) / Real.Gamma a) * ((1 - α) ^ (γ * a) * (1 / γ) * Real.Gamma a) =
      ((1 - α) ^ (-γ * a) * (1 - α) ^ (γ * a)) * (γ * (1 / γ)) *
        (Real.Gamma a / Real.Gamma a) by ring,
    hcancel, mul_one_div_cancel hγ.ne', div_self (Real.Gamma_pos_of_pos ha_pos).ne']
  ring

end Proposition51FirstOrder

/-! ### 4. Second-Order Density (`2ndApproxDensity`, Eqs. (5.5)--(5.6)) and Residue Identities -/

section Proposition51SecondOrder

/-- Second-order Mellin--Barnes integrand `mbIntegrand2 α γ x t`:
`((1 - α) x)^(-γ t) * Γ(a - t) Γ(1 + b - t) Γ(1 - b - t) / (Γ(1 - t)^2 Γ(a) Γ(1 + b) Γ(1 - b))`
with `a = (1 - α)⁻¹` and `b = √α / ((1 - α) √γ)`. -/
noncomputable def mbIntegrand2 (α γ x : ℝ) (t : ℂ) : ℂ :=
  let a : ℂ := (((1 - α)⁻¹ : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt α / ((1 - α) * Real.sqrt γ) : ℝ) : ℂ)
  (((1 - α) * x : ℝ) : ℂ) ^ (-(γ : ℂ) * t) *
    (Complex.Gamma (a - t) * Complex.Gamma (1 + b - t) * Complex.Gamma (1 - b - t) /
      (Complex.Gamma (1 - t) ^ 2 * Complex.Gamma a * Complex.Gamma (1 + b) *
        Complex.Gamma (1 - b)))

/-- Definitional expansion of `mbIntegrand2`. -/
theorem mbIntegrand2_def (α γ x : ℝ) (t : ℂ) :
    mbIntegrand2 α γ x t =
      let a : ℂ := (((1 - α)⁻¹ : ℝ) : ℂ)
      let b : ℂ := ((Real.sqrt α / ((1 - α) * Real.sqrt γ) : ℝ) : ℂ)
      (((1 - α) * x : ℝ) : ℂ) ^ (-(γ : ℂ) * t) *
        (Complex.Gamma (a - t) * Complex.Gamma (1 + b - t) * Complex.Gamma (1 - b - t) /
          (Complex.Gamma (1 - t) ^ 2 * Complex.Gamma a * Complex.Gamma (1 + b) *
            Complex.Gamma (1 - b))) := rfl

/-- Second-order Mellin--Barnes contour integral along `Re t = c`. -/
noncomputable def mbIntegral2 (α γ c x : ℝ) : ℂ :=
  ((γ : ℂ) / (2 * Real.pi * Complex.I * (x : ℂ))) *
    (Complex.I * ∫ y : ℝ, mbIntegrand2 α γ x ((c : ℂ) + (y : ℂ) * Complex.I))

/-- Definitional expansion of `mbIntegral2`. -/
theorem mbIntegral2_def (α γ c x : ℝ) :
    mbIntegral2 α γ c x = ((γ : ℂ) / (2 * Real.pi * Complex.I * (x : ℂ))) *
      (Complex.I * ∫ y : ℝ, mbIntegrand2 α γ x ((c : ℂ) + (y : ℂ) * Complex.I)) := rfl

/-- First `₂F₂` term in the second-order approximate density, corresponding to the
poles `t = l + (1 - α)⁻¹`. -/
noncomputable def approxDensity2Term1 (α γ x : ℝ) : ℝ :=
  let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  (γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))) *
    ((Real.Gamma ((Real.sqrt α / Real.sqrt γ - α) / (1 - α)) *
        Real.Gamma (-((Real.sqrt α / Real.sqrt γ + α) / (1 - α))) /
        Real.Gamma (-α / (1 - α)) ^ 2) * ((1 - α) * x) ^ (-γ / (1 - α)) *
      Hypergeometric.generalized ![a, a] ![(1 - Real.sqrt α / Real.sqrt γ) / (1 - α),
        (1 + Real.sqrt α / Real.sqrt γ) / (1 - α)] (-(1 - α) ^ (-γ) * x ^ (-γ)))

/-- Definitional expansion of `approxDensity2Term1`. -/
theorem approxDensity2Term1_def (α γ x : ℝ) :
    approxDensity2Term1 α γ x =
      let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
      (γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))) *
        ((Real.Gamma ((Real.sqrt α / Real.sqrt γ - α) / (1 - α)) *
            Real.Gamma (-((Real.sqrt α / Real.sqrt γ + α) / (1 - α))) /
            Real.Gamma (-α / (1 - α)) ^ 2) * ((1 - α) * x) ^ (-γ / (1 - α)) *
          Hypergeometric.generalized ![a, a] ![(1 - Real.sqrt α / Real.sqrt γ) / (1 - α),
            (1 + Real.sqrt α / Real.sqrt γ) / (1 - α)] (-(1 - α) ^ (-γ) * x ^ (-γ))) := rfl

/-- Second `₂F₂` term in the second-order approximate density, corresponding to the
poles `t = l + 1 + √α / ((1 - α) √γ)`. -/
noncomputable def approxDensity2Term2 (α γ x : ℝ) : ℝ :=
  let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  (γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))) *
    ((Real.Gamma ((-Real.sqrt α / Real.sqrt γ + α) / (1 - α)) * Real.Gamma (-2 * b) /
        Real.Gamma (-b) ^ 2) * ((1 - α) * x) ^ (-γ * (1 + b)) *
      Hypergeometric.generalized ![1 + b, 1 + b]
        ![1 - (α - Real.sqrt α / Real.sqrt γ) / (1 - α), 1 + 2 * b] (-(1 - α) ^ (-γ) * x ^ (-γ)))

/-- Definitional expansion of `approxDensity2Term2`. -/
theorem approxDensity2Term2_def (α γ x : ℝ) :
    approxDensity2Term2 α γ x =
      let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
      (γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))) *
        ((Real.Gamma ((-Real.sqrt α / Real.sqrt γ + α) / (1 - α)) * Real.Gamma (-2 * b) /
            Real.Gamma (-b) ^ 2) * ((1 - α) * x) ^ (-γ * (1 + b)) *
          Hypergeometric.generalized ![1 + b, 1 + b] ![1 - (α - Real.sqrt α / Real.sqrt γ) /
            (1 - α), 1 + 2 * b] (-(1 - α) ^ (-γ) * x ^ (-γ))) := rfl

/-- Third `₂F₂` term in the second-order approximate density, corresponding to the
poles `t = l + 1 - √α / ((1 - α) √γ)`. -/
noncomputable def approxDensity2Term3 (α γ x : ℝ) : ℝ :=
  let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  (γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))) *
    ((Real.Gamma ((Real.sqrt α / Real.sqrt γ + α) / (1 - α)) * Real.Gamma (2 * b) /
        Real.Gamma b ^ 2) * ((1 - α) * x) ^ (-γ * (1 - b)) *
      Hypergeometric.generalized ![1 - b, 1 - b]
        ![1 - (α + Real.sqrt α / Real.sqrt γ) / (1 - α), 1 - 2 * b] (-(1 - α) ^ (-γ) * x ^ (-γ)))

/-- Definitional expansion of `approxDensity2Term3`. -/
theorem approxDensity2Term3_def (α γ x : ℝ) :
    approxDensity2Term3 α γ x =
      let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
      (γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))) *
        ((Real.Gamma ((Real.sqrt α / Real.sqrt γ + α) / (1 - α)) * Real.Gamma (2 * b) /
            Real.Gamma b ^ 2) * ((1 - α) * x) ^ (-γ * (1 - b)) *
          Hypergeometric.generalized ![1 - b, 1 - b] ![1 - (α + Real.sqrt α / Real.sqrt γ) /
            (1 - α), 1 - 2 * b] (-(1 - α) ^ (-γ) * x ^ (-γ))) := rfl

/-- Second-order approximate density `approxDensity2 α γ x`. -/
noncomputable def approxDensity2 (α γ x : ℝ) : ℝ :=
  approxDensity2Term1 α γ x + approxDensity2Term2 α γ x + approxDensity2Term3 α γ x

/-- Definitional expansion of `approxDensity2`. -/
theorem approxDensity2_def (α γ x : ℝ) :
    approxDensity2 α γ x =
      approxDensity2Term1 α γ x + approxDensity2Term2 α γ x + approxDensity2Term3 α γ x := rfl

/-- Small-`x` asymptotic form of the second-order approximate density. -/
noncomputable def approxDensity2Asymp (α γ x : ℝ) : ℝ :=
  let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  γ * (1 - α) ^ (-γ / (1 - α)) /
    (Real.Gamma (1 - α)⁻¹ * Real.Gamma (1 + b) * Real.Gamma (1 - b)) *
    x ^ (-1 - γ / (1 - α)) * Real.exp (-(1 - α) ^ (-γ) * x ^ (-γ))

/-- Definitional expansion of `approxDensity2Asymp`. -/
theorem approxDensity2Asymp_def (α γ x : ℝ) :
    approxDensity2Asymp α γ x =
      let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
      γ * (1 - α) ^ (-γ / (1 - α)) /
        (Real.Gamma (1 - α)⁻¹ * Real.Gamma (1 + b) * Real.Gamma (1 - b)) *
        x ^ (-1 - γ / (1 - α)) * Real.exp (-(1 - α) ^ (-γ) * x ^ (-γ)) := rfl

/-- Relation between `approxDensity2Asymp` and `approxDensity1`:
`approxDensity2Asymp α γ x = approxDensity1 α γ x / (Γ(1 + b) Γ(1 - b))`. -/
theorem approxDensity2Asymp_eq_approxDensity1_div (α γ x : ℝ) :
    let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
    approxDensity2Asymp α γ x =
      approxDensity1 α γ x / (Real.Gamma (1 + b) * Real.Gamma (1 - b)) := by
  intro b; rw [approxDensity2Asymp_def, approxDensity1_def]
  rw [show -γ * (1 - α)⁻¹ = -γ / (1 - α) by ring]; ring

/-- `l`-th formal residue contribution of `(γ / x) * mbIntegrand2 α γ x` at `t = l + a`. -/
noncomputable def residue2Pole1 (α γ x : ℝ) (l : ℕ) : ℝ :=
  let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  (γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))) *
    ((-1 : ℝ) ^ l / (l.factorial : ℝ)) * (((1 - α) * x) ^ (-γ * ((l : ℝ) + a)) *
      (Real.Gamma (1 + b - ((l : ℝ) + a)) * Real.Gamma (1 - b - ((l : ℝ) + a)) /
        Real.Gamma (1 - ((l : ℝ) + a)) ^ 2))

/-- Definitional expansion of `residue2Pole1`. -/
theorem residue2Pole1_def (α γ x : ℝ) (l : ℕ) :
    residue2Pole1 α γ x l =
      let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
      (γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))) *
        ((-1 : ℝ) ^ l / (l.factorial : ℝ)) * (((1 - α) * x) ^ (-γ * ((l : ℝ) + a)) *
          (Real.Gamma (1 + b - ((l : ℝ) + a)) * Real.Gamma (1 - b - ((l : ℝ) + a)) /
            Real.Gamma (1 - ((l : ℝ) + a)) ^ 2)) := rfl

/-- `l`-th formal residue contribution of `(γ / x) * mbIntegrand2 α γ x` at `t = l + 1 + b`. -/
noncomputable def residue2Pole2 (α γ x : ℝ) (l : ℕ) : ℝ :=
  let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  (γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))) *
    ((-1 : ℝ) ^ l / (l.factorial : ℝ)) * (((1 - α) * x) ^ (-γ * ((l : ℝ) + 1 + b)) *
      (Real.Gamma (a - ((l : ℝ) + 1 + b)) * Real.Gamma (1 - b - ((l : ℝ) + 1 + b)) /
        Real.Gamma (1 - ((l : ℝ) + 1 + b)) ^ 2))

/-- Definitional expansion of `residue2Pole2`. -/
theorem residue2Pole2_def (α γ x : ℝ) (l : ℕ) :
    residue2Pole2 α γ x l =
      let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
      (γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))) *
        ((-1 : ℝ) ^ l / (l.factorial : ℝ)) * (((1 - α) * x) ^ (-γ * ((l : ℝ) + 1 + b)) *
          (Real.Gamma (a - ((l : ℝ) + 1 + b)) * Real.Gamma (1 - b - ((l : ℝ) + 1 + b)) /
            Real.Gamma (1 - ((l : ℝ) + 1 + b)) ^ 2)) := rfl

/-- `l`-th formal residue contribution of `(γ / x) * mbIntegrand2 α γ x` at `t = l + 1 - b`. -/
noncomputable def residue2Pole3 (α γ x : ℝ) (l : ℕ) : ℝ :=
  let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  (γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))) *
    ((-1 : ℝ) ^ l / (l.factorial : ℝ)) * (((1 - α) * x) ^ (-γ * ((l : ℝ) + 1 - b)) *
      (Real.Gamma (a - ((l : ℝ) + 1 - b)) * Real.Gamma (1 + b - ((l : ℝ) + 1 - b)) /
        Real.Gamma (1 - ((l : ℝ) + 1 - b)) ^ 2))

/-- Definitional expansion of `residue2Pole3`. -/
theorem residue2Pole3_def (α γ x : ℝ) (l : ℕ) :
    residue2Pole3 α γ x l =
      let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
      (γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))) *
        ((-1 : ℝ) ^ l / (l.factorial : ℝ)) * (((1 - α) * x) ^ (-γ * ((l : ℝ) + 1 - b)) *
          (Real.Gamma (a - ((l : ℝ) + 1 - b)) * Real.Gamma (1 + b - ((l : ℝ) + 1 - b)) /
            Real.Gamma (1 - ((l : ℝ) + 1 - b)) ^ 2)) := rfl

private lemma complex_gamma_add_nat_of_ne_zero {s : ℂ} {m : ℕ} (hs : ∀ j < m, s + j ≠ 0) :
    Complex.Gamma (s + m) = (∏ j ∈ Finset.range m, (s + j)) * Complex.Gamma s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc,
      Complex.Gamma_add_one _ (hs m (Nat.lt_succ_self m)),
      ih (fun j hj ↦ hs j (Nat.lt_succ_of_lt hj))]; ring

private lemma inv_Gamma_eq_prod_mul_inv_Gamma_add (z : ℂ) (n : ℕ) :
    (Complex.Gamma z)⁻¹ = (∏ j ∈ Finset.range n, (z + j)) * (Complex.Gamma (z + n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, ih, mul_assoc,
      ← Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + n)]

private lemma prod_range_sub_nat (l : ℕ) :
    ∏ j ∈ Finset.range l, (-(l : ℂ) + j) = (-1 : ℂ) ^ l * (l.factorial : ℂ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, Nat.factorial_succ]
    rw [Finset.prod_congr rfl fun j _ ↦
      show (-((l + 1 : ℕ) : ℂ) + ((j + 1 : ℕ) : ℂ)) = -(l : ℂ) + j by push_cast; ring, ih]
    push_cast; ring

private lemma tendsto_neg_sub_mul_Gamma_sub (p : ℝ) (l : ℕ) :
    Tendsto (fun t : ℂ ↦ -(t - ((l : ℂ) + (p : ℂ))) * Complex.Gamma ((p : ℂ) - t))
      (nhdsWithin ((l : ℂ) + (p : ℂ)) {((l : ℂ) + (p : ℂ))}ᶜ)
      (nhds (((-1 : ℝ) ^ l / (l.factorial : ℝ) : ℝ) : ℂ)) := by
  let t₀ : ℂ := (l : ℂ) + (p : ℂ)
  have hw_lim : Tendsto (fun t : ℂ ↦ t₀ - t) (nhdsWithin t₀ {t₀}ᶜ) (nhdsWithin (0 : ℂ) {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [sub_self] using (tendsto_const_nhds.sub tendsto_id :
        Tendsto (fun t : ℂ ↦ t₀ - t) (nhds t₀) (nhds (t₀ - t₀))).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht ↦ sub_ne_zero.mpr (Ne.symm ht)⟩
  have hgam0 := Complex.tendsto_self_mul_Gamma_nhds_zero.comp hw_lim
  have hden : Tendsto (fun t : ℂ ↦ ∏ j ∈ Finset.range l, ((t₀ - t) - l + j))
      (nhdsWithin t₀ {t₀}ᶜ) (nhds ((-1 : ℂ) ^ l * (l.factorial : ℂ))) := by
    have h1 : Tendsto (fun t : ℂ ↦ ∏ j ∈ Finset.range l, ((t₀ - t) - l + j))
        (nhds t₀) (nhds (∏ j ∈ Finset.range l, ((t₀ - t₀) - l + j))) :=
      tendsto_finsetProd (Finset.range l) fun j _ ↦
        (((tendsto_const_nhds (x := t₀)).sub tendsto_id).sub tendsto_const_nhds).add
          tendsto_const_nhds
    simpa only [sub_self, zero_sub, prod_range_sub_nat] using h1.mono_left nhdsWithin_le_nhds
  have hden_ne : (-1 : ℂ) ^ l * (l.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero l (by norm_num)) (Nat.cast_ne_zero.mpr l.factorial_ne_zero)
  have hlim_val : (1 : ℂ) / ((-1 : ℂ) ^ l * (l.factorial : ℂ)) =
      (((-1 : ℝ) ^ l / (l.factorial : ℝ) : ℝ) : ℂ) := by
    rw [div_eq_iff hden_ne]; push_cast
    have hfac : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    field_simp [hfac]; rw [← pow_mul]; norm_num
  have hdiv := hgam0.div hden hden_ne
  rw [hlim_val] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ one_pos),
    self_mem_nhdsWithin] with t ht_ball _
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at ht_ball
  have hs : ∀ j < l, ((t₀ - t) - l) + j ≠ 0 := fun j hj h0 ↦ by
    have heq : t₀ - t = ((l - j : ℕ) : ℂ) := by rw [Nat.cast_sub hj.le]; linear_combination h0
    have hnorm : ‖t₀ - t‖ = ((l - j : ℕ) : ℝ) := by rw [heq, Complex.norm_natCast]
    have hge : (1 : ℝ) ≤ ((l - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
    linarith
  have hG := complex_gamma_add_nat_of_ne_zero hs
  rw [show (t₀ - t) - l + l = t₀ - t by ring, show (t₀ - t) - l = (p : ℂ) - t by dsimp [t₀]; ring]
    at hG
  have hprod_eq : ∏ j ∈ Finset.range l, ((t₀ - t) - l + j) =
      ∏ j ∈ Finset.range l, ((p : ℂ) - t + j) :=
    Finset.prod_congr rfl fun j _ ↦ by dsimp [t₀]; ring
  have hprod_ne : ∏ j ∈ Finset.range l, ((p : ℂ) - t + j) ≠ 0 := by
    rw [← hprod_eq]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hs j (Finset.mem_range.mp hj)
  dsimp only [Pi.div_apply, Function.comp_apply]
  rw [hG, hprod_eq]
  field_simp [hprod_ne]
  dsimp [t₀]; ring

private lemma tendsto_neg_sub_mul_mbIntegrand2_pole_core {u γ p q₁ q₂ C₀ : ℝ} (hu : 0 < u) (l : ℕ)
    (hq₁ : ∀ k : ℤ, q₁ - ((l : ℝ) + p) ≠ (k : ℝ))
    (hq₂ : ∀ k : ℤ, q₂ - ((l : ℝ) + p) ≠ (k : ℝ))
    (hp : (∀ k : ℤ, p ≠ (k : ℝ)) ∨ (∃ n : ℕ, p = (n : ℝ) + 1)) :
    Tendsto (fun t : ℂ ↦ -(t - ((l : ℂ) + (p : ℂ))) * ((C₀ : ℂ) * ((u : ℂ) ^ (-(γ : ℂ) * t) *
        (Complex.Gamma ((p : ℂ) - t) * Complex.Gamma ((q₁ : ℂ) - t) *
          Complex.Gamma ((q₂ : ℂ) - t) * (Complex.Gamma (1 - t))⁻¹ ^ 2))))
      (nhdsWithin ((l : ℂ) + (p : ℂ)) {((l : ℂ) + (p : ℂ))}ᶜ)
      (nhds (((C₀ * ((-1 : ℝ) ^ l / (l.factorial : ℝ)) * (u ^ (-γ * ((l : ℝ) + p)) *
        (Real.Gamma (q₁ - ((l : ℝ) + p)) * Real.Gamma (q₂ - ((l : ℝ) + p)) /
          Real.Gamma (1 - ((l : ℝ) + p)) ^ 2)) : ℝ) : ℂ))) := by
  let t₀ : ℂ := (l : ℂ) + (p : ℂ)
  have hcont_pow : ContinuousAt (fun t : ℂ ↦ (u : ℂ) ^ (-(γ : ℂ) * t)) t₀ :=
    (continuousAt_const.neg.mul continuousAt_id).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
  have hcont_q (q : ℝ) (hq : ∀ k : ℤ, q - ((l : ℝ) + p) ≠ (k : ℝ)) :
      ContinuousAt (fun t : ℂ ↦ Complex.Gamma ((q : ℂ) - t)) t₀ :=
    (Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [sub_re, ofReal_re, add_re, natCast_re, neg_re, t₀] at hre
      exact hq (-(m : ℤ)) (by push_cast; linarith)).continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have hcont_invG : ContinuousAt (fun t : ℂ ↦ (Complex.Gamma (1 - t))⁻¹) t₀ :=
    (Complex.differentiable_one_div_Gamma.continuous.comp
      (continuous_const.sub continuous_id)).continuousAt
  rcases hp with _ | ⟨n, rfl⟩
  · have hcont_tail : ContinuousAt (fun t : ℂ ↦ (u : ℂ) ^ (-(γ : ℂ) * t) *
        (Complex.Gamma ((q₁ : ℂ) - t) * Complex.Gamma ((q₂ : ℂ) - t) *
          (Complex.Gamma (1 - t))⁻¹ ^ 2)) t₀ :=
      hcont_pow.mul (((hcont_q q₁ hq₁).mul (hcont_q q₂ hq₂)).mul (hcont_invG.pow 2))
    have hlim_full := (tendsto_const_nhds (x := (C₀ : ℂ))).mul
      ((tendsto_neg_sub_mul_Gamma_sub p l).mul (hcont_tail.tendsto.mono_left nhdsWithin_le_nhds))
    refine (hlim_full.congr fun t ↦ by ring).trans_eq ?_
    simp only [t₀]
    rw [show -(γ : ℂ) * ((l : ℂ) + (p : ℂ)) = ((-γ * ((l : ℝ) + p) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hu.le,
      show (q₁ : ℂ) - ((l : ℂ) + (p : ℂ)) = ((q₁ - ((l : ℝ) + p) : ℝ) : ℂ) by push_cast; ring,
      show (q₂ : ℂ) - ((l : ℂ) + (p : ℂ)) = ((q₂ - ((l : ℝ) + p) : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - ((l : ℂ) + (p : ℂ)) = ((1 - ((l : ℝ) + p) : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_inv,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2; ring
  · have hG0 : Real.Gamma (1 - ((l : ℝ) + ((n : ℝ) + 1))) = 0 := by
      rw [show 1 - ((l : ℝ) + ((n : ℝ) + 1)) = -((l + n : ℕ) : ℝ) by push_cast; ring,
        Real.Gamma_neg_nat_eq_zero]
    rw [show (((C₀ * ((-1 : ℝ) ^ l / (l.factorial : ℝ)) * (u ^ (-γ * ((l : ℝ) + ((n : ℝ) + 1))) *
        (Real.Gamma (q₁ - ((l : ℝ) + ((n : ℝ) + 1))) * Real.Gamma (q₂ - ((l : ℝ) + ((n : ℝ) + 1))) /
          Real.Gamma (1 - ((l : ℝ) + ((n : ℝ) + 1))) ^ 2)) : ℝ) : ℂ)) = 0 by simp [hG0]]
    have hsub : Tendsto (fun t : ℂ ↦ -(t - t₀)) (𝓝 t₀) (𝓝 0) := by
      simpa [sub_self] using
        ((by fun_prop : Continuous fun t : ℂ ↦ -(t - t₀)).continuousAt (x := t₀)).tendsto
    have hlin : Tendsto (fun t : ℂ ↦ -(t - t₀)) (nhdsWithin t₀ {t₀}ᶜ) (nhds 0) :=
      hsub.mono_left nhdsWithin_le_nhds
    have hrest : ContinuousAt (fun t : ℂ ↦ (C₀ : ℂ) * ((u : ℂ) ^ (-(γ : ℂ) * t) *
        ((∏ j ∈ Finset.range n, (1 - t + j)) * (Complex.Gamma ((q₁ : ℂ) - t) *
          Complex.Gamma ((q₂ : ℂ) - t) * (Complex.Gamma (1 - t))⁻¹)))) t₀ :=
      continuousAt_const.mul (hcont_pow.mul ((Continuous.continuousAt (continuous_finsetProd _
        fun j _ ↦ (continuous_const.sub continuous_id).add continuous_const)).mul
          (((hcont_q q₁ hq₁).mul (hcont_q q₂ hq₂)).mul hcont_invG)))
    refine (by simpa using hlin.mul (hrest.tendsto.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun t : ℂ ↦ -(t - t₀) * ((C₀ : ℂ) * ((u : ℂ) ^ (-(γ : ℂ) * t) *
          ((∏ j ∈ Finset.range n, (1 - t + j)) * (Complex.Gamma ((q₁ : ℂ) - t) *
            Complex.Gamma ((q₂ : ℂ) - t) * (Complex.Gamma (1 - t))⁻¹)))))
          (nhdsWithin t₀ {t₀}ᶜ) (nhds 0)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with t ht_ball ht_ne
    rw [Metric.mem_ball, dist_eq_norm] at ht_ball
    have hG_ne : Complex.Gamma ((((n : ℝ) + 1 : ℝ) : ℂ) - t) ≠ 0 :=
      Complex.Gamma_ne_zero fun m hm ↦ by
        have hdiff : t - t₀ = ((m : ℂ) - (l : ℂ)) := by
          dsimp [t₀]; push_cast at hm ⊢; linear_combination -hm
        rcases eq_or_ne m l with rfl | hml
        · exact ht_ne (sub_eq_zero.mp (by simpa using hdiff))
        · have hnorm : ‖t - t₀‖ = |(m : ℝ) - (l : ℝ)| := by
            rw [hdiff, show ((m : ℂ) - (l : ℂ)) = (((m : ℝ) - (l : ℝ) : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs]
          have hsub : (m : ℤ) - (l : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hml)
          have hge : (1 : ℝ) ≤ |(m : ℝ) - (l : ℝ)| := by exact_mod_cast Int.one_le_abs hsub
          linarith
    have harg : ((((n : ℝ) + 1 : ℝ) : ℂ) - t) = (1 - t) + (n : ℂ) := by push_cast; ring
    have hprod_eq : Complex.Gamma ((((n : ℝ) + 1 : ℝ) : ℂ) - t) * (Complex.Gamma (1 - t))⁻¹ ^ 2 =
        (∏ j ∈ Finset.range n, (1 - t + j)) * (Complex.Gamma (1 - t))⁻¹ := by
      conv_lhs => rw [sq]; arg 2; arg 1; rw [inv_Gamma_eq_prod_mul_inv_Gamma_add (1 - t) n, ← harg]
      have hc : Complex.Gamma ((((n : ℝ) + 1 : ℝ) : ℂ) - t) *
          (Complex.Gamma ((((n : ℝ) + 1 : ℝ) : ℂ) - t))⁻¹ = 1 := mul_inv_cancel₀ hG_ne
      linear_combination ((∏ j ∈ Finset.range n, (1 - t + j)) * (Complex.Gamma (1 - t))⁻¹) * hc
    linear_combination (-(t - t₀) * (C₀ : ℂ) * (u : ℂ) ^ (-(γ : ℂ) * t) *
      Complex.Gamma ((q₁ : ℂ) - t) * Complex.Gamma ((q₂ : ℂ) - t)) * hprod_eq.symm

private lemma mbIntegrand2_pole_congr (α γ x : ℝ) (t : ℂ) :
    let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
    let C₀ : ℝ := γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))
    ((C₀ : ℂ) * (((1 - α) * x : ℝ) : ℂ) ^ (-(γ : ℂ) * t) *
      (Complex.Gamma (a - t) * Complex.Gamma (((1 + b : ℝ) : ℂ) - t) *
        Complex.Gamma (((1 - b : ℝ) : ℂ) - t) * (Complex.Gamma (1 - t))⁻¹ ^ 2)) =
      ((γ : ℂ) / (x : ℂ)) * mbIntegrand2 α γ x t := by
  intro a b C₀; rw [mbIntegrand2_def]; dsimp only [C₀]; push_cast
  rw [← Complex.Gamma_ofReal a, ← Complex.Gamma_ofReal (1 + b), ← Complex.Gamma_ofReal (1 - b)]
  dsimp only [a, b]; push_cast; ring

/-- Complex residue limit at the pole `t = l + a` (`a = (1 - α)⁻¹`) of
`-(t - t_l) * ((γ / x) * mbIntegrand2 α γ x t)`. -/
theorem tendsto_neg_sub_mul_mbIntegrand2_pole1 {α γ x : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hx : 0 < x) (l : ℕ)
    (hab1 : ∀ k : ℤ, (1 - α)⁻¹ - (1 + Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ))
    (hab2 : ∀ k : ℤ, (1 - α)⁻¹ - (1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ)) :
    let a : ℝ := (1 - α)⁻¹
    Tendsto
      (fun t : ℂ ↦ -(t - ((l : ℂ) + (a : ℂ))) * (((γ : ℂ) / (x : ℂ)) * mbIntegrand2 α γ x t))
      (nhdsWithin ((l : ℂ) + (a : ℂ)) {((l : ℂ) + (a : ℂ))}ᶜ)
      (nhds (residue2Pole1 α γ x l : ℂ)) := by
  intro a; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  let C₀ : ℝ := γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))
  have hp : (∀ k : ℤ, a ≠ (k : ℝ)) ∨ (∃ n : ℕ, a = (n : ℝ) + 1) := by
    by_cases hk : ∃ k : ℤ, a = (k : ℝ)
    · obtain ⟨k, hk⟩ := hk
      have ha_ge1 : (1 : ℝ) ≤ a := one_le_inv₀ (sub_pos.mpr hα1) |>.mpr (by linarith)
      have hk1 : 1 ≤ k := by exact_mod_cast (hk ▸ ha_ge1)
      refine Or.inr ⟨(k - 1).toNat, hk.trans ?_⟩
      exact_mod_cast (show (k : ℤ) = ((k - 1).toNat : ℤ) + 1 by omega)
    · exact Or.inl (by push Not at hk; exact hk)
  refine ((tendsto_neg_sub_mul_mbIntegrand2_pole_core (u := (1 - α) * x) (γ := γ)
    (p := a) (q₁ := 1 + b) (q₂ := 1 - b) (C₀ := C₀) (mul_pos (sub_pos.mpr hα1) hx) l
    (fun k hk ↦ hab1 (-(l : ℤ) - k) (by dsimp [a, b] at hk ⊢; push_cast; linarith))
    (fun k hk ↦ hab2 (-(l : ℤ) - k) (by dsimp [a, b] at hk ⊢; push_cast; linarith))
    hp).congr fun t ↦ ?_).trans_eq (by rw [residue2Pole1_def])
  have hcon := mbIntegrand2_pole_congr α γ x t; dsimp only at hcon
  linear_combination -(t - ((l : ℂ) + (a : ℂ))) * hcon

/-- Complex residue limit at the pole `t = l + 1 + b` (`b = √α / ((1 - α) √γ)`) of
`-(t - t_l) * ((γ / x) * mbIntegrand2 α γ x t)`. -/
theorem tendsto_neg_sub_mul_mbIntegrand2_pole2 {α γ x : ℝ} (hα1 : α < 1) (hx : 0 < x) (l : ℕ)
    (hab1 : ∀ k : ℤ, (1 - α)⁻¹ - (1 + Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ))
    (hb2 : ∀ k : ℤ, 2 * (Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ)) :
    let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
    Tendsto
      (fun t : ℂ ↦ -(t - ((l : ℂ) + 1 + (b : ℂ))) * (((γ : ℂ) / (x : ℂ)) * mbIntegrand2 α γ x t))
      (nhdsWithin ((l : ℂ) + 1 + (b : ℂ)) {((l : ℂ) + 1 + (b : ℂ))}ᶜ)
      (nhds (residue2Pole2 α γ x l : ℂ)) := by
  intro b; let a : ℝ := (1 - α)⁻¹
  let C₀ : ℝ := γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))
  have hlim := tendsto_neg_sub_mul_mbIntegrand2_pole_core (u := (1 - α) * x) (γ := γ)
    (p := 1 + b) (q₁ := a) (q₂ := 1 - b) (C₀ := C₀) (mul_pos (sub_pos.mpr hα1) hx) l
    (fun k hk ↦ hab1 (k + (l : ℤ)) (by dsimp [a, b] at hk ⊢; push_cast; linarith))
    (fun k hk ↦ hb2 (-((k : ℤ) + (l : ℤ))) (by dsimp [b] at hk ⊢; push_cast; linarith))
    (Or.inl fun k hk ↦ hb2 (2 * (k - 1)) (by dsimp [b] at hk ⊢; push_cast; linarith))
  simp only [show (l : ℂ) + ((1 + b : ℝ) : ℂ) = (l : ℂ) + 1 + (b : ℂ) by push_cast; ring,
    show (l : ℝ) + (1 + b) = (l : ℝ) + 1 + b by ring] at hlim
  refine (hlim.congr fun t ↦ ?_).trans_eq (by rw [residue2Pole2_def])
  have hcon := mbIntegrand2_pole_congr α γ x t; dsimp only at hcon
  linear_combination -(t - ((l : ℂ) + 1 + (b : ℂ))) * hcon

/-- Complex residue limit at the pole `t = l + 1 - b` (`b = √α / ((1 - α) √γ)`) of
`-(t - t_l) * ((γ / x) * mbIntegrand2 α γ x t)`. -/
theorem tendsto_neg_sub_mul_mbIntegrand2_pole3 {α γ x : ℝ} (hα1 : α < 1) (hx : 0 < x) (l : ℕ)
    (hab2 : ∀ k : ℤ, (1 - α)⁻¹ - (1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ))
    (hb2 : ∀ k : ℤ, 2 * (Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ)) :
    let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
    Tendsto
      (fun t : ℂ ↦ -(t - ((l : ℂ) + 1 - (b : ℂ))) * (((γ : ℂ) / (x : ℂ)) * mbIntegrand2 α γ x t))
      (nhdsWithin ((l : ℂ) + 1 - (b : ℂ)) {((l : ℂ) + 1 - (b : ℂ))}ᶜ)
      (nhds (residue2Pole3 α γ x l : ℂ)) := by
  intro b; let a : ℝ := (1 - α)⁻¹
  let C₀ : ℝ := γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))
  have hlim := tendsto_neg_sub_mul_mbIntegrand2_pole_core (u := (1 - α) * x) (γ := γ)
    (p := 1 - b) (q₁ := a) (q₂ := 1 + b) (C₀ := C₀) (mul_pos (sub_pos.mpr hα1) hx) l
    (fun k hk ↦ hab2 (k + (l : ℤ)) (by dsimp [a, b] at hk ⊢; push_cast; linarith))
    (fun k hk ↦ hb2 ((k : ℤ) + (l : ℤ)) (by dsimp [b] at hk ⊢; push_cast; linarith))
    (Or.inl fun k hk ↦ hb2 (2 * (1 - k)) (by dsimp [b] at hk ⊢; push_cast; linarith))
  simp only [show (l : ℂ) + ((1 - b : ℝ) : ℂ) = (l : ℂ) + 1 - (b : ℂ) by push_cast; ring,
    show (l : ℝ) + (1 - b) = (l : ℝ) + 1 - b by ring] at hlim
  refine (hlim.congr fun t ↦ ?_).trans_eq (by rw [residue2Pole3_def])
  have hcon := mbIntegrand2_pole_congr α γ x t; dsimp only at hcon
  linear_combination -(t - ((l : ℂ) + 1 - (b : ℂ))) * hcon

private lemma real_gamma_sub_nat_eq {w : ℝ} (hw : ∀ k : ℤ, w ≠ (k : ℝ)) (l : ℕ) :
    Real.Gamma (w - (l : ℝ)) =
      Real.Gamma w / ((-1 : ℝ) ^ l * (ascPochhammer ℝ l).eval (1 - w)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hwl : w - (l : ℝ) - 1 ≠ 0 := fun h ↦ hw (l + 1 : ℕ) (by push_cast; linarith)
    have hwl' : w - ((l + 1 : ℕ) : ℝ) ≠ 0 := fun h ↦ hwl (by push_cast at h; linear_combination h)
    have hstep : Real.Gamma (w - (l : ℝ)) =
        (w - (l : ℝ) - 1) * Real.Gamma (w - ((l + 1 : ℕ) : ℝ)) := by
      rw [show w - (l : ℝ) = (w - ((l + 1 : ℕ) : ℝ)) + 1 by push_cast; ring,
        Real.Gamma_add_one hwl']; push_cast; ring
    have heval := congrArg (· / (w - (l : ℝ) - 1)) hstep
    rw [mul_div_cancel_left₀ _ hwl] at heval
    have hpoch_ne : (ascPochhammer ℝ l).eval (1 - w) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hk⟩; exact hw (1 + (k : ℤ)) (by push_cast; linarith)
    rw [← heval, ih, show (ascPochhammer ℝ (l + 1)).eval (1 - w) =
        -(w - (l : ℝ) - 1) * (ascPochhammer ℝ l).eval (1 - w) by
      rw [ascPochhammer_succ_eval]; ring, pow_succ]
    field_simp [hwl, hpoch_ne, pow_ne_zero l (by norm_num : (-1 : ℝ) ≠ 0)]

private lemma summable_generalizedCoeff_two_two (a₁ a₂ b₁ b₂ z : ℝ)
    (hb₁ : ∀ k : ℕ, b₁ + k ≠ 0) (hb₂ : ∀ k : ℕ, b₂ + k ≠ 0) :
    Summable (Hypergeometric.generalizedCoeff ![a₁, a₂] ![b₁, b₂] z) := by
  have hratio_lim :
      Tendsto (fun k : ℕ ↦ |((a₁ + k) * (a₂ + k) * z) / (((k : ℝ) + 1) * (b₁ + k) * (b₂ + k))|)
        atTop (𝓝 0) := by
    have hlim1 (c : ℝ) : Tendsto (fun k : ℕ ↦ c / (k : ℝ) + 1) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds (x := (1 : ℝ)))
    have hquot_abs := ((((hlim1 a₁).mul (hlim1 a₂)).mul (by
      simpa using (tendsto_const_nhds (x := z)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun k : ℕ ↦ z / ((k : ℝ) + 1)) atTop (𝓝 0))).div
      ((hlim1 b₁).mul (hlim1 b₂)) (by norm_num : (1 : ℝ) * 1 ≠ 0)).abs
    norm_num at hquot_abs
    refine hquot_abs.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    congr 1; field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hratio_lim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
  have hb_ne : ∀ j : Fin 2, (ascPochhammer ℝ (k + 1)).eval (![b₁, b₂] j) ≠ 0 := fun j ↦ by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
    fin_cases j <;> [exact hb₁ m (by dsimp at hm; linarith); exact hb₂ m (by dsimp at hm; linarith)]
  have hrec := Hypergeometric.generalizedCoeff_succ ![a₁, a₂] ![b₁, b₂] z k
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hb_ne
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at hrec
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hrec
  rw [hrec, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using hk.le) (abs_nonneg _)

private lemma hasSum_residue2_pole_core {C₀ u γ p w₁ w₂ w₃ : ℝ} (hu : 0 < u)
    (hw₁ : ∀ k : ℤ, w₁ ≠ (k : ℝ)) (hw₂ : ∀ k : ℤ, w₂ ≠ (k : ℝ))
    (hw₃ : (∀ k : ℤ, w₃ ≠ (k : ℝ)) ∨ (∃ n : ℕ, w₃ = -(n : ℝ))) :
    HasSum (fun l : ℕ ↦ C₀ * ((-1 : ℝ) ^ l / (l.factorial : ℝ)) *
        (u ^ (-γ * ((l : ℝ) + p)) * (Real.Gamma (w₁ - (l : ℝ)) * Real.Gamma (w₂ - (l : ℝ)) /
            Real.Gamma (w₃ - (l : ℝ)) ^ 2)))
      (C₀ * ((Real.Gamma w₁ * Real.Gamma w₂ / Real.Gamma w₃ ^ 2) * u ^ (-γ * p) *
        Hypergeometric.generalized ![1 - w₃, 1 - w₃] ![1 - w₁, 1 - w₂] (-u ^ (-γ)))) := by
  rcases hw₃ with hw₃_nonint | ⟨n, rfl⟩
  · have hsum_coeff : Summable
        (Hypergeometric.generalizedCoeff ![1 - w₃, 1 - w₃] ![1 - w₁, 1 - w₂] (-u ^ (-γ))) :=
      summable_generalizedCoeff_two_two _ _ _ _ _
        (fun k hk ↦ hw₁ (1 + (k : ℤ)) (by push_cast; linarith))
        (fun k hk ↦ hw₂ (1 + (k : ℤ)) (by push_cast; linarith))
    have hhas := (hsum_coeff.hasSum).mul_left
      (C₀ * ((Real.Gamma w₁ * Real.Gamma w₂ / Real.Gamma w₃ ^ 2) * u ^ (-γ * p)))
    rw [← Hypergeometric.generalized_def, mul_assoc C₀] at hhas
    refine hhas.congr_fun fun l ↦ ?_
    rw [real_gamma_sub_nat_eq hw₁ l, real_gamma_sub_nat_eq hw₂ l,
      real_gamma_sub_nat_eq hw₃_nonint l]
    have hp1 : (ascPochhammer ℝ l).eval (1 - w₁) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
      exact hw₁ (1 + (k : ℤ)) (by push_cast; linarith)
    have hp2 : (ascPochhammer ℝ l).eval (1 - w₂) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
      exact hw₂ (1 + (k : ℤ)) (by push_cast; linarith)
    have hpow_u : u ^ (-γ * ((l : ℝ) + p)) = u ^ (-γ * p) * (u ^ (-γ)) ^ l := by
      rw [show -γ * ((l : ℝ) + p) = -γ * p + (-γ * (l : ℝ)) by ring, Real.rpow_add hu,
        show u ^ (-γ * (l : ℝ)) = (u ^ (-γ)) ^ l by rw [Real.rpow_mul hu.le, Real.rpow_natCast]]
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hpow_u, neg_pow (u ^ (-γ)) l]
    field_simp [hp1, hp2, (Nat.cast_ne_zero.mpr l.factorial_ne_zero : (l.factorial : ℝ) ≠ 0),
      pow_ne_zero l (by norm_num : (-1 : ℝ) ≠ 0)]
  · have hzero : ∀ l : ℕ, C₀ * ((-1 : ℝ) ^ l / (l.factorial : ℝ)) * (u ^ (-γ * ((l : ℝ) + p)) *
        (Real.Gamma (w₁ - (l : ℝ)) * Real.Gamma (w₂ - (l : ℝ)) /
          Real.Gamma (-(n : ℝ) - (l : ℝ)) ^ 2)) = 0 := fun l ↦ by
      rw [show -(n : ℝ) - (l : ℝ) = -((n + l : ℕ) : ℝ) by push_cast; ring,
        Real.Gamma_neg_nat_eq_zero]; simp
    simp_rw [hzero, Real.Gamma_neg_nat_eq_zero]; simp

/-- First pole-family residue-series evaluation: under `0 ≤ α < 1`, `0 < x`,
and the generic non-overlap conditions `a - (1 + b) ∉ ℤ`, `a - (1 - b) ∉ ℤ`, the sum over `l : ℕ`
of the formal residues at `t = l + a` equals `approxDensity2Term1 α γ x`. -/
theorem residue2_pole1_eq_hypergeom {α γ x : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hx : 0 < x)
    (hab1 : ∀ k : ℤ, (1 - α)⁻¹ - (1 + Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ))
    (hab2 : ∀ k : ℤ, (1 - α)⁻¹ - (1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ)) :
    ∑' l : ℕ, residue2Pole1 α γ x l = approxDensity2Term1 α γ x := by
  let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  let C₀ : ℝ := γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hw₃ : (∀ k : ℤ, 1 - a ≠ (k : ℝ)) ∨ (∃ n : ℕ, 1 - a = -(n : ℝ)) := by
    by_cases hk : ∃ k : ℤ, 1 - a = (k : ℝ)
    · obtain ⟨k, hk⟩ := hk
      have ha_ge1 : (1 : ℝ) ≤ a := one_le_inv₀ h1α_pos |>.mpr (by linarith)
      have hk0 : k ≤ 0 := by exact_mod_cast (by linarith : (k : ℝ) ≤ 0)
      refine Or.inr ⟨(-k).toNat, hk.trans ?_⟩
      exact_mod_cast (show (k : ℤ) = -((-k).toNat : ℤ) by omega)
    · exact Or.inl (by push Not at hk; exact hk)
  have hhas := hasSum_residue2_pole_core (C₀ := C₀) (u := (1 - α) * x) (γ := γ)
    (p := a) (w₁ := 1 + b - a) (w₂ := 1 - b - a) (w₃ := 1 - a) (mul_pos h1α_pos hx)
    (fun k hk ↦ hab1 (-k) (by dsimp [a, b] at hk ⊢; push_cast; linarith))
    (fun k hk ↦ hab2 (-k) (by dsimp [a, b] at hk ⊢; push_cast; linarith)) hw₃
  rw [show (fun l : ℕ ↦ residue2Pole1 α γ x l) = fun l : ℕ ↦
      C₀ * ((-1 : ℝ) ^ l / (l.factorial : ℝ)) * (((1 - α) * x) ^ (-γ * ((l : ℝ) + a)) *
        (Real.Gamma (1 + b - a - (l : ℝ)) * Real.Gamma (1 - b - a - (l : ℝ)) /
          Real.Gamma (1 - a - (l : ℝ)) ^ 2)) by
      ext l; rw [residue2Pole1_def]; dsimp [a, b, C₀]
      rw [show 1 + b - ((l : ℝ) + (1 - α)⁻¹) = 1 + b - (1 - α)⁻¹ - (l : ℝ) by ring,
        show 1 - b - ((l : ℝ) + (1 - α)⁻¹) = 1 - b - (1 - α)⁻¹ - (l : ℝ) by ring,
        show 1 - ((l : ℝ) + (1 - α)⁻¹) = 1 - (1 - α)⁻¹ - (l : ℝ) by ring],
    hhas.tsum_eq, approxDensity2Term1_def]
  dsimp only [a, b, C₀]
  rw [show 1 + Real.sqrt α / ((1 - α) * Real.sqrt γ) - (1 - α)⁻¹ =
      (Real.sqrt α / Real.sqrt γ - α) / (1 - α) by field_simp [h1α_pos.ne']; ring,
    show 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ) - (1 - α)⁻¹ =
      -((Real.sqrt α / Real.sqrt γ + α) / (1 - α)) by field_simp [h1α_pos.ne']; ring,
    show 1 - (1 - (1 - α)⁻¹) = (1 - α)⁻¹ by ring,
    show 1 - (1 - α)⁻¹ = -α / (1 - α) by field_simp [h1α_pos.ne']; ring,
    show 1 - (Real.sqrt α / Real.sqrt γ - α) / (1 - α) =
      (1 - Real.sqrt α / Real.sqrt γ) / (1 - α) by field_simp [h1α_pos.ne']; ring,
    show 1 - -((Real.sqrt α / Real.sqrt γ + α) / (1 - α)) =
      (1 + Real.sqrt α / Real.sqrt γ) / (1 - α) by field_simp [h1α_pos.ne']; ring,
    show -((1 - α) * x) ^ (-γ) = -(1 - α) ^ (-γ) * x ^ (-γ) by
      rw [Real.mul_rpow h1α_pos.le hx.le]; ring,
    show -γ * (1 - α)⁻¹ = -γ / (1 - α) by ring]

/-- Second pole-family residue-series evaluation: under `α < 1`, `0 < x`, and
`a - (1 + b) ∉ ℤ`, `2 * b ∉ ℤ`, the sum over `l : ℕ` of the formal residues at `t = l + 1 + b`
equals `approxDensity2Term2 α γ x`. -/
theorem residue2_pole2_eq_hypergeom {α γ x : ℝ} (hα1 : α < 1) (hx : 0 < x)
    (hab1 : ∀ k : ℤ, (1 - α)⁻¹ - (1 + Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ))
    (hb2 : ∀ k : ℤ, 2 * (Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ)) :
    ∑' l : ℕ, residue2Pole2 α γ x l = approxDensity2Term2 α γ x := by
  let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  let C₀ : ℝ := γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hhas := hasSum_residue2_pole_core (C₀ := C₀) (u := (1 - α) * x) (γ := γ)
    (p := 1 + b) (w₁ := a - 1 - b) (w₂ := -2 * b) (w₃ := -b) (mul_pos h1α_pos hx)
    (fun k hk ↦ hab1 k (by dsimp [a, b] at hk ⊢; linarith))
    (fun k hk ↦ hb2 (-k) (by dsimp [b] at hk ⊢; push_cast; linarith))
    (Or.inl fun k hk ↦ hb2 (-(2 * k)) (by dsimp [b] at hk ⊢; push_cast; linarith))
  rw [show (fun l : ℕ ↦ residue2Pole2 α γ x l) = fun l : ℕ ↦
      C₀ * ((-1 : ℝ) ^ l / (l.factorial : ℝ)) * (((1 - α) * x) ^ (-γ * ((l : ℝ) + (1 + b))) *
        (Real.Gamma (a - 1 - b - (l : ℝ)) * Real.Gamma (-2 * b - (l : ℝ)) /
          Real.Gamma (-b - (l : ℝ)) ^ 2)) by
      ext l; rw [residue2Pole2_def]; dsimp [a, b, C₀]
      rw [show (l : ℝ) + 1 + b = (l : ℝ) + (1 + b) by ring,
        show a - ((l : ℝ) + (1 + b)) = a - 1 - b - (l : ℝ) by ring,
        show 1 - b - ((l : ℝ) + (1 + b)) = -2 * b - (l : ℝ) by ring,
        show 1 - ((l : ℝ) + (1 + b)) = -b - (l : ℝ) by ring],
    hhas.tsum_eq, approxDensity2Term2_def]
  dsimp only [a, b, C₀]
  rw [show (1 - α)⁻¹ - 1 - Real.sqrt α / ((1 - α) * Real.sqrt γ) =
      (-Real.sqrt α / Real.sqrt γ + α) / (1 - α) by field_simp [h1α_pos.ne']; ring,
    show 1 - (-Real.sqrt α / Real.sqrt γ + α) / (1 - α) =
      1 - (α - Real.sqrt α / Real.sqrt γ) / (1 - α) by ring,
    show 1 - -2 * (Real.sqrt α / ((1 - α) * Real.sqrt γ)) =
      1 + 2 * (Real.sqrt α / ((1 - α) * Real.sqrt γ)) by ring,
    show -((1 - α) * x) ^ (-γ) = -(1 - α) ^ (-γ) * x ^ (-γ) by
      rw [Real.mul_rpow h1α_pos.le hx.le]; ring, sub_neg_eq_add]

/-- Third pole-family residue-series evaluation: under `α < 1`, `0 < x`, and
`a - (1 - b) ∉ ℤ`, `2 * b ∉ ℤ`, the sum over `l : ℕ` of the formal residues at `t = l + 1 - b`
equals `approxDensity2Term3 α γ x`. -/
theorem residue2_pole3_eq_hypergeom {α γ x : ℝ} (hα1 : α < 1) (hx : 0 < x)
    (hab2 : ∀ k : ℤ, (1 - α)⁻¹ - (1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ))
    (hb2 : ∀ k : ℤ, 2 * (Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ)) :
    ∑' l : ℕ, residue2Pole3 α γ x l = approxDensity2Term3 α γ x := by
  let a : ℝ := (1 - α)⁻¹; let b : ℝ := Real.sqrt α / ((1 - α) * Real.sqrt γ)
  let C₀ : ℝ := γ * x⁻¹ / (Real.Gamma a * Real.Gamma (1 + b) * Real.Gamma (1 - b))
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hhas := hasSum_residue2_pole_core (C₀ := C₀) (u := (1 - α) * x) (γ := γ)
    (p := 1 - b) (w₁ := a - 1 + b) (w₂ := 2 * b) (w₃ := b) (mul_pos h1α_pos hx)
    (fun k hk ↦ hab2 k (by dsimp [a, b] at hk ⊢; linarith)) hb2
    (Or.inl fun k hk ↦ hb2 (2 * k) (by dsimp [b] at hk ⊢; push_cast; linarith))
  rw [show (fun l : ℕ ↦ residue2Pole3 α γ x l) = fun l : ℕ ↦
      C₀ * ((-1 : ℝ) ^ l / (l.factorial : ℝ)) * (((1 - α) * x) ^ (-γ * ((l : ℝ) + (1 - b))) *
        (Real.Gamma (a - 1 + b - (l : ℝ)) * Real.Gamma (2 * b - (l : ℝ)) /
          Real.Gamma (b - (l : ℝ)) ^ 2)) by
      ext l; rw [residue2Pole3_def]; dsimp [a, b, C₀]
      rw [show (l : ℝ) + 1 - b = (l : ℝ) + (1 - b) by ring,
        show a - ((l : ℝ) + (1 - b)) = a - 1 + b - (l : ℝ) by ring,
        show 1 + b - ((l : ℝ) + (1 - b)) = 2 * b - (l : ℝ) by ring,
        show 1 - ((l : ℝ) + (1 - b)) = b - (l : ℝ) by ring],
    hhas.tsum_eq, approxDensity2Term3_def]
  dsimp only [a, b, C₀]
  rw [show (1 - α)⁻¹ - 1 + Real.sqrt α / ((1 - α) * Real.sqrt γ) =
      (Real.sqrt α / Real.sqrt γ + α) / (1 - α) by field_simp [h1α_pos.ne']; ring,
    show 1 - (Real.sqrt α / Real.sqrt γ + α) / (1 - α) =
      1 - (α + Real.sqrt α / Real.sqrt γ) / (1 - α) by ring,
    show -((1 - α) * x) ^ (-γ) = -(1 - α) ^ (-γ) * x ^ (-γ) by
      rw [Real.mul_rpow h1α_pos.le hx.le]; ring]

/-- Combined second-order residue sum identity: `approxDensity2 α γ x` equals the sum
of the three formal residue series at `t = l + a`, `t = l + 1 + b`, and `t = l + 1 - b`. -/
theorem approxDensity2_eq_tsum_residues {α γ x : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hx : 0 < x)
    (hab1 : ∀ k : ℤ, (1 - α)⁻¹ - (1 + Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ))
    (hab2 : ∀ k : ℤ, (1 - α)⁻¹ - (1 - Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ))
    (hb2 : ∀ k : ℤ, 2 * (Real.sqrt α / ((1 - α) * Real.sqrt γ)) ≠ (k : ℝ)) :
    approxDensity2 α γ x =
      (∑' l : ℕ, residue2Pole1 α γ x l) + (∑' l : ℕ, residue2Pole2 α γ x l) +
        (∑' l : ℕ, residue2Pole3 α γ x l) := by
  rw [approxDensity2_def, residue2_pole1_eq_hypergeom hα0 hα1 hx hab1 hab2,
    residue2_pole2_eq_hypergeom hα1 hx hab1 hb2,
    residue2_pole3_eq_hypergeom hα1 hx hab2 hb2]

end Proposition51SecondOrder

end Papers.arxiv_2306_10655
