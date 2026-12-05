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

public import Papers.arxiv_2305_17585.IndexFactorization
public import Papers.arxiv_2305_17585.MultisectionCore
public import Papers.arxiv_2305_17585.MultisectionConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units

/-!
# Sections 1–2: Introduction, $q$-Multisections, and Base-$b$ Specializations

Formalization of Sections 1 and 2 of C. Vignat and M. Milgram,
*A curious multisection identity by index factorization* (`arXiv:2305.17585`, lines 70–417),
built on `IndexFactorization`, `MultisectionCore`, and `MultisectionConvergence`.

## Main declarations and source correspondence

- `\eqref{eq:tan}`: `hasProd_tan_div_two_pow_complex`, `hasProd_tan_div_two_pow_real`.
- `\eqref{eq:general}` (lines 82, 110): `hasProd_baseTwo_group`, `hasProd_baseTwo_posReal`,
  `hasProd_baseTwo_complex`, `hasSum_baseTwo`.
- Lines 97, 102: `hasProd_dissection_two`, `hasSum_lattice_trichotomy`.
- `\eqref{valuation}`, `\eqref{representation}` (lines 120–136): `isGreatest_multiplicity_modEq`,
  `existsUnique_base_decomposition`, `valuation_examples`.
- Lines 198–240: `multisetCD_eq_Icc_add_multisetE`, `symmetric_multiset_eq`,
  `sum_lt_pair_multisetCD_eq`.
- Unconditional arbitrary-base $q$-multisection (removing boundary assumptions via absolute
  summability): `hasSum_qMultisection_of_summable_norm`, `hasSum_qMultisection_real`,
  `hasSum_qMultisection_complex`, `hasProd_qMultisection_posReal`,
  `hasProd_qMultisection_complex`, `hasProd_qMultisection_real_units`,
  `hasProd_qMultisection_group_of_natAbs_le_one`.
- Proposition 2.1 (`\eqref{eq:q-case}`, `\eqref{q-caseLn}`): `prop2_1_int`, `prop2_1_posReal`,
  `prop2_1_complex`, `prop2_1_series`.
- Examples 2.1.1–2.1.3 (`\eqref{eq:X4}`): `ex2_1_1_qZero`, `ex2_1_2_qOne`, `ex2_1_3_qNegOne`.
- Corollary 2.1.1 (`\eqref{eq:linear}`, `\eqref{X5b3}`): `cor2_1_1_complex`, `cor2_1_1_qOne`,
  `cor2_1_1_qOne_tail`, `cor2_1_1_qZero`.
- Proposition 2.2 (`\eqref{eq:linear-1}`, line 414): `prop2_2_complex`, `prop2_2_qOne`,
  `prop2_2_qOne_tail`, `prop2_2_qZero`, `prop2_2_qZero_literal_counterexample`.

## Formalization Notes

- Proposition 2.2 (`main.tex:399, 414`): line 399 prints `n ≥ 2` for the base `b ≥ 2`; line 414
  for `q = 0` prints `a_{(bn) \cdot n^j} a_{(bn-1) \cdot b^j} \cdots` with an unbound `j` and `n^j`
  instead of `j = 0`. Refuted for `b = 2, j = 1` by `prop2_2_qZero_literal_counterexample` and
  repaired in `prop2_2_qZero`.
-/

public section

namespace Papers.arxiv_2305_17585

open Filter Finset
open scoped Topology

/-! ### Section 1: Introduction -/

section TangentProduct

private lemma complex_sin_ne_zero_div_two_pow {a : ℂ} (hsin : Complex.sin a ≠ 0) (j : ℕ) :
    Complex.sin (a / 2 ^ j) ≠ 0 := by
  induction j with
  | zero => simpa using hsin
  | succ j ih =>
    intro h0
    apply ih
    rw [show a / 2 ^ j = 2 * (a / 2 ^ (j + 1)) by rw [pow_succ']; ring,
      Complex.sin_two_mul, h0, mul_zero, zero_mul]

private lemma norm_exp_sub_quad_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 * (2 / 9 : ℝ) := by
  have hb := Complex.exp_bound hw (n := 3) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hb
  have hsum : w ^ 0 / ((0 : ℕ).factorial : ℂ) + w ^ 1 / ((1 : ℕ).factorial : ℂ) +
      w ^ 2 / ((2 : ℕ).factorial : ℂ) = 1 + w + w ^ 2 / 2 := by
    simp [Nat.factorial]
  rw [hsum] at hb
  norm_num [Nat.factorial] at hb
  exact hb

private lemma norm_sin_sub_id_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.sin z - z‖ ≤ ‖z‖ ^ 3 := by
  have h1 : ‖Complex.exp (z * Complex.I) - (1 + z * Complex.I + (z * Complex.I) ^ 2 / 2)‖ ≤
      ‖z‖ ^ 3 * (2 / 9 : ℝ) := by
    simpa using norm_exp_sub_quad_le (w := z * Complex.I) (by simpa using hz)
  have h2 : ‖Complex.exp (-z * Complex.I) - (1 + -z * Complex.I + (-z * Complex.I) ^ 2 / 2)‖ ≤
      ‖z‖ ^ 3 * (2 / 9 : ℝ) := by
    simpa using norm_exp_sub_quad_le (w := -z * Complex.I) (by simpa using hz)
  have hid : Complex.sin z - z =
      ((Complex.exp (-z * Complex.I) - (1 + -z * Complex.I + (-z * Complex.I) ^ 2 / 2)) -
        (Complex.exp (z * Complex.I) - (1 + z * Complex.I + (z * Complex.I) ^ 2 / 2))) *
        Complex.I / 2 := by
    rw [Complex.sin]; ring_nf; simp [Complex.I_sq]
  rw [hid, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have hle := (norm_sub_le _ _).trans (add_le_add h2 h1)
  linarith [pow_nonneg (norm_nonneg z) 3]

private lemma norm_sin_div_sub_one_le {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1) :
    ‖Complex.sin z / z - 1‖ ≤ ‖z‖ ^ 2 := by
  rw [show Complex.sin z / z - 1 = (Complex.sin z - z) / z by field_simp [hz0], norm_div]
  refine (div_le_div_of_nonneg_right (norm_sin_sub_id_le hz) (norm_nonneg _)).trans_eq ?_
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  field_simp [hnz]

private lemma norm_tan_div_sub_one_le {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 2)
    (hcos : Complex.cos z ≠ 0) :
    ‖Complex.tan z / z - 1‖ ≤ 4 * ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num)
  have h1 : ‖Complex.exp (z * Complex.I) - 1 - z * Complex.I‖ ≤ ‖z‖ ^ 2 := by
    simpa using Complex.norm_exp_sub_one_sub_id_le (x := z * Complex.I) (by simpa using hz1)
  have h2 : ‖Complex.exp (-z * Complex.I) - 1 - -z * Complex.I‖ ≤ ‖z‖ ^ 2 := by
    simpa using Complex.norm_exp_sub_one_sub_id_le (x := -z * Complex.I) (by simpa using hz1)
  have hcos_sub : ‖Complex.cos z - 1‖ ≤ ‖z‖ ^ 2 := by
    rw [show Complex.cos z - 1 = ((Complex.exp (z * Complex.I) - 1 - z * Complex.I) +
        (Complex.exp (-z * Complex.I) - 1 - -z * Complex.I)) / 2 by rw [Complex.cos]; ring,
      norm_div, Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two).trans (by linarith)
  have hcos_lb : (1 / 2 : ℝ) ≤ ‖Complex.cos z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (Complex.cos z)
    rw [norm_one, norm_sub_rev] at htri
    nlinarith [norm_nonneg z]
  rw [show Complex.tan z / z - 1 = ((Complex.sin z / z - 1) - (Complex.cos z - 1)) / Complex.cos z
      by rw [Complex.tan_eq_sin_div_cos]; field_simp [hz0, hcos]; ring, norm_div]
  refine (div_le_div₀ (by positivity) (norm_sub_le _ _) (by norm_num) hcos_lb).trans ?_
  linarith [norm_sin_div_sub_one_le hz0 hz1]

private lemma prod_range_tan_div_two_pow {a : ℂ} (ha : a ≠ 0) (hsin : Complex.sin a ≠ 0)
    (hcos : ∀ j : ℕ, Complex.cos (a / 2 ^ (j + 1)) ≠ 0) (N : ℕ) :
    ∏ j ∈ Finset.range N, (Complex.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1))) ^ (2 ^ j) =
      (a / Complex.sin a) * (Complex.sin (a / 2 ^ N) / (a / 2 ^ N)) ^ (2 ^ N) := by
  let s : ℕ → ℂ := fun j ↦ Complex.sin (a / 2 ^ j) / (a / 2 ^ j)
  have hs_ne : ∀ j : ℕ, s j ≠ 0 := fun j ↦ div_ne_zero
    (complex_sin_ne_zero_div_two_pow hsin j) (div_ne_zero ha (pow_ne_zero j two_ne_zero))
  have htel : ∀ M : ℕ,
      ∏ j ∈ Finset.range M, (Complex.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1))) ^ (2 ^ j) =
        s M ^ (2 ^ M) / s 0 ^ (2 ^ 0) := by
    intro M
    induction M with
    | zero => simp [div_self (hs_ne 0)]
    | succ M ih =>
      rw [Finset.prod_range_succ, ih]
      have hstep : Complex.tan (a / 2 ^ (M + 1)) / (a / 2 ^ (M + 1)) = s (M + 1) ^ 2 / s M := by
        dsimp only [s]
        rw [Complex.tan_eq_sin_div_cos, show a / 2 ^ M = 2 * (a / 2 ^ (M + 1)) by
          rw [pow_succ']; ring, Complex.sin_two_mul]
        have hx : a / 2 ^ (M + 1) ≠ 0 := div_ne_zero ha (pow_ne_zero _ two_ne_zero)
        have hsm := complex_sin_ne_zero_div_two_pow hsin (M + 1)
        have hcm := hcos M
        field_simp [hx, hsm, hcm]
      have hpow : (s (M + 1) ^ 2 / s M) ^ (2 ^ M) = s (M + 1) ^ (2 ^ (M + 1)) / s M ^ (2 ^ M) := by
        rw [div_pow, ← pow_mul, mul_comm 2, ← pow_succ]
      rw [hstep, hpow, div_mul_div_comm, mul_comm (s M ^ (2 ^ M)),
        mul_div_mul_right _ _ (pow_ne_zero _ (hs_ne M))]
  rw [htel N]; dsimp only [s]; simp only [pow_zero, div_one, pow_one]
  rw [div_div_eq_mul_div]; ring

private lemma norm_mul_log_le_of_sub_one_le {n : ℕ} {w : ℂ} {c : ℝ}
    (hw : ‖w - 1‖ ≤ c * (2⁻¹ : ℝ) ^ (2 * n)) (hc : c * (2⁻¹ : ℝ) ^ (2 * n) ≤ 1 / 2) :
    ‖(2 ^ n : ℂ) * Complex.log w‖ ≤ (3 / 2 * c) * (2⁻¹ : ℝ) ^ n := by
  have hlog := (Complex.norm_log_one_add_half_le_self (hw.trans hc)).trans
    (mul_le_mul_of_nonneg_left hw (by norm_num))
  rw [add_sub_cancel] at hlog
  rw [norm_mul, Complex.norm_pow, Complex.norm_ofNat]
  calc
    (2 : ℝ) ^ n * ‖Complex.log w‖ ≤ (2 : ℝ) ^ n * (3 / 2 * (c * (2⁻¹ : ℝ) ^ (2 * n))) := by
      gcongr
    _ = 3 / 2 * c * ((2 : ℝ) ^ n * ((2⁻¹ : ℝ) ^ 2) ^ n) := by rw [pow_mul]; ring
    _ = (3 / 2 * c) * (2⁻¹ : ℝ) ^ n := by
      rw [← mul_pow, show (2 : ℝ) * (2⁻¹ : ℝ) ^ 2 = 2⁻¹ by norm_num]

/-- Milgram's tangent-product identity over `ℂ`: for `a ≠ 0` with `Complex.sin a ≠ 0` and
`Complex.cos (a / 2 ^ (j + 1)) ≠ 0` for all `j : ℕ`,
`∏_{j ≥ 1} (tan (a / 2^j) / (a / 2^j)) ^ (2^(j - 1)) = a / sin a`. -/
theorem hasProd_tan_div_two_pow_complex {a : ℂ} (ha : a ≠ 0) (hsin : Complex.sin a ≠ 0)
    (hcos : ∀ j : ℕ, Complex.cos (a / 2 ^ (j + 1)) ≠ 0) :
    HasProd (fun j : ℕ ↦ (Complex.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1))) ^ (2 ^ j))
      (a / Complex.sin a) := by
  have hpow2 : Tendsto (fun j : ℕ ↦ ‖a‖ * (2⁻¹ : ℝ) ^ j) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := ‖a‖)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
  obtain ⟨J₀, hJ₀⟩ :=
    eventually_atTop.mp (hpow2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))
  have hnorm_div : ∀ j : ℕ, ‖a / 2 ^ j‖ = ‖a‖ * (2⁻¹ : ℝ) ^ j := fun j ↦ by
    rw [norm_div, norm_pow, Complex.norm_ofNat, div_eq_mul_inv, inv_pow]
  have hc_bd : ∀ j : ℕ, J₀ ≤ j → ‖a‖ ^ 2 * (2⁻¹ : ℝ) ^ (2 * j) ≤ 1 / 2 := fun j hj ↦ by
    have := hJ₀ j hj
    calc
      ‖a‖ ^ 2 * (2⁻¹ : ℝ) ^ (2 * j) = (‖a‖ * (2⁻¹ : ℝ) ^ j) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm j 2]
      _ ≤ (1 / 4 : ℝ) ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have hlog_tan : Summable (fun j : ℕ ↦
      (2 ^ j : ℂ) * Complex.log (Complex.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1)))) := by
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left
      (3 / 2 * ‖a‖ ^ 2)).of_norm_bounded_eventually_nat (eventually_atTop.mpr ⟨J₀, fun j hj ↦ ?_⟩)
    have hzj : ‖a / 2 ^ (j + 1)‖ ≤ 1 / 2 := by rw [hnorm_div, pow_succ]; nlinarith [hJ₀ j hj]
    have hu : ‖Complex.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1)) - 1‖ ≤
        ‖a‖ ^ 2 * (2⁻¹ : ℝ) ^ (2 * j) :=
      (norm_tan_div_sub_one_le (div_ne_zero ha (pow_ne_zero _ two_ne_zero)) hzj
        (hcos j)).trans (le_of_eq (by
          rw [hnorm_div, mul_pow, pow_succ' (2⁻¹ : ℝ) j, mul_pow, ← pow_mul, mul_comm j 2]; ring))
    exact norm_mul_log_le_of_sub_one_le hu (hc_bd j hj)
  have hmult : Multipliable
      (fun j : ℕ ↦ (Complex.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1))) ^ (2 ^ j)) := by
    refine ⟨_, hlog_tan.hasSum.cexp.congr_fun fun j ↦ ?_⟩
    have hne : Complex.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1)) ≠ 0 := by
      rw [Complex.tan_eq_sin_div_cos]
      exact div_ne_zero (div_ne_zero (complex_sin_ne_zero_div_two_pow hsin (j + 1)) (hcos j))
        (div_ne_zero ha (pow_ne_zero _ two_ne_zero))
    dsimp only [Function.comp_def]
    calc
      (Complex.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1))) ^ (2 ^ j)
          = (Complex.exp (Complex.log
              (Complex.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1))))) ^ (2 ^ j) := by
            rw [Complex.exp_log hne]
      _ = Complex.exp (((2 ^ j : ℕ) : ℂ) *
            Complex.log (Complex.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1)))) := by
          rw [← Complex.exp_nat_mul]
      _ = Complex.exp ((2 ^ j : ℂ) *
            Complex.log (Complex.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1)))) := by
          push_cast; rfl
  have htail : Tendsto
      (fun N : ℕ ↦ (Complex.sin (a / 2 ^ N) / (a / 2 ^ N)) ^ (2 ^ N)) atTop (𝓝 1) := by
    have hdom0 : Tendsto (fun N : ℕ ↦ (3 / 2 * ‖a‖ ^ 2) * (2⁻¹ : ℝ) ^ N) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := 3 / 2 * ‖a‖ ^ 2)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
    have harg0 : Tendsto (fun N : ℕ ↦
        (2 ^ N : ℂ) * Complex.log (Complex.sin (a / 2 ^ N) / (a / 2 ^ N))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_atTop.mpr ⟨J₀, fun N hN ↦ ?_⟩) hdom0)
      have hzN : ‖a / 2 ^ N‖ ≤ 1 := (hnorm_div N ▸ hJ₀ N hN).trans (by norm_num)
      have hs : ‖Complex.sin (a / 2 ^ N) / (a / 2 ^ N) - 1‖ ≤
          ‖a‖ ^ 2 * (2⁻¹ : ℝ) ^ (2 * N) :=
        (norm_sin_div_sub_one_le (div_ne_zero ha (pow_ne_zero _ two_ne_zero)) hzN).trans
          (le_of_eq (by rw [hnorm_div, mul_pow, ← pow_mul, mul_comm N 2]))
      exact norm_mul_log_le_of_sub_one_le hs (hc_bd N hN)
    refine (harg0.cexp.congr fun N ↦ ?_).trans (by simp)
    have hne : Complex.sin (a / 2 ^ N) / (a / 2 ^ N) ≠ 0 := div_ne_zero
      (complex_sin_ne_zero_div_two_pow hsin N) (div_ne_zero ha (pow_ne_zero _ two_ne_zero))
    calc
      Complex.exp ((2 ^ N : ℂ) * Complex.log (Complex.sin (a / 2 ^ N) / (a / 2 ^ N)))
          = Complex.exp (((2 ^ N : ℕ) : ℂ) *
              Complex.log (Complex.sin (a / 2 ^ N) / (a / 2 ^ N))) := by push_cast; rfl
      _ = (Complex.sin (a / 2 ^ N) / (a / 2 ^ N)) ^ (2 ^ N) := by
            rw [Complex.exp_nat_mul, Complex.exp_log hne]
  refine hmult.hasProd_iff_tendsto_nat.mpr ?_
  simpa only [mul_one] using ((tendsto_const_nhds (x := a / Complex.sin a)).mul htail).congr fun N ↦
    (prod_range_tan_div_two_pow ha hsin hcos N).symm

/-- Milgram's tangent-product identity over `ℝ`: for `a ≠ 0` with `Real.sin a ≠ 0` and
`Real.cos (a / 2 ^ (j + 1)) ≠ 0` for all `j : ℕ`,
`∏_{j ≥ 1} (tan (a / 2^j) / (a / 2^j)) ^ (2^(j - 1)) = a / sin a`. -/
theorem hasProd_tan_div_two_pow_real {a : ℝ} (ha : a ≠ 0) (hsin : Real.sin a ≠ 0)
    (hcos : ∀ j : ℕ, Real.cos (a / 2 ^ (j + 1)) ≠ 0) :
    HasProd (fun j : ℕ ↦ (Real.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1))) ^ (2 ^ j))
      (a / Real.sin a) := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (hasProd_tan_div_two_pow_complex (Complex.ofReal_ne_zero.mpr ha)
      (by exact_mod_cast hsin) (fun j ↦ by exact_mod_cast hcos j))
  have hcast : ∀ s : Finset ℕ,
      (∏ j ∈ s, (Complex.tan ((a : ℂ) / 2 ^ (j + 1)) /
        ((a : ℂ) / 2 ^ (j + 1))) ^ (2 ^ j)).re =
        ∏ j ∈ s, (Real.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1))) ^ (2 ^ j) := fun s ↦ by
    have hprod : ∏ j ∈ s, (Complex.tan ((a : ℂ) / 2 ^ (j + 1)) /
        ((a : ℂ) / 2 ^ (j + 1))) ^ (2 ^ j) =
        ((∏ j ∈ s, (Real.tan (a / 2 ^ (j + 1)) / (a / 2 ^ (j + 1))) ^ (2 ^ j) : ℝ) : ℂ) := by
      push_cast [Complex.ofReal_tan]; rfl
    rw [hprod, Complex.ofReal_re]
  simpa [HasProd, Function.comp_def, hcast, ← Complex.ofReal_sin, ← Complex.ofReal_div] using ht

end TangentProduct

section IntroStructural

/-- Base-$2$ multiplicative index-factorization identity (`q = 2`) in a Hausdorff commutative
topological group. -/
theorem hasProd_baseTwo_group {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (a : ℕ → G) {P Q : G}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (hQ : HasProd (fun p : ℕ × ℕ ↦
      (a ((2 * p.2 + 1) * 2 ^ p.1) / a ((2 * p.2 + 2) * 2 ^ p.1)) ^ ((2 : ℤ) ^ p.1)) Q) :
    Q = P :=
  hasProd_qMultisection_baseTwo_int (2 : ℤ) a ha
    (by simpa only [show ((2 : ℤ) - 1) = 1 by decide, zpow_one] using hQ)

/-- Base-$2$ positive-real multiplicative index-factorization identity (`q = 2`). -/
theorem hasProd_baseTwo_posReal (a : ℕ → ℝ) (ha : ∀ m, 1 ≤ m → 0 < a m) {P Q : ℝ}
    (hP : 0 < P) (hQ : 0 < Q)
    (haP : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (haQ : HasProd (fun p : ℕ × ℕ ↦
      (a ((2 * p.2 + 1) * 2 ^ p.1) / a ((2 * p.2 + 2) * 2 ^ p.1)) ^ ((2 : ℝ) ^ p.1)) Q) :
    Q = P :=
  hasProd_qMultisection_baseTwo_posReal (2 : ℝ) a ha hP hQ haP
    (by simpa only [show ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one] using haQ)

/-- Branch-safe complex multiplicative base-$2$ index-factorization identity (`q = 2`). -/
theorem hasProd_baseTwo_complex (a : ℕ → ℂ) (ha : ∀ m, 1 ≤ m → a m ≠ 0) {S T : ℂ}
    (hS : HasSum (fun m : ℕ ↦ Complex.log (a (m + 1))) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ (2 : ℂ) ^ p.1 *
      (Complex.log (a ((2 * p.2 + 1) * 2 ^ p.1)) -
        Complex.log (a ((2 * p.2 + 2) * 2 ^ p.1)))) T) :
    T = S ∧ HasProd (fun m : ℕ ↦ a (m + 1)) (Complex.exp S) ∧
      HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ ((2 : ℂ) ^ p.1) *
        a ((2 * p.2 + 2) * 2 ^ p.1) ^ (-((2 : ℂ) ^ p.1))) (Complex.exp S) := by
  have h := hasProd_qMultisection_baseTwo_complex (2 : ℂ) a ha hS
    (by simpa only [show ((2 : ℂ) - 1) = 1 by ring, one_mul] using hT)
  simpa only [show -((2 : ℂ) - 1) = -1 by ring, neg_one_mul] using h

/-- Base-$2$ additive index-factorization identity (`q = 2`) in a normed vector space. -/
theorem hasSum_baseTwo {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (b : ℕ → E) {S T : E}
    (hb : HasSum (fun m : ℕ ↦ b (m + 1)) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦
      (2 : 𝕜) ^ p.1 • (b ((2 * p.2 + 1) * 2 ^ p.1) - b ((2 * p.2 + 2) * 2 ^ p.1))) T) :
    T = S :=
  hasSum_qMultisection_baseTwo (2 : 𝕜) b hb
    (by simpa only [show ((2 : 𝕜) - 1) = 1 by ring, one_smul] using hT)

/-- Two-term dissection identity: `\prod_{m \ge 1} a_{2m-1} a_{2m} = \prod_{m \ge 1} a_m`. -/
theorem hasProd_dissection_two {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] [RegularSpace M] {a : ℕ → M} {P : M}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    HasProd (fun n : ℕ ↦ a (2 * n + 1) * a (2 * n + 2)) P := by
  have h := hasProd_dissection_pairs (b := 2) (by decide) ha
  have hIco : Finset.Ico 1 2 = {1} := by decide
  simpa [hIco, mul_add] using h

private def latticeTrichotomyEquiv :
    ({p : ℤ × ℤ // p.1 < p.2} ⊕ {p : ℤ × ℤ // p.2 < p.1}) ⊕ ℤ ≃ ℤ × ℤ where
  toFun := Sum.elim (Sum.elim Subtype.val Subtype.val) fun m ↦ (m, m)
  invFun p := if h1 : p.1 < p.2 then Sum.inl (Sum.inl ⟨p, h1⟩)
    else if h2 : p.2 < p.1 then Sum.inl (Sum.inr ⟨p, h2⟩) else Sum.inr p.1
  left_inv x := by
    rcases x with (⟨⟨m, n⟩, h⟩ | ⟨⟨m, n⟩, h⟩) | m
    · simp [h]
    · simp [not_lt_of_gt h, h]
    · simp
  right_inv := fun ⟨m, n⟩ ↦ by
    rcases lt_trichotomy m n with h1 | rfl | h2
    · simp [h1]
    · simp
    · simp [not_lt_of_gt h2, h2]

/-- Trichotomy decomposition of a summable double series over `\mathbb{Z} \times \mathbb{Z}`
into strictly upper-triangular (`m < n`), strictly lower-triangular (`n < m`), and diagonal
(`m = n`) parts. -/
theorem hasSum_lattice_trichotomy {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] (a : ℤ → ℤ → E)
    (ha : Summable (fun p : ℤ × ℤ ↦ a p.1 p.2)) :
    ∑' p : ℤ × ℤ, a p.1 p.2 =
      (∑' p : {p : ℤ × ℤ // p.1 < p.2}, a p.1.1 p.1.2) +
        (∑' p : {p : ℤ × ℤ // p.2 < p.1}, a p.1.1 p.1.2) +
        ∑' m : ℤ, a m m := by
  let f : ({p : ℤ × ℤ // p.1 < p.2} ⊕ {p : ℤ × ℤ // p.2 < p.1}) ⊕ ℤ → E :=
    fun x ↦ a (latticeTrichotomyEquiv x).1 (latticeTrichotomyEquiv x).2
  have h1 : HasSum ((f ∘ Sum.inl) ∘ Sum.inl)
      (∑' p : {p : ℤ × ℤ // p.1 < p.2}, a p.1.1 p.1.2) :=
    (ha.subtype fun p : ℤ × ℤ ↦ p.1 < p.2).hasSum
  have h2 : HasSum ((f ∘ Sum.inl) ∘ Sum.inr)
      (∑' p : {p : ℤ × ℤ // p.2 < p.1}, a p.1.1 p.1.2) :=
    (ha.subtype fun p : ℤ × ℤ ↦ p.2 < p.1).hasSum
  have h12 : HasSum (f ∘ Sum.inl)
      ((∑' p : {p : ℤ × ℤ // p.1 < p.2}, a p.1.1 p.1.2) +
        ∑' p : {p : ℤ × ℤ // p.2 < p.1}, a p.1.1 p.1.2) :=
    HasSum.sum (f := f ∘ Sum.inl) h1 h2
  have hdiag : HasSum (f ∘ Sum.inr) (∑' m : ℤ, a m m) :=
    (ha.comp_injective (i := fun m : ℤ ↦ (m, m))
      fun _ _ h ↦ (Prod.ext_iff.mp h).1).hasSum
  have he : HasSum f
      ((∑' p : {p : ℤ × ℤ // p.1 < p.2}, a p.1.1 p.1.2) +
        (∑' p : {p : ℤ × ℤ // p.2 < p.1}, a p.1.1 p.1.2) + ∑' m : ℤ, a m m) :=
    HasSum.sum (f := f) h12 hdiag
  exact ((latticeTrichotomyEquiv.hasSum_iff (f := fun p : ℤ × ℤ ↦ a p.1 p.2)).mp he).tsum_eq

end IntroStructural

section ValuationAndMultiset

/-- Base-`b` valuation `\nu_b(m)` as the maximum exponent `k` satisfying `m ≡ 0 [MOD b ^ k]`
for `2 ≤ b` and `1 ≤ m`. -/
theorem isGreatest_multiplicity_modEq {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    IsGreatest {k : ℕ | m ≡ 0 [MOD b ^ k]} (multiplicity b m) := by
  refine ⟨?_, fun k hk ↦ ?_⟩ <;> change m ≡ 0 [MOD _] at * <;> rw [Nat.modEq_zero_iff_dvd] at *
  · exact (Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)).mpr le_rfl
  · exact (Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)).mp hk

/-- Unique base-`b` decomposition `m = n * b ^ j` with `b ∤ n` for `2 ≤ b` and `1 ≤ m`. -/
theorem existsUnique_base_decomposition {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    ∃! p : ℕ × ℕ, m = p.1 * b ^ p.2 ∧ ¬ b ∣ p.1 :=
  ⟨(m.divMaxPow b, multiplicity b m),
    ⟨eq_divMaxPow_mul_pow b m, not_dvd_divMaxPow hb hm⟩,
    fun ⟨_, _⟩ ⟨heq, hndvd⟩ ↦ Prod.ext
      (divMaxPow_eq_of_eq_mul_pow hm heq hndvd).symm
      (multiplicity_eq_of_eq_mul_pow hm heq hndvd).symm⟩

/-- Concrete valuation values from the introduction: `\nu_2(3) = 0`, `\nu_3(6) = 1`,
`\nu_5(100) = 2`, `\nu_2(100) = 2`. -/
theorem valuation_examples :
    multiplicity 2 3 = 0 ∧ multiplicity 3 6 = 1 ∧
      multiplicity 5 100 = 2 ∧ multiplicity 2 100 = 2 :=
  ⟨multiplicity_eq_of_eq_mul_pow (n := 3) (by decide) (by norm_num) (by decide),
    multiplicity_eq_of_eq_mul_pow (n := 2) (by decide) (by norm_num) (by decide),
    multiplicity_eq_of_eq_mul_pow (n := 4) (by decide) (by norm_num) (by decide),
    multiplicity_eq_of_eq_mul_pow (n := 25)
      (by decide) (by norm_num) (by decide)⟩

/-- Finite-cutoff multiset union duality `C_b^{\le N} + D_b^{\le N} = [1, N] + E_b^{\le N}`. -/
theorem multisetCD_eq_Icc_add_multisetE {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    multisetC b N + multisetD b N =
      (Finset.Icc 1 N).val + multisetE b N := by
  rw [multisetC_eq_Icc hb N, multisetD_eq_multisetE hb N]

/-- Invariance of any symmetric multiset functional under replacing `C_b^{\le N} + D_b^{\le N}`
with `[1, N] + E_b^{\le N}`. -/
theorem symmetric_multiset_eq {α : Type*} {b : ℕ} (hb : 2 ≤ b) (N : ℕ) (F : Multiset ℕ → α) :
    F (multisetC b N + multisetD b N) =
      F ((Finset.Icc 1 N).val + multisetE b N) :=
  congrArg F (multisetCD_eq_Icc_add_multisetE hb N)

/-- Explicit symmetric quadratic form identity over the finite-cutoff multisets: equality of
`\sum_{n_1 < n_2} u_{n_1} u_{n_2}` over `C_b^{\le N} + D_b^{\le N}` and
`[1, N] + E_b^{\le N}`. -/
theorem sum_lt_pair_multisetCD_eq {R : Type*} [Semiring R] {b : ℕ} (hb : 2 ≤ b) (N : ℕ)
    (u : ℕ → R) :
    (((multisetC b N + multisetD b N).product
        (multisetC b N + multisetD b N)).filter
        (fun p : ℕ × ℕ ↦ p.1 < p.2) |>.map (fun p ↦ u p.1 * u p.2)).sum =
      ((((Finset.Icc 1 N).val + multisetE b N).product
        ((Finset.Icc 1 N).val + multisetE b N)).filter
        (fun p : ℕ × ℕ ↦ p.1 < p.2) |>.map (fun p ↦ u p.1 * u p.2)).sum :=
  symmetric_multiset_eq hb N fun S ↦
    (((S.product S).filter fun p : ℕ × ℕ ↦ p.1 < p.2).map fun p ↦ u p.1 * u p.2).sum

end ValuationAndMultiset

/-! ### Section 2: Unconditional Convergence and First Generalizations -/

section UnconditionalQMultisection

private lemma tendsto_qBlockFinset_atTop' {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (qBlockFinset b) atTop atTop :=
  tendsto_qBlockFinset_atTop hb

private lemma tendsto_q_pow_smul_sub {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {b : ℕ} (hb : 2 ≤ b) (q : 𝕜) (a : ℕ → E) {S T : E}
    (ha : HasSum (fun m : ℕ ↦ a (m + 1)) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 •
      ((∑ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) -
        (q - 1) • a (b * (p.2 + 1) * b ^ p.1))) T) :
    Tendsto (fun K : ℕ ↦ q ^ K • a (b ^ K)) atTop (𝓝 (S - T)) := by
  have hS_block : Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.Icc 1 (b ^ K), a m) atTop (𝓝 S) := by
    refine (ha.tendsto_sum_nat.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < b))).congr fun K ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  refine (hS_block.sub (hT.comp (tendsto_qBlockFinset_atTop' hb))).congr fun K ↦ ?_
  dsimp only [Function.comp_def]
  rw [sum_qBlockFinset (by omega) K q a]
  abel

private def divBlockEquiv (b : ℕ) (hb : 2 ≤ b) : ℕ × Fin b ≃ ℕ where
  toFun p := b * (p.1 + 1) - p.2.1 - 1
  invFun m := (m / b, ⟨b - 1 - m % b, by have := Nat.mod_lt m (by omega : 0 < b); omega⟩)
  left_inv p := by
    rcases p with ⟨n, ⟨k, hk⟩⟩
    have hsplit : b * (n + 1) - k - 1 = b * n + (b - 1 - k) := by rw [Nat.mul_succ]; omega
    have hlt : b - 1 - k < b := by omega
    apply Prod.ext
    · dsimp only
      rw [hsplit, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
    · apply Fin.ext
      dsimp only
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      omega
  right_inv m := by
    have hlt := Nat.mod_lt m (by omega : 0 < b); have heuc := Nat.div_add_mod m b
    dsimp only; rw [Nat.mul_succ]; omega

private lemma divBlockEquiv_add_one {b : ℕ} (hb : 2 ≤ b) (p : ℕ × Fin b) :
    divBlockEquiv b hb p + 1 = b * (p.1 + 1) - p.2.1 := by
  have hk := p.2.2
  have hle : b ≤ b * (p.1 + 1) := Nat.le_mul_of_pos_right b (by omega : 0 < p.1 + 1)
  exact Nat.sub_add_cancel (by omega)

private lemma summable_mul_pow_pred {E : Type*} [NormedAddCommGroup E] {b : ℕ} (hb : 2 ≤ b)
    {a : ℕ → E} (ha_norm : Summable (fun m : ℕ ↦ ‖a (m + 1)‖)) (j k : ℕ) (hk : k < b) :
    Summable (fun n : ℕ ↦ ‖a ((b * (n + 1) - k) * b ^ j)‖) := by
  have hpos : ∀ n : ℕ, 1 ≤ (b * (n + 1) - k) * b ^ j := fun n ↦ Nat.mul_pos
    (Nat.sub_pos_of_lt (hk.trans_le (Nat.le_mul_of_pos_right b (Nat.succ_pos _))))
    (Nat.pow_pos (by omega))
  have hinj : Function.Injective (fun n : ℕ ↦ (b * (n + 1) - k) * b ^ j - 1) := by
    intro n₁ n₂ h
    have hmul : (b * (n₁ + 1) - k) * b ^ j = (b * (n₂ + 1) - k) * b ^ j := by
      have h' := congrArg (· + 1) h
      rwa [Nat.sub_add_cancel (hpos n₁), Nat.sub_add_cancel (hpos n₂)] at h'
    have hsub := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) hmul
    have hle₁ := hk.le.trans (Nat.le_mul_of_pos_right b (Nat.succ_pos n₁))
    have hle₂ := hk.le.trans (Nat.le_mul_of_pos_right b (Nat.succ_pos n₂))
    have heq : b * (n₁ + 1) = b * (n₂ + 1) := by
      have h' := congrArg (· + k) hsub
      rwa [Nat.sub_add_cancel hle₁, Nat.sub_add_cancel hle₂] at h'
    have hsucc := Nat.eq_of_mul_eq_mul_left (by omega) heq
    omega
  refine (ha_norm.comp_injective hinj).congr fun n ↦ ?_
  dsimp only [Function.comp_def]; rw [Nat.sub_add_cancel (hpos n)]

private lemma summable_norm_mul_pow {E : Type*} [NormedAddCommGroup E] {b : ℕ} (hb : 2 ≤ b)
    {a : ℕ → E} (ha_norm : Summable (fun m : ℕ ↦ ‖a (m + 1)‖)) (j : ℕ) :
    Summable (fun p : ℕ ↦ ‖a ((p + 1) * b ^ j)‖) := by
  have hpos : ∀ p : ℕ, 1 ≤ (p + 1) * b ^ j :=
    fun p ↦ Nat.mul_pos (Nat.succ_pos p) (Nat.pow_pos (by omega))
  have hinj : Function.Injective (fun p : ℕ ↦ (p + 1) * b ^ j - 1) := fun p₁ p₂ h ↦ by
    have hmul : (p₁ + 1) * b ^ j = (p₂ + 1) * b ^ j := by
      have h' := congrArg (· + 1) h
      rwa [Nat.sub_add_cancel (hpos p₁), Nat.sub_add_cancel (hpos p₂)] at h'
    have := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) hmul; omega
  exact (ha_norm.comp_injective hinj).congr fun p ↦ by
    dsimp only [Function.comp_def]; rw [Nat.sub_add_cancel (hpos p)]

/-- Unconditional arbitrary-base (`b ≥ 2`) additive `q`-multisection convergence in any normed
vector space assuming absolute summability: `q ^ K • a (b ^ K) → 0` and `T = S` with zero extra
boundary hypothesis. -/
theorem hasSum_qMultisection_of_summable_norm {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {b : ℕ} (hb : 2 ≤ b) (q : 𝕜) (a : ℕ → E)
    {S T : E}
    (ha : HasSum (fun m : ℕ ↦ a (m + 1)) S)
    (ha_norm : Summable (fun m : ℕ ↦ ‖a (m + 1)‖))
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 •
      ((∑ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) -
        (q - 1) • a (b * (p.2 + 1) * b ^ p.1))) T)
    (hT_norm : Summable (fun p : ℕ × ℕ ↦ ‖q ^ p.1 •
      ((∑ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) -
        (q - 1) • a (b * (p.2 + 1) * b ^ p.1))‖)) :
    Tendsto (fun K : ℕ ↦ q ^ K • a (b ^ K)) atTop (𝓝 0) ∧ T = S := by
  by_cases hq : ‖q‖ ≤ 1
  · have heq := hasSum_qMultisection_of_norm_le_one hb hq a ha hT
    have hlim := tendsto_q_pow_smul_sub hb q a ha hT
    rw [heq, sub_self] at hlim
    exact ⟨hlim, heq⟩
  · push Not at hq
    have hq_pos : 0 < ‖q‖ := zero_lt_one.trans hq
    have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_pos
    set L : E := S - T
    have hlim : Tendsto (fun K : ℕ ↦ q ^ K • a (b ^ K)) atTop (𝓝 L) :=
      tendsto_q_pow_smul_sub hb q a ha hT
    suffices hL0 : L = 0 by exact ⟨by rwa [hL0] at hlim, (sub_eq_zero.mp hL0).symm⟩
    by_contra hL_ne
    have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL_ne
    let T_term : ℕ → ℕ → E := fun j n ↦ q ^ j •
      ((∑ k ∈ Finset.Ico 1 b, a ((b * (n + 1) - k) * b ^ j)) -
        (q - 1) • a (b * (n + 1) * b ^ j))
    let M : ℕ → ℝ := fun j ↦ ∑' p : ℕ, ‖a ((p + 1) * b ^ j)‖
    let E_j : ℕ → ℝ := fun j ↦ ∑' n : ℕ, ‖T_term j n‖
    have hM_sum : ∀ j, Summable (fun p : ℕ ↦ ‖a ((p + 1) * b ^ j)‖) :=
      summable_norm_mul_pow hb ha_norm
    have hIco_sum : ∀ j, Summable
        (fun n : ℕ ↦ ∑ k ∈ Finset.Ico 1 b, ‖a ((b * (n + 1) - k) * b ^ j)‖) := fun j ↦
      summable_sum fun k hk ↦ summable_mul_pow_pred hb ha_norm j k (Finset.mem_Ico.mp hk).2
    have hM_split : ∀ j, M j = ‖a (b ^ j)‖ + ∑' m : ℕ, ‖a ((m + 2) * b ^ j)‖ ∧
        M j = M (j + 1) + ‖a (b ^ j)‖ +
          (∑ k ∈ Finset.Ico 1 (b - 1), ‖a ((b - k) * b ^ j)‖) +
          ∑' m : ℕ, ∑ k ∈ Finset.Ico 1 b, ‖a ((b * (m + 2) - k) * b ^ j)‖ := fun j ↦ by
      have h0 : M j = ‖a (b ^ j)‖ + ∑' m : ℕ, ‖a ((m + 2) * b ^ j)‖ := by
        dsimp only [M]; rw [(hM_sum j).tsum_eq_zero_add]; simp [add_assoc]
      have hprod_sum : Summable (fun p : ℕ × Fin b ↦ ‖a ((b * (p.1 + 1) - p.2.1) * b ^ j)‖) :=
        ((hM_sum j).comp_injective (divBlockEquiv b hb).injective).congr fun p ↦ by
          dsimp only [Function.comp_def]; rw [divBlockEquiv_add_one]
      have hM_eq1 : M j = ∑' n : ℕ, ∑ k : Fin b, ‖a ((b * (n + 1) - k.1) * b ^ j)‖ := by
        dsimp only [M]
        rw [← (divBlockEquiv b hb).tsum_eq,
          show (fun p : ℕ × Fin b ↦ ‖a ((divBlockEquiv b hb p + 1) * b ^ j)‖) =
            (fun p : ℕ × Fin b ↦ ‖a ((b * (p.1 + 1) - p.2.1) * b ^ j)‖) from
              funext fun p ↦ by rw [divBlockEquiv_add_one],
          hprod_sum.tsum_prod' fun _ ↦ .of_finite]
        exact tsum_congr fun n ↦ tsum_fintype _
      have hslice : ∀ n, (∑ k : Fin b, ‖a ((b * (n + 1) - k.1) * b ^ j)‖) =
          ‖a ((n + 1) * b ^ (j + 1))‖ +
            ∑ k ∈ Finset.Ico 1 b, ‖a ((b * (n + 1) - k) * b ^ j)‖ := fun n ↦ by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ ‖a ((b * (n + 1) - k) * b ^ j)‖) b,
          ← Nat.Ico_zero_eq_range,
          show Finset.Ico 0 b = insert 0 (Finset.Ico 1 b) by
            ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
          Finset.sum_insert (by simp), Nat.sub_zero,
          show b * (n + 1) * b ^ j = (n + 1) * b ^ (j + 1) by rw [pow_succ']; ring]
      have hM_eq2 : M j = M (j + 1) +
          ∑' n : ℕ, ∑ k ∈ Finset.Ico 1 b, ‖a ((b * (n + 1) - k) * b ^ j)‖ := by
        rw [hM_eq1]; simp_rw [hslice]; exact (hM_sum (j + 1)).tsum_add (hIco_sum j)
      have h0_ico : (∑ k ∈ Finset.Ico 1 b, ‖a ((b - k) * b ^ j)‖) =
          ‖a (b ^ j)‖ + ∑ k ∈ Finset.Ico 1 (b - 1), ‖a ((b - k) * b ^ j)‖ := by
        rw [show Finset.Ico 1 b = insert (b - 1) (Finset.Ico 1 (b - 1)) by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), Nat.sub_sub_self (by omega), one_mul]
      rw [(hIco_sum j).tsum_eq_zero_add] at hM_eq2
      simp only [zero_add, mul_one] at hM_eq2; rw [h0_ico] at hM_eq2
      exact ⟨h0, by rw [hM_eq2, ← add_assoc, ← add_assoc]⟩
    have hstep_ineq : ∀ j : ℕ,
        ‖q‖ ^ j * M j - ‖q‖ ^ (j + 1) * M (j + 1) ≥
          ‖q ^ j • a (b ^ j)‖ +
            ‖((q - 1) / q) • (q ^ (j + 1) • a (b ^ (j + 1))) - q ^ j • a (b ^ j)‖ +
            ((1 - ‖q‖) / ‖q‖) * ‖q ^ (j + 1) • a (b ^ (j + 1))‖ - E_j j := fun j ↦ by
      set R_next : ℝ := ∑' m : ℕ, ‖a ((m + 2) * b ^ (j + 1))‖
      have hR_sum : Summable (fun m : ℕ ↦ ‖a ((m + 2) * b ^ (j + 1))‖) :=
        (summable_nat_add_iff 1).mpr (hM_sum (j + 1))
      have hE_sum : Summable (fun n : ℕ ↦ ‖T_term j n‖) := hT_norm.prod_factor j
      have hE_split : E_j j = ‖T_term j 0‖ + ∑' m : ℕ, ‖T_term j (m + 1)‖ :=
        hE_sum.tsum_eq_zero_add
      have h_n0 : ‖(q - 1) • a (b ^ (j + 1)) - a (b ^ j)‖ - (‖q‖ ^ j)⁻¹ * ‖T_term j 0‖ ≤
          ∑ k ∈ Finset.Ico 1 (b - 1), ‖a ((b - k) * b ^ j)‖ := by
        have hid0 : ∑ k ∈ Finset.Ico 1 (b - 1), a ((b - k) * b ^ j) =
            ((q - 1) • a (b ^ (j + 1)) - a (b ^ j)) + (q ^ j)⁻¹ • T_term j 0 := by
          dsimp only [T_term]
          rw [zero_add, mul_one, ← pow_succ', smul_smul, inv_mul_cancel₀ (pow_ne_zero j hq_ne),
            one_smul, show Finset.Ico 1 b = insert (b - 1) (Finset.Ico 1 (b - 1)) by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), Nat.sub_sub_self (by omega), one_mul]
          abel
        have htri := norm_add_le (∑ k ∈ Finset.Ico 1 (b - 1), a ((b - k) * b ^ j))
          (-((q ^ j)⁻¹ • T_term j 0))
        rw [hid0, add_neg_cancel_right, ← hid0, norm_neg, norm_smul, norm_inv, norm_pow] at htri
        exact (sub_le_iff_le_add.mpr htri).trans (norm_sum_le _ _)
      have h_tail_pt : ∀ m : ℕ,
          ‖q - 1‖ * ‖a ((m + 2) * b ^ (j + 1))‖ - (‖q‖ ^ j)⁻¹ * ‖T_term j (m + 1)‖ ≤
            ∑ k ∈ Finset.Ico 1 b, ‖a ((b * (m + 2) - k) * b ^ j)‖ := fun m ↦ by
        have hidm : (q - 1) • a ((m + 2) * b ^ (j + 1)) =
            (∑ k ∈ Finset.Ico 1 b, a ((b * (m + 2) - k) * b ^ j)) -
              (q ^ j)⁻¹ • T_term j (m + 1) := by
          dsimp only [T_term]
          rw [show m + 1 + 1 = m + 2 by ring, smul_smul, inv_mul_cancel₀ (pow_ne_zero j hq_ne),
            one_smul, show b * (m + 2) * b ^ j = (m + 2) * b ^ (j + 1) by rw [pow_succ']; ring]
          abel
        have htri := norm_sub_le (∑ k ∈ Finset.Ico 1 b, a ((b * (m + 2) - k) * b ^ j))
          ((q ^ j)⁻¹ • T_term j (m + 1))
        rw [← hidm, norm_smul, norm_smul, norm_inv, norm_pow] at htri
        exact sub_le_iff_le_add.mpr (htri.trans (add_le_add (norm_sum_le _ _) le_rfl))
      have h_tail_sum :
          ‖q - 1‖ * R_next - (‖q‖ ^ j)⁻¹ * ∑' m : ℕ, ‖T_term j (m + 1)‖ ≤
            ∑' m : ℕ, ∑ k ∈ Finset.Ico 1 b, ‖a ((b * (m + 2) - k) * b ^ j)‖ := by
        have hts := ((hR_sum.mul_left ‖q - 1‖).sub
          (((summable_nat_add_iff 1).mpr hE_sum).mul_left (‖q‖ ^ j)⁻¹)).tsum_le_tsum
            h_tail_pt (by simpa [add_assoc] using (summable_nat_add_iff 1).mpr (hIco_sum j))
        rwa [(hR_sum.mul_left _).tsum_sub (((summable_nat_add_iff 1).mpr hE_sum).mul_left _),
          tsum_mul_left, tsum_mul_left] at hts
      have hM_next := (hM_split (j + 1)).1
      have hM_cur := (hM_split j).2
      have hgap : ‖q‖ * R_next ≤ R_next + ‖q - 1‖ * R_next := by
        have htri_q : ‖q‖ ≤ 1 + ‖q - 1‖ := by
          simpa [add_sub_cancel] using norm_add_le (1 : 𝕜) (q - 1)
        simpa [add_mul] using mul_le_mul_of_nonneg_right htri_q (tsum_nonneg fun _ ↦ norm_nonneg _)
      have hqM : ‖q‖ * M (j + 1) = ‖q‖ * ‖a (b ^ (j + 1))‖ + ‖q‖ * R_next := by
        rw [hM_next, mul_add]
      have hE_mul : (‖q‖ ^ j)⁻¹ * E_j j =
          (‖q‖ ^ j)⁻¹ * ‖T_term j 0‖ + (‖q‖ ^ j)⁻¹ * ∑' m : ℕ, ‖T_term j (m + 1)‖ := by
        rw [hE_split, mul_add]
      have hdiff : ‖a (b ^ j)‖ + ‖(q - 1) • a (b ^ (j + 1)) - a (b ^ j)‖ +
          (1 - ‖q‖) * ‖a (b ^ (j + 1))‖ - (‖q‖ ^ j)⁻¹ * E_j j ≤ M j - ‖q‖ * M (j + 1) := by
        have hsum_le := add_le_add h_n0 h_tail_sum
        rw [hM_cur, hqM, hM_next, hE_mul]
        exact sub_nonneg.mp
          ((add_nonneg (sub_nonneg.mpr hgap) (sub_nonneg.mpr hsum_le)).trans_eq (by ring))
      have hmul_q := mul_le_mul_of_nonneg_left hdiff (pow_nonneg hq_pos.le j)
      have hmul_rhs : ‖q‖ ^ j * (M j - ‖q‖ * M (j + 1)) =
          ‖q‖ ^ j * M j - ‖q‖ ^ (j + 1) * M (j + 1) := by
        rw [mul_sub, ← mul_assoc, ← pow_succ]
      have hE_cancel : ‖q‖ ^ j * ((‖q‖ ^ j)⁻¹ * E_j j) = E_j j := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hq_pos.ne'), one_mul]
      rw [hmul_rhs, mul_sub, mul_add, mul_add, hE_cancel] at hmul_q
      have h1 : ‖q‖ ^ j * ‖a (b ^ j)‖ = ‖q ^ j • a (b ^ j)‖ := by rw [norm_smul, norm_pow]
      have h2 : ‖q‖ ^ j * ‖(q - 1) • a (b ^ (j + 1)) - a (b ^ j)‖ =
          ‖((q - 1) / q) • (q ^ (j + 1) • a (b ^ (j + 1))) - q ^ j • a (b ^ j)‖ := by
        rw [← norm_pow q j, ← norm_smul, smul_sub, smul_smul, smul_smul,
          show q ^ j * (q - 1) = (q - 1) / q * q ^ (j + 1) by rw [pow_succ']; field_simp [hq_ne]]
      have h3 : ‖q‖ ^ j * ((1 - ‖q‖) * ‖a (b ^ (j + 1))‖) =
          ((1 - ‖q‖) / ‖q‖) * ‖q ^ (j + 1) • a (b ^ (j + 1))‖ := by
        rw [norm_smul, norm_pow q (j + 1), pow_succ' ‖q‖ j]; field_simp [hq_pos.ne']
      rw [h1, h2, h3] at hmul_q
      exact hmul_q
    let g : ℕ → ℝ := fun j ↦ ‖q ^ j • a (b ^ j)‖ +
      ‖((q - 1) / q) • (q ^ (j + 1) • a (b ^ (j + 1))) - q ^ j • a (b ^ j)‖ +
      ((1 - ‖q‖) / ‖q‖) * ‖q ^ (j + 1) • a (b ^ (j + 1))‖
    have hg_lim : Tendsto g atTop (𝓝 ((2 / ‖q‖) * ‖L‖)) := by
      have hX1 := hlim.comp (tendsto_add_atTop_nat 1)
      have hlim_eq : ‖L‖ + ‖((q - 1) / q) • L - L‖ + ((1 - ‖q‖) / ‖q‖) * ‖L‖ =
          (2 / ‖q‖) * ‖L‖ := by
        have hsub : ((q - 1) / q) • L - L = (-1 / q) • L := by
          nth_rw 2 [← one_smul 𝕜 L]
          rw [← sub_smul, show (q - 1) / q - 1 = -1 / q by field_simp [hq_ne]; ring]
        rw [hsub, norm_smul, norm_div, norm_neg, norm_one]; field_simp [hq_pos.ne']; ring
      have hg_t := ((hlim.norm.add
        (((tendsto_const_nhds (x := (q - 1) / q)).smul hX1).sub hlim).norm).add
        ((tendsto_const_nhds (x := (1 - ‖q‖) / ‖q‖)).mul hX1.norm))
      rw [hlim_eq] at hg_t
      exact hg_t
    have hL_half : ‖L‖ / ‖q‖ < (2 / ‖q‖) * ‖L‖ := by
      rw [show (2 / ‖q‖) * ‖L‖ = ‖L‖ / ‖q‖ + ‖L‖ / ‖q‖ by ring]
      exact lt_add_of_pos_right _ (div_pos hL_pos hq_pos)
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hg_lim.eventually (Ici_mem_nhds hL_half))
    have htel : ∀ K : ℕ, ∑ j ∈ Finset.Ico J₀ (J₀ + K),
        (‖q‖ ^ j * M j - ‖q‖ ^ (j + 1) * M (j + 1)) =
        ‖q‖ ^ J₀ * M J₀ - ‖q‖ ^ (J₀ + K) * M (J₀ + K) := fun K ↦ by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right J₀ K), ih]; ring
    obtain ⟨K, hK⟩ := exists_nat_gt ((‖q‖ ^ J₀ * M J₀ + ∑' j : ℕ, E_j j) / (‖L‖ / ‖q‖))
    have hsum_ge : ∑ j ∈ Finset.Ico J₀ (J₀ + K), (g j - E_j j) ≤
        ‖q‖ ^ J₀ * M J₀ - ‖q‖ ^ (J₀ + K) * M (J₀ + K) :=
      (Finset.sum_le_sum fun j _ ↦ hstep_ineq j).trans_eq (htel K)
    have hMJ_nonneg : 0 ≤ ‖q‖ ^ (J₀ + K) * M (J₀ + K) :=
      mul_nonneg (pow_nonneg hq_pos.le _) (tsum_nonneg fun _ ↦ norm_nonneg _)
    have hE_fin : ∑ j ∈ Finset.Ico J₀ (J₀ + K), E_j j ≤ ∑' j : ℕ, E_j j :=
      hT_norm.prod.sum_le_tsum _ fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _
    have hg_fin : (K : ℝ) * (‖L‖ / ‖q‖) ≤ ∑ j ∈ Finset.Ico J₀ (J₀ + K), g j := by
      calc
        (K : ℝ) * (‖L‖ / ‖q‖) = ∑ _j ∈ Finset.Ico J₀ (J₀ + K), (‖L‖ / ‖q‖) := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Ico J₀ (J₀ + K), g j :=
          Finset.sum_le_sum fun j hj ↦ hJ₀ j (Finset.mem_Ico.mp hj).1
    have hK' : ‖q‖ ^ J₀ * M J₀ + ∑' j : ℕ, E_j j < (K : ℝ) * (‖L‖ / ‖q‖) :=
      (div_lt_iff₀ (div_pos hL_pos hq_pos)).mp hK
    have hcontra : ‖q‖ ^ J₀ * M J₀ + ∑' j : ℕ, E_j j < ‖q‖ ^ J₀ * M J₀ + ∑' j : ℕ, E_j j :=
      calc ‖q‖ ^ J₀ * M J₀ + ∑' j : ℕ, E_j j
          < (K : ℝ) * (‖L‖ / ‖q‖) := hK'
        _ ≤ ∑ j ∈ Finset.Ico J₀ (J₀ + K), g j := hg_fin
        _ = (∑ j ∈ Finset.Ico J₀ (J₀ + K), (g j - E_j j)) +
              ∑ j ∈ Finset.Ico J₀ (J₀ + K), E_j j := by
              rw [Finset.sum_sub_distrib, sub_add_cancel]
        _ ≤ (‖q‖ ^ J₀ * M J₀ - ‖q‖ ^ (J₀ + K) * M (J₀ + K)) + ∑' j : ℕ, E_j j :=
              add_le_add hsum_ge hE_fin
        _ ≤ ‖q‖ ^ J₀ * M J₀ + ∑' j : ℕ, E_j j :=
              add_le_add (sub_le_self _ hMJ_nonneg) le_rfl
    exact lt_irrefl _ hcontra

/-- Unconditional arbitrary-base (`b ≥ 2`) real additive `q`-multisection with zero extra
boundary hypothesis. -/
theorem hasSum_qMultisection_real {b : ℕ} (hb : 2 ≤ b) (q : ℝ) (a : ℕ → ℝ) {S T : ℝ}
    (ha : HasSum (fun m : ℕ ↦ a (m + 1)) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 *
      ((∑ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) -
        (q - 1) * a (b * (p.2 + 1) * b ^ p.1))) T) :
    T = S :=
  (hasSum_qMultisection_of_summable_norm hb q a ha ha.summable.norm hT hT.summable.norm).2

/-- Unconditional arbitrary-base (`b ≥ 2`) complex additive `q`-multisection with zero extra
boundary hypothesis. -/
theorem hasSum_qMultisection_complex {b : ℕ} (hb : 2 ≤ b) (q : ℂ) (a : ℕ → ℂ) {S T : ℂ}
    (ha : HasSum (fun m : ℕ ↦ a (m + 1)) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 *
      ((∑ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) -
        (q - 1) * a (b * (p.2 + 1) * b ^ p.1))) T) :
    T = S :=
  (hasSum_qMultisection_of_summable_norm hb q a ha ha.summable.norm hT hT.summable.norm).2

private lemma hasSum_log_qMultisection_pos {b : ℕ} (hb : 2 ≤ b) (q : ℝ) (f : ℕ → ℝ)
    (hf : ∀ m, 1 ≤ m → 0 < f m) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (haP : HasProd (fun m : ℕ ↦ f (m + 1)) P)
    (haQ : HasProd (fun p : ℕ × ℕ ↦
      ((∏ k ∈ Finset.Ico 1 b, f ((b * (p.2 + 1) - k) * b ^ p.1)) /
        f (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) Q) :
    HasSum (fun m : ℕ ↦ Real.log (f (m + 1))) (Real.log P) ∧
      HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 *
        ((∑ k ∈ Finset.Ico 1 b, Real.log (f ((b * (p.2 + 1) - k) * b ^ p.1))) -
          (q - 1) * Real.log (f (b * (p.2 + 1) * b ^ p.1)))) (Real.log Q) := by
  have hc_pos : ∀ (p : ℕ × ℕ) (k : ℕ), k ∈ Finset.Ico 1 b →
      0 < f ((b * (p.2 + 1) - k) * b ^ p.1) := fun p k hk ↦ hf _ (Nat.mul_pos
    (Nat.sub_pos_of_lt ((Finset.mem_Ico.mp hk).2.trans_le
      (Nat.le_mul_of_pos_right b (Nat.succ_pos _)))) (Nat.pow_pos (by omega)))
  have hd_pos : ∀ p : ℕ × ℕ, 0 < f (b * (p.2 + 1) * b ^ p.1) := fun p ↦
    hf _ (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.pow_pos (by omega)))
  have hT_pos : ∀ p : ℕ × ℕ,
      0 < ((∏ k ∈ Finset.Ico 1 b, f ((b * (p.2 + 1) - k) * b ^ p.1)) /
        f (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1) := fun p ↦
    Real.rpow_pos_of_pos (div_pos (Finset.prod_pos fun k hk ↦ hc_pos p k hk)
      (Real.rpow_pos_of_pos (hd_pos p) _)) _
  have hS : HasSum (fun m : ℕ ↦ Real.log (f (m + 1))) (Real.log P) :=
    ((Real.continuousAt_log hP.ne').tendsto.comp haP).congr fun _ ↦
      Real.log_prod fun m _ ↦ (hf (m + 1) (Nat.succ_pos m)).ne'
  have hT0 : HasSum (fun p : ℕ × ℕ ↦ Real.log (((∏ k ∈ Finset.Ico 1 b,
      f ((b * (p.2 + 1) - k) * b ^ p.1)) / f (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1)))
      (Real.log Q) :=
    ((Real.continuousAt_log hQ.ne').tendsto.comp haQ).congr fun _ ↦
      Real.log_prod fun p _ ↦ (hT_pos p).ne'
  refine ⟨hS, hT0.congr_fun fun p ↦ ?_⟩
  have hprod_pos := Finset.prod_pos (s := Finset.Ico 1 b) fun k hk ↦ hc_pos p k hk
  rw [Real.log_rpow (div_pos hprod_pos (Real.rpow_pos_of_pos (hd_pos p) _)),
    Real.log_div hprod_pos.ne' (Real.rpow_pos_of_pos (hd_pos p) _).ne',
    Real.log_prod fun k hk ↦ (hc_pos p k hk).ne', Real.log_rpow (hd_pos p), mul_comm]

/-- Unconditional arbitrary-base (`b ≥ 2`) positive-real multiplicative `q`-multisection with
zero extra boundary hypothesis. -/
theorem hasProd_qMultisection_posReal {b : ℕ} (hb : 2 ≤ b) (q : ℝ) (a : ℕ → ℝ)
    (ha : ∀ m, 1 ≤ m → 0 < a m) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (haP : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (haQ : HasProd (fun p : ℕ × ℕ ↦
      ((∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) /
        a (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) Q) :
    Q = P :=
  have ⟨hS, hT⟩ := hasSum_log_qMultisection_pos hb q a ha hP hQ haP haQ
  Real.log_injOn_pos hQ hP (hasSum_qMultisection_real hb q (fun m ↦ Real.log (a m)) hS hT)

/-- Unconditional branch-safe arbitrary-base (`b ≥ 2`) complex multiplicative `q`-multisection
with zero extra boundary hypothesis. -/
theorem hasProd_qMultisection_complex {b : ℕ} (hb : 2 ≤ b) (q : ℂ) (a : ℕ → ℂ)
    (ha : ∀ m, 1 ≤ m → a m ≠ 0) {S T : ℂ}
    (hS : HasSum (fun m : ℕ ↦ Complex.log (a (m + 1))) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 *
      ((∑ k ∈ Finset.Ico 1 b, Complex.log (a ((b * (p.2 + 1) - k) * b ^ p.1))) -
        (q - 1) * Complex.log (a (b * (p.2 + 1) * b ^ p.1)))) T) :
    T = S ∧ HasProd (fun m : ℕ ↦ a (m + 1)) (Complex.exp S) ∧
      HasProd (fun p : ℕ × ℕ ↦
        (∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1) ^ (q ^ p.1)) *
          a (b * (p.2 + 1) * b ^ p.1) ^ (-(q - 1) * q ^ p.1)) (Complex.exp S) :=
  hasProd_qMultisection_complex_of_tendsto hb q a ha hS hT
    (hasSum_qMultisection_of_summable_norm hb q (fun m ↦ Complex.log (a m))
      hS hS.summable.norm hT hT.summable.norm).1

private lemma tendsto_basePow_one {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {b : ℕ} (hb : 2 ≤ b) {a : ℕ → G} {P : G}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    Tendsto (fun K : ℕ ↦ a (b ^ K)) atTop (𝓝 1) := by
  have ha1 : Tendsto (fun m : ℕ ↦ a (m + 1)) atTop (𝓝 1) :=
    Nat.cofinite_eq_atTop ▸ ha.multipliable.tendsto_cofinite_one
  have hpow : Tendsto (fun K : ℕ ↦ b ^ K - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ (tendsto_atTop_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < b)) (N + 1)).imp fun K₀ hK₀ K hK ↦ by
        have := hK₀ K hK; omega
  exact (ha1.comp hpow).congr fun K ↦ by
    dsimp only [Function.comp_def]; rw [Nat.sub_add_cancel (Nat.pow_pos (by omega))]

/-- Unconditional arbitrary-base (`b ≥ 2`) multiplicative `q`-multisection in `ℝˣ` for any
integer parameter `q : ℤ` with zero extra boundary hypothesis. -/
theorem hasProd_qMultisection_real_units {b : ℕ} (hb : 2 ≤ b) (q : ℤ) (a : ℕ → ℝˣ) {P Q : ℝˣ}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (hQ : HasProd (fun p : ℕ × ℕ ↦
      ((∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) /
        a (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) Q) :
    Q = P := by
  let f : ℝˣ →* ℝ :=
    { toFun := fun u ↦ |(u : ℝ)|
      map_one' := by simp
      map_mul' := fun x y ↦ abs_mul (x : ℝ) (y : ℝ) }
  have hf_cont : Continuous f := continuous_abs.comp Units.continuous_val
  have hf_zpow : ∀ (u : ℝˣ) (z : ℤ), f (u ^ z) = (f u) ^ (z : ℝ) := fun u z ↦ by
    change |((u ^ z : ℝˣ) : ℝ)| = |(u : ℝ)| ^ (z : ℝ)
    rw [Units.val_zpow_eq_zpow_val, abs_zpow, Real.rpow_intCast]
  have hf_div : ∀ u v : ℝˣ, f (u / v) = f u / f v := fun u v ↦ by
    change |((u / v : ℝˣ) : ℝ)| = |(u : ℝ)| / |(v : ℝ)|
    rw [Units.val_div_eq_div_val, abs_div]
  have hQ_abs : HasProd (fun p : ℕ × ℕ ↦
      ((∏ k ∈ Finset.Ico 1 b, f (a ((b * (p.2 + 1) - k) * b ^ p.1))) /
        f (a (b * (p.2 + 1) * b ^ p.1)) ^ ((q : ℝ) - 1)) ^ ((q : ℝ) ^ p.1)) (f Q) :=
    (hQ.map f hf_cont).congr_fun fun p ↦ by
      rw [Function.comp_apply, hf_zpow, hf_div, hf_zpow, map_prod f]
      push_cast; rfl
  have ⟨hS, hT⟩ := hasSum_log_qMultisection_pos hb (q : ℝ) (fun m ↦ f (a m))
    (fun m _ ↦ abs_pos.mpr (a m).ne_zero) (abs_pos.mpr P.ne_zero) (abs_pos.mpr Q.ne_zero)
    (ha.map f hf_cont) hQ_abs
  have hbd_log := (hasSum_qMultisection_of_summable_norm hb (q : ℝ)
    (fun m ↦ Real.log (f (a m))) hS hS.summable.norm hT hT.summable.norm).1
  have hbd_abs : Tendsto (fun K : ℕ ↦ f (a (b ^ K) ^ (q ^ K))) atTop (𝓝 1) := by
    refine (hbd_log.rexp.congr fun K ↦ ?_).trans (by simp)
    dsimp only [Function.comp_def, smul_eq_mul]
    rw [mul_comm, ← Real.rpow_def_of_pos (show 0 < f (a (b ^ K)) from
        abs_pos.mpr (a (b ^ K)).ne_zero),
      show ((q : ℝ) ^ K) = (((q ^ K : ℤ) : ℝ)) by push_cast; rfl, ← hf_zpow]
  have hpos_ev : ∀ᶠ K in atTop, 0 < (a (b ^ K) : ℝ) :=
    (Units.continuous_val.continuousAt.tendsto.comp
      (tendsto_basePow_one hb ha)).eventually (Ioi_mem_nhds zero_lt_one)
  have hbd : Tendsto (fun K : ℕ ↦ a (b ^ K) ^ (q ^ K)) atTop (𝓝 1) :=
    Units.isEmbedding_val₀.tendsto_nhds_iff.mpr (hbd_abs.congr' (hpos_ev.mono fun K hK ↦ by
      change |((a (b ^ K) ^ (q ^ K) : ℝˣ) : ℝ)| = (a (b ^ K) ^ (q ^ K) : ℝˣ)
      rw [Units.val_zpow_eq_zpow_val, abs_of_pos (zpow_pos hK _)]))
  exact hasProd_qMultisection_int hb q a ha hQ hbd

/-- Unconditional arbitrary-base (`b ≥ 2`) multiplicative `q`-multisection in any Hausdorff
commutative topological group for `q ∈ {-1, 0, 1}` (`q.natAbs ≤ 1`). -/
theorem hasProd_qMultisection_group_of_natAbs_le_one {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {b : ℕ} (hb : 2 ≤ b) {q : ℤ}
    (hq : q.natAbs ≤ 1) (a : ℕ → G) {P Q : G}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (hQ : HasProd (fun p : ℕ × ℕ ↦
      ((∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) /
        a (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) Q) :
    Q = P := by
  refine hasProd_qMultisection_int hb q a ha hQ ?_
  have hcases : q = 0 ∨ q = 1 ∨ q = -1 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ by
      dsimp only; rw [zero_pow (by omega), zpow_zero]⟩)
  · exact (tendsto_basePow_one hb ha).congr fun K ↦ by rw [one_pow, zpow_one]
  · have hlim := tendsto_basePow_one hb ha
    have hlim_inv : Tendsto (fun K : ℕ ↦ (a (b ^ K))⁻¹) atTop (𝓝 1) := by simpa using hlim.inv
    refine Filter.tendsto_iff_forall_eventually_mem.mpr fun U hU ↦ ?_
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hlim hU)
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hlim_inv hU)
    refine eventually_atTop.mpr ⟨max K₁ K₂, fun K hK ↦ ?_⟩
    rcases Nat.even_or_odd K with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]
      rw [pow_mul (-1 : ℤ) 2 k, show ((-1 : ℤ) ^ 2) = 1 by decide, one_pow, zpow_one]
      exact hK₁ (2 * k) (by omega)
    · rw [pow_succ (-1 : ℤ) (2 * k), pow_mul (-1 : ℤ) 2 k,
        show ((-1 : ℤ) ^ 2) = 1 by decide, one_pow, one_mul, zpow_neg_one]
      exact hK₂ (2 * k + 1) (le_of_max_le_right hK)

end UnconditionalQMultisection

section Prop2_1_AndExamples

/-- Proposition 2.1 (integer `q` in a Hausdorff commutative topological group): base-$2$
`q`-multisection product identity. -/
theorem prop2_1_int {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (q : ℤ) (a : ℕ → G) {P Q : G}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (hQ : HasProd (fun p : ℕ × ℕ ↦
      (a ((2 * p.2 + 1) * 2 ^ p.1) / a ((2 * p.2 + 2) * 2 ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) Q) :
    Q = P :=
  hasProd_qMultisection_baseTwo_int q a ha hQ

/-- Proposition 2.1 (positive real): base-$2$ `q`-multisection product identity for `q : ℝ`. -/
theorem prop2_1_posReal (q : ℝ) (a : ℕ → ℝ) (ha : ∀ m, 1 ≤ m → 0 < a m) {P Q : ℝ}
    (hP : 0 < P) (hQ : 0 < Q)
    (haP : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (haQ : HasProd (fun p : ℕ × ℕ ↦
      (a ((2 * p.2 + 1) * 2 ^ p.1) / a ((2 * p.2 + 2) * 2 ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) Q) :
    Q = P :=
  hasProd_qMultisection_baseTwo_posReal q a ha hP hQ haP haQ

/-- Proposition 2.1 (complex, branch-safe): base-$2$ `q`-multisection product identity for
`q : ℂ`. -/
theorem prop2_1_complex (q : ℂ) (a : ℕ → ℂ) (ha : ∀ m, 1 ≤ m → a m ≠ 0) {S T : ℂ}
    (hS : HasSum (fun m : ℕ ↦ Complex.log (a (m + 1))) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 *
      (Complex.log (a ((2 * p.2 + 1) * 2 ^ p.1)) -
        (q - 1) * Complex.log (a ((2 * p.2 + 2) * 2 ^ p.1)))) T) :
    T = S ∧ HasProd (fun m : ℕ ↦ a (m + 1)) (Complex.exp S) ∧
      HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ (q ^ p.1) *
        a ((2 * p.2 + 2) * 2 ^ p.1) ^ (-(q - 1) * q ^ p.1)) (Complex.exp S) :=
  hasProd_qMultisection_baseTwo_complex q a ha hS hT

/-- Proposition 2.1 (series version): base-$2$ additive `q`-multisection identity. -/
theorem prop2_1_series {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (q : 𝕜) (b : ℕ → E) {S T : E}
    (hb : HasSum (fun m : ℕ ↦ b (m + 1)) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 •
      (b ((2 * p.2 + 1) * 2 ^ p.1) - (q - 1) • b ((2 * p.2 + 2) * 2 ^ p.1))) T) :
    T = S :=
  hasSum_qMultisection_baseTwo q b hb hT

/-- Example 2.1.1 (`q = 0`): Proposition 2.1 at `q = 0` collapses to the two-term dissection
identity `\prod_{n \ge 1} a_{2n-1} a_{2n} = \prod_{m \ge 1} a_m`. -/
theorem ex2_1_1_qZero {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (a : ℕ → G) {P : G}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    HasProd (fun p : ℕ × ℕ ↦
      (a ((2 * p.2 + 1) * 2 ^ p.1) /
        a ((2 * p.2 + 2) * 2 ^ p.1) ^ ((0 : ℤ) - 1)) ^ ((0 : ℤ) ^ p.1)) P ∧
      HasProd (fun n : ℕ ↦ a (2 * n + 1) * a (2 * n + 2)) P := by
  have hdis := hasProd_dissection_two ha
  refine ⟨?_, hdis⟩
  let e : ℕ × ℕ ≃ ℕ ⊕ (ℕ × ℕ) :=
    { toFun := fun p ↦ match p.1 with | 0 => Sum.inl p.2 | j + 1 => Sum.inr (j, p.2)
      invFun := Sum.elim (fun n ↦ (0, n)) fun p ↦ (p.1 + 1, p.2)
      left_inv := fun p ↦ by rcases p with ⟨_ | j, n⟩ <;> rfl
      right_inv := fun x ↦ by rcases x with n | ⟨j, n⟩ <;> rfl }
  have hcomb : HasProd (fun x : ℕ ⊕ (ℕ × ℕ) ↦
      (fun p : ℕ × ℕ ↦ (a ((2 * p.2 + 1) * 2 ^ p.1) /
        a ((2 * p.2 + 2) * 2 ^ p.1) ^ ((0 : ℤ) - 1)) ^ ((0 : ℤ) ^ p.1))
        (e.symm x)) (P * 1) := by
    refine HasProd.sum ?_ ?_
    · refine hdis.congr_fun fun n ↦ ?_
      change (a ((2 * n + 1) * 2 ^ 0) / a ((2 * n + 2) * 2 ^ 0) ^ ((0 : ℤ) - 1)) ^ ((0 : ℤ) ^ 0) = _
      simp only [pow_zero, mul_one, zero_sub, zpow_one, zpow_neg_one, div_inv_eq_mul]
    · refine (hasProd_one : HasProd (fun _ : ℕ × ℕ ↦ (1 : G)) 1).congr_fun fun p ↦ ?_
      change (a ((2 * p.2 + 1) * 2 ^ (p.1 + 1)) /
        a ((2 * p.2 + 2) * 2 ^ (p.1 + 1)) ^ ((0 : ℤ) - 1)) ^ ((0 : ℤ) ^ (p.1 + 1)) = 1
      rw [zero_pow (Nat.succ_ne_zero p.1), zpow_zero]
  rw [mul_one] at hcomb
  exact e.symm.hasProd_iff.mp hcomb

private lemma hasProd_qOne_tail_of_ge {G : Type*} [CommGroup G] [UniformSpace G]
    [IsUniformGroup G] [CompleteSpace G] {b : ℕ} (hb : 2 ≤ b) (a : ℕ → G) {P : G}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    HasProd (fun p : ℕ × ℕ ↦
      ∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ (p.1 + 1)))
      (∏' m : ℕ, a (b * (m + 1))) := by
  have hinj : Function.Injective (fun m : ℕ ↦ b * (m + 1) - 1) := fun m₁ m₂ h ↦ by
    have h₁ : 1 ≤ b * (m₁ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
    have h₂ : 1 ≤ b * (m₂ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
    have heq : b * (m₁ + 1) = b * (m₂ + 1) := by
      have h' := congrArg (· + 1) h; rwa [Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂] at h'
    have := Nat.eq_of_mul_eq_mul_left (by omega) heq; omega
  have hmult : Multipliable (fun m : ℕ ↦ a (b * (m + 1))) :=
    (ha.multipliable.comp_injective hinj).congr fun m ↦ by
      dsimp only [Function.comp_def]
      rw [Nat.sub_add_cancel (Nat.mul_pos (by omega) (Nat.succ_pos _))]
  exact ((hasProd_odd_times_base_pow hb
    (a := fun m ↦ a (b * m)) hmult.hasProd).2).congr_fun fun p ↦
      Finset.prod_congr rfl fun k _ ↦ by congr 1; rw [pow_succ']; ring

/-- Example 2.1.2 (`q = 1`, `\eqref{eq:X4}`): the `q = 1` base-$2$ multisection yields both
`\prod_{j \ge 0, n \ge 1} a_{(2n-1) \cdot 2^j} = \prod_{m \ge 1} a_m` and
`\prod_{j \ge 1, n \ge 1} a_{(2n-1) \cdot 2^j} = \prod_{n \ge 1} a_{2n}`. -/
theorem ex2_1_2_qOne {G : Type*} [CommGroup G] [UniformSpace G] [IsUniformGroup G]
    [CompleteSpace G] (a : ℕ → G) {P : G}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1)) P ∧
      HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ (p.1 + 1)))
        (∏' n : ℕ, a (2 * (n + 1))) := by
  have hIco : Finset.Ico 1 2 = {1} := by decide
  exact ⟨by simpa [hIco, mul_add] using (hasProd_odd_times_base_pow
      (b := 2) (by decide) ha).2,
    by simpa [hIco, mul_add] using hasProd_qOne_tail_of_ge (b := 2) (by decide) a ha⟩

/-- Example 2.1.3 (`q = -1`): Proposition 2.1 at `q = -1` pairs even and odd `j` to yield
`\prod_{j \ge 0, n \ge 1} (a_{(2n-1)2^{2j}} a_{2n \cdot 2^{2j}}^2) /
(a_{(2n-1)2^{2j+1}} a_{2n \cdot 2^{2j+1}}^2) = \prod_{m \ge 1} a_m`. -/
theorem ex2_1_3_qNegOne {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (a : ℕ → G) {P Q : G}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (hQ : HasProd (fun p : ℕ × ℕ ↦
      (a ((2 * p.2 + 1) * 2 ^ p.1) * a ((2 * p.2 + 2) * 2 ^ p.1) ^ 2) ^ ((-1 : ℤ) ^ p.1)) Q) :
    Q = P ∧ HasProd (fun p : ℕ × ℕ ↦
      (a ((2 * p.2 + 1) * 2 ^ (2 * p.1)) * a ((2 * p.2 + 2) * 2 ^ (2 * p.1)) ^ 2) /
        (a ((2 * p.2 + 1) * 2 ^ (2 * p.1 + 1)) *
          a ((2 * p.2 + 2) * 2 ^ (2 * p.1 + 1)) ^ 2)) P := by
  have hQ' : HasProd (fun p : ℕ × ℕ ↦ (a ((2 * p.2 + 1) * 2 ^ p.1) /
      a ((2 * p.2 + 2) * 2 ^ p.1) ^ ((-1 : ℤ) - 1)) ^ ((-1 : ℤ) ^ p.1)) Q :=
    hQ.congr_fun fun p ↦ by rw [show (-1 : ℤ) - 1 = -(2 : ℤ) by decide, zpow_neg, div_inv_eq_mul,
      zpow_two, sq]
  have hQP := hasProd_qMultisection_baseTwo_int (-1 : ℤ) a ha hQ'
  refine ⟨hQP, ?_⟩; subst hQP
  let e : (ℕ × ℕ) × Fin 2 ≃ ℕ × ℕ :=
    { toFun := fun q ↦ (2 * q.1.1 + q.2.1, q.1.2)
      invFun := fun p ↦ ((p.1 / 2, p.2), ⟨p.1 % 2, Nat.mod_lt p.1 two_pos⟩)
      left_inv := fun ⟨⟨j, n⟩, ⟨k, hk⟩⟩ ↦ Prod.ext (Prod.ext (by
        dsimp only; rw [Nat.mul_add_div two_pos, Nat.div_eq_of_lt hk, add_zero]) rfl)
        (Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]))
      right_inv := fun ⟨j, n⟩ ↦ Prod.ext (Nat.div_add_mod j 2) rfl }
  refine (e.hasProd_iff.mpr hQ).prod_fiberwise fun p ↦ ?_
  have hfin := hasProd_fintype (fun k : Fin 2 ↦
    (a ((2 * p.2 + 1) * 2 ^ (2 * p.1 + k.1)) *
      a ((2 * p.2 + 2) * 2 ^ (2 * p.1 + k.1)) ^ 2) ^ ((-1 : ℤ) ^ (2 * p.1 + k.1)))
  rw [Fin.prod_univ_two] at hfin
  have hsq : ((-1 : ℤ) ^ (2 * p.1)) = 1 := by
    rw [pow_mul, show ((-1 : ℤ) ^ 2) = 1 by decide, one_pow]
  have hsucc : ((-1 : ℤ) ^ (2 * p.1 + 1)) = -1 := by rw [pow_succ, hsq, one_mul]
  have hlim : (a ((2 * p.2 + 1) * 2 ^ (2 * p.1 + (0 : Fin 2).1)) *
      a ((2 * p.2 + 2) * 2 ^ (2 * p.1 + (0 : Fin 2).1)) ^ 2) ^
      ((-1 : ℤ) ^ (2 * p.1 + (0 : Fin 2).1)) *
      (a ((2 * p.2 + 1) * 2 ^ (2 * p.1 + (1 : Fin 2).1)) *
      a ((2 * p.2 + 2) * 2 ^ (2 * p.1 + (1 : Fin 2).1)) ^ 2) ^
      ((-1 : ℤ) ^ (2 * p.1 + (1 : Fin 2).1)) =
      (a ((2 * p.2 + 1) * 2 ^ (2 * p.1)) * a ((2 * p.2 + 2) * 2 ^ (2 * p.1)) ^ 2) /
        (a ((2 * p.2 + 1) * 2 ^ (2 * p.1 + 1)) *
          a ((2 * p.2 + 2) * 2 ^ (2 * p.1 + 1)) ^ 2) := by
    simp only [Fin.val_zero, Fin.val_one, add_zero, hsq, hsucc, zpow_one, zpow_neg_one,
      ← div_eq_mul_inv]
  rwa [hlim] at hfin

private lemma prod_ico_three {α : Type*} [CommMonoid α] (f : ℕ → α) (n j : ℕ) :
    ∏ k ∈ Finset.Ico 1 3, f ((3 * (n + 1) - k) * 3 ^ j) =
      f ((3 * n + 2) * 3 ^ j) * f ((3 * n + 1) * 3 ^ j) := by
  rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.prod_pair (by decide)]
  simp only [mul_add, mul_one, show 3 * n + 3 - 1 = 3 * n + 2 by omega,
    show 3 * n + 3 - 2 = 3 * n + 1 by omega]

/-- Corollary 2.1.1 (base-$3$ complex `q`-multisection, general `q : ℂ`): branch-safe
unconditional identity with zero extra boundary hypothesis. -/
theorem cor2_1_1_complex (q : ℂ) (a : ℕ → ℂ) (ha : ∀ m, 1 ≤ m → a m ≠ 0) {S T : ℂ}
    (hS : HasSum (fun m : ℕ ↦ Complex.log (a (m + 1))) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 *
      (Complex.log (a ((3 * p.2 + 2) * 3 ^ p.1)) +
        Complex.log (a ((3 * p.2 + 1) * 3 ^ p.1)) -
        (q - 1) * Complex.log (a ((3 * p.2 + 3) * 3 ^ p.1)))) T) :
    T = S ∧ HasProd (fun m : ℕ ↦ a (m + 1)) (Complex.exp S) ∧
      HasProd (fun p : ℕ × ℕ ↦
        (a ((3 * p.2 + 2) * 3 ^ p.1) ^ (q ^ p.1) *
          a ((3 * p.2 + 1) * 3 ^ p.1) ^ (q ^ p.1)) *
          a ((3 * p.2 + 3) * 3 ^ p.1) ^ (-(q - 1) * q ^ p.1)) (Complex.exp S) := by
  have hT' : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 *
      ((∑ k ∈ Finset.Ico 1 3, Complex.log (a ((3 * (p.2 + 1) - k) * 3 ^ p.1))) -
        (q - 1) * Complex.log (a (3 * (p.2 + 1) * 3 ^ p.1)))) T := by
    refine hT.congr_fun fun p ↦ ?_
    have hsum := @prod_ico_three (Multiplicative ℂ) _
      (fun m ↦ Multiplicative.ofAdd (Complex.log (a m))) p.2 p.1
    change ∑ k ∈ Finset.Ico 1 3, Complex.log (a ((3 * (p.2 + 1) - k) * 3 ^ p.1)) =
        Complex.log (a ((3 * p.2 + 2) * 3 ^ p.1)) +
          Complex.log (a ((3 * p.2 + 1) * 3 ^ p.1)) at hsum
    rw [hsum, show 3 * (p.2 + 1) = 3 * p.2 + 3 by ring]
  have h := hasProd_qMultisection_complex (b := 3) (by decide) q a ha hS hT'
  exact ⟨h.1, h.2.1, h.2.2.congr_fun fun p ↦ by
    rw [prod_ico_three (fun m ↦ a m ^ (q ^ p.1)) p.2 p.1, show 3 * (p.2 + 1) = 3 * p.2 + 3 by ring]⟩

/-- Corollary 2.1.1 (`q = 1`, `\eqref{eq:linear}`):
`\prod_{n \ge 1, j \ge 0} a_{(3n-1)\cdot 3^j} a_{(3n-2)\cdot 3^j} = \prod_{m \ge 1} a_m`. -/
theorem cor2_1_1_qOne {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    [RegularSpace M] {a : ℕ → M} {P : M} (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    HasProd (fun p : ℕ × ℕ ↦ a ((3 * p.2 + 2) * 3 ^ p.1) * a ((3 * p.2 + 1) * 3 ^ p.1)) P :=
  ((hasProd_odd_times_base_pow (b := 3) (by decide) ha).2).congr_fun
    fun p ↦ (prod_ico_three a p.2 p.1).symm

/-- Corollary 2.1.1 (`q = 1` tail, `\eqref{X5b3}`):
`\prod_{n \ge 1, j \ge 1} a_{(3n-1)\cdot 3^j} a_{(3n-2)\cdot 3^j} = \prod_{m \ge 1} a_{3m}`. -/
theorem cor2_1_1_qOne_tail {G : Type*} [CommGroup G] [UniformSpace G] [IsUniformGroup G]
    [CompleteSpace G] (a : ℕ → G) {P : G}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    HasProd (fun p : ℕ × ℕ ↦
      a ((3 * p.2 + 2) * 3 ^ (p.1 + 1)) * a ((3 * p.2 + 1) * 3 ^ (p.1 + 1)))
      (∏' m : ℕ, a (3 * (m + 1))) :=
  (hasProd_qOne_tail_of_ge (b := 3) (by decide) a ha).congr_fun
    fun p ↦ (prod_ico_three a p.2 (p.1 + 1)).symm

/-- Corollary 2.1.1 (`q = 0`):
`\prod_{n \ge 1} a_{3n} a_{3n-1} a_{3n-2} = \prod_{m \ge 1} a_m`. -/
theorem cor2_1_1_qZero {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    [RegularSpace M] {a : ℕ → M} {P : M} (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    HasProd (fun n : ℕ ↦ a (3 * n + 3) * a (3 * n + 2) * a (3 * n + 1)) P :=
  (hasProd_dissection_pairs (b := 3) (by decide) ha).congr_fun fun n ↦ by
    have h3 := prod_ico_three a n 0
    simp only [pow_zero, mul_one] at h3
    rw [h3, show 3 * (n + 1) = 3 * n + 3 by ring,
      mul_comm (a (3 * n + 2) * a (3 * n + 1)) (a (3 * n + 3)), ← mul_assoc]

/-- Proposition 2.2 (general base `b ≥ 2`, `q : ℂ`): branch-safe unconditional complex
`q`-multisection with zero extra boundary hypothesis. -/
theorem prop2_2_complex {b : ℕ} (hb : 2 ≤ b) (q : ℂ) (a : ℕ → ℂ)
    (ha : ∀ m, 1 ≤ m → a m ≠ 0) {S T : ℂ}
    (hS : HasSum (fun m : ℕ ↦ Complex.log (a (m + 1))) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 *
      ((∑ k ∈ Finset.Ico 1 b, Complex.log (a ((b * (p.2 + 1) - k) * b ^ p.1))) -
        (q - 1) * Complex.log (a (b * (p.2 + 1) * b ^ p.1)))) T) :
    T = S ∧ HasProd (fun m : ℕ ↦ a (m + 1)) (Complex.exp S) ∧
      HasProd (fun p : ℕ × ℕ ↦
        (∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1) ^ (q ^ p.1)) *
          a (b * (p.2 + 1) * b ^ p.1) ^ (-(q - 1) * q ^ p.1)) (Complex.exp S) :=
  hasProd_qMultisection_complex hb q a ha hS hT

/-- Proposition 2.2 (`q = 1`, `\eqref{eq:linear-1}`):
`\prod_{n \ge 1, j \ge 0} \prod_{k=1}^{b-1} a_{(bn - k) b^j} = \prod_{m \ge 1} a_m`. -/
theorem prop2_2_qOne {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    [RegularSpace M] {b : ℕ} (hb : 2 ≤ b) {a : ℕ → M} {P : M}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    HasProd (fun p : ℕ × ℕ ↦ ∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) P :=
  (hasProd_odd_times_base_pow hb ha).2

/-- Proposition 2.2 (`q = 1` tail):
`\prod_{n \ge 1, j \ge 1} \prod_{k=1}^{b-1} a_{(bn - k) b^j} = \prod_{m \ge 1} a_{bm}`. -/
theorem prop2_2_qOne_tail {G : Type*} [CommGroup G] [UniformSpace G] [IsUniformGroup G]
    [CompleteSpace G] {b : ℕ} (hb : 2 ≤ b) (a : ℕ → G) {P : G}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    HasProd (fun p : ℕ × ℕ ↦
      ∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ (p.1 + 1)))
      (∏' m : ℕ, a (b * (m + 1))) :=
  hasProd_qOne_tail_of_ge hb a ha

/-- Proposition 2.2 (repaired `q = 0` identity):
`\prod_{n \ge 1} \prod_{k=0}^{b-1} a_{bn - k} = \prod_{m \ge 1} a_m`. -/
theorem prop2_2_qZero {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    [RegularSpace M] {b : ℕ} (hb : 2 ≤ b) {a : ℕ → M} {P : M}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    HasProd (fun n : ℕ ↦ ∏ k ∈ Finset.range b, a (b * (n + 1) - k)) P := by
  refine (hasProd_dissection_pairs (by omega : 1 ≤ b) ha).congr_fun fun n ↦ ?_
  rw [← Nat.Ico_zero_eq_range,
    show Finset.Ico 0 b = insert 0 (Finset.Ico 1 b) by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.prod_insert (by simp), Nat.sub_zero, mul_comm]

/-- Counterexample refuting the literal `q = 0` equation in Proposition 2.2 (`main.tex:414`)
for `b = 2, j = 1` using `a_1 = 2` and `a_m = 1` for `m ≥ 2`. -/
theorem prop2_2_qZero_literal_counterexample :
    ∃ a : ℕ → ℝ, (∀ m, 1 ≤ m → 0 < a m) ∧
      HasProd (fun m : ℕ ↦ a (m + 1)) 2 ∧
      HasProd (fun n : ℕ ↦ a ((2 * (n + 1)) * (n + 1) ^ 1) *
        (∏ k ∈ Finset.Ico 1 2, a ((2 * (n + 1) - k) * 2 ^ 1))) 1 ∧
      (1 : ℝ) ≠ 2 := by
  let a : ℕ → ℝ := fun m ↦ if m = 1 then 2 else 1
  refine ⟨a, fun m _ ↦ by dsimp only [a]; split_ifs <;> norm_num, ?_, ?_, by norm_num⟩
  · exact (hasProd_ite_eq 0 (2 : ℝ)).congr_fun fun m ↦ by cases m <;> simp [a]
  · refine hasProd_one.congr_fun fun n ↦ ?_
    have h1 : 2 * (n + 1) * (n + 1) ^ 1 ≠ 1 := by
      have : 2 ≤ 2 * (n + 1) * (n + 1) ^ 1 := calc
        2 = 2 * 1 * 1 ^ 1 := by norm_num
        _ ≤ 2 * (n + 1) * (n + 1) ^ 1 := by gcongr <;> omega
      omega
    have h2 : (2 * (n + 1) - 1) * 2 ^ 1 ≠ 1 := by omega
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton]
    simp only [a, h1, h2, ↓reduceIte, mul_one]

end Prop2_1_AndExamples

end Papers.arxiv_2305_17585
