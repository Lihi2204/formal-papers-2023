module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, "A New Lower Bound in the
   $abc$ Conjecture", arXiv:2301.11056 (v2), https://arxiv.org/abs/2301.11056v2, DOI:
   https://doi.org/10.4153/S0008439523000784. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.L1MinkowskiHlawka
public import PaperLib.NumberTheory.GeometryOfNumbers.RankinL1Bound
public import Mathlib.RingTheory.Radical.NatInt
public import Papers.arxiv_2301_11056.HermiteL1Bounds
public import Papers.arxiv_2301_11056.KernelAbcBound
public import Papers.arxiv_2301_11056.PrimeAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.PrimeCounting

/-!
# Exceptional $abc$ Triples from Kernel Sublattices (Theorem 3.2)

Formalization of Subsection 3.1 of Curtis Bright, *A new lower bound in the $abc$ conjecture*
(`arXiv:2301.11056`):

1. **Theorem 3.2 (`exists_large_abcTriple_of_delta`, `infinitely_many_abcTriples_of_delta`)**:
   for any constant $\delta > 0$ such that $\delta_n \le n / \delta + O(\log n)$, there exist
   infinitely many $abc$ triples $(a, b, c)$ satisfying
   $$\exp\left(\frac{4\sqrt{2(\delta/e)\log c}}{\log\log c}\right) \mathrm{rad}(abc) \le c.$$
2. **Explicit Lower Bound (`exists_large_abcTriple_explicit`,
   `infinitely_many_abcTriples_explicit`)**: instantiation via
   `exists_maxOn_rankinDelta_permissible` ($\Delta(x_0) > 3.65931$) giving
   $$\exp\left(\frac{6.563\sqrt{\log c}}{\log\log c}\right) \mathrm{rad}(abc) \le c.$$

## Main declarations

- `exists_large_abcTriple_of_delta`
- `infinitely_many_abcTriples_of_delta`
- `exists_large_abcTriple_explicit`
- `infinitely_many_abcTriples_explicit`

## Source correspondence

- `abc-lower-clean.tex`, Subsection 3.1, Theorem 3.2:
  `exists_large_abcTriple_of_delta`, `infinitely_many_abcTriples_of_delta`,
  `exists_large_abcTriple_explicit`, `infinitely_many_abcTriples_explicit`

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Finset MeasureTheory Module Submodule
open scoped Topology

namespace Papers.arxiv_2301_11056

/-! ### Theorem 3.2: Optimal Choice of $m$ and Infinitely Many Exceptional $abc$ Triples -/

private lemma nth_prime_ge_three {n : ℕ} (hn : 1 ≤ n) : 3 ≤ Nat.nth Nat.Prime n := by
  have h := Nat.add_two_le_nth_prime n; omega

private lemma natCast_le_nth_prime (n : ℕ) : (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
  have hlt : n < Nat.nth Nat.Prime n := by linarith [Nat.add_two_le_nth_prime n]
  exact_mod_cast hlt.le

/-- Reindexing `∑ i : Fin n, f (oddPrime i)` to `∑ i ∈ Finset.Icc 1 n, f (Nat.nth Nat.Prime i)`. -/
private lemma sum_fin_oddPrime_eq (f : ℕ → ℝ) (n : ℕ) :
    ∑ i : Fin n, f (oddPrime i) = ∑ i ∈ Finset.Icc 1 n, f (Nat.nth Nat.Prime i) := by
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ (i : ℕ) + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ?_) fun _ _ ↦ rfl
  obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
  exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

private lemma tendsto_nth_prime_real :
    Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

/-- Eventually `Real.log (Nat.nth Nat.Prime n) ≤ p_n / Real.log p_n ^ 3`. -/
private lemma eventually_log_nth_prime_le_err3 :
    ∀ᶠ n : ℕ in atTop,
      Real.log (Nat.nth Nat.Prime n) ≤
        (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3 := by
  have hlog4 := (_root_.isLittleO_log_rpow_atTop (r := (1 / 4 : ℝ)) (by norm_num)).bound zero_lt_one
  filter_upwards [eventually_ge_atTop 1, tendsto_nth_prime_real.eventually hlog4] with n hn hx_log4
  have hp_ge3 := nth_prime_ge_three (by omega : 1 ≤ n)
  set x : ℝ := (Nat.nth Nat.Prime n : ℝ); set L : ℝ := Real.log x
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hL_pos : 0 < L := Real.log_pos (by dsimp only [x]; exact_mod_cast (by omega : 1 < _))
  rw [Real.norm_eq_abs, abs_of_nonneg hL_pos.le, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hx_pos _), one_mul] at hx_log4
  have hL4 : L ^ 4 ≤ x := (pow_le_pow_left₀ hL_pos.le hx_log4 4).trans_eq
    (by rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)), ← Real.rpow_mul hx_pos.le]; norm_num)
  rw [le_div_iff₀ (pow_pos hL_pos 3)]; nlinarith [pow_nonneg hL_pos.le 3]

/-- Quadratic remainder bound `|Real.log (1 + u) - u| ≤ 2 * u ^ 2` for `|u| ≤ 1 / 2`. -/
private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hu_bounds := abs_le.mp hu; have h1u_pos : 0 < 1 + u := by linarith
  have hup : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
  have hlow : u / (1 + u) ≤ Real.log (1 + u) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos); rw [Real.log_inv] at h
    have hid : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u_pos.ne']; ring
    linarith
  have hdiff : u - Real.log (1 + u) ≤ 2 * u ^ 2 := by
    have hdiv : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by rw [div_le_iff₀ h1u_pos]; nlinarith [sq_nonneg u]
    have hsub : u - u / (1 + u) = u ^ 2 / (1 + u) := by field_simp [h1u_pos.ne']; ring
    linarith
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Two-term PNT expansion `n = p_n / log p_n + p_n / log^2 p_n + O(p_n / log^3 p_n)`. -/
private lemma natCast_sub_two_term_nth_prime_isBigO :
    (fun n : ℕ ↦ (n : ℝ) -
      ((Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) +
        (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 2)) =O[atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3 := by
  have hp_tendsto := tendsto_nth_prime_real
  have h4_le_3 : (fun x : ℝ ↦ x / Real.log x ^ 4) =O[atTop] fun x : ℝ ↦ x / Real.log x ^ 3 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog_ge1 : 1 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) hx; rwa [Real.log_exp] at h
    have hlog_pos : 0 < Real.log x := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hx_pos (pow_pos hlog_pos 4)),
      Real.norm_eq_abs, abs_of_pos (div_pos hx_pos (pow_pos hlog_pos 3)), one_mul, pow_succ]
    exact div_le_div_of_nonneg_left hx_pos.le (pow_pos hlog_pos 3)
      (le_mul_of_one_le_right (pow_nonneg hlog_pos.le 3) hlog_ge1)
  have hn3 : (fun n : ℕ ↦ (n : ℝ) -
      ((Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) +
        (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 2 +
        2 * (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3)) =O[atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3 := by
    refine ((natCast_sub_logIntegral_nth_prime_isBigO.add
      (logIntegral_expansion_isBigO.comp_tendsto hp_tendsto)).trans
      (h4_le_3.comp_tendsto hp_tendsto)).congr' ?_ EventuallyEq.rfl
    filter_upwards with n; dsimp only [Function.comp_def]; ring
  have htwo : (fun n : ℕ ↦ 2 * (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3)
      =O[atTop] fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3 := by
    simpa [mul_div_assoc] using (isBigO_refl (fun n : ℕ ↦
      (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3) atTop).const_mul_left 2
  refine (hn3.add htwo).congr' ?_ EventuallyEq.rfl; filter_upwards with n; ring

/-- Asymptotic estimate `n * log (n * log p_n / p_n) = p_n / log^2 p_n + O(p_n / log^3 p_n)`. -/
private lemma natCast_mul_log_ratio_isBigO :
    (fun n : ℕ ↦ (n : ℝ) *
      Real.log ((n : ℝ) * Real.log (Nat.nth Nat.Prime n) / (Nat.nth Nat.Prime n : ℝ)) -
      (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 2) =O[atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3 := by
  obtain ⟨C, hC⟩ := natCast_sub_two_term_nth_prime_isBigO.bound
  let C_pos : ℝ := max C 1; have hCp : 0 < C_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (Real.exp (4 * C_pos + 8))
  refine IsBigO.of_bound (4 * C_pos + 25) ?_
  filter_upwards [eventually_ge_atTop (max N₁ 3), hC] with n hn hbound
  set x : ℝ := (Nat.nth Nat.Prime n : ℝ); set L : ℝ := Real.log x
  have hx_ge3 : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast nth_prime_ge_three (by omega)
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx_ge3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_ge : 4 * C_pos + 8 ≤ L := (Real.le_log_iff_exp_le hx_pos).mpr (hN₁.trans
    ((by exact_mod_cast le_of_max_le_left hn : (N₁ : ℝ) ≤ n).trans (natCast_le_nth_prime n)))
  have hL_pos : 0 < L := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hx_pos (pow_pos hL_pos 3))] at hbound
  have hbound' : |(n : ℝ) - (x / L + x / L ^ 2)| ≤ C_pos * (x / L ^ 3) :=
    hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let u : ℝ := (n : ℝ) * L / x - 1
  have hu_eq : u = 1 / L + ((n : ℝ) - (x / L + x / L ^ 2)) * (L / x) := by
    dsimp only [u]; field_simp [hx_pos.ne', hL_pos.ne']; ring
  have hr_abs : |((n : ℝ) - (x / L + x / L ^ 2)) * (L / x)| ≤ C_pos / L ^ 2 := by
    rw [abs_mul, abs_of_pos (div_pos hL_pos hx_pos)]
    exact (mul_le_mul_of_nonneg_right hbound' (by positivity)).trans_eq
      (by rw [pow_succ]; field_simp [hx_pos.ne', hL_pos.ne'])
  have hu_abs : |u| ≤ 2 / L := by
    have hC_div_L : C_pos / L ^ 2 ≤ 1 / L := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) hL_pos]; nlinarith
    have htri := abs_add_le (1 / L) (((n : ℝ) - (x / L + x / L ^ 2)) * (L / x))
    rw [← hu_eq, abs_of_pos (one_div_pos.mpr hL_pos)] at htri
    linarith [show 1 / L + 1 / L = 2 / L by ring]
  have hlog_u : |Real.log (1 + u) - 1 / L| ≤ (C_pos + 8) / L ^ 2 := by
    have h1 := abs_log_one_add_sub_le (hu_abs.trans
      (by rw [div_le_div_iff₀ hL_pos zero_lt_two]; linarith))
    have h2 : 2 * u ^ 2 ≤ 8 / L ^ 2 := by
      have husq : u ^ 2 ≤ (2 / L) ^ 2 := by
        rw [← sq_abs u]; apply sq_le_sq.mpr
        rw [abs_abs, abs_of_nonneg (div_nonneg zero_le_two hL_pos.le)]; exact hu_abs
      linarith [show 2 * (2 / L) ^ 2 = 8 / L ^ 2 by ring]
    have h3 : |u - 1 / L| ≤ C_pos / L ^ 2 := by rw [hu_eq, add_sub_cancel_left]; exact hr_abs
    calc |Real.log (1 + u) - 1 / L| = |(Real.log (1 + u) - u) + (u - 1 / L)| := by ring_nf
      _ ≤ |Real.log (1 + u) - u| + |u - 1 / L| := abs_add_le _ _
      _ ≤ 8 / L ^ 2 + C_pos / L ^ 2 := add_le_add (h1.trans h2) h3
      _ = (C_pos + 8) / L ^ 2 := by ring
  have hn_abs : |(n : ℝ)| ≤ 3 * (x / L) := by
    rw [abs_of_pos hn_pos]; have h1 := (abs_le.mp hbound').2
    have h2 : x / L ^ 2 ≤ x / L := div_le_div_of_nonneg_left hx_pos.le hL_pos (by nlinarith)
    have h3 : C_pos * (x / L ^ 3) ≤ x / L := by
      have hL2 : C_pos ≤ L ^ 2 := by nlinarith
      calc C_pos * (x / L ^ 3) = (C_pos / L ^ 2) * (x / L) := by
            rw [pow_succ]; field_simp [hL_pos.ne']
        _ ≤ 1 * (x / L) := mul_le_mul_of_nonneg_right
            ((div_le_one (sq_pos_of_pos hL_pos)).mpr hL2) (by positivity)
        _ = x / L := one_mul _
    linarith
  have hid_main : (n : ℝ) * Real.log ((n : ℝ) * L / x) - x / L ^ 2 =
      (n : ℝ) * (Real.log (1 + u) - 1 / L) + ((n : ℝ) - (x / L + x / L ^ 2)) * (1 / L) +
        x / L ^ 3 := by
    rw [show (n : ℝ) * L / x = 1 + u by dsimp only [u]; ring, pow_succ]
    field_simp [hL_pos.ne']; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hx_pos (pow_pos hL_pos 3)), hid_main]
  have ht1 : |(n : ℝ) * (Real.log (1 + u) - 1 / L)| ≤ (3 * C_pos + 24) * (x / L ^ 3) := by
    rw [abs_mul]; exact (mul_le_mul hn_abs hlog_u (abs_nonneg _) (by positivity)).trans_eq
      (by rw [pow_succ]; field_simp [hL_pos.ne']; ring)
  have ht2 : |((n : ℝ) - (x / L + x / L ^ 2)) * (1 / L)| ≤ C_pos * (x / L ^ 3) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hL_pos)]
    exact (mul_le_mul_of_nonneg_right hbound' (by positivity)).trans
      ((mul_le_mul_of_nonneg_left ((div_le_one hL_pos).mpr (by linarith)) (by positivity)).trans_eq
        (mul_one _))
  have htri1 := abs_add_le
    ((n : ℝ) * (Real.log (1 + u) - 1 / L) + ((n : ℝ) - (x / L + x / L ^ 2)) * (1 / L)) (x / L ^ 3)
  have htri2 := abs_add_le
    ((n : ℝ) * (Real.log (1 + u) - 1 / L)) (((n : ℝ) - (x / L + x / L ^ 2)) * (1 / L))
  rw [abs_of_pos (div_pos hx_pos (pow_pos hL_pos 3))] at htri1; linarith

/-- Optimal parameter `R(n) = (e / δ) * p_n ^ 2` for `n ≥ 1`. -/
private noncomputable def optR (δ : ℝ) (n : ℕ) : ℝ :=
  (Real.exp 1 / δ) * (Nat.nth Nat.Prime n : ℝ) ^ 2

/-- Target `2 ^ (m - 1)` quotient `(δ * R(n) / (n + C_l * log n)) ^ (n + 1) / (n^3 * ∏ log p_i)`. -/
private noncomputable def optQ (δ C_l : ℝ) (n : ℕ) : ℝ :=
  ((δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) ^ (n + 1)) /
    ((n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i))

/-- Optimal choice `m(n) = ⌊1 + log₂(optQ(n))⌋`. -/
private noncomputable def optM (δ C_l : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (1 + Real.logb 2 (optQ δ C_l n))

/-- Asymptotic ratio `Real.logb 2 (optQ δ C_l n) / (n * Real.logb 2 n) → 1` as `n → ∞`. -/
private theorem tendsto_logb_optQ_div {δ C_l : ℝ} (hδ_pos : 0 < δ) (hCl_nn : 0 ≤ C_l) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (optQ δ C_l n) / ((n : ℝ) * Real.logb 2 n))
      atTop (𝓝 1) := by
  have hpnt_le : ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime n : ℝ) ≤ 2 * (n : ℝ) * Real.log (n : ℝ) := by
    have hdiff := nth_prime_isEquivalent_mul_log.isLittleO.def zero_lt_one
    filter_upwards [hdiff, eventually_ge_atTop 2] with n hn_diff hn2
    dsimp only [Pi.sub_apply] at hn_diff
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg hn_pos.le hlogn_pos.le), one_mul] at hn_diff
    linarith [le_abs_self ((Nat.nth Nat.Prime n : ℝ) - (n : ℝ) * Real.log (n : ℝ))]
  have hlog_sub : Tendsto (fun n : ℕ ↦
      Real.log (optQ δ C_l n) / ((n : ℝ) * Real.log n) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) :
      Tendsto (fun n : ℕ ↦ (3 * C_l + 24) / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 24, hpnt_le] with n hn24 hpnt
    set x : ℝ := (Nat.nth Nat.Prime n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hx_ge3 : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast nth_prime_ge_three (by omega)
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx_ge3
    have hn_le_x : (n : ℝ) ≤ x := natCast_le_nth_prime n
    have hlogn_ge2 : 2 ≤ Real.log (n : ℝ) := by
      refine (Real.le_log_iff_exp_le hn_pos).mpr ?_
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn24
      nlinarith [Real.exp_pos 1]
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hlogn_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlogn_pos
    have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hloglog : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
      have h1 : Real.log (Real.log (n : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (n : ℝ))) := by
        conv_lhs => rw [← Real.sq_sqrt hlogn_pos.le, Real.log_pow]
        push_cast; ring
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have hlog2_lt1 : Real.log 2 < 1 :=
      (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.exp_one_gt_d9])
    have hlog4 : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    have hprod_ge1 : 1 ≤ ∏ i : Fin n, Real.log (oddPrime i) := one_le_prod_log_oddPrime n
    have hprod_le : ∏ i : Fin n, Real.log (oddPrime i) ≤ (4 * Real.log (n : ℝ)) ^ n := by
      have hlogx_le : Real.log x ≤ 4 * Real.log (n : ℝ) := by
        have hlog25 : Real.log 25 ≤ 4 := by
          refine (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 25)).mpr ?_
          have hexp2 : (5 : ℝ) < Real.exp 2 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            have : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            nlinarith [Real.exp_pos 1]
          rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 2]
        calc Real.log x ≤ Real.log (25 * (n : ℝ) ^ 2) :=
              Real.log_le_log hx_pos (nth_prime_le_sq (by omega))
          _ = Real.log 25 + 2 * Real.log (n : ℝ) := by
              rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hn_pos.ne'), Real.log_pow]
              push_cast; ring
          _ ≤ 4 * Real.log (n : ℝ) := by linarith
      calc ∏ i : Fin n, Real.log (oddPrime i) ≤ (Real.log x) ^ n := prod_log_oddPrime_le_pow n
            fun i ↦ Real.log_le_log (Nat.cast_pos.mpr (oddPrime_prime i).pos) (by
              dsimp only [x]; exact Nat.cast_le.mpr
                ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)))
        _ ≤ (4 * Real.log (n : ℝ)) ^ n :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogx_le n
    have hlog_prod_up : Real.log (∏ i : Fin n, Real.log (oddPrime i)) ≤
        4 * ((n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
      have h1 := (Real.log_le_log (by linarith) hprod_le).trans_eq (Real.log_pow _ _)
      have h2 : Real.log (4 * Real.log (n : ℝ)) ≤ 4 * Real.sqrt (Real.log (n : ℝ)) := by
        rw [Real.log_mul (by norm_num) hlogn_pos.ne']; linarith
      calc Real.log (∏ i : Fin n, Real.log (oddPrime i))
          ≤ (n : ℝ) * Real.log (4 * Real.log (n : ℝ)) := h1
        _ ≤ (n : ℝ) * (4 * Real.sqrt (Real.log (n : ℝ))) := mul_le_mul_of_nonneg_left h2 hn_pos.le
        _ = 4 * ((n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by ring
    have hnum_pos : 0 < δ * optR δ n / ((n : ℝ) + C_l * Real.log n) := by
      dsimp only [optR]; positivity
    have hden_pos : 0 < (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i) := by positivity
    have hlogQ : Real.log (optQ δ C_l n) =
        ((n : ℝ) + 1) * Real.log (δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) -
          (3 * Real.log (n : ℝ) + Real.log (∏ i : Fin n, Real.log (oddPrime i))) := by
      dsimp only [optQ]
      rw [Real.log_div (pow_ne_zero _ hnum_pos.ne') hden_pos.ne', Real.log_pow,
        Real.log_mul (pow_ne_zero _ hn_pos.ne') (by linarith), Real.log_pow]; push_cast; ring
    have hbase_eq : δ * optR δ n / ((n : ℝ) + C_l * Real.log n) =
        Real.exp 1 * x ^ 2 / ((n : ℝ) + C_l * Real.log n) := by
      dsimp only [optR, x]; field_simp [hδ_pos.ne']
    have hbase_ge : (n : ℝ) / (1 + C_l) ≤ δ * optR δ n / ((n : ℝ) + C_l * Real.log n) := by
      rw [hbase_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hx2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hn_pos.le hn_le_x 2
      have hmul_le : (n : ℝ) ^ 2 * (1 + C_l) ≤ Real.exp 1 * x ^ 2 * (1 + C_l) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      calc (n : ℝ) * ((n : ℝ) + C_l * Real.log (n : ℝ))
          ≤ (n : ℝ) * ((n : ℝ) + C_l * (n : ℝ)) := by gcongr
        _ = (n : ℝ) ^ 2 * (1 + C_l) := by ring
        _ ≤ Real.exp 1 * x ^ 2 * (1 + C_l) := hmul_le
    have hbase_le : δ * optR δ n / ((n : ℝ) + C_l * Real.log n) ≤
        4 * Real.exp 1 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
      rw [hbase_eq, div_le_iff₀ (by positivity)]
      have hx2_le : x ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log (n : ℝ) ^ 2 :=
        (pow_le_pow_left₀ hx_pos.le hpnt 2).trans_eq (by ring)
      calc Real.exp 1 * x ^ 2 ≤ Real.exp 1 * (4 * (n : ℝ) ^ 2 * Real.log (n : ℝ) ^ 2) := by gcongr
        _ = 4 * Real.exp 1 * (n : ℝ) * Real.log (n : ℝ) ^ 2 * (n : ℝ) := by ring
        _ ≤ 4 * Real.exp 1 * (n : ℝ) * Real.log (n : ℝ) ^ 2 *
              ((n : ℝ) + C_l * Real.log (n : ℝ)) := by
            gcongr; linarith [mul_nonneg hCl_nn hlogn_pos.le]
    have hlog_base_low : Real.log (n : ℝ) - C_l ≤
        Real.log (δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) := by
      calc Real.log (n : ℝ) - C_l ≤ Real.log (n : ℝ) - Real.log (1 + C_l) := by
            linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + C_l)]
        _ = Real.log ((n : ℝ) / (1 + C_l)) :=
            (Real.log_div hn_pos.ne' (by linarith : 1 + C_l ≠ 0)).symm
        _ ≤ Real.log (δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) :=
            Real.log_le_log (by positivity) hbase_ge
    have hlog_base_up : Real.log (δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) ≤
        3 + Real.log (n : ℝ) + 4 * Real.sqrt (Real.log (n : ℝ)) := by
      calc Real.log (δ * optR δ n / ((n : ℝ) + C_l * Real.log n))
          ≤ Real.log (4 * Real.exp 1 * (n : ℝ) * Real.log (n : ℝ) ^ 2) :=
            Real.log_le_log hnum_pos hbase_le
        _ = Real.log 4 + 1 + Real.log (n : ℝ) + 2 * Real.log (Real.log (n : ℝ)) := by
            rw [Real.log_mul (by positivity) (pow_ne_zero 2 hlogn_pos.ne'),
              Real.log_mul (by positivity) hn_pos.ne',
              Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp, Real.log_pow]
            push_cast; ring
        _ ≤ 3 + Real.log (n : ℝ) + 4 * Real.sqrt (Real.log (n : ℝ)) := by linarith
    have hlog_prod_nn : 0 ≤ Real.log (∏ i : Fin n, Real.log (oddPrime i)) :=
      Real.log_nonneg hprod_ge1
    have hdiff_abs : |Real.log (optQ δ C_l n) - (n : ℝ) * Real.log (n : ℝ)| ≤
        (3 * C_l + 24) * ((n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
      rw [hlogQ, abs_le]
      have hn_le_nsqrt : (n : ℝ) ≤ (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) :=
        le_mul_of_one_le_right hn_pos.le hsqrt_ge1
      have hlogn_le_nsqrt := hlogn_le_n.trans hn_le_nsqrt
      have hCl_n := mul_le_mul_of_nonneg_left hn_le_nsqrt hCl_nn
      have hCl_1 : C_l ≤ C_l * ((n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by nlinarith
      constructor
      · have h1 := mul_le_mul_of_nonneg_left hlog_base_low (by positivity : 0 ≤ (n : ℝ) + 1)
        linarith
      · have h2 := mul_le_mul_of_nonneg_left hlog_base_up (by positivity : 0 ≤ (n : ℝ) + 1)
        have hsqrt_le_nsqrt : Real.sqrt (Real.log (n : ℝ)) ≤
            (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) :=
          le_mul_of_one_le_left hsqrt_pos.le (by exact_mod_cast (by omega : 1 ≤ n))
        linarith
    rw [Real.norm_eq_abs,
      show Real.log (optQ δ C_l n) / ((n : ℝ) * Real.log n) - 1 =
        (Real.log (optQ δ C_l n) - (n : ℝ) * Real.log n) / ((n : ℝ) * Real.log n) by
        field_simp [hn_pos.ne', hlogn_pos.ne'],
      abs_div, abs_of_pos (mul_pos hn_pos hlogn_pos),
      div_le_div_iff₀ (mul_pos hn_pos hlogn_pos) hsqrt_pos]
    have hsq_id : (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) =
        (n : ℝ) * Real.log (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hlogn_pos.le]
    nlinarith
  have h1 := hlog_sub.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at h1; refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n _
  simp only [sub_add_cancel, Real.logb]; field_simp [(Real.log_pos one_lt_two).ne']

/-- The optimal choice `optM δ C_l n` satisfies `optM δ C_l n ~ n * Real.logb 2 n`. -/
private theorem optM_isEquivalent {δ C_l : ℝ} (hδ_pos : 0 < δ) (hCl_nn : 0 ≤ C_l) :
    (fun n : ℕ ↦ (optM δ C_l n : ℝ)) ~[atTop] fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n := by
  have hlogb_lim := tendsto_logb_optQ_div hδ_pos hCl_nn
  have hge_half := hlogb_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      ((optM δ C_l n : ℝ) - Real.logb 2 (optQ δ C_l n)) / ((n : ℝ) * Real.logb 2 n))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (Real.log_pos one_lt_two)) : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.logb 2 n) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 2, hge_half] with n hn2 hhalf
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogb_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
    have hden : 0 < (n : ℝ) * Real.logb 2 (n : ℝ) := mul_pos hn_pos hlogb_pos
    have hnonneg : 0 ≤ 1 + Real.logb 2 (optQ δ C_l n) := by
      have h := (le_div_iff₀ hden).mp hhalf; nlinarith
    have habs_le1 : |(optM δ C_l n : ℝ) - Real.logb 2 (optQ δ C_l n)| ≤ 1 := by
      dsimp only [optM]; rw [abs_le]
      exact ⟨by linarith [Nat.lt_floor_add_one (1 + Real.logb 2 (optQ δ C_l n))],
        by linarith [Nat.floor_le hnonneg]⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
    exact (div_le_div_of_nonneg_right habs_le1 hden.le).trans
      (div_le_div_of_nonneg_left zero_le_one hlogb_pos
        (le_mul_of_one_le_left hlogb_pos.le (by exact_mod_cast (by omega : 1 ≤ n))))
  have htendsto : Tendsto (fun n : ℕ ↦ (optM δ C_l n : ℝ) / ((n : ℝ) * Real.logb 2 n))
      atTop (𝓝 1) := by
    simpa only [sub_div, sub_add_cancel, zero_add] using hdiff_zero.add hlogb_lim
  exact (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    exact (mul_pos (by positivity : (0 : ℝ) < n)
      (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n)))).ne')).mpr htendsto

/-- Eventually `1 ≤ optM δ C_l n`, `0 < optQ δ C_l n`, and
`optQ δ C_l n / 2 ≤ 2 ^ (optM δ C_l n - 1) ≤ optQ δ C_l n`. -/
private theorem optM_eventually_bounds {δ C_l : ℝ} (hδ_pos : 0 < δ) (hCl_nn : 0 ≤ C_l) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ optM δ C_l n ∧ 0 < optQ δ C_l n ∧
      optQ δ C_l n / 2 ≤ (2 : ℝ) ^ (optM δ C_l n - 1) ∧
      (2 : ℝ) ^ (optM δ C_l n - 1) ≤ optQ δ C_l n := by
  have hlogb_lim := tendsto_logb_optQ_div hδ_pos hCl_nn
  have hge_half := hlogb_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop 2, hge_half] with n hn2 hhalf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
  have hlogb_nn : 0 ≤ Real.logb 2 (optQ δ C_l n) := by
    have h := (le_div_iff₀ (mul_pos hn_pos hlogb_pos)).mp hhalf; nlinarith
  have hm1 : 1 ≤ optM δ C_l n := by dsimp only [optM]; exact Nat.le_floor (by norm_num; linarith)
  have hprod_pos : 0 < ∏ i : Fin n, Real.log (oddPrime i) :=
    Finset.prod_pos fun i _ ↦ log_oddPrime_pos i
  have hden1 : 0 < (n : ℝ) + C_l * Real.log n := by linarith [mul_nonneg hCl_nn hlogn_nn]
  have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := Nat.cast_pos.mpr (Nat.prime_nth_prime n).pos
  have hoptQ_pos : 0 < optQ δ C_l n :=
    div_pos (pow_pos (div_pos (mul_pos hδ_pos
      (mul_pos (div_pos (Real.exp_pos 1) hδ_pos) (sq_pos_of_pos hp_pos))) hden1) _)
      (mul_pos (pow_pos hn_pos 3) hprod_pos)
  have hfloor_low : Real.logb 2 (optQ δ C_l n) < (optM δ C_l n : ℝ) := by
    dsimp only [optM]; linarith [Nat.lt_floor_add_one (1 + Real.logb 2 (optQ δ C_l n))]
  have hfloor_up : (optM δ C_l n : ℝ) ≤ 1 + Real.logb 2 (optQ δ C_l n) := by
    dsimp only [optM]; exact Nat.floor_le (by linarith)
  have h2_pow : (2 : ℝ) ^ (optM δ C_l n - 1) = (2 : ℝ) ^ ((optM δ C_l n : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hm1, Nat.cast_one]
  refine ⟨hm1, hoptQ_pos, ?_, ?_⟩
  · calc optQ δ C_l n / 2
        = (2 : ℝ) ^ Real.logb 2 (optQ δ C_l n) / (2 : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_logb zero_lt_two (by norm_num) hoptQ_pos, Real.rpow_one]
      _ = (2 : ℝ) ^ (Real.logb 2 (optQ δ C_l n) - 1) := (Real.rpow_sub zero_lt_two _ _).symm
      _ ≤ (2 : ℝ) ^ ((optM δ C_l n : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = (2 : ℝ) ^ (optM δ C_l n - 1) := h2_pow.symm
  · rw [h2_pow, ← Real.rpow_logb zero_lt_two (by norm_num) hoptQ_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- Combined remainder term in Equations (3.3)–(3.7). -/
private noncomputable def mainAsymptoticError (δ C_l : ℝ) (n : ℕ) : ℝ :=
  let x : ℝ := (Nat.nth Nat.Prime n : ℝ); let L : ℝ := Real.log x
  (((n : ℝ) + 1) * Real.log (δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) -
    (n : ℝ) * (1 + 2 * L - Real.log (n : ℝ))) + (-3 * Real.log (n : ℝ) - Real.log 2) +
  (-((∑ i : Fin n, Real.log (oddPrime i)) - ((n : ℝ) * L - (n : ℝ) - x / L ^ 2))) +
  (-((∑ i : Fin n, Real.log (Real.log (oddPrime i))) - ((n : ℝ) * Real.log L - x / L ^ 2))) +
  (-((n : ℝ) * Real.log ((n : ℝ) * L / x) - x / L ^ 2)) + (2 * ((n : ℝ) - (x / L + x / L ^ 2)))

/-- `mainAsymptoticError δ C_l n = O(p_n / log^3 p_n)` as `n → ∞`. -/
private theorem mainAsymptoticError_isBigO {δ C_l : ℝ} (hδ_pos : 0 < δ) (hCl_nn : 0 ≤ C_l) :
    mainAsymptoticError δ C_l =O[atTop]
      fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / Real.log (Nat.nth Nat.Prime n) ^ 3 := by
  let x : ℕ → ℝ := fun n ↦ (Nat.nth Nat.Prime n : ℝ)
  let L : ℕ → ℝ := fun n ↦ Real.log (x n)
  let err3 : ℕ → ℝ := fun n ↦ x n / L n ^ 3
  have hE12 : (fun n : ℕ ↦
      (((n : ℝ) + 1) * Real.log (δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) -
        (n : ℝ) * (1 + 2 * L n - Real.log (n : ℝ))) +
      (-3 * Real.log (n : ℝ) - Real.log 2)) =O[atTop] err3 := by
    refine IsBigO.of_bound (8 + 2 * C_l) ?_
    filter_upwards [eventually_ge_atTop 3, eventually_log_nth_prime_le_err3] with n hn3 hL_le_err3
    have hx_ge3 : (3 : ℝ) ≤ x n := by dsimp only [x]; exact_mod_cast nth_prime_ge_three (by omega)
    have hx_pos : 0 < x n := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL_ge1 : 1 ≤ L n := (Real.le_log_iff_exp_le hx_pos).mpr
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans hx_ge3)
    have hL_pos : 0 < L n := by linarith
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlogn_le_L : Real.log (n : ℝ) ≤ L n := Real.log_le_log hn_pos (natCast_le_nth_prime n)
    have hlog2_le_L : Real.log 2 ≤ L n := Real.log_le_log zero_lt_two (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hratio_nn : 0 ≤ C_l * Real.log (n : ℝ) / (n : ℝ) := by positivity
    have hbase_id : δ * optR δ n / ((n : ℝ) + C_l * Real.log n) =
        (Real.exp 1 * x n ^ 2 / (n : ℝ)) / (1 + C_l * Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [optR, x]; field_simp [hδ_pos.ne', hn_pos.ne']
    have hlog_base : Real.log (δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) =
        (1 + 2 * L n - Real.log (n : ℝ)) - Real.log (1 + C_l * Real.log (n : ℝ) / (n : ℝ)) := by
      rw [hbase_id, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) hn_pos.ne',
        Real.log_mul (Real.exp_ne_zero 1) (pow_ne_zero 2 hx_pos.ne'), Real.log_exp, Real.log_pow]
      dsimp only [L]; push_cast; ring
    have hE1_eq : ((n : ℝ) + 1) * Real.log (δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) -
        (n : ℝ) * (1 + 2 * L n - Real.log (n : ℝ)) =
        (1 + 2 * L n - Real.log (n : ℝ)) -
          ((n : ℝ) + 1) * Real.log (1 + C_l * Real.log (n : ℝ) / (n : ℝ)) := by rw [hlog_base]; ring
    have hrem_nn : 0 ≤ ((n : ℝ) + 1) * Real.log (1 + C_l * Real.log (n : ℝ) / (n : ℝ)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have hrem_le : ((n : ℝ) + 1) * Real.log (1 + C_l * Real.log (n : ℝ) / (n : ℝ)) ≤
        2 * C_l * L n := by
      have hlog1 : Real.log (1 + C_l * Real.log (n : ℝ) / (n : ℝ)) ≤
          C_l * Real.log (n : ℝ) / (n : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      calc ((n : ℝ) + 1) * Real.log (1 + C_l * Real.log (n : ℝ) / (n : ℝ))
          ≤ (2 * (n : ℝ)) * (C_l * Real.log (n : ℝ) / (n : ℝ)) :=
            mul_le_mul hn1_le hlog1 (Real.log_nonneg (by linarith)) (by positivity)
        _ = 2 * C_l * Real.log (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ 2 * C_l * L n := mul_le_mul_of_nonneg_left hlogn_le_L (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hx_pos (pow_pos hL_pos 3)), hE1_eq]
    have habs_E12 : |((1 + 2 * L n - Real.log (n : ℝ)) -
        ((n : ℝ) + 1) * Real.log (1 + C_l * Real.log (n : ℝ) / (n : ℝ))) +
        (-3 * Real.log (n : ℝ) - Real.log 2)| ≤ (8 + 2 * C_l) * L n := by
      rw [abs_le]; constructor <;> nlinarith
    exact habs_E12.trans (mul_le_mul_of_nonneg_left hL_le_err3 (by positivity))
  have hE3 : (fun n : ℕ ↦ -((∑ i : Fin n, Real.log (oddPrime i)) -
      ((n : ℝ) * L n - (n : ℝ) - x n / L n ^ 2))) =O[atTop] err3 :=
    sum_log_oddPrimes_isBigO.neg_left.congr' (Eventually.of_forall fun n ↦ by
      dsimp only [x, L]; rw [sum_fin_oddPrime_eq (fun k ↦ Real.log (k : ℝ))]) EventuallyEq.rfl
  have hE4 : (fun n : ℕ ↦ -((∑ i : Fin n, Real.log (Real.log (oddPrime i))) -
      ((n : ℝ) * Real.log (L n) - x n / L n ^ 2))) =O[atTop] err3 :=
    sum_log_log_oddPrimes_isBigO.neg_left.congr' (Eventually.of_forall fun n ↦ by
      dsimp only [x, L]
      rw [sum_fin_oddPrime_eq (fun k ↦ Real.log (Real.log (k : ℝ)))]) EventuallyEq.rfl
  exact (((hE12.add hE3).add hE4).add natCast_mul_log_ratio_isBigO.neg_left).add
    (natCast_sub_two_term_nth_prime_isBigO.const_mul_left 2)

/-- Algebraic shift identity replacing `2 x / L + 3 x / L^2` by `4 x / U + η x / (2 L)^2 - ...`
where `U + α = 2 L` and `η = 12 - 4 α`. -/
private lemma shift_algebra_id {α x L U η : ℝ} (hL : L ≠ 0) (hU : U ≠ 0)
    (hUα : U + α = 2 * L) (hη : η = 12 - 4 * α) :
    2 * x / L + 3 * x / L ^ 2 =
      4 * x / U + η * x / (2 * L) ^ 2 - 4 * α ^ 2 * x / (U * (2 * L) ^ 2) := by
  have h2x : 2 * x / L = 4 * x / (2 * L) := by field_simp [hL]; ring
  have h3x : 3 * x / L ^ 2 = 12 * x / (2 * L) ^ 2 := by field_simp [hL]; ring
  rw [h2x, h3x, ← hUα, hη]
  field_simp [hU, (show U + α ≠ 0 by rw [hUα]; exact mul_ne_zero two_ne_zero hL)]
  ring

/-- Upper bound `|4 α^2 x / (U (2 L)^2)| ≤ α^2 (x / L^3)` whenever `0 < x`, `0 < L ≤ U`. -/
private lemma abs_shift_rem_le {α x L U : ℝ} (hx : 0 < x) (hL : 0 < L) (hLU : L ≤ U) :
    |4 * α ^ 2 * x / (U * (2 * L) ^ 2)| ≤ α ^ 2 * (x / L ^ 3) := by
  have hU : 0 < U := lt_of_lt_of_le hL hLU; have h2L : 0 < 2 * L := by linarith
  have hden : 0 < U * (2 * L) ^ 2 := mul_pos hU (sq_pos_of_pos h2L)
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg (sq_nonneg α), abs_of_pos hx, abs_of_pos hden, div_le_iff₀ hden]
  have h1 : 4 * L ^ 3 ≤ U * (2 * L) ^ 2 := by nlinarith [sq_nonneg L]
  have h2 : α ^ 2 * x * (4 * L ^ 3) ≤ α ^ 2 * x * (U * (2 * L) ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : α ^ 2 * (x / L ^ 3) * (U * (2 * L) ^ 2) * L ^ 3 =
      α ^ 2 * x * (U * (2 * L) ^ 2) := by field_simp [hL.ne']
  have h4 : (4 * α ^ 2 * x) * L ^ 3 = α ^ 2 * x * (4 * L ^ 3) := by ring
  exact le_of_mul_le_mul_right (by linarith) (pow_pos hL 3)

/-- Core asymptotic inequality (Equations (3.3)–(3.10) of Bright). -/
private theorem log_div_radical_lower_bound {δ C_l : ℝ} (hδ_pos : 0 < δ)
    (hδ_upper : 2 * δ < Real.exp 4) (hCl_nn : 0 ≤ C_l) :
    ∀ᶠ n : ℕ in atTop, ∀ a b c : ℕ,
      IsAbcTriple a b c →
      ((2 : ℝ) ^ (optM δ C_l n - 1) / ∏ i : Fin n, (oddPrime i : ℝ)) *
        ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ≤ (c : ℝ) →
      4 * Real.sqrt ((δ / Real.exp 1) * optR δ n) / Real.log (optR δ n / 2) +
        Real.log ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ≤ Real.log (c : ℝ) := by
  obtain ⟨C_err, hC_err⟩ := (mainAsymptoticError_isBigO hδ_pos hCl_nn).bound
  let α : ℝ := Real.log (2 * δ / Real.exp 1)
  have hα_lt3 : α < 3 := (Real.log_lt_iff_lt_exp (by positivity)).mpr
    (by rw [div_lt_iff₀ (Real.exp_pos 1), ← Real.exp_add]; norm_num; exact hδ_upper)
  let η : ℝ := 12 - 4 * α; have hη_pos : 0 < η := by dsimp only [η]; linarith
  let C_tot : ℝ := |C_err| + α ^ 2; have hC_tot_nn : 0 ≤ C_tot := by dsimp only [C_tot]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp (4 * C_tot / η + |α| + 4))
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (2 * δ / Real.exp 1 * Real.exp 4 + 4)
  filter_upwards [optM_eventually_bounds hδ_pos hCl_nn,
    eventually_ge_atTop (max N₀ (max N₂ 3)), hC_err] with n hm_bds hn hbound_err
  obtain ⟨_, hoptQ_pos, hpow_low, _⟩ := hm_bds
  set x : ℝ := (Nat.nth Nat.Prime n : ℝ); set L : ℝ := Real.log x
  have hx_ge3 : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast nth_prime_ge_three (by omega)
  have hx_pos : 0 < x := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_le_x : (n : ℝ) ≤ x := natCast_le_nth_prime n
  have hL_ge : 4 * C_tot / η + |α| + 4 ≤ L := (Real.le_log_iff_exp_le hx_pos).mpr
    (hN₀.trans ((by exact_mod_cast le_of_max_le_left hn : (N₀ : ℝ) ≤ n).trans hn_le_x))
  have h4C_nn : 0 ≤ 4 * C_tot / η := by positivity
  have habs_α_nn : 0 ≤ |α| := abs_nonneg α
  have hL_pos : 0 < L := by linarith
  have hoptR_pos : 0 < optR δ n := by dsimp only [optR]; positivity
  have hR_half_gt1 : 1 < optR δ n / 2 := by
    have hN₂_le : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_left (le_of_max_le_right hn)
    have hx_ge_N₂ : 2 * δ / Real.exp 1 * Real.exp 4 + 4 ≤ x := hN₂.trans (hN₂_le.trans hn_le_x)
    have hx2_ge : x ≤ x ^ 2 := by nlinarith
    dsimp only [optR]; rw [lt_div_iff₀ zero_lt_two]
    have h1 : 2 < (Real.exp 1 / δ) * (2 * δ / Real.exp 1 * Real.exp 4 + 4) := by
      rw [show (Real.exp 1 / δ) * (2 * δ / Real.exp 1 * Real.exp 4 + 4) =
        2 * Real.exp 4 + 4 * Real.exp 1 / δ by field_simp [hδ_pos.ne', (Real.exp_pos 1).ne']]
      have : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
      have : 0 < 4 * Real.exp 1 / δ := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_left (hx_ge_N₂.trans hx2_ge)
      (by positivity : 0 ≤ Real.exp 1 / δ)
    linarith
  set U : ℝ := Real.log (optR δ n / 2); have hU_pos : 0 < U := Real.log_pos hR_half_gt1
  have hU_add_α : U + α = 2 * L := by
    have hlog_eq := congrArg Real.log (show (2 * δ / Real.exp 1) * (optR δ n / 2) = x ^ 2 by
      dsimp only [optR, x]; field_simp [hδ_pos.ne', (Real.exp_pos 1).ne'])
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow] at hlog_eq
    dsimp only [U, α, L]; push_cast at hlog_eq; linarith
  have hU_ge_L : L ≤ U := by linarith [le_abs_self α]
  intro a b c habc hrad_ineq
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr habc.2.2.1
  have hrad_pos : (0 : ℝ) < ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.radical_pos (a * b * c))
  have hprod_odd_pos : (0 : ℝ) < ∏ i : Fin n, (oddPrime i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (oddPrime_prime i).pos
  have hlog_Q_ineq : Real.log (optQ δ C_l n) - Real.log 2 -
      (∑ i : Fin n, Real.log (oddPrime i)) +
        Real.log ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ≤
      Real.log (c : ℝ) := by
    have h1 := Real.log_le_log (by positivity)
      ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_low hprod_odd_pos.le)
        hrad_pos.le).trans hrad_ineq)
    rw [Real.log_mul (by positivity) hrad_pos.ne', Real.log_div (by positivity) hprod_odd_pos.ne',
      Real.log_div hoptQ_pos.ne' two_ne_zero, Real.log_prod (s := (Finset.univ : Finset (Fin n)))
        fun i _ ↦ (Nat.cast_pos.mpr (oddPrime_prime i).pos).ne'] at h1; linarith
  have hlogQ_expand : Real.log (optQ δ C_l n) =
      ((n : ℝ) + 1) * Real.log (δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) -
        3 * Real.log (n : ℝ) - ∑ i : Fin n, Real.log (Real.log (oddPrime i)) := by
    have hnum_pos : 0 < δ * optR δ n / ((n : ℝ) + C_l * Real.log n) := by positivity
    have hprod_log_pos : 0 < ∏ i : Fin n, Real.log (oddPrime i) :=
      Finset.prod_pos fun i _ ↦ log_oddPrime_pos i
    dsimp only [optQ]
    rw [Real.log_div (pow_ne_zero _ hnum_pos.ne') (by positivity), Real.log_pow,
      Real.log_mul (pow_ne_zero _ hn_pos.ne') hprod_log_pos.ne', Real.log_pow,
      Real.log_prod (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ (log_oddPrime_pos i).ne']
    push_cast; ring
  have hsqrt_R : Real.sqrt ((δ / Real.exp 1) * optR δ n) = x := by
    rw [show (δ / Real.exp 1) * optR δ n = x ^ 2 by
      dsimp only [optR, x]; field_simp [hδ_pos.ne', (Real.exp_pos 1).ne'], Real.sqrt_sq hx_pos.le]
  have hlog_ratio_id : L - Real.log (n : ℝ) - Real.log L = -Real.log ((n : ℝ) * L / x) := by
    rw [Real.log_div (mul_pos hn_pos hL_pos).ne' hx_pos.ne', Real.log_mul hn_pos.ne' hL_pos.ne']
    dsimp only [L]; ring
  set E : ℝ := mainAsymptoticError δ C_l n
  have hE_all_bound : |E| ≤ |C_err| * (x / L ^ 3) := by
    dsimp only [E]; rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos hx_pos (pow_pos hL_pos 3))] at hbound_err
    exact hbound_err.trans (mul_le_mul_of_nonneg_right (le_abs_self C_err) (by positivity))
  have hpos_margin : 0 ≤ η * x / (2 * L) ^ 2 + (E - 4 * α ^ 2 * x / (U * (2 * L) ^ 2)) := by
    have htot_abs : |E - 4 * α ^ 2 * x / (U * (2 * L) ^ 2)| ≤ (|C_err| + α ^ 2) * (x / L ^ 3) :=
      (abs_sub _ _).trans ((add_le_add hE_all_bound
        (abs_shift_rem_le (α := α) hx_pos hL_pos hU_ge_L)).trans_eq (by ring))
    have hC_tot_le : (|C_err| + α ^ 2) * (x / L ^ 3) ≤ η * x / (2 * L) ^ 2 := by
      have h4C : 4 * (|C_err| + α ^ 2) ≤ η * L := by
        have h1 := (div_le_iff₀ hη_pos).mp (hL_ge.trans' (by dsimp only [C_tot]; linarith))
        linarith
      rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 2 * L)),
        show (|C_err| + α ^ 2) * (x / L ^ 3) * (2 * L) ^ 2 =
          (4 * (|C_err| + α ^ 2)) * (x / L) by rw [pow_succ]; field_simp [hL_pos.ne']; ring,
        show η * x = (η * L) * (x / L) by field_simp [hL_pos.ne']]
      exact mul_le_mul_of_nonneg_right h4C (div_nonneg hx_pos.le hL_pos.le)
    linarith [(abs_le.mp htot_abs).1]
  have hlhs_eq : Real.log (optQ δ C_l n) - Real.log 2 - (∑ i : Fin n, Real.log (oddPrime i)) =
      4 * x / U + (η * x / (2 * L) ^ 2 + (E - 4 * α ^ 2 * x / (U * (2 * L) ^ 2))) := by
    have hpre : Real.log (optQ δ C_l n) - Real.log 2 - (∑ i : Fin n, Real.log (oddPrime i)) =
        2 * x / L + 3 * x / L ^ 2 + E := by
      rw [hlogQ_expand]; dsimp only [E, mainAsymptoticError]
      linear_combination (n : ℝ) * hlog_ratio_id
    rw [hpre, shift_algebra_id (x := x) hL_pos.ne' hU_pos.ne' hU_add_α rfl]; dsimp only [η]; ring
  rw [hsqrt_R]; dsimp only [U] at hlhs_eq; linarith

/-- Monotonicity of `t ↦ Real.sqrt t / Real.log (t / 2)` on `[2 * Real.exp 2, ∞)`. -/
private theorem monotoneOn_sqrt_div_log_half :
    MonotoneOn (fun t : ℝ ↦ Real.sqrt t / Real.log (t / 2)) (Set.Ici (2 * Real.exp 2)) := by
  let g : ℝ → ℝ := fun t ↦ Real.sqrt t / Real.log (t / 2)
  have hexp2 : 0 < Real.exp 2 := Real.exp_pos 2
  have hlog_ge2 : ∀ t ∈ Set.Ici (2 * Real.exp 2), 2 ≤ Real.log (t / 2) := fun t ht ↦ by
    have ht' : 2 * Real.exp 2 ≤ t := ht
    exact (Real.le_log_iff_exp_le (by linarith)).mpr ((le_div_iff₀ zero_lt_two).mpr (by linarith))
  have hcont : ContinuousOn g (Set.Ici (2 * Real.exp 2)) :=
    Real.continuous_sqrt.continuousOn.div
      (Real.continuousOn_log.comp (continuous_id.div_const 2).continuousOn fun t ht ↦ by
        have ht' : 2 * Real.exp 2 ≤ t := ht; exact div_ne_zero (by linarith) two_ne_zero)
      fun t ht ↦ by have := hlog_ge2 t ht; linarith
  have hhasDeriv : ∀ t ∈ interior (Set.Ici (2 * Real.exp 2)), HasDerivAt g
      (((2 * Real.sqrt t)⁻¹ * Real.log (t / 2) -
        Real.sqrt t * ((t / 2)⁻¹ * (1 / 2))) / Real.log (t / 2) ^ 2) t := by
    intro t ht; rw [interior_Ici, Set.mem_Ioi] at ht
    have ht_pos : 0 < t := by linarith
    have hlog_ge : 2 ≤ Real.log (t / 2) := hlog_ge2 t (Set.mem_Ici.mpr ht.le)
    have hd1 : HasDerivAt Real.sqrt ((2 * Real.sqrt t)⁻¹) t := by
      have hr := (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := (1 / 2 : ℝ)))
      rw [show (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) = Real.sqrt from
        funext fun x ↦ (Real.sqrt_eq_rpow x).symm] at hr
      refine hr.congr_deriv ?_
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
        ← Real.sqrt_eq_rpow]; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (x / 2)) ((t / 2)⁻¹ * (1 / 2)) t :=
      ((Real.hasDerivAt_log (div_ne_zero ht_pos.ne' two_ne_zero)).comp t
        ((hasDerivAt_id t).div_const 2)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hd1.div hd2 (by linarith)
  refine monotoneOn_of_deriv_nonneg (convex_Ici (2 * Real.exp 2)) hcont
    (fun t ht ↦ (hhasDeriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  change 0 ≤ deriv g t; rw [(hhasDeriv t ht).deriv]; rw [interior_Ici, Set.mem_Ioi] at ht
  have ht_pos : 0 < t := by linarith
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hlog_ge : 2 ≤ Real.log (t / 2) := hlog_ge2 t (Set.mem_Ici.mpr ht.le)
  have hid : Real.sqrt t * ((t / 2)⁻¹ * (1 / 2)) = (2 * Real.sqrt t)⁻¹ * 2 := by
    calc Real.sqrt t * ((t / 2)⁻¹ * (1 / 2))
        = Real.sqrt t * (((Real.sqrt t * Real.sqrt t) / 2)⁻¹ * (1 / 2)) := by
          rw [Real.mul_self_sqrt ht_pos.le]
      _ = (2 * Real.sqrt t)⁻¹ * 2 := by field_simp [hsqrt_pos.ne']
  refine div_nonneg ?_ (sq_nonneg _)
  rw [hid, show (2 * Real.sqrt t)⁻¹ * Real.log (t / 2) - (2 * Real.sqrt t)⁻¹ * 2 =
    (2 * Real.sqrt t)⁻¹ * (Real.log (t / 2) - 2) by ring]
  exact mul_nonneg (by positivity) (by linarith)

/-- **Theorem 3.2 (arbitrarily large triples)**: for any `δ > 0` such that
`l1HermiteConst n ≤ n / δ + O(log n)`, and any `N : ℕ`, there exists an $abc$ triple `(a, b, c)`
with `N ≤ c` and `exp (4 * sqrt (2 * (δ / e) * log c) / log log c) * rad(abc) ≤ c`. -/
theorem exists_large_abcTriple_of_delta
    (δ : ℝ) (hδ_pos : 0 < δ)
    (hδ_bound : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      ZLattice.l1HermiteConst n ≤ (n : ℝ) / δ + C * Real.log n) (N : ℕ) :
    ∃ a b c : ℕ, N ≤ c ∧ IsAbcTriple a b c ∧
      Real.exp (4 * Real.sqrt (2 * (δ / Real.exp 1) * Real.log c) / Real.log (Real.log c)) *
        ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ≤ (c : ℝ) := by
  have hδ_le_2e : δ ≤ 2 * Real.exp 1 := delta_le_two_mul_exp_one hδ_pos hδ_bound
  have hδ_upper : 2 * δ < Real.exp 4 := by
    have hexp1_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hexp4_eq : Real.exp 4 = (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by
      rw [show (4 : ℝ) = (1 + 1) + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
    have h4_lt_exp3 : (4 : ℝ) < Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith
    nlinarith
  obtain ⟨C_h, hC_h⟩ := hδ_bound
  let C_l : ℝ := 1 + 2 * δ * |C_h|; have hCl_nn : 0 ≤ C_l := by positivity
  let m : ℕ → ℕ := optM δ C_l
  have hm_equiv := optM_isEquivalent hδ_pos hCl_nn
  have hm_bds := optM_eventually_bounds hδ_pos hCl_nn
  have habc_ev := exists_abcTriple_of_kernelSublattice_explicit hδ_pos hC_h m
    (hm_bds.mono fun _ h ↦ h.1) fun _ hε ↦ isEquivalent_mul_logb_eventually_le hm_equiv hε
  let B_thresh : ℝ := max (Real.log ((N : ℝ) + 1)) (4 * Real.exp 2)
  have hR_tendsto : Tendsto (optR δ) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_nth_prime_real).const_mul_atTop
      (div_pos (Real.exp_pos 1) hδ_pos)
  have hB_ev : ∀ᶠ n : ℕ in atTop,
      B_thresh < 4 * Real.sqrt ((δ / Real.exp 1) * optR δ n) / Real.log (optR δ n / 2) := by
    have hlo := (_root_.isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
      (show 0 < 4 * Real.sqrt (δ / Real.exp 1) / (|B_thresh| + 1) by positivity)
    filter_upwards [hR_tendsto.eventually_gt_atTop 4,
      (hR_tendsto.atTop_div_const zero_lt_two).eventually hlo] with n hRn hbound
    have hlog_pos : 0 < Real.log (optR δ n / 2) := Real.log_pos (by linarith)
    have hsqrt_pos : 0 < Real.sqrt (optR δ n) := Real.sqrt_pos.mpr (by linarith)
    rw [Real.norm_eq_abs, abs_of_pos hlog_pos, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith) _), ← Real.sqrt_eq_rpow] at hbound
    have hlog_le := hbound.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith : optR δ n / 2 ≤ optR δ n)) (by positivity))
    have hB_lt : B_thresh < |B_thresh| + 1 := by linarith [le_abs_self B_thresh]
    rw [lt_div_iff₀ hlog_pos, Real.sqrt_mul (div_nonneg hδ_pos.le (Real.exp_pos 1).le)]
    calc B_thresh * Real.log (optR δ n / 2) < (|B_thresh| + 1) * Real.log (optR δ n / 2) :=
          mul_lt_mul_of_pos_right hB_lt hlog_pos
      _ ≤ (|B_thresh| + 1) *
            (4 * Real.sqrt (δ / Real.exp 1) / (|B_thresh| + 1) * Real.sqrt (optR δ n)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 4 * (Real.sqrt (δ / Real.exp 1) * Real.sqrt (optR δ n)) := by
          field_simp [(by positivity : |B_thresh| + 1 ≠ 0)]
  obtain ⟨n, _, hm_bd, habc_n, hlower_n, hB_n⟩ := (eventually_ge_atTop 2 |>.and (hm_bds.and
    (habc_ev.and ((log_div_radical_lower_bound hδ_pos hδ_upper hCl_nn).and hB_ev)))).exists
  obtain ⟨_, _, _, hpow_up⟩ := hm_bd; obtain ⟨a, b, c, habc, hbound1, hbound2⟩ := habc_n
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr habc.2.2.1
  have hrad_pos : (0 : ℝ) < ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.radical_pos (a * b * c))
  have hlow := hlower_n a b c habc hbound1
  have hlog_rad_nn : 0 ≤ Real.log ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.radical_pos (a * b * c)))
  have hlogc_gt : B_thresh < Real.log (c : ℝ) := by linarith
  have hN_le_c : N ≤ c := by
    have hlt_real : (N : ℝ) + 1 < (c : ℝ) := (Real.log_lt_log_iff (by positivity) hc_pos).mp
      (lt_of_le_of_lt (le_max_left _ _) hlogc_gt)
    have : N + 1 ≤ c := by exact_mod_cast hlt_real.le
    omega
  have h2logc_ge : 2 * Real.exp 2 ≤ 2 * Real.log (c : ℝ) := by
    have := lt_of_le_of_lt (le_max_right _ _) hlogc_gt; linarith [(Real.exp_pos 2).le]
  have h2logc_le_R : 2 * Real.log (c : ℝ) ≤ optR δ n := by
    have hprod_ge1 : 1 ≤ ∏ i : Fin n, Real.log (oddPrime i) := one_le_prod_log_oddPrime n
    have hden_pos : 0 < (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i) := by positivity
    have hV_eq : (2 : ℝ) ^ (m n - 1) * (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i) ≤
        (δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) ^ (n + 1) := by
      calc (2 : ℝ) ^ (m n - 1) * (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i)
          = (2 : ℝ) ^ (m n - 1) * ((n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i)) := by ring
        _ ≤ optQ δ C_l n * ((n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i)) :=
            mul_le_mul_of_nonneg_right hpow_up hden_pos.le
        _ = (δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) ^ (n + 1) := by
            dsimp only [optQ]; exact div_mul_cancel₀ _ hden_pos.ne'
    have hbase_nn : 0 ≤ δ * optR δ n / ((n : ℝ) + C_l * Real.log n) := by
      dsimp only [optR]; positivity
    have hcoeff_nn : 0 ≤ ((n : ℝ) + C_l * Real.log n) / δ := by positivity
    calc 2 * Real.log (c : ℝ)
        ≤ (((n : ℝ) + C_l * Real.log n) / δ) *
            ((2 : ℝ) ^ (m n - 1) * (n : ℝ) ^ 3 * ∏ i : Fin n, Real.log (oddPrime i)) ^
              (1 / ((n : ℝ) + 1)) := hbound2
      _ ≤ (((n : ℝ) + C_l * Real.log n) / δ) *
            (((δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) ^ (n + 1)) ^
              (1 / ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hV_eq (by positivity))
            hcoeff_nn
      _ = (((n : ℝ) + C_l * Real.log n) / δ) *
            (δ * optR δ n / ((n : ℝ) + C_l * Real.log n)) := by
          rw [← Real.rpow_natCast (δ * optR δ n / ((n : ℝ) + C_l * Real.log n)),
            ← Real.rpow_mul hbase_nn, show (((n + 1 : ℕ) : ℝ)) * (1 / ((n : ℝ) + 1)) = 1 by
              push_cast; field_simp [(show (n : ℝ) + 1 ≠ 0 by positivity)], Real.rpow_one]
      _ = optR δ n := by
          have hnum_ne : (n : ℝ) + C_l * Real.log n ≠ 0 := by positivity
          field_simp [hδ_pos.ne', hnum_ne]
  have hmono := monotoneOn_sqrt_div_log_half
    (Set.mem_Ici.mpr h2logc_ge) (Set.mem_Ici.mpr (h2logc_ge.trans h2logc_le_R)) h2logc_le_R
  dsimp only at hmono; rw [show 2 * Real.log (c : ℝ) / 2 = Real.log (c : ℝ) by ring] at hmono
  have hsqrt_ineq : 4 * Real.sqrt (2 * (δ / Real.exp 1) * Real.log (c : ℝ)) /
      Real.log (Real.log (c : ℝ)) ≤
      4 * Real.sqrt ((δ / Real.exp 1) * optR δ n) / Real.log (optR δ n / 2) := by
    have hδe_nn : 0 ≤ δ / Real.exp 1 := div_nonneg hδ_pos.le (Real.exp_pos 1).le
    rw [show 2 * (δ / Real.exp 1) * Real.log (c : ℝ) =
      (δ / Real.exp 1) * (2 * Real.log (c : ℝ)) by ring, Real.sqrt_mul hδe_nn,
      Real.sqrt_mul hδe_nn (optR δ n), ← mul_assoc (4 : ℝ), ← mul_assoc (4 : ℝ),
      mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  refine ⟨a, b, c, hN_le_c, habc, ?_⟩
  have hexp_le := Real.exp_le_exp.mpr (by linarith :
    4 * Real.sqrt (2 * (δ / Real.exp 1) * Real.log (c : ℝ)) / Real.log (Real.log (c : ℝ)) +
      Real.log ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ≤ Real.log (c : ℝ))
  rwa [Real.exp_add, Real.exp_log hrad_pos, Real.exp_log hc_pos] at hexp_le

/-- **Theorem 3.2**: for any `δ > 0` such that `l1HermiteConst n ≤ n / δ + O(log n)`, there are
infinitely many $abc$ triples `(a, b, c)` satisfying
`exp (4 * sqrt (2 * (δ / e) * log c) / log log c) * rad(abc) ≤ c`. -/
theorem infinitely_many_abcTriples_of_delta
    (δ : ℝ) (hδ_pos : 0 < δ)
    (hδ_bound : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      ZLattice.l1HermiteConst n ≤ (n : ℝ) / δ + C * Real.log n) :
    Set.Infinite {t : ℕ × ℕ × ℕ | IsAbcTriple t.1 t.2.1 t.2.2 ∧
      Real.exp (4 * Real.sqrt (2 * (δ / Real.exp 1) * Real.log t.2.2) /
        Real.log (Real.log t.2.2)) *
        ((UniqueFactorizationMonoid.radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) ≤ (t.2.2 : ℝ)} := by
  intro hfin; obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨a, b, c, hNc, habc, hbound⟩ :=
    exists_large_abcTriple_of_delta δ hδ_pos hδ_bound (N.2.2 + 1)
  have hle : (a, b, c) ≤ N := hN ⟨habc, hbound⟩; have hle_c : c ≤ N.2.2 := hle.2.2; omega

/-- **Unconditional explicit lower bound (arbitrarily large triples)**: for every `N : ℕ`, there
exists an $abc$ triple `(a, b, c)` with `N ≤ c` and
`exp ((6563 / 1000) * sqrt (log c) / log log c) * rad(abc) ≤ c`. -/
theorem exists_large_abcTriple_explicit (N : ℕ) :
    ∃ a b c : ℕ, N ≤ c ∧ IsAbcTriple a b c ∧
      Real.exp ((6563 / 1000 : ℝ) * Real.sqrt (Real.log c) / Real.log (Real.log c)) *
        ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ≤ (c : ℝ) := by
  obtain ⟨x₀, _, _, hδ_gt, C, hC⟩ := exists_maxOn_rankinDelta_permissible
  let δ : ℝ := 365931 / 100000
  have hδ_pos : 0 < δ := by dsimp only [δ]; norm_num
  have hδ_bound : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      ZLattice.l1HermiteConst n ≤ (n : ℝ) / δ + C * Real.log n := by
    refine ⟨C, hC.mono fun n hn ↦ hn.trans ?_⟩
    have := div_le_div_of_nonneg_left (Nat.cast_nonneg n) hδ_pos hδ_gt.le
    linarith
  obtain ⟨a, b, c, hNc, habc, hbound⟩ :=
    exists_large_abcTriple_of_delta δ hδ_pos hδ_bound (max N 16)
  have hlogc_gt2 : 2 < Real.log (c : ℝ) := by
    refine (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr habc.2.2.1)).mpr ?_
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have : (16 : ℝ) ≤ (c : ℝ) := by exact_mod_cast le_trans (le_max_right N 16) hNc
    nlinarith [Real.exp_pos 1]
  have hloglog_pos : 0 < Real.log (Real.log (c : ℝ)) := Real.log_pos (by linarith)
  have hconst_le : (6563 / 1000 : ℝ) ≤ 4 * Real.sqrt (2 * (δ / Real.exp 1)) := by
    have : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
    have hsq_lt : (6563 / 1000 : ℝ) ^ 2 < 16 * (2 * (δ / Real.exp 1)) := by
      rw [show 16 * (2 * (δ / Real.exp 1)) = 32 * δ / Real.exp 1 by ring,
        lt_div_iff₀ (Real.exp_pos 1)]; dsimp only [δ]; nlinarith
    rw [show 16 * (2 * (δ / Real.exp 1)) = (4 * Real.sqrt (2 * (δ / Real.exp 1))) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring] at hsq_lt
    nlinarith [Real.sqrt_nonneg (2 * (δ / Real.exp 1))]
  have hexp_le : (6563 / 1000 : ℝ) * Real.sqrt (Real.log c) / Real.log (Real.log c) ≤
      4 * Real.sqrt (2 * (δ / Real.exp 1) * Real.log c) / Real.log (Real.log c) := by
    rw [Real.sqrt_mul (by positivity), ← mul_assoc (4 : ℝ), mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hconst_le (by positivity)
  exact ⟨a, b, c, le_trans (le_max_left N 16) hNc, habc,
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (Nat.cast_nonneg _)).trans hbound⟩

/-- **Main Theorem (unconditional explicit lower bound)**: there exist infinitely many $abc$
triples `(a, b, c)` satisfying `exp ((6563 / 1000) * sqrt (log c) / log log c) * rad(abc) ≤ c`. -/
theorem infinitely_many_abcTriples_explicit :
    Set.Infinite {t : ℕ × ℕ × ℕ | IsAbcTriple t.1 t.2.1 t.2.2 ∧
      Real.exp ((6563 / 1000 : ℝ) * Real.sqrt (Real.log t.2.2) / Real.log (Real.log t.2.2)) *
        ((UniqueFactorizationMonoid.radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) ≤ (t.2.2 : ℝ)} := by
  intro hfin; obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨a, b, c, hNc, habc, hbound⟩ := exists_large_abcTriple_explicit (N.2.2 + 1)
  have hle : (a, b, c) ≤ N := hN ⟨habc, hbound⟩; have hle_c : c ≤ N.2.2 := hle.2.2; omega

end Papers.arxiv_2301_11056
