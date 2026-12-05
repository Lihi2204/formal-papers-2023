module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Gold, Koray Karabina, Francis C.
   Motta, "An Algorithm for Persistent Homology Computation Using Homomorphic Encryption",
   arXiv:2307.01923 (v1), https://arxiv.org/abs/2307.01923v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01923.ErrataContinuity
public import Papers.arxiv_2307_01923.HEReduce
public import Papers.arxiv_2307_01923.HEReduceOptimized
public import Papers.arxiv_2307_01923.HEDAGComplexity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Compiling Counterexamples for Verified Source Discrepancies

This module formalizes compiling counterexamples on canonical carriers for five verified
discrepancies in the un-repaired source statements (and re-exports the uniform continuity
impossibility counterexamples from `ErrataContinuity`):

1. `erratum_comp_negative_counterexample`: the limit definition of `comp` fails on negative
   nonzero inputs (`a = -2, b = 1` converges to `1` while `compExact (-2) 1 = 0`, and
   `a = -1, b = 1` hits division by zero on odd exponents and `1 / 2` on even exponents).
2. `erratum_low_error_n_one_fails`, `erratum_low_maxidx_sharp_n_one_fails`,
   `erratum_maxidx_missing_distinct_fails`, and (via `ErrataContinuity`)
   `erratum_maxidx_universal_alpha_gt_one_fails` and
   `compApprox_universal_eta_le_half_fails`: `n = 1` edge cases, omitted `DistinctCoords`, and
   continuity impossibilities for uniform `MaxIdx` (`α > 1`) and `Comp` (`η ≤ 1 / 2`) accuracy.
3. `erratum_cheon_thm4_unrepaired_fails` and `erratum_lowcomp_parms_unrepaired_fails`: explicit
   parameter counterexamples showing that the un-repaired Cheon Theorem 4 and `LowComp` parameter
   inequalities fail to guarantee the claimed `2 ^ (-α)` and `η` accuracy bounds.
4. `erratum_cheon_thm5_and_low_parms_unrepaired_fails`: joint explicit counterexample showing that
   the un-repaired Cheon Theorem 5 and `Low` parameter inequalities fail to guarantee accuracy.
5. `erratum_alg7_low_calls_gt`, `erratum_alg7_internal_depth_gt`,
   `erratum_alg7_depth_formula_mismatch`, `erratum_alg7_complexity_m_for_n`,
   `erratum_square_remark_complexity_gap`, and `erratum_cum_omega_multi_zero_cols`:
   `HE-Reduce-Optimized` `Low` call count, internal `L_{m-1}` depth, `D_L`/`D_C` and `n`-vs-`m`
   mismatches, square-matrix remark gaps, and `squareOrdering` multi-zero-column cumulative `Ω`
   overflow under valid `low_parms`/`lowcomp_parms` parameters.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub
public section

noncomputable section

/-! ### Helper Lemmas -/

private lemma logb_two_lt_of_lt_two_pow {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : x < (2 : ℝ) ^ k) :
    Real.logb 2 x < (k : ℝ) := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx, Real.rpow_natCast]
  exact hk

private lemma logb_two_pow_eq (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private lemma logb_div_ge_of_pow_ge {c A : ℝ} {m t : ℕ} (hc : 1 < c) (hA : 0 < A)
    (hm : 2 ≤ m) (hpow : (2 : ℝ) ^ (A / (m : ℝ) ^ t) ≤ c) :
    (t : ℝ) ≥ (Real.logb 2 A - Real.logb 2 (Real.logb 2 c)) / Real.logb 2 m := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hlogm_pos : 0 < Real.logb 2 m := Real.logb_pos (by norm_num) hm1
  have hlogc_pos : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc
  have hc_pos : 0 < c := by linarith
  have hlogc_ge : A / (m : ℝ) ^ t ≤ Real.logb 2 c :=
    (Real.le_logb_iff_rpow_le (by norm_num) hc_pos).2 hpow
  have hmt_pos : 0 < (m : ℝ) ^ t := by positivity
  have hmul : A / Real.logb 2 c ≤ (m : ℝ) ^ t := by
    rw [div_le_iff₀ hlogc_pos]
    calc
      A = (A / (m : ℝ) ^ t) * (m : ℝ) ^ t := by field_simp [hmt_pos.ne']
      _ ≤ Real.logb 2 c * (m : ℝ) ^ t := mul_le_mul_of_nonneg_right hlogc_ge hmt_pos.le
      _ = (m : ℝ) ^ t * Real.logb 2 c := mul_comm _ _
  have hlog_le : Real.logb 2 (A / Real.logb 2 c) ≤ Real.logb 2 ((m : ℝ) ^ t) :=
    (Real.logb_le_logb (by norm_num) (div_pos hA hlogc_pos) hmt_pos).2 hmul
  rw [Real.logb_div hA.ne' hlogc_pos.ne', Real.logb_pow] at hlog_le
  rw [ge_iff_le, div_le_iff₀ hlogm_pos]
  exact hlog_le

private lemma two_rpow_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (2 : ℝ) ^ x ≤ 1 + 2 * x := by
  have hlog2_pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith [Real.exp_one_gt_d9])
  have hu0 : 0 ≤ Real.log 2 * x := mul_nonneg hlog2_pos hx0
  have hux : Real.log 2 * x ≤ x := mul_le_of_le_one_left hx0 hlog2_lt.le
  have hu1 : Real.log 2 * x ≤ 1 / 2 := hux.trans hx1
  have hexp_ge : 1 - Real.log 2 * x ≤ Real.exp (-(Real.log 2 * x)) := by
    linarith [Real.add_one_le_exp (-(Real.log 2 * x))]
  have hexp_le : Real.exp (Real.log 2 * x) ≤ (1 - Real.log 2 * x)⁻¹ := by
    rw [← inv_inv (Real.exp (Real.log 2 * x)), ← Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp_ge
  have hinv_le : (1 - Real.log 2 * x)⁻¹ ≤ 1 + 2 * (Real.log 2 * x) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  rw [Real.rpow_def_of_pos (by norm_num)]
  linarith [hexp_le.trans hinv_le]

/-! ### Discrepancy 1: Negative Nonzero Inputs in `comp` -/

/-- For negative nonzero inputs `a = -2, b = 1` (`a < b`), the ratio `a ^ k / (a ^ k + b ^ k)`
converges to `1` while `compExact a b = 0`; for `a = -1, b = 1`, the denominator vanishes on
every odd exponent `k` and the ratio equals `1 / 2` on every even exponent `k`, so the limit
does not equal `compExact (-1) 1 = 0`. -/
theorem erratum_comp_negative_counterexample :
    ((-2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (-2 : ℝ) < 1 ∧
      Filter.Tendsto (fun k : ℕ ↦ (-2 : ℝ) ^ k / ((-2 : ℝ) ^ k + (1 : ℝ) ^ k))
        Filter.atTop (nhds 1) ∧
      compExact (-2) 1 = 0 ∧
      ¬ Filter.Tendsto (fun k : ℕ ↦ (-2 : ℝ) ^ k / ((-2 : ℝ) ^ k + (1 : ℝ) ^ k))
        Filter.atTop (nhds (compExact (-2) 1))) ∧
    ((-1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (-1 : ℝ) < 1 ∧
      (∀ k : ℕ, Odd k → (-1 : ℝ) ^ k + (1 : ℝ) ^ k = 0) ∧
      (∀ k : ℕ, Even k → (-1 : ℝ) ^ k / ((-1 : ℝ) ^ k + (1 : ℝ) ^ k) = 1 / 2) ∧
      compExact (-1) 1 = 0 ∧
      ¬ Filter.Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ k / ((-1 : ℝ) ^ k + (1 : ℝ) ^ k))
        Filter.atTop (nhds (compExact (-1) 1))) := by
  have hcomp_neg2 : compExact (-2) 1 = 0 := compExact_of_gt (by norm_num)
  have hcomp_neg1 : compExact (-1) 1 = 0 := compExact_of_gt (by norm_num)
  have hhalf_tend : Filter.Tendsto (fun k : ℕ ↦ (-1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun k : ℕ ↦ ‖(-1 / 2 : ℝ) ^ k‖) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
      ext k; rw [norm_pow, Real.norm_eq_abs]; norm_num
    rw [hnorm]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim_neg2 : Filter.Tendsto
      (fun k : ℕ ↦ (-2 : ℝ) ^ k / ((-2 : ℝ) ^ k + (1 : ℝ) ^ k)) Filter.atTop (nhds 1) := by
    have hlim_aux : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (1 + (-1 / 2 : ℝ) ^ k))
        Filter.atTop (nhds 1) := by
      simpa [Pi.div_def] using Filter.Tendsto.div (tendsto_const_nhds (x := (1 : ℝ)))
        (tendsto_const_nhds.add hhalf_tend) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    refine hlim_aux.congr' (Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
    have h2k_ge : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have hpow_ne : (-2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have habs : |(-2 : ℝ) ^ k| = (2 : ℝ) ^ k := by rw [abs_pow]; norm_num
    have hden_ne : (-2 : ℝ) ^ k + (1 : ℝ) ^ k ≠ 0 := by
      intro h0
      rw [one_pow] at h0
      have heq : (-2 : ℝ) ^ k = -1 := by linarith
      rw [heq] at habs; norm_num at habs; linarith
    have hhalf_eq : (-1 / 2 : ℝ) ^ k = (1 : ℝ) ^ k / (-2 : ℝ) ^ k := by
      rw [← div_pow, show (1 : ℝ) / (-2 : ℝ) = -1 / 2 by norm_num]
    rw [hhalf_eq]
    field_simp [hpow_ne, hden_ne]
  have hnot_neg2 :
      ¬ Filter.Tendsto (fun k : ℕ ↦ (-2 : ℝ) ^ k / ((-2 : ℝ) ^ k + (1 : ℝ) ^ k))
        Filter.atTop (nhds (compExact (-2) 1)) := by
    rw [hcomp_neg2]
    intro h0
    exact one_ne_zero (tendsto_nhds_unique hlim_neg2 h0)
  have hodd : ∀ k : ℕ, Odd k → (-1 : ℝ) ^ k + (1 : ℝ) ^ k = 0 := fun k hk ↦ by
    rw [hk.neg_one_pow, one_pow]; norm_num
  have heven : ∀ k : ℕ, Even k → (-1 : ℝ) ^ k / ((-1 : ℝ) ^ k + (1 : ℝ) ^ k) = 1 / 2 :=
    fun k hk ↦ by rw [hk.neg_one_pow, one_pow]; norm_num
  have hnot_neg1 :
      ¬ Filter.Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ k / ((-1 : ℝ) ^ k + (1 : ℝ) ^ k))
        Filter.atTop (nhds (compExact (-1) 1)) := by
    rw [hcomp_neg1]
    intro h0
    have hev := (tendsto_nhds.1 h0) (Set.Iio (1 / 4 : ℝ)) isOpen_Iio (by norm_num)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
    have hval := hK (2 * K) (by omega)
    dsimp only at hval
    rw [heven (2 * K) (even_two_mul K)] at hval
    norm_num at hval
  exact ⟨⟨by norm_num, by norm_num, by norm_num, hlim_neg2, hcomp_neg2, hnot_neg2⟩,
    ⟨by norm_num, by norm_num, by norm_num, hodd, heven, hcomp_neg1, hnot_neg1⟩⟩

/-! ### Discrepancy 2: Dimension `n = 1` and Missing `DistinctCoords` (`D^n`) -/

/-- At `n = 1`, the error bounds `((n : ℝ) * (n - 1) / 2) * 2 ^ (-α)` and
`(3 / 2 : ℝ) * n * (n - 1) * 2 ^ (-α)` vanish for every `α : ℝ`, so the strict error
inequalities fail on `v = fun _ : Fin 1 ↦ 1` for all parameters `(d, d', m, t)`. -/
theorem erratum_low_error_n_one_fails (α : ℝ) (d d' m t : ℕ) :
    let n : ℕ := 1
    let v : Fin 1 → ℝ := fun _ ↦ 1
    IsBinaryVec v ∧ (∀ i : Fin 1, v i ∈ Set.Icc (0 : ℝ) 1) ∧
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * (2 : ℝ) ^ (-α) = 0 ∧
      (3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ (-α) = 0 ∧
      ¬ (|lowApprox v d d' m t - (lowReal v : ℝ)| <
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * (2 : ℝ) ^ (-α)) ∧
      ¬ (|lowApprox v d d' m t - (lowReal v : ℝ)| <
        (3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ (-α)) := by
  dsimp only
  have hbin : IsBinaryVec (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    rw [isBinaryVec_iff]; intro i; right; rfl
  have hmem : ∀ i : Fin 1, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by constructor <;> norm_num
  have hzero1 : (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / 2) * (2 : ℝ) ^ (-α) = 0 := by norm_num
  have hzero2 : (3 / 2 : ℝ) * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) * (2 : ℝ) ^ (-α) = 0 := by
    norm_num
  refine ⟨hbin, hmem, hzero1, hzero2, ?_, ?_⟩
  · rw [hzero1]; exact not_lt_of_ge (abs_nonneg _)
  · rw [hzero2]; exact not_lt_of_ge (abs_nonneg _)

/-- At `n = 1`, `Fin 1` has only a single index `(0 : Fin 1) = ⟨1 - 1, _⟩`, so the sharpness
separation `0 ≠ n - 1` and `lowReal v ≠ maxidx (transS v')` cannot hold when `n = 1`. -/
theorem erratum_low_maxidx_sharp_n_one_fails :
    (0 : Fin 1) = ⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.one_pos⟩ ∧
      ∀ v v' : Fin 1 → ℝ, lowReal v = maxidx (transS v') :=
  ⟨rfl, fun _ _ ↦ Subsingleton.elim _ _⟩

private lemma maxIdxInit_const_one_two (d' : ℕ) :
    maxIdxInit (fun _ : Fin 2 ↦ (1 : ℝ)) d' = fun _ ↦ 1 / 2 := by
  have hsum : ∑ j : Fin 2, (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 := by rw [Fin.sum_univ_two]; norm_num
  have hmul : (1 : ℝ) * goldschmidtInv 1 d' = 1 := by
    rw [goldschmidtInv_mul_eq]; simp
  have hI : goldschmidtInv 1 d' = 1 := by linarith
  have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < 2 - 1) = {0} := by decide
  have h0 : maxIdxInit (fun _ : Fin 2 ↦ (1 : ℝ)) d' 0 = 1 / 2 := by
    rw [maxIdxInit_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : Fin 2).val < 2 - 1) h, hsum, hI]
    norm_num
  have h1 : maxIdxInit (fun _ : Fin 2 ↦ (1 : ℝ)) d' 1 = 1 / 2 := by
    rw [maxIdxInit_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      hfilt, Finset.sum_singleton, hsum, hI]
    norm_num
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma maxIdxApprox_const_one_two_eq_half (d d' : ℕ) :
    ∀ t : ℕ, maxIdxApprox (fun _ : Fin 2 ↦ (1 : ℝ)) d d' 1 t = fun _ ↦ 1 / 2 := by
  intro t; induction t with
  | zero =>
    rw [maxIdxApprox_apply, Function.iterate_zero_apply]
    exact maxIdxInit_const_one_two d'
  | succ k ih =>
    rw [maxIdxApprox_apply, Function.iterate_succ_apply', ← maxIdxApprox_apply, ih]
    have hsum : ∑ j : Fin 2, (1 / 2 : ℝ) ^ 1 = 1 := by rw [Fin.sum_univ_two]; norm_num
    have hmul : (1 : ℝ) * goldschmidtInv 1 d = 1 := by
      rw [goldschmidtInv_mul_eq]; simp
    have hI : goldschmidtInv 1 d = 1 := by linarith
    have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < 2 - 1) = {0} := by decide
    have h0 : maxIdxStep d 1 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 0 = 1 / 2 := by
      rw [maxIdxStep_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : Fin 2).val < 2 - 1) h, hsum, hI]
      norm_num
    have h1 : maxIdxStep d 1 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1 = 1 / 2 := by
      rw [maxIdxStep_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
        hfilt, Finset.sum_singleton, hsum, hI]
      norm_num
    ext i; fin_cases i
    · exact h0
    · exact h1

private lemma maxIdxApprox_const_one_two_coord0_le (d d' m : ℕ) (hm : 1 ≤ m) :
    ∀ t : ℕ, maxIdxApprox (fun _ : Fin 2 ↦ (1 : ℝ)) d d' m t 0 ≤ 1 / 2 := by
  have hmem0 : ∀ i : Fin 2, (1 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) := fun _ ↦ by
    constructor <;> norm_num
  intro t; induction t with
  | zero =>
    rw [maxIdxApprox_apply, Function.iterate_zero_apply, maxIdxInit_const_one_two d']
  | succ k ih =>
    rw [maxIdxApprox_apply, Function.iterate_succ_apply', ← maxIdxApprox_apply]
    set b := maxIdxApprox (fun _ : Fin 2 ↦ (1 : ℝ)) d d' m k
    have hb0 : 0 < b 0 := (maxIdxApprox_mem_Ioo (by decide) hmem0 d d' hm k 0).1
    have hb1 : 0 < b 1 := (maxIdxApprox_mem_Ioo (by decide) hmem0 d d' hm k 1).1
    have hbsum : b 0 + b 1 = 1 := by
      have hs := maxIdxApprox_sum_eq_one (fun _ : Fin 2 ↦ (1 : ℝ)) d d' m k
      rw [Fin.sum_univ_two] at hs
      exact hs
    have hble : b 0 ≤ b 1 := by linarith
    have hpow : b 0 ^ m ≤ b 1 ^ m := pow_le_pow_left₀ hb0.le hble m
    have hS_pos : 0 < ∑ j : Fin 2, b j ^ m := by
      rw [Fin.sum_univ_two]; exact add_pos (pow_pos hb0 m) (pow_pos hb1 m)
    have hI_le : goldschmidtInv (∑ j : Fin 2, b j ^ m) d ≤ (∑ j : Fin 2, b j ^ m)⁻¹ :=
      goldschmidtInv_le_inv hS_pos d
    rw [maxIdxStep_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : Fin 2).val < 1) h]
    calc b 0 ^ m * goldschmidtInv (∑ j : Fin 2, b j ^ m) d
        ≤ b 0 ^ m * (∑ j : Fin 2, b j ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_left hI_le (pow_nonneg hb0.le m)
      _ = b 0 ^ m / (b 0 ^ m + b 1 ^ m) := by rw [Fin.sum_univ_two, div_eq_mul_inv]
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- Omitting `DistinctCoords` (`D^n`) breaks `MaxIdx` accuracy: on `n = 2` with uniform input
`x₂ = ![1, 1]`, `maxIdxApprox` returns `![1 / 2, 1 / 2]` whenever `m = 1` or `t = 0` (at
distance `1 / 2` from every basis vector) and keeps coordinate `0` at most `1 / 2` for all
`1 ≤ m`; on `n = 3` with `x₃ = ![1, 1, 1 / 2]`, `maxIdxApprox` fails `< 2 ^ (-2)` relative to
`stdBasis (maxidx x₃)` for every choice of parameters `(d, d', m, t)` with `1 ≤ m`. -/
theorem erratum_maxidx_missing_distinct_fails :
    let x2 : Fin 2 → ℝ := fun _ ↦ 1
    let x3 : Fin 3 → ℝ := ![1, 1, 1 / 2]
    (∀ i : Fin 2, x2 i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) ∧ ¬ DistinctCoords x2 ∧
      (∀ d d' m t : ℕ, m = 1 ∨ t = 0 → ∀ k : Fin 2,
        ‖maxIdxApprox x2 d d' m t - stdBasis k‖ = 1 / 2) ∧
      (∀ d d' m t : ℕ, 1 ≤ m → 1 / 2 ≤ ‖maxIdxApprox x2 d d' m t - stdBasis 0‖) ∧
      (∀ i : Fin 3, x3 i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) ∧ ¬ DistinctCoords x3 ∧
      (∀ d d' m t : ℕ, 1 ≤ m →
        1 / 2 < ‖maxIdxApprox x3 d d' m t - stdBasis (maxidx x3)‖ ∧
        ¬ (‖maxIdxApprox x3 d d' m t - stdBasis (maxidx x3)‖ < (2 : ℝ) ^ (-2 : ℝ))) := by
  dsimp only
  have hx2_mem : ∀ i : Fin 2, (1 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) := fun _ ↦ by
    constructor <;> norm_num
  have hx2_ndist : ¬ DistinctCoords (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    rw [distinctCoords_iff]; intro hinj; exact absurd (@hinj 0 1 rfl) (by decide)
  have hx2_half : ∀ d d' m t : ℕ, m = 1 ∨ t = 0 → ∀ k : Fin 2,
      ‖maxIdxApprox (fun _ : Fin 2 ↦ (1 : ℝ)) d d' m t - stdBasis k‖ = 1 / 2 := by
    intro d d' m t hmt k
    have heq : maxIdxApprox (fun _ : Fin 2 ↦ (1 : ℝ)) d d' m t = fun _ ↦ 1 / 2 := by
      rcases hmt with rfl | rfl
      · exact maxIdxApprox_const_one_two_eq_half d d' t
      · rw [maxIdxApprox_apply, Function.iterate_zero_apply]
        exact maxIdxInit_const_one_two d'
    rw [heq]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i; rw [Pi.sub_apply, Real.norm_eq_abs, stdBasis_apply]
      fin_cases i <;> fin_cases k <;> norm_num
    · have h0 : ‖((fun _ : Fin 2 ↦ (1 / 2 : ℝ)) - stdBasis k) k‖ = 1 / 2 := by
        rw [Pi.sub_apply, Real.norm_eq_abs, stdBasis_self]; norm_num
      calc (1 / 2 : ℝ) = ‖((fun _ : Fin 2 ↦ (1 / 2 : ℝ)) - stdBasis k) k‖ := h0.symm
        _ ≤ ‖(fun _ : Fin 2 ↦ (1 / 2 : ℝ)) - stdBasis k‖ :=
            norm_le_pi_norm ((fun _ : Fin 2 ↦ (1 / 2 : ℝ)) - stdBasis k) k
  have hx2_ge : ∀ d d' m t : ℕ, 1 ≤ m →
      1 / 2 ≤ ‖maxIdxApprox (fun _ : Fin 2 ↦ (1 : ℝ)) d d' m t - stdBasis 0‖ := by
    intro d d' m t hm
    have h0le := maxIdxApprox_const_one_two_coord0_le d d' m hm t
    have h0 : 1 / 2 ≤
        ‖(maxIdxApprox (fun _ : Fin 2 ↦ (1 : ℝ)) d d' m t - stdBasis (0 : Fin 2)) 0‖ := by
      rw [Pi.sub_apply, Real.norm_eq_abs, stdBasis_self, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      linarith
    exact h0.trans
      (norm_le_pi_norm (maxIdxApprox (fun _ : Fin 2 ↦ (1 : ℝ)) d d' m t - stdBasis (0 : Fin 2)) 0)
  let x3 : Fin 3 → ℝ := ![1, 1, 1 / 2]
  have hx3_mem : ∀ i : Fin 3, x3 i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) := fun i ↦ by
    fin_cases i <;> dsimp [x3] <;> constructor <;> norm_num
  have hx3_ndist : ¬ DistinctCoords x3 := by
    rw [distinctCoords_iff]; intro hinj
    exact absurd (@hinj 0 1 (by simp [x3])) (by decide)
  have hx3_eq01 : ∀ d d' m t : ℕ,
      maxIdxApprox x3 d d' m t 0 = maxIdxApprox x3 d d' m t 1 := by
    intro d d' m t; induction t with
    | zero =>
      rw [maxIdxApprox_apply, Function.iterate_zero_apply]
      rw [maxIdxInit_apply, maxIdxInit_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : Fin 3).val < 3 - 1) h,
        ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (1 : Fin 3).val < 3 - 1) h]
      have hx01 : x3 0 = x3 1 := by simp [x3]
      rw [hx01]
    | succ k ih =>
      rw [maxIdxApprox_apply, Function.iterate_succ_apply', ← maxIdxApprox_apply]
      rw [maxIdxStep_apply, maxIdxStep_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : Fin 3).val < 3 - 1) h,
        ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (1 : Fin 3).val < 3 - 1) h, ih]
  have hx3_fail : ∀ d d' m t : ℕ, 1 ≤ m →
      1 / 2 < ‖maxIdxApprox x3 d d' m t - stdBasis (maxidx x3)‖ ∧
      ¬ (‖maxIdxApprox x3 d d' m t - stdBasis (maxidx x3)‖ < (2 : ℝ) ^ (-2 : ℝ)) := by
    intro d d' m t hm
    set b := maxIdxApprox x3 d d' m t
    have hb_eq : b 0 = b 1 := hx3_eq01 d d' m t
    have hb2_pos : 0 < b 2 := (maxIdxApprox_mem_Ioo (by decide) hx3_mem d d' hm t 2).1
    have hbsum : b 0 + b 1 + b 2 = 1 := by
      have hs := maxIdxApprox_sum_eq_one x3 d d' m t
      rw [Fin.sum_univ_three] at hs
      linarith
    have hb0_half : b 0 < 1 / 2 := by linarith
    have hb1_half : b 1 < 1 / 2 := by linarith
    have hmax_ne2 : maxidx x3 ≠ 2 := by
      intro h2
      have hle := le_maxidx x3 0
      rw [h2] at hle
      simp [x3] at hle; norm_num at hle
    have hk_half : b (maxidx x3) < 1 / 2 := by
      have hcases : maxidx x3 = 0 ∨ maxidx x3 = 1 := by omega
      rcases hcases with h0 | h1 <;> [rw [h0]; rw [h1]] <;> assumption
    have hgt_half : 1 / 2 < ‖b - stdBasis (maxidx x3)‖ := by
      have h0 : 1 / 2 < ‖(b - stdBasis (maxidx x3)) (maxidx x3)‖ := by
        rw [Pi.sub_apply, Real.norm_eq_abs, stdBasis_self, abs_sub_comm,
          abs_of_pos (by linarith)]
        linarith
      exact h0.trans_le (norm_le_pi_norm (b - stdBasis (maxidx x3)) (maxidx x3))
    refine ⟨hgt_half, ?_⟩
    have hpow : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
    rw [hpow]; linarith
  exact ⟨hx2_mem, hx2_ndist, hx2_half, hx2_ge, hx3_mem, hx3_ndist, hx3_fail⟩

/-! ### Discrepancy 3: Un-repaired Cheon Theorem 4 and `LowComp` Parameters -/

/-- Counterexample to the un-repaired parameter conditions of Cheon et al. (2019), Theorem 4:
with `x = 21 / 40, y = 1 / 2, c = 21 / 20, α = 1, m = 2, t = 5, d = 3, d' = 1`, all
un-repaired inequalities hold, yet `compApprox x y d d' m t < 1 / 2` while `compExact x y = 1`,
so the error strictly exceeds `2 ^ (-α) = 1 / 2`. -/
theorem erratum_cheon_thm4_unrepaired_fails :
    let x : ℝ := 21 / 40
    let y : ℝ := 1 / 2
    let c : ℝ := 21 / 20
    let α : ℝ := 1
    let m : ℕ := 2
    let t : ℕ := 5
    let d : ℕ := 3
    let d' : ℕ := 1
    x ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) ∧ y ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) ∧ x ≠ y ∧
      c ∈ Set.Ioo (1 : ℝ) 3 ∧ c ≤ max x y / min x y ∧
      (t : ℝ) ≥ (Real.logb 2 (α + 1) - Real.logb 2 (Real.logb 2 c)) / Real.logb 2 m ∧
      (d : ℝ) ≥ Real.logb 2 (α + t + 2) + m - 2 ∧
      (d' : ℝ) ≥ Real.logb 2 (α + 2) - 1 ∧
      compExact x y = 1 ∧ compApprox x y d d' m t < 1 / 2 ∧
      (2 : ℝ) ^ (-α) < |compApprox x y d d' m t - compExact x y| := by
  dsimp only; simp only [Nat.cast_ofNat, Nat.cast_one]
  have ht_ge : (5 : ℝ) ≥
      (Real.logb 2 ((1 : ℝ) + 1) - Real.logb 2 (Real.logb 2 (21 / 20))) / Real.logb 2 2 := by
    have hpow : (2 : ℝ) ^ (((1 : ℝ) + 1) / (2 : ℝ) ^ (5 : ℕ)) ≤ 21 / 20 := by
      have hexp : ((1 : ℝ) + 1) / (2 : ℝ) ^ (5 : ℕ) = 1 / 16 := by norm_num
      have hlt : ((2 : ℝ) ^ (1 / 16 : ℝ)) ^ 16 < (21 / 20 : ℝ) ^ 16 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hexp]
      exact le_of_lt ((pow_lt_pow_iff_left₀ (by positivity) (by norm_num)
        (by norm_num : 16 ≠ 0)).1 hlt)
    exact logb_div_ge_of_pow_ge (by norm_num) (by norm_num) (by decide) hpow
  have hd_ge : (3 : ℝ) ≥ Real.logb 2 (1 + 5 + 2) + 2 - 2 := by
    rw [show (1 : ℝ) + 5 + 2 = (2 : ℝ) ^ (3 : ℕ) by norm_num, logb_two_pow_eq]
    norm_num
  have hd'_ge : (1 : ℝ) ≥ Real.logb 2 (1 + 2) - 1 := by
    have h3 : Real.logb 2 (1 + 2 : ℝ) < (2 : ℕ) :=
      logb_two_lt_of_lt_two_pow (by norm_num) (by norm_num)
    norm_num at h3 ⊢; linarith
  have hcomp_ex : compExact (21 / 40) (1 / 2) = 1 := compExact_of_lt (by norm_num)
  have ha0_lt : (21 / 40 : ℝ) / 2 * goldschmidtInv ((21 / 40 + 1 / 2) / 2) 1 < 1 / 2 := by
    have hmul := goldschmidtInv_mul_eq ((21 / 40 + 1 / 2 : ℝ) / 2) 1
    have hI : goldschmidtInv ((21 / 40 + 1 / 2 : ℝ) / 2) 1 =
        (1 - (1 - (21 / 40 + 1 / 2 : ℝ) / 2) ^ 4) / ((21 / 40 + 1 / 2 : ℝ) / 2) := by
      rw [eq_div_iff (by norm_num), mul_comm]; simpa using hmul
    rw [hI]; norm_num
  have ha0_pos : 0 < (21 / 40 : ℝ) / 2 * goldschmidtInv ((21 / 40 + 1 / 2) / 2) 1 :=
    mul_pos (by norm_num) (goldschmidtInv_pos (by norm_num) (by norm_num) 1)
  have hat_lt : compApprox (21 / 40) (1 / 2) 3 1 2 5 < 1 / 2 := by
    rw [compApprox_apply]
    exact (iterate_compStep_lt_half (by decide) ha0_pos ha0_lt 5).2
  have herr : (2 : ℝ) ^ (-(1 : ℝ)) <
      |compApprox (21 / 40) (1 / 2) 3 1 2 5 - compExact (21 / 40) (1 / 2)| := by
    have hpos : 0 < 1 - compApprox (21 / 40) (1 / 2) 3 1 2 5 := by linarith
    rw [hcomp_ex, abs_sub_comm, abs_of_pos hpos, show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num]
    linarith
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
    ⟨by norm_num, by norm_num⟩, ?_, ht_ge, hd_ge, hd'_ge, hcomp_ex, hat_lt, herr⟩
  rw [max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 21 / 40),
    min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 21 / 40)]
  norm_num

/-- Counterexample to the un-repaired `LowComp` parameter theorem: with `n = 64`,
`δ = 249 / 1000`, `η = 1 / 4`, `α = 3`, `m = 2`, `t = 26`, `d = 5`, `d' = 2`,
`x = y = fun i ↦ if i = 0 then 1 else 0`, and `Lx = Ly = 0`, all un-repaired inequalities
hold, yet `lowCompApprox n Lx Ly (optimalPhi n δ) d d' m t < 1 / 2` while
`lowcomp (lowReal x).val (lowReal y).val = 1`, so the error strictly exceeds `1 / 2 > η`. -/
theorem erratum_lowcomp_parms_unrepaired_fails :
    let n : ℕ := 64
    let δ : ℝ := 249 / 1000
    let η : ℝ := 1 / 4
    let α : ℝ := 3
    let m : ℕ := 2
    let t : ℕ := 26
    let d : ℕ := 5
    let d' : ℕ := 2
    let x : Fin 64 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let y : Fin 64 → ℝ := x
    let Lx : ℝ := 0
    let Ly : ℝ := 0
    let c : ℝ := Real.sqrt
      (((n : ℝ) ^ 2 + 2 * (1 - 2 * δ) ^ 2) / ((n : ℝ) ^ 2 + 2 * (2 * δ) ^ 2))
    IsBinaryVec x ∧ IsBinaryVec y ∧
      0 < δ ∧ δ < 1 / 4 ∧ 0 < η ∧
      |Lx - (lowReal x : ℝ)| < δ ∧ |Ly - (lowReal y : ℝ)| < δ ∧
      α > -Real.logb 2 η ∧
      (t : ℝ) ≥ (Real.logb 2 (α + 2) - Real.logb 2 (Real.logb 2 c)) / Real.logb 2 m ∧
      (d : ℝ) ≥ Real.logb 2 (α + t + 2) + m - 2 ∧
      (d' : ℝ) ≥ Real.logb 2 (α + 2) - 1 ∧
      lowcomp (lowReal x).val (lowReal y).val = 1 ∧
      lowCompApprox n Lx Ly (optimalPhi n δ) d d' m t < 1 / 2 ∧
      η < |lowCompApprox n Lx Ly (optimalPhi n δ) d d' m t -
        lowcomp (lowReal x).val (lowReal y).val| := by
  dsimp only; simp only [Nat.cast_ofNat]
  let x : Fin 64 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hx_bin : IsBinaryVec x := by
    rw [isBinaryVec_iff]; intro i; dsimp [x]; split_ifs <;> simp
  have hlow_x : lowReal x = 0 := by
    refine lowReal_eq_of_eq_one (by simp [x]) fun j hj ↦ ?_
    have hj0 : j ≠ 0 := ne_of_gt hj
    simp [x, hj0]
  have hLx_err : |(0 : ℝ) - (lowReal x : ℝ)| < 249 / 1000 := by
    rw [hlow_x]; norm_num
  have halpha_eta : (3 : ℝ) > -Real.logb 2 (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  set c : ℝ := Real.sqrt
    (((64 : ℝ) ^ 2 + 2 * (1 - 2 * (249 / 1000)) ^ 2) /
      ((64 : ℝ) ^ 2 + 2 * (2 * (249 / 1000)) ^ 2))
  have hc_sq : c ^ 2 = ((64 : ℝ) ^ 2 + 2 * (1 - 2 * (249 / 1000)) ^ 2) /
      ((64 : ℝ) ^ 2 + 2 * (2 * (249 / 1000)) ^ 2) :=
    Real.sq_sqrt (by norm_num)
  have hc_gt1 : 1 < c := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpow_c : (2 : ℝ) ^ (((3 : ℝ) + 2) / (2 : ℝ) ^ (26 : ℕ)) ≤ c := by
    have hc2_ge : (1 + (1 / 1024251 : ℝ)) ^ 2 ≤ c ^ 2 := by
      rw [hc_sq]; norm_num
    have hc_ge : 1 + (1 / 1024251 : ℝ) ≤ c :=
      (pow_le_pow_iff_left₀ (by norm_num) (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)).1 hc2_ge
    have hrpow : (2 : ℝ) ^ (((3 : ℝ) + 2) / (2 : ℝ) ^ (26 : ℕ)) ≤
        1 + 2 * (((3 : ℝ) + 2) / (2 : ℝ) ^ (26 : ℕ)) :=
      two_rpow_le_one_add_two_mul (by norm_num) (by norm_num)
    have hnum : 1 + 2 * (((3 : ℝ) + 2) / (2 : ℝ) ^ (26 : ℕ)) ≤ 1 + (1 / 1024251 : ℝ) := by
      norm_num
    exact hrpow.trans (hnum.trans hc_ge)
  have ht_ge : (26 : ℝ) ≥
      (Real.logb 2 ((3 : ℝ) + 2) - Real.logb 2 (Real.logb 2 c)) / Real.logb 2 2 :=
    logb_div_ge_of_pow_ge hc_gt1 (by norm_num) (by decide) hpow_c
  have hd_ge : (5 : ℝ) ≥ Real.logb 2 (3 + 26 + 2) + 2 - 2 := by
    have h31 : Real.logb 2 (3 + 26 + 2 : ℝ) < (5 : ℕ) :=
      logb_two_lt_of_lt_two_pow (by norm_num) (by norm_num)
    norm_num at h31 ⊢; linarith
  have hd'_ge : (2 : ℝ) ≥ Real.logb 2 (3 + 2) - 1 := by
    have h5 : Real.logb 2 (3 + 2 : ℝ) < (3 : ℕ) :=
      logb_two_lt_of_lt_two_pow (by norm_num) (by norm_num)
    norm_num at h5 ⊢; linarith
  have hlowcomp_eq : lowcomp (lowReal x).val (lowReal x).val = 1 := lowcomp_self _
  have hc_bound := lowcomp_c_bound (n := 64) (by norm_num : (0 : ℝ) < 249 / 1000)
    (by norm_num : (249 / 1000 : ℝ) < 1 / 4)
  set xTC : ℝ := transTC 64 ((optimalPhi 64 (249 / 1000)) ^ 2)
  have hxTC_eq : xTC = Real.sqrt
      ((1 / 2 + (2 * (249 / 1000) / (64 : ℝ)) ^ 2) *
        (1 / 2 + ((1 - 2 * (249 / 1000)) / (64 : ℝ)) ^ 2)) := hc_bound.2.1
  have hxTC_gt : 1 / 2 < xTC := by
    rw [hxTC_eq, Real.lt_sqrt (by norm_num)]
    norm_num
  have hxTC_lt : xTC < 1 / 2 + 1 / 16000 := by
    rw [hxTC_eq, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hyTC_eq : transTC 64 (((0 : ℝ) - 0) ^ 2) = 1 / 2 := by rw [transTC_eq]; norm_num
  set u0 : ℝ := (xTC + 1 / 2) / 2
  have hu0_gt : 1 / 2 < u0 := by dsimp [u0]; linarith
  have hu0_lt : u0 < 1 / 2 + 1 / 32000 := by dsimp [u0]; linarith
  have h1u0_gt : 1 / 2 - 1 / 32000 < 1 - u0 := by linarith
  have h1u0_pow : (1 / 2 - 1 / 32000 : ℝ) ^ 8 < (1 - u0) ^ 8 :=
    pow_lt_pow_left₀ h1u0_gt (by norm_num) (by norm_num)
  have ha0_eq : xTC / 2 * goldschmidtInv ((xTC + 1 / 2) / 2) 2 =
      xTC / (xTC + 1 / 2) * (1 - (1 - u0) ^ 8) := by
    have hmul := goldschmidtInv_mul_eq u0 2
    have hI : goldschmidtInv u0 2 = (1 - (1 - u0) ^ 8) / u0 := by
      rw [eq_div_iff (by linarith), mul_comm]; simpa using hmul
    change xTC / 2 * goldschmidtInv u0 2 = _
    rw [hI]; dsimp [u0]; field_simp [(by linarith : xTC + 1 / 2 ≠ 0)]
  have ha0_lt : xTC / 2 * goldschmidtInv ((xTC + 1 / 2) / 2) 2 < 1 / 2 := by
    rw [ha0_eq]
    have hfac1 : xTC / (xTC + 1 / 2) < 1 / 2 + 1 / 16000 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have hfac2 : 1 - (1 - u0) ^ 8 < 1 - (1 / 2 - 1 / 32000 : ℝ) ^ 8 := by linarith
    have h2_pos : 0 < 1 - (1 - u0) ^ 8 := by
      rw [show (8 : ℕ) = 2 ^ (2 + 1) by norm_num, ← goldschmidtInv_error_eq]
      have hm := mul_pos (by linarith : 0 < u0)
        (goldschmidtInv_pos (x := u0) (by linarith) (by linarith) 2)
      linarith
    calc
      xTC / (xTC + 1 / 2) * (1 - (1 - u0) ^ 8)
          < (1 / 2 + 1 / 16000) * (1 - (1 / 2 - 1 / 32000 : ℝ) ^ 8) :=
            mul_lt_mul hfac1 hfac2.le h2_pos (by norm_num)
      _ < 1 / 2 := by norm_num
  have ha0_pos : 0 < xTC / 2 * goldschmidtInv ((xTC + 1 / 2) / 2) 2 :=
    mul_pos (by linarith) (goldschmidtInv_pos (by linarith) (by linarith) 2)
  have hat_lt : lowCompApprox 64 0 0 (optimalPhi 64 (249 / 1000)) 5 2 2 26 < 1 / 2 := by
    rw [lowCompApprox_eq, compApprox_apply]
    rw [hyTC_eq]
    exact (iterate_compStep_lt_half (by decide) ha0_pos ha0_lt 26).2
  have herr : (1 / 4 : ℝ) < |lowCompApprox 64 0 0 (optimalPhi 64 (249 / 1000)) 5 2 2 26 -
      lowcomp (lowReal x).val (lowReal x).val| := by
    have hpos : 0 < 1 - lowCompApprox 64 0 0 (optimalPhi 64 (249 / 1000)) 5 2 2 26 := by linarith
    rw [hlowcomp_eq, abs_sub_comm, abs_of_pos hpos]; linarith
  exact ⟨hx_bin, hx_bin, by norm_num, by norm_num, by norm_num, hLx_err, hLx_err,
    halpha_eta, ht_ge, hd_ge, hd'_ge, hlowcomp_eq, hat_lt, herr⟩

/-! ### Discrepancy 4: Un-repaired Cheon Theorem 5 and `Low` Parameters -/

private lemma one_add_rpow_le_inv_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    1 + y ≤ (1 - y)⁻¹ := by
  rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
  nlinarith

private lemma one_sub_pow_gt_exp {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) (N : ℕ)
    (hNS : (N : ℝ) * (S / (1 - S)) < 17) : (3 : ℝ) ^ (-17 : ℤ) < (1 - S) ^ N := by
  have hu : 0 < S / (1 - S) := div_pos hS0 (by linarith)
  have hexp_le : Real.exp (-(S / (1 - S))) ≤ 1 - S := by
    have hadd : (1 - S)⁻¹ ≤ Real.exp (S / (1 - S)) := by
      have h1 : S / (1 - S) + 1 = (1 - S)⁻¹ := by field_simp [(by linarith : 1 - S ≠ 0)]; ring
      rw [← h1]
      exact Real.add_one_le_exp (S / (1 - S))
    rw [Real.exp_neg]
    exact (inv_anti₀ (inv_pos.2 (by linarith)) hadd).trans_eq (inv_inv (1 - S))
  have hpow_le : Real.exp (-((N : ℝ) * (S / (1 - S)))) ≤ (1 - S) ^ N := by
    rw [show -((N : ℝ) * (S / (1 - S))) = (N : ℝ) * -(S / (1 - S)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_le N
  have hexp_lt : (3 : ℝ) ^ (-17 : ℤ) < Real.exp (-17) := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have he17 : Real.exp 17 < (3 : ℝ) ^ 17 := by
      rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    rw [zpow_neg, show (3 : ℝ) ^ (17 : ℤ) = (3 : ℝ) ^ (17 : ℕ) by norm_num,
      show (-17 : ℝ) = -17 by rfl, Real.exp_neg]
    exact inv_strictAnti₀ (Real.exp_pos 17) he17
  exact hexp_lt.trans ((Real.exp_lt_exp.2 (by linarith)).trans_le hpow_le)

private lemma maxIdxStep_two_preserve_lt_half {d m : ℕ} (hm : 1 ≤ m) {b : Fin 2 → ℝ}
    (hb0 : 0 < b 0) (hb1 : 0 < b 1) (hbsum : b 0 + b 1 = 1) (hb_lt : b 0 < 1 / 2) :
    0 < maxIdxStep d m b 0 ∧ 0 < maxIdxStep d m b 1 ∧
      maxIdxStep d m b 0 + maxIdxStep d m b 1 = 1 ∧ maxIdxStep d m b 0 < 1 / 2 := by
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  have hbpos : ∀ i : Fin 2, 0 < b i := fun i ↦ by
    fin_cases i
    · exact hb0
    · exact hb1
  have hpos0 := maxIdxStep_pos (n := 2) (by decide) d hm hbpos
    (by simpa [Fin.sum_univ_two] using hbsum) 0
  have hpos1 := maxIdxStep_pos (n := 2) (by decide) d hm hbpos
    (by simpa [Fin.sum_univ_two] using hbsum) 1
  have hsum1 : maxIdxStep d m b 0 + maxIdxStep d m b 1 = 1 := by
    simpa [Fin.sum_univ_two] using maxIdxStep_sum_eq_one d m b
  have hlt1 : b 0 < b 1 := by linarith
  have hpow : b 0 ^ m < b 1 ^ m := pow_lt_pow_left₀ hlt1 hb0.le hm_ne
  have hS_pos : 0 < ∑ j : Fin 2, b j ^ m := by
    rw [Fin.sum_univ_two]; exact add_pos (pow_pos hb0 m) (pow_pos hb1 m)
  have hI_le : goldschmidtInv (∑ j : Fin 2, b j ^ m) d ≤ (∑ j : Fin 2, b j ^ m)⁻¹ :=
    goldschmidtInv_le_inv hS_pos d
  have hstep0 : maxIdxStep d m b 0 < 1 / 2 := by
    rw [maxIdxStep_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : Fin 2).val < 1) h,
      Fin.sum_univ_two]
    rw [Fin.sum_univ_two] at hI_le hS_pos
    calc b 0 ^ m * goldschmidtInv (b 0 ^ m + b 1 ^ m) d
        ≤ b 0 ^ m / (b 0 ^ m + b 1 ^ m) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hI_le (pow_nonneg hb0.le m)
      _ < 1 / 2 := by
          rw [div_lt_div_iff₀ hS_pos (by norm_num)]
          linarith
  exact ⟨hpos0, hpos1, hsum1, hstep0⟩

private lemma thm5_step1_aux {x : Fin 2 → ℝ}
    (hx_mem : ∀ i : Fin 2, x i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2))
    (hx0_eq : x 0 = 7 / 8 + (2 : ℝ) ^ (-39 : ℤ))
    (hx1_eq : x 1 = 7 / 8 - (2 : ℝ) ^ (-39 : ℤ))
    (N : ℕ) (hN_ge : 14 ≤ N) (hN_real : (N : ℝ) = (2 : ℝ) ^ (35 : ℤ))
    (hinv78 : (7 / 8 : ℝ) * goldschmidtInv (7 / 8 : ℝ) 34 = 1 - (1 / 8 : ℝ) ^ N)
    (hinvS : ∀ S : ℝ, S * goldschmidtInv S 34 = 1 - (1 - S) ^ N) :
    maxIdxApprox x 34 34 32 1 0 < 1 / 2 := by
  set b0 := maxIdxInit x 34
  have hb0_sum : b0 0 + b0 1 = 1 := by
    have hs := maxIdxInit_sum_eq_one x 34
    rw [Fin.sum_univ_two] at hs
    exact hs
  have hu0_eq : ∑ j : Fin 2, x j / (2 : ℝ) = 7 / 8 := by
    rw [Fin.sum_univ_two, hx0_eq, hx1_eq]; norm_num
  have hb0_0_eq : b0 0 = (1 / 2 + (2 : ℝ) ^ (-37 : ℤ) / 7) * (1 - (1 / 8 : ℝ) ^ N) := by
    dsimp [b0]
    rw [maxIdxInit_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : Fin 2).val < 1) h]
    simp only [Nat.cast_ofNat]
    rw [hu0_eq]
    have hI : goldschmidtInv (7 / 8 : ℝ) 34 = (8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ N) := by
      linarith
    have hcoef : (7 / 8 + (2 : ℝ) ^ (-39 : ℤ)) / 2 * (8 / 7 : ℝ) =
        1 / 2 + (2 : ℝ) ^ (-37 : ℤ) / 7 := by norm_num
    rw [hI, hx0_eq, ← mul_assoc, hcoef]
  have hb0_0_gt : 1 / 2 < b0 0 := by
    have hpow8 : (1 / 8 : ℝ) ^ N ≤ (1 / 8 : ℝ) ^ 14 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hN_ge
    rw [hb0_0_eq]
    have hge : (1 / 2 + (2 : ℝ) ^ (-37 : ℤ) / 7) * (1 - (1 / 8 : ℝ) ^ 14) ≤
        (1 / 2 + (2 : ℝ) ^ (-37 : ℤ) / 7) * (1 - (1 / 8 : ℝ) ^ N) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hpow8 1) (by norm_num)
    have hnum : (1 / 2 : ℝ) < (1 / 2 + (2 : ℝ) ^ (-37 : ℤ) / 7) * (1 - (1 / 8 : ℝ) ^ 14) := by
      norm_num
    linarith
  have hb0_0_lt : b0 0 < 1 / 2 + (2 : ℝ) ^ (-39 : ℤ) := by
    rw [hb0_0_eq]
    have h18_nn : 0 ≤ (1 / 8 : ℝ) ^ N := pow_nonneg (by norm_num) N
    have hle1 : (1 / 2 + (2 : ℝ) ^ (-37 : ℤ) / 7) * (1 - (1 / 8 : ℝ) ^ N) ≤
        1 / 2 + (2 : ℝ) ^ (-37 : ℤ) / 7 :=
      mul_le_of_le_one_right (by norm_num) (by linarith)
    have hlt2 : 1 / 2 + (2 : ℝ) ^ (-37 : ℤ) / 7 < 1 / 2 + (2 : ℝ) ^ (-39 : ℤ) := by norm_num
    linarith
  have hb0_1_lt : b0 1 < 1 / 2 := by linarith
  have hb0_0_pos : 0 < b0 0 := maxIdxInit_pos (fun i ↦ by linarith [(hx_mem i).1])
    (by rw [Nat.cast_ofNat, hu0_eq]; norm_num) 34 0
  have hb0_1_pos : 0 < b0 1 := maxIdxInit_pos (fun i ↦ by linarith [(hx_mem i).1])
    (by rw [Nat.cast_ofNat, hu0_eq]; norm_num) 34 1
  set S : ℝ := b0 0 ^ 32 + b0 1 ^ 32
  have hS_pos : 0 < S := add_pos (pow_pos hb0_0_pos 32) (pow_pos hb0_1_pos 32)
  have hb00_pow : b0 0 ^ 32 < (2 : ℝ) ^ (-32 : ℤ) + (2 : ℝ) ^ (-64 : ℤ) := by
    have h1 : b0 0 ^ 32 < (1 / 2 + (2 : ℝ) ^ (-39 : ℤ)) ^ 32 :=
      pow_lt_pow_left₀ hb0_0_lt hb0_0_pos.le (by norm_num)
    have hfac : 1 / 2 + (2 : ℝ) ^ (-39 : ℤ) = (1 / 2 : ℝ) * (1 + (2 : ℝ) ^ (-38 : ℤ)) := by
      norm_num
    have hinv : (1 + (2 : ℝ) ^ (-38 : ℤ)) ^ 32 ≤ ((1 - (2 : ℝ) ^ (-38 : ℤ)) ^ 32)⁻¹ := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by norm_num)
        (one_add_rpow_le_inv_one_sub (by norm_num) (by norm_num)) 32
    have hbern : 1 - (32 : ℝ) * (2 : ℝ) ^ (-38 : ℤ) ≤ (1 - (2 : ℝ) ^ (-38 : ℤ)) ^ 32 := by
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -((2 : ℝ) ^ (-38 : ℤ))) 32
    have hinv_le : ((1 - (2 : ℝ) ^ (-38 : ℤ)) ^ 32)⁻¹ ≤
        (1 - (32 : ℝ) * (2 : ℝ) ^ (-38 : ℤ))⁻¹ :=
      inv_anti₀ (by norm_num) hbern
    have hnum_le : (1 / 2 : ℝ) ^ 32 * (1 - (32 : ℝ) * (2 : ℝ) ^ (-38 : ℤ))⁻¹ ≤
        (2 : ℝ) ^ (-32 : ℤ) + (2 : ℝ) ^ (-64 : ℤ) := by norm_num
    rw [hfac, mul_pow] at h1
    have hm1 :=
      mul_le_mul_of_nonneg_left (hinv.trans hinv_le) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ 32)
    exact (h1.trans_le hm1).trans_le hnum_le
  have hb01_pow : b0 1 ^ 32 < (2 : ℝ) ^ (-32 : ℤ) := by
    have h1 := pow_lt_pow_left₀ hb0_1_lt hb0_1_pos.le (by norm_num : 32 ≠ 0)
    exact h1.trans_eq (by norm_num)
  have hS_lt : S < (2 : ℝ) ^ (-31 : ℤ) + (2 : ℝ) ^ (-36 : ℤ) := by
    have h32 : (2 : ℝ) ^ (-32 : ℤ) + (2 : ℝ) ^ (-32 : ℤ) = (2 : ℝ) ^ (-31 : ℤ) := by norm_num
    have h64 : (2 : ℝ) ^ (-64 : ℤ) ≤ (2 : ℝ) ^ (-36 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    change b0 0 ^ 32 + b0 1 ^ 32 < _
    linarith
  have hS_lt1 : S < 1 := by
    have hsmall : (2 : ℝ) ^ (-31 : ℤ) + (2 : ℝ) ^ (-36 : ℤ) < 1 / 1000 := by norm_num
    exact (hS_lt.trans hsmall).trans (by norm_num)
  have hNS : (N : ℝ) * (S / (1 - S)) < 17 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_real]; exact zpow_pos (by norm_num) _
    have hnum : (N : ℝ) * S < 33 / 2 := by
      have hm := mul_lt_mul_of_pos_left hS_lt hN_pos
      have hval : (N : ℝ) * ((2 : ℝ) ^ (-31 : ℤ) + (2 : ℝ) ^ (-36 : ℤ)) = 33 / 2 := by
        rw [hN_real, mul_add, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
        norm_num
      exact hm.trans_eq hval
    have hden : (999 / 1000 : ℝ) < 1 - S := by
      have hsmall : (2 : ℝ) ^ (-31 : ℤ) + (2 : ℝ) ^ (-36 : ℤ) < 1 / 1000 := by norm_num
      have hS_small : S < 1 / 1000 := hS_lt.trans hsmall
      linarith
    rw [mul_div_assoc']
    have hdiv : ((N : ℝ) * S) / (1 - S) < (33 / 2 : ℝ) / (999 / 1000 : ℝ) := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      have h1 : (N : ℝ) * S * (999 / 1000 : ℝ) < (33 / 2 : ℝ) * (999 / 1000 : ℝ) :=
        mul_lt_mul_of_pos_right hnum (by norm_num)
      have h2 : (33 / 2 : ℝ) * (999 / 1000 : ℝ) < (33 / 2 : ℝ) * (1 - S) :=
        mul_lt_mul_of_pos_left hden (by norm_num)
      exact h1.trans h2
    exact hdiv.trans (by norm_num)
  have h1S_pow : (3 : ℝ) ^ (-17 : ℤ) < (1 - S) ^ N :=
    one_sub_pow_gt_exp hS_pos hS_lt1 N hNS
  have hratio_lt : b0 0 ^ 32 / S < 1 / 2 + (2 : ℝ) ^ (-31 : ℤ) := by
    have h01 : b0 0 / b0 1 < (1 / 2 + (2 : ℝ) ^ (-39 : ℤ)) / (1 / 2 - (2 : ℝ) ^ (-39 : ℤ)) := by
      rw [div_lt_div_iff₀ hb0_1_pos (by norm_num)]
      exact mul_lt_mul'' hb0_0_lt (by linarith) hb0_0_pos.le (by norm_num)
    have h01' : b0 0 / b0 1 < 1 + (2 : ℝ) ^ (-36 : ℤ) := by norm_num at h01 ⊢; linarith
    have hpow_32 : (b0 0 / b0 1) ^ 32 < (1 + (2 : ℝ) ^ (-36 : ℤ)) ^ 32 :=
      pow_lt_pow_left₀ h01' (div_nonneg hb0_0_pos.le hb0_1_pos.le) (by norm_num)
    have hinv : (1 + (2 : ℝ) ^ (-36 : ℤ)) ^ 32 ≤ ((1 - (2 : ℝ) ^ (-36 : ℤ)) ^ 32)⁻¹ := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by norm_num)
        (one_add_rpow_le_inv_one_sub (by norm_num) (by norm_num)) 32
    have hbern : 1 - (32 : ℝ) * (2 : ℝ) ^ (-36 : ℤ) ≤ (1 - (2 : ℝ) ^ (-36 : ℤ)) ^ 32 := by
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -((2 : ℝ) ^ (-36 : ℤ))) 32
    have hinv_le : ((1 - (2 : ℝ) ^ (-36 : ℤ)) ^ 32)⁻¹ ≤
        (1 - (32 : ℝ) * (2 : ℝ) ^ (-36 : ℤ))⁻¹ :=
      inv_anti₀ (by norm_num) hbern
    have hbound_pow : (b0 0 / b0 1) ^ 32 < 1 + (2 : ℝ) ^ (-30 : ℤ) := by
      have hnum : (1 - (32 : ℝ) * (2 : ℝ) ^ (-36 : ℤ))⁻¹ < 1 + (2 : ℝ) ^ (-30 : ℤ) := by norm_num
      linarith [hinv.trans hinv_le]
    rw [div_pow] at hbound_pow
    have hmul : b0 0 ^ 32 < (1 + (2 : ℝ) ^ (-30 : ℤ)) * b0 1 ^ 32 :=
      (div_lt_iff₀ (pow_pos hb0_1_pos 32)).1 hbound_pow
    have hdiv : b0 0 ^ 32 / S < (1 + (2 : ℝ) ^ (-30 : ℤ)) / (2 + (2 : ℝ) ^ (-30 : ℤ)) := by
      rw [div_lt_div_iff₀ hS_pos (by norm_num)]
      have hm2 : (2 + (2 : ℝ) ^ (-30 : ℤ)) * b0 0 ^ 32 <
          (1 + (2 : ℝ) ^ (-30 : ℤ)) * S := by
        dsimp [S]; linarith
      linarith
    have hnum : (1 + (2 : ℝ) ^ (-30 : ℤ)) / (2 + (2 : ℝ) ^ (-30 : ℤ)) <
        1 / 2 + (2 : ℝ) ^ (-31 : ℤ) := by norm_num
    linarith
  rw [maxIdxApprox_apply, Function.iterate_one]
  change maxIdxStep 34 32 b0 0 < 1 / 2
  rw [maxIdxStep_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : Fin 2).val < 1) h]
  have hsum_eq : ∑ j : Fin 2, b0 j ^ 32 = S := by rw [Fin.sum_univ_two]
  rw [hsum_eq]
  have hI : goldschmidtInv S 34 = (1 - (1 - S) ^ N) / S := by
    rw [eq_div_iff hS_pos.ne', mul_comm]; exact hinvS S
  rw [hI]
  have hSI_nn : 0 ≤ 1 - (1 - S) ^ N :=
    sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))
  have hprod_lt : (b0 0 ^ 32 / S) * (1 - (1 - S) ^ N) <
      (1 / 2 + (2 : ℝ) ^ (-31 : ℤ)) * (1 - (3 : ℝ) ^ (-17 : ℤ)) :=
    mul_lt_mul' hratio_lt.le (by linarith) hSI_nn (by norm_num)
  have hnum : (1 / 2 + (2 : ℝ) ^ (-31 : ℤ)) * (1 - (3 : ℝ) ^ (-17 : ℤ)) < 1 / 2 := by norm_num
  have heq : ∀ a b c : ℝ, a * (b / c) = (a / c) * b := fun a b c ↦ by ring
  rw [heq]; linarith

/-- Joint counterexample to the un-repaired parameter conditions of Cheon et al. (2019), Theorem 5
and the paper's un-repaired `Low` parameter theorem: with `n = 2`, `ε = 1 - (2 : ℝ) ^ (-36 : ℤ)`,
`δ = 1 / 5`, `α = 5`, `m = 32`, `t = 9`, `d = 34`, `d' = 34`, `v = ![1, 0]`, and
`v' = ![1 - ε / 4, ε / 4]`, every un-repaired inequality holds (both for the `Low` gap ratio
`c_low` and for the exact max-to-second-max ratio `x 0 / x 1` of `x = transTL (transS v')`), yet
`maxIdxApprox x d d' m 1 0 < 1 / 2` and `1 / 2 < maxIdxApprox x d d' m k 1` for all `k ≥ 1`, so
both `MaxIdx` and `Low` fail their accuracy bounds at step `t = 9`. -/
theorem erratum_cheon_thm5_and_low_parms_unrepaired_fails :
    let n : ℕ := 2
    let ε : ℝ := 1 - (2 : ℝ) ^ (-36 : ℤ)
    let δ : ℝ := 1 / 5
    let α : ℝ := 5
    let m : ℕ := 32
    let t : ℕ := 9
    let d : ℕ := 34
    let d' : ℕ := 34
    let v : Fin 2 → ℝ := ![1, 0]
    let v' : Fin 2 → ℝ := ![1 - ε / 4, ε / 4]
    let x : Fin 2 → ℝ := transTL (transS v')
    let c_low : ℝ := 1 + (2 - 2 * ε) / (6 * (n : ℝ) - 4 + ε)
    let c_exact : ℝ := x 0 / x 1
    IsBinaryVec v ∧ (∀ i : Fin 2, v' i ∈ Set.Icc (0 : ℝ) 1) ∧
      0 ≤ ε ∧ ε < 1 ∧ ‖v - v'‖ = ε / (2 * (n : ℝ)) ∧
      (∀ i : Fin 2, x i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) ∧
      DistinctCoords x ∧ maxidx x = 0 ∧ lowReal v = 0 ∧
      c_low ∈ Set.Ioo (1 : ℝ) 3 ∧ c_exact ∈ Set.Ioo (1 : ℝ) 3 ∧ c_low ≤ c_exact ∧
      α > Real.logb 2 3 + 2 * Real.logb 2 n - Real.logb 2 δ - 1 ∧
      (t : ℝ) ≥ (Real.logb 2 (α + 1 + Real.logb 2 n) - Real.logb 2 (Real.logb 2 c_low)) /
        Real.logb 2 m ∧
      (t : ℝ) ≥ (Real.logb 2 (α + 1 + Real.logb 2 n) - Real.logb 2 (Real.logb 2 c_exact)) /
        Real.logb 2 m ∧
      min (d : ℝ) (d' : ℝ) ≥ Real.logb 2 (α + t + 2) + ((m : ℝ) - 1) * Real.logb 2 n - 1 ∧
      maxIdxApprox x d d' m 1 0 < 1 / 2 ∧
      (∀ k : ℕ, 1 ≤ k → 1 / 2 < maxIdxApprox x d d' m k 1) ∧
      (2 : ℝ) ^ (-α) < ‖maxIdxApprox x d d' m t - stdBasis (maxidx x)‖ ∧
      δ < |lowApprox v' d d' m t - (lowReal v : ℝ)| := by
  dsimp only; simp only [Nat.cast_ofNat]
  let ε : ℝ := 1 - (2 : ℝ) ^ (-36 : ℤ)
  let v : Fin 2 → ℝ := ![1, 0]
  let v' : Fin 2 → ℝ := ![1 - ε / 4, ε / 4]
  let x : Fin 2 → ℝ := transTL (transS v')
  have hv_bin : IsBinaryVec v := by
    rw [isBinaryVec_iff]; intro i; fin_cases i <;> simp [v]
  have hv'_mem : ∀ i : Fin 2, v' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> dsimp [v', ε] <;> constructor <;> norm_num
  have hnorm : ‖v - v'‖ = ε / (2 * (2 : ℝ)) := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by dsimp [ε]; norm_num)]
      intro i; fin_cases i <;> simp [v, v', Real.norm_eq_abs] <;>
        dsimp [ε] <;> norm_num
    · have h0 : ‖(v - v') 0‖ = ε / (2 * (2 : ℝ)) := by
        rw [Pi.sub_apply, Real.norm_eq_abs]
        have hv0 : v 0 = 1 := rfl
        have hv'0 : v' 0 = 1 - ε / 4 := rfl
        rw [hv0, hv'0, abs_of_nonneg (by dsimp [ε]; norm_num)]
        ring
      exact h0 ▸ norm_le_pi_norm (v - v') 0
  have hx0_eq : x 0 = 7 / 8 + (2 : ℝ) ^ (-39 : ℤ) := by
    dsimp [x, v', ε]; rw [transTL_apply, transS_apply]; norm_num
  have hx1_eq : x 1 = 7 / 8 - (2 : ℝ) ^ (-39 : ℤ) := by
    dsimp [x, v', ε]; rw [transTL_apply, transS_apply]; norm_num
  have hx_mem : ∀ i : Fin 2, x i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) := fun i ↦ by
    fin_cases i
    · dsimp; rw [hx0_eq]; constructor <;> norm_num
    · dsimp; rw [hx1_eq]; constructor <;> norm_num
  have hx1_lt_x0 : x 1 < x 0 := by rw [hx0_eq, hx1_eq]; norm_num
  have hx_dist : DistinctCoords x := by
    rw [distinctCoords_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hx1_lt_x0.ne' |
      exact absurd hij hx1_lt_x0.ne
  have hmax_x : maxidx x = 0 := eq_maxidx_of_forall_lt fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · exact hx1_lt_x0
  have hlow_v : lowReal v = 0 := lowReal_eq_of_eq_one (by simp [v]) fun j hj ↦ by
    fin_cases j
    · exact absurd hj (lt_irrefl 0)
    · simp [v]
  set c_low : ℝ := 1 + (2 - 2 * ε) / (6 * (2 : ℝ) - 4 + ε)
  set c_exact : ℝ := x 0 / x 1
  have hclow_mem : c_low ∈ Set.Ioo (1 : ℝ) 3 := by
    dsimp [c_low, ε]; constructor <;> norm_num
  have hcex_mem : c_exact ∈ Set.Ioo (1 : ℝ) 3 := by
    dsimp [c_exact]; rw [hx0_eq, hx1_eq]; constructor <;> norm_num
  have hc_le : c_low ≤ c_exact := by
    dsimp [c_low, c_exact, ε]; rw [hx0_eq, hx1_eq]; norm_num
  have halpha_delta : (5 : ℝ) > Real.logb 2 3 + 2 * Real.logb 2 2 - Real.logb 2 (1 / 5) - 1 := by
    have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    have hlog15 : Real.logb 2 3 - Real.logb 2 (1 / 5) = Real.logb 2 15 := by
      rw [← Real.logb_div (by norm_num) (by norm_num)]; norm_num
    have h15 : Real.logb 2 15 < (4 : ℕ) :=
      logb_two_lt_of_lt_two_pow (by norm_num) (by norm_num)
    norm_num at h15; linarith
  have hpow_clow : (2 : ℝ) ^ (((5 : ℝ) + 1 + Real.logb 2 2) / (32 : ℝ) ^ (9 : ℕ)) ≤ c_low := by
    have hc_ge : 1 + (2 : ℝ) ^ (-35 : ℤ) / 9 ≤ c_low := by dsimp [c_low, ε]; norm_num
    have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    have h32 : (32 : ℝ) ^ (9 : ℕ) = (1024 : ℝ) * (2 : ℝ) ^ (35 : ℕ) := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← pow_mul,
        show 5 * 9 = 10 + 35 from rfl, pow_add, show (2 : ℝ) ^ (10 : ℕ) = 1024 by norm_num]
    have hx0 : 0 ≤ ((5 : ℝ) + 1 + Real.logb 2 2) / (32 : ℝ) ^ (9 : ℕ) := by
      rw [hlog2]; positivity
    have hx1 : ((5 : ℝ) + 1 + Real.logb 2 2) / (32 : ℝ) ^ (9 : ℕ) ≤ 1 / 2 := by
      rw [hlog2, h32, div_le_iff₀ (by positivity)]
      have h235_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) := one_le_pow₀ (by norm_num)
      linarith
    have hrpow := two_rpow_le_one_add_two_mul hx0 hx1
    have hmul_le : 2 * (((5 : ℝ) + 1 + Real.logb 2 2) / (32 : ℝ) ^ (9 : ℕ)) ≤
        (2 : ℝ) ^ (-35 : ℤ) / 9 := by
      rw [hlog2, h32, show (-35 : ℤ) = -((35 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
        div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
      have hinv_nn : 0 ≤ ((2 : ℝ) ^ (35 : ℕ))⁻¹ := inv_nonneg.2 (pow_nonneg (by norm_num) 35)
      generalize ((2 : ℝ) ^ (35 : ℕ))⁻¹ = inv35 at hinv_nn ⊢
      have hnum : (14 / 1024 : ℝ) ≤ 1 / 9 := by norm_num
      calc 2 * ((5 + 1 + 1) * (inv35 * (1024 : ℝ)⁻¹))
          = (14 / 1024 : ℝ) * inv35 := by ring
        _ ≤ (1 / 9 : ℝ) * inv35 := mul_le_mul_of_nonneg_right hnum hinv_nn
        _ = inv35 * (9 : ℝ)⁻¹ := by ring
    linarith
  have ht_clow : (9 : ℝ) ≥
      (Real.logb 2 (5 + 1 + Real.logb 2 2) - Real.logb 2 (Real.logb 2 c_low)) / Real.logb 2 32 :=
    logb_div_ge_of_pow_ge hclow_mem.1 (by norm_num [Real.logb_self_eq_one]) (by decide) hpow_clow
  have ht_cex : (9 : ℝ) ≥
      (Real.logb 2 (5 + 1 + Real.logb 2 2) - Real.logb 2 (Real.logb 2 c_exact)) /
        Real.logb 2 32 := by
    have hlogc_le : Real.logb 2 (Real.logb 2 c_low) ≤ Real.logb 2 (Real.logb 2 c_exact) :=
      (Real.logb_le_logb (by norm_num) (Real.logb_pos (by norm_num) hclow_mem.1)
        (Real.logb_pos (by norm_num) hcex_mem.1)).2
        ((Real.logb_le_logb (by norm_num) (by linarith [hclow_mem.1])
          (by linarith [hcex_mem.1])).2 hc_le)
    have hsub : (Real.logb 2 (5 + 1 + Real.logb 2 2) - Real.logb 2 (Real.logb 2 c_exact)) /
          Real.logb 2 32 ≤
        (Real.logb 2 (5 + 1 + Real.logb 2 2) - Real.logb 2 (Real.logb 2 c_low)) /
          Real.logb 2 32 :=
      div_le_div_of_nonneg_right (by linarith) (Real.logb_pos (by norm_num) (by norm_num)).le
    linarith
  have hd_min : min (34 : ℝ) (34 : ℝ) ≥
      Real.logb 2 (5 + 9 + 2) + (32 - 1 : ℝ) * Real.logb 2 2 - 1 := by
    rw [Real.logb_self_eq_one (by norm_num),
      show (5 : ℝ) + 9 + 2 = (2 : ℝ) ^ (4 : ℕ) by norm_num, logb_two_pow_eq]
    norm_num
  have hb1_0_lt : maxIdxApprox x 34 34 32 1 0 < 1 / 2 := by
    refine thm5_step1_aux hx_mem hx0_eq hx1_eq (2 ^ (34 + 1)) ?_ ?_ ?_
      (fun S ↦ goldschmidtInv_mul_eq S 34)
    · exact le_trans (by norm_num : 14 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    · rw [show (34 : ℕ) + 1 = 35 from rfl, Nat.cast_pow, Nat.cast_ofNat,
        show (35 : ℤ) = ((35 : ℕ) : ℤ) from rfl, zpow_natCast]
    · have h18 : (1 : ℝ) - 7 / 8 = 1 / 8 := by norm_num
      rw [← h18]; exact goldschmidtInv_mul_eq (7 / 8 : ℝ) 34
  have hk_prop : ∀ k : ℕ, 1 ≤ k →
      0 < maxIdxApprox x 34 34 32 k 0 ∧ 0 < maxIdxApprox x 34 34 32 k 1 ∧
      maxIdxApprox x 34 34 32 k 0 + maxIdxApprox x 34 34 32 k 1 = 1 ∧
      maxIdxApprox x 34 34 32 k 0 < 1 / 2 := by
    intro k hk
    induction k with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hr
      · refine ⟨?_, ?_, ?_, hb1_0_lt⟩
        · exact (maxIdxApprox_mem_Ioo (by decide) hx_mem 34 34 (by decide) 1 0).1
        · exact (maxIdxApprox_mem_Ioo (by decide) hx_mem 34 34 (by decide) 1 1).1
        · simpa [Fin.sum_univ_two] using maxIdxApprox_sum_eq_one x 34 34 32 1
      · obtain ⟨ih0, ih1, ihsum, ihlt⟩ := ih hr
        rw [maxIdxApprox_apply, Function.iterate_succ_apply', ← maxIdxApprox_apply]
        exact maxIdxStep_two_preserve_lt_half (by decide) ih0 ih1 ihsum ihlt
  have hk1_gt : ∀ k : ℕ, 1 ≤ k → 1 / 2 < maxIdxApprox x 34 34 32 k 1 := fun k hk ↦ by
    obtain ⟨_, _, hsum, h0⟩ := hk_prop k hk; linarith
  have hfail_max : (2 : ℝ) ^ (-(5 : ℝ)) < ‖maxIdxApprox x 34 34 32 9 - stdBasis (maxidx x)‖ := by
    have h0 := (hk_prop 9 (by decide)).2.2.2
    have hsub : (2 : ℝ) ^ (-(5 : ℝ)) <
        ‖(maxIdxApprox x 34 34 32 9 - stdBasis (0 : Fin 2)) 0‖ := by
      rw [Pi.sub_apply, Real.norm_eq_abs, stdBasis_self, abs_sub_comm,
        abs_of_pos (by linarith), show (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 by norm_num]
      linarith
    rw [hmax_x]
    exact hsub.trans_le (norm_le_pi_norm (maxIdxApprox x 34 34 32 9 - stdBasis (0 : Fin 2)) 0)
  have hfail_low : (1 / 5 : ℝ) < |lowApprox v' 34 34 32 9 - (lowReal v : ℝ)| := by
    have hlow_eq : lowApprox v' 34 34 32 9 = maxIdxApprox x 34 34 32 9 1 := by
      rw [lowApprox_eq, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        zero_mul, one_mul, zero_add]
      rfl
    rw [hlow_eq, hlow_v, Fin.val_zero, Nat.cast_zero, sub_zero,
      abs_of_pos (hk_prop 9 (by decide)).2.1]
    exact (by norm_num : (1 / 5 : ℝ) < 1 / 2).trans (hk1_gt 9 (by decide))
  exact ⟨hv_bin, hv'_mem, by norm_num, by norm_num, hnorm, hx_mem, hx_dist,
    hmax_x, hlow_v, hclow_mem, hcex_mem, hc_le, halpha_delta, ht_clow, ht_cex, hd_min, hb1_0_lt,
    hk1_gt, hfail_max, hfail_low⟩

/-! ### Discrepancy 5: Counts, Depths, Complexity, and Cumulative `Ω` in `HE-Reduce-Optimized` -/

/-- For `m ≥ 1`, the actual `Low` call count in `DagState.heReduceOptDAG` is
`m + m * (m - 1) / 2`, strictly exceeding the `m * (m - 1) / 2` bound stated in the proof of
`thm: depth and complexity optimized` (`main.tex:1344`), while the `LowComp` call count equals
`m * (m - 1) * (2 * m - 1) / 6`. -/
theorem erratum_alg7_low_calls_gt (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (ϕ : ℝ)
    (dL dL' mL tL dC dC' mC tC : ℕ) :
    (DagState.heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).2.2.2.1 =
        m + m * (m - 1) / 2 ∧
      m * (m - 1) / 2 <
        (DagState.heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).2.2.2.1 ∧
      (DagState.heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).2.2.2.2 =
        m * (m - 1) * (2 * m - 1) / 6 := by
  rw [DagState.lowCalls_heReduceOptDAG, DagState.lowCompCalls_heReduceOptDAG]
  exact ⟨rfl, by omega, rfl⟩

/-- For `2 ≤ n`, `1 ≤ m`, `1 ≤ mL`, `1 ≤ mC`, the maximum internal gate depth of
`DagState.heReduceOptDAG` (and of the final cached `Low` wire `L_{m - 1}` in both `heReduceOptDAG`
and `heReduceOptAuxCircuit`) equals `m * (m - 1) / 2 * (D_L + D_C + 1) + D_L`, strictly
exceeding the worst-case output matrix depth `m * (m - 1) / 2 * (D_L + D_C + 1)` by `D_L ≥ 1`
(e.g. output depth `0` vs internal depth `D_L` at `m = 1`). -/
theorem erratum_alg7_internal_depth_gt {n m mL mC : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hmL : 1 ≤ mL) (hmC : 1 ≤ mC) (ϕ : ℝ) (dL dL' tL dC dC' tC : ℕ) :
    let D_L := maxIdxDepth n dL dL' mL tL
    let D_C := lowCompDepth dC dC' mC tC
    let res := DagState.heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC
    Finset.sup (Finset.univ : Finset (Fin n × Fin m))
          (fun p ↦ (DagState.heReduceOptEntryDAG n m ϕ dL dL' mL tL dC dC' mC tC p).depth) =
        m * (m - 1) / 2 * (D_L + D_C + 1) ∧
      res.1.wireDepth (res.2.2.1 ⟨m - 1, by omega⟩) =
        m * (m - 1) / 2 * (D_L + D_C + 1) + D_L ∧
      res.1.maxGateDepth = m * (m - 1) / 2 * (D_L + D_C + 1) + D_L ∧
      Finset.sup (Finset.univ : Finset (Fin n × Fin m))
          (fun p ↦ (DagState.heReduceOptEntryDAG n m ϕ dL dL' mL tL dC dC' mC tC p).depth) <
        res.1.maxGateDepth ∧
      Finset.sup (Finset.univ : Finset (Fin n × Fin m))
          (fun p ↦ (heReduceOptCircuit n m ϕ dL dL' mL tL dC dC' mC tC p).multDepth) <
        ((heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC m).2
          ⟨m - 1, by omega⟩).multDepth ∧
      Finset.sup (Finset.univ : Finset (Fin n × Fin 1))
          (fun p ↦ (DagState.heReduceOptEntryDAG n 1 ϕ dL dL' mL tL dC dC' mC tC p).depth) =
        0 ∧
      (DagState.heReduceOptDAG n 1 ϕ dL dL' mL tL dC dC' mC tC).1.maxGateDepth = D_L := by
  dsimp only
  have hDL : 1 ≤ maxIdxDepth n dL dL' mL tL := one_le_maxIdxDepth hn dL dL' mL tL
  have hsupD := DagState.depth_heReduceOptDAG_sup (n := n) (m := m) hn hmL hmC ϕ dL dL' tL dC dC' tC
  have hlowD := DagState.wireDepth_heReduceOptDAG_low_last hn hm hmL hmC ϕ dL dL' tL dC dC' tC
  have hmaxD := DagState.maxGateDepth_heReduceOptDAG hn hm hmL hmC ϕ dL dL' tL dC dC' tC
  have hsupC := multDepth_heReduceOptCircuit_sup (n := n) (m := m) hn hmL hmC ϕ dL dL' tL dC dC' tC
  have hlowC := multDepth_heReduceOptAuxCircuit_low_last hn hm hmL hmC ϕ dL dL' tL dC dC' tC
  have hsup1 := DagState.depth_heReduceOptDAG_sup (n := n) (m := 1) hn hmL hmC ϕ dL dL' tL dC dC' tC
  have hmax1 := DagState.maxGateDepth_heReduceOptDAG hn (le_rfl : 1 ≤ 1) hmL hmC ϕ dL dL'
    tL dC dC' tC
  dsimp only at hlowD
  have hz : 1 * (1 - 1) / 2 * (maxIdxDepth n dL dL' mL tL + lowCompDepth dC dC' mC tC + 1) = 0 := by
    simp
  rw [hz] at hsup1 hmax1
  rw [zero_add] at hmax1
  exact ⟨hsupD, hlowD, hmaxD, by omega, by omega, hsup1, hmax1⟩

/-- The depth statement (`thm: depth and complexity optimized`, `main.tex:1322`) swaps `(d, d')`
and uses `+ 1` instead of `+ 2`, while `MaxIdx`/`Comp` (`main.tex:654, 925`) and `Low`/`LowComp`
(`main.tex:730, 1022`) omit the extra squaring inside Goldschmidt inversion (`goldDepth d = d + 1`
for `d ≥ 1`) and the initial `L_d^2` squaring in `LowComp`: at `n = 2, d = 1, d' = 10, m = 2,
t = 2`, `maxIdxDepth 2 1 10 2 2 = 20` and `lowCompDepth 1 10 2 2 = 21` vs `d + 1 + t * (d' +
log₂ m + 2) = 28`; at `d = d' = 1, m = 2, t = 1`, `compDepth = 7 ≠ 6` (`Alg. 2/4`) and
`lowCompDepth = 8 ≠ 7` (`Alg. 5`); and at `d = d' = 1, m = 2, t = 0`, `maxIdxDepth = 3 ≠ 2` and
`lowCompDepth = 4 ≠ 2, 3`. -/
theorem erratum_alg7_depth_formula_mismatch :
    let d : ℕ := 1; let d' : ℕ := 10; let m : ℕ := 2; let t : ℕ := 2
    let paperThm := fun d₀ d₀' m₀ t₀ ↦ d₀ + 1 + t₀ * (d₀' + Nat.log 2 m₀ + 2)
    let paperAlg24 := fun d₀ d₀' m₀ t₀ ↦ d₀' + 1 + t₀ * (d₀ + Nat.log 2 m₀ + 2)
    let paperAlg35 := fun d₀ d₀' m₀ t₀ ↦ d₀' + 2 + t₀ * (d₀ + Nat.log 2 m₀ + 2)
    maxIdxDepth 2 d d' m t = 20 ∧ lowCompDepth d d' m t = 21 ∧
      paperThm d d' m t = 28 ∧
      maxIdxDepth 2 d d' m t ≠ paperThm d d' m t ∧
      lowCompDepth d d' m t ≠ paperThm d d' m t ∧
      compDepth 1 1 2 1 = 7 ∧ paperAlg24 1 1 2 1 = 6 ∧
      compDepth 1 1 2 1 ≠ paperAlg24 1 1 2 1 ∧
      lowCompDepth 1 1 2 1 = 8 ∧ paperAlg35 1 1 2 1 = 7 ∧
      lowCompDepth 1 1 2 1 ≠ paperAlg35 1 1 2 1 ∧
      maxIdxDepth 2 1 1 2 0 = 3 ∧ lowCompDepth 1 1 2 0 = 4 ∧
      paperThm 1 1 2 0 = 2 ∧ paperAlg35 1 1 2 0 = 3 := by
  dsimp only
  have hlog : Nat.log 2 2 = 1 := by decide
  have hclog : Nat.clog 2 2 = 1 := by decide
  have hmax : maxIdxDepth 2 1 10 2 2 = compDepth 1 10 2 2 :=
    maxIdxDepth_of_two_le (by decide) _ _ _ _
  have hmax0 : maxIdxDepth 2 1 1 2 0 = compDepth 1 1 2 0 :=
    maxIdxDepth_of_two_le (by decide) _ _ _ _
  have hg1 : goldDepth 1 = 2 := goldDepth_of_pos (by decide)
  have hg10 : goldDepth 10 = 11 := goldDepth_of_pos (by decide)
  simp only [hmax, hmax0, lowCompDepth_def, compDepth_def, hclog, hlog, hg1, hg10]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Separating row dimension `n` from column count `m` in `Low` (`lowApproxDAG`) and
`HE-Reduce-Optimized` (`heReduceOptDAG`): for fixed `m = 2` and `dL = dL' = dC = dC' = 1`,
`mL = mC = 2`, `tL = tC = 1`, the `main.tex:1325, 1344` expressions evaluate to constants (`6` for
`Low` and `48` for `HE-Reduce-Optimized`) independent of `n`, whereas `lowApproxDAG` and
`heReduceOptDAG` require at least `4 * n` and `15 * n + 18` arithmetic operations, exceeding every
constant multiple `C` of those `n`-free expressions as `n` grows. -/
theorem erratum_alg7_complexity_m_for_n :
    let m : ℕ := 2
    let dL : ℕ := 1; let dL' : ℕ := 1; let mL : ℕ := 2; let tL : ℕ := 1
    let dC : ℕ := 1; let dC' : ℕ := 1; let mC : ℕ := 2; let tC : ℕ := 1
    let paperLow : ℕ := m + dL' + tL * (dL + m * Nat.log 2 mL)
    let paperOpt : ℕ := m ^ 3 * (1 + dC' + tC * (dC + Nat.log 2 mC)) +
      m ^ 2 * (dL' + tL * (dL + m * Nat.log 2 mL))
    paperLow = 6 ∧ paperOpt = 48 ∧
    (∀ n : ℕ, 1 ≤ n →
      let S0 := (DagState.empty ℝ (Fin n)).allocConst 0
      4 * n ≤ (S0.1.lowApproxDAG n (fun _ ↦ S0.2) dL dL' mL tL).1.dagOpCount ∧
      15 * n + 18 ≤ (DagState.heReduceOptDAG n m 0 dL dL' mL tL dC dC' mC tC).1.dagOpCount) ∧
    (∀ C : ℕ, ∃ n : ℕ, 1 ≤ n ∧
      let S0 := (DagState.empty ℝ (Fin n)).allocConst 0
      C * paperLow < (S0.1.lowApproxDAG n (fun _ ↦ S0.2) dL dL' mL tL).1.dagOpCount ∧
      C * paperOpt <
        (DagState.heReduceOptDAG n m 0 dL dL' mL tL dC dC' mC tC).1.dagOpCount) := by
  dsimp only
  have hlog : Nat.log 2 2 = 1 := by decide
  have hBound : ∀ n : ℕ, 1 ≤ n →
      let S0 := (DagState.empty ℝ (Fin n)).allocConst 0
      4 * n ≤ (S0.1.lowApproxDAG n (fun _ ↦ S0.2) 1 1 2 1).1.dagOpCount ∧
      15 * n + 18 ≤ (DagState.heReduceOptDAG n 2 0 1 1 2 1 1 1 2 1).1.dagOpCount := by
    intro n hn S0
    have hLowGe := DagState.opCount_lowApproxDAG_ge S0.1 n (vs := fun _ ↦ S0.2)
      (fun _ ↦ DagState.allocConst_wire_lt _ _) 1 1 2 1
    have hOptGe := DagState.opCount_heReduceOptDAG_ge (n := n) (m := 2) hn 0 1 1
      (mL := 2) (by decide) 1 1 1 (mC := 2) (by decide) 1
    have h0 : S0.1.dagOpCount = 0 := by
      dsimp [S0]; rw [DagState.dagOpCount_def]; simp
    rw [h0, Nat.zero_add] at hLowGe
    have hOptSimp :
        2 * (4 * n) + (2 * (2 - 1) / 2) * (5 * n + 1) +
            (2 * (2 - 1) * (2 * 2 - 1) / 6) * (2 * n + 11 + 1 + 1 * (1 + 4)) =
          15 * n + 18 := by
      change 2 * (4 * n) + 1 * (5 * n + 1) + 1 * (2 * n + 11 + 1 + 1 * (1 + 4)) = 15 * n + 18
      omega
    rw [hOptSimp] at hOptGe
    exact ⟨hLowGe, hOptGe⟩
  refine ⟨by rw [hlog], by rw [hlog]; norm_num, hBound, fun C ↦ ?_⟩
  refine ⟨4 * C + 1, by omega, ?_⟩
  obtain ⟨hL, hO⟩ := hBound (4 * C + 1) (by omega)
  rw [hlog]
  refine ⟨?_, ?_⟩ <;> omega

/-- Square `n × n` remark discrepancies (`main.tex:1351-1353`, `m_L = m_C = 2`, `d_L' > d_C'`,
`d_L > d_C`, `t_L = t_C`): the stated `O(n^3 + n^2 * (d_L' + t_C * (d_L + n)))` formula omits both
the scalar-wire `n^4` coordinate-update growth as `n → ∞` (even at fixed parameters `d_L' = 2 >
d_C' = 1`, `d_L = 2 > d_C = 1`, `t_L = t_C = 1`) and the `n^3 * (d_C' + t_C * d_C)` contribution
(so at `n = 6` with `d_L' = d_C' + 1`, `d_L = 2 > d_C = 1`, `t_L = t_C = 1`, `heReduceOptDAG`
strictly exceeds `paperRemark` for all `d_C' ≥ 2`). -/
theorem erratum_square_remark_complexity_gap :
    let paperRemark := fun n dL dL' tC : ℕ ↦ n ^ 3 + n ^ 2 * (dL' + tC * (dL + n))
    (∀ C : ℕ, ∃ n : ℕ, 2 ≤ n ∧
      C * paperRemark n 2 2 1 <
        (DagState.heReduceOptDAG n n 0 2 2 2 1 1 1 2 1).1.dagOpCount) ∧
    (∀ dC' : ℕ, 2 ≤ dC' →
      let n := 6; let dL := 2; let dL' := dC' + 1; let tL := 1; let dC := 1; let tC := 1
      paperRemark n dL dL' tC <
        (DagState.heReduceOptDAG n n 0 dL dL' 2 tL dC dC' 2 tC).1.dagOpCount) := by
  dsimp only
  constructor
  · intro C
    let k := C + 2
    let n := 6 * k
    refine ⟨n, by dsimp [n, k]; omega, ?_⟩
    have hn : 1 ≤ n := by dsimp [n, k]; omega
    have hGe := DagState.opCount_heReduceOptDAG_ge (n := n) (m := n) hn 0 2 2
      (mL := 2) (by decide) 1 1 1 (mC := 2) (by decide) 1
    have hCtot : k * (6 * k - 1) * (12 * k - 1) ≤ n * (n - 1) * (2 * n - 1) / 6 := by
      have hdiv : 6 * (k * (6 * k - 1) * (12 * k - 1)) = n * (n - 1) * (2 * n - 1) := by
        rw [show 2 * n = 12 * k from by dsimp [n]; omega]
        dsimp [n]; ring
      rw [← hdiv, Nat.mul_div_right _ (by norm_num)]
    have hGeCtot : C * (n ^ 3 + n ^ 2 * (2 + 1 * (2 + n))) <
        (n * (n - 1) * (2 * n - 1) / 6) * (2 * n + 11 + 1 + 1 * (1 + 4)) := by
      have hk1 : 6 * k - 1 ≥ 5 * k := by dsimp [k]; omega
      have hk2 : 12 * k - 1 ≥ 11 * k := by dsimp [k]; omega
      have h1 : k * (6 * k - 1) * (12 * k - 1) ≥ 55 * k ^ 3 := by
        have hm1 : 55 * k ^ 3 = k * (5 * k) * (11 * k) := by ring
        rw [hm1]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left k hk1) hk2
      have h2 : C * (n ^ 3 + n ^ 2 * (2 + 1 * (2 + n))) = C * (432 * k ^ 3 + 144 * k ^ 2) := by
        dsimp [n]; ring
      have hk3 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by dsimp [k]; omega) (by norm_num)
      have h3 : 432 * k ^ 3 + 144 * k ^ 2 ≤ 576 * k ^ 3 := by omega
      have h4 : C * (576 * k ^ 3) < 55 * k ^ 3 * (12 * k) := by
        have hCk : C + 2 = k := rfl
        nlinarith [pow_pos (by dsimp [k]; omega : 0 < k) 3]
      have h5 : 55 * k ^ 3 * (12 * k) ≤
          (n * (n - 1) * (2 * n - 1) / 6) * (2 * n + 11 + 1 + 1 * (1 + 4)) := by
        refine Nat.mul_le_mul (h1.trans hCtot) ?_
        dsimp [n]; omega
      nlinarith
    omega
  · intro dC' hdC'
    have hGe := DagState.opCount_heReduceOptDAG_ge (n := 6) (m := 6) (by decide) 0 2 (dC' + 1)
      (mL := 2) (by decide) 1 1 dC' (mC := 2) (by decide) 1
    have h1 : 6 * (6 - 1) * (2 * 6 - 1) / 6 = 55 := by decide
    have h2 : 6 * (6 - 1) / 2 = 15 := by decide
    rw [h1, h2] at hGe
    omega

/-- On the Figure 2 square filtration matrix `B = boundaryMatrix squareOrdering` (`n = 12`, at
column `j = 3` after columns `0, 1, 2` reduce to `0, e_0, 0` and column `3` cancels column `1`),
there exist valid repaired parameters `(dL, dL', mL, tL, dC, dC', mC, tC, ϕ)` satisfying
`low_parms` and `lowcomp_parms` (at `ε = 6 / 25`, `δ = 1 / 8`, `η = 1 / 10`) such that a perturbed
column `col'` within `‖col' - 0‖ = 1 / 100 < 1 / (2 * 12)` satisfies
`lowcomp (lowReal (prev j₀)).val (lowReal 0).val = 1` for both zero columns `j₀ = 0, 2`, produces
cumulative `LowComp` weight `cumOmega > 9 / 5 > 1` (contradicting the claim of at most one
matching `j₀ < j`), and pushes `heReduceOptInner prev prevL col' Lcol ϕ dC dC' mC tC 3 1 < 0`,
exiting `[0, 1]`. -/
theorem erratum_cum_omega_multi_zero_cols :
    ∃ (dL dL' mL tL dC dC' mC tC : ℕ) (ϕ : ℝ),
      1 ≤ mL ∧ 1 ≤ mC ∧ ϕ ∈ Set.Ioo (2 * (1 / 8 : ℝ)) (1 - 2 * (1 / 8 : ℝ)) ∧
      let prev : Fin 12 → Fin 12 → ℝ := fun j₀ ↦
        zmodTwoToRealVec ((reduce (boundaryMatrix squareOrdering)).col j₀)
      let prevL : Fin 12 → ℝ := fun j₀ ↦ lowApprox (prev j₀) dL dL' mL tL
      let col0 : Fin 12 → ℝ := 0
      let col' : Fin 12 → ℝ := fun i ↦ if i = 1 then 1 / 100 else 0
      let Lcol : ℝ := lowApprox col' dL dL' mL tL
      let omegas : Fin 12 → ℝ := fun j₀ ↦ lowCompApprox 12 (prevL j₀) Lcol ϕ dC dC' mC tC
      let cumOmega : ℝ :=
        ∑ j₀ ∈ Finset.univ.filter (fun x : Fin 12 ↦ x.val < 3), omegas j₀
      ‖col' - col0‖ = 1 / 100 ∧ ‖col' - col0‖ < 1 / (2 * (12 : ℝ)) ∧
        (∀ j₀ : Fin 12, j₀ = 0 ∨ j₀ = 2 →
          lowcomp (lowReal (prev j₀)).val (lowReal col0).val = 1 ∧
          |omegas j₀ - lowcomp (lowReal (prev j₀)).val (lowReal col0).val| < 1 / 10) ∧
        9 / 5 < cumOmega ∧ 1 < cumOmega ∧
        heReduceOptInner prev prevL col' Lcol ϕ dC dC' mC tC 3 1 < 0 := by
  let ε : ℝ := 6 / 25
  let δ : ℝ := 1 / 8
  let η : ℝ := 1 / 10
  obtain ⟨kαL, hkαL⟩ := exists_nat_gt
    (max 1 (Real.logb 2 3 + 2 * Real.logb 2 12 - Real.logb 2 δ - 1))
  set αL : ℝ := (kαL : ℝ)
  have hαL_pos : 0 < αL := by
    linarith [le_max_left (1 : ℝ) (Real.logb 2 3 + 2 * Real.logb 2 12 - Real.logb 2 δ - 1)]
  have hαL_delta : αL > Real.logb 2 3 + 2 * Real.logb 2 12 - Real.logb 2 δ - 1 :=
    (le_max_right _ _).trans_lt hkαL
  set cL : ℝ := 1 + (2 - 2 * ε) / (6 * (12 : ℝ) - 4 + ε)
  obtain ⟨tL, htL⟩ := exists_nat_gt
    ((Real.logb 2 (αL + Real.logb 2 12 + 2) - Real.logb 2 (Real.logb 2 cL)) / Real.logb 2 2)
  obtain ⟨dL, hdL⟩ := exists_nat_gt
    (Real.logb 2 (2 * αL + 10 + 3 * Real.logb 2 12 + max 0 (-Real.logb 2 (Real.logb 2 cL))) +
      ((2 : ℝ) - 1) * Real.logb 2 12 - 1)
  have hLowApprox : ∀ (v v' : Fin 12 → ℝ), IsBinaryVec v →
      (∀ i, v' i ∈ Set.Icc (0 : ℝ) 1) → ‖v - v'‖ ≤ ε / (2 * (12 : ℝ)) →
      |lowApprox v' dL dL 2 tL - (lowReal v : ℝ)| < δ := fun v v' hv hv' hnorm ↦
    low_parms (by decide) hv hv' (by norm_num) (by norm_num) hnorm (by norm_num) hαL_pos
      (by simpa using hαL_delta) (by decide) (by simpa using htL.le)
      (by simpa [min_self] using hdL.le)
  obtain ⟨kαC, hkαC⟩ := exists_nat_gt (max 1 (-Real.logb 2 η))
  set αC : ℝ := (kαC : ℝ)
  have hαC_pos : 0 < αC := by linarith [le_max_left (1 : ℝ) (-Real.logb 2 η)]
  have hαC_eta : αC > -Real.logb 2 η := (le_max_right _ _).trans_lt hkαC
  set cC : ℝ :=
    Real.sqrt (((12 : ℝ) ^ 2 + 2 * (1 - 2 * δ) ^ 2) / ((12 : ℝ) ^ 2 + 2 * (2 * δ) ^ 2))
  obtain ⟨tC, htC⟩ := exists_nat_gt
    ((Real.logb 2 (αC + 2) - Real.logb 2 (Real.logb 2 cC)) / Real.logb 2 2)
  obtain ⟨dC', hdC'⟩ := exists_nat_gt
    (Real.logb 2 (αC + 6 + max 0 (-Real.logb 2 (Real.logb 2 cC))) - 1)
  obtain ⟨dC, hdC⟩ := exists_nat_gt
    (Real.logb 2 (2 * αC + 10 + max 0 (-Real.logb 2 (Real.logb 2 cC))) + (2 : ℕ) - 2)
  obtain ⟨hϕ_mem, _⟩ := lowcomp_c_bound (n := 12) (by norm_num : (0 : ℝ) < δ) (by norm_num)
  refine ⟨dL, dL, 2, tL, dC, dC', 2, tC, optimalPhi 12 δ, by decide, by decide, hϕ_mem, ?_⟩
  dsimp only
  let prev : Fin 12 → Fin 12 → ℝ := fun j₀ ↦
    zmodTwoToRealVec ((reduce (boundaryMatrix squareOrdering)).col j₀)
  let prevL : Fin 12 → ℝ := fun j₀ ↦ lowApprox (prev j₀) dL dL 2 tL
  let col0 : Fin 12 → ℝ := 0
  let col' : Fin 12 → ℝ := fun i ↦ if i = 1 then 1 / 100 else 0
  let Lcol : ℝ := lowApprox col' dL dL 2 tL
  let omegas : Fin 12 → ℝ := fun j₀ ↦
    lowCompApprox 12 (prevL j₀) Lcol (optimalPhi 12 δ) dC dC' 2 tC
  have hnorm : ‖col' - col0‖ = 1 / 100 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i; dsimp [col', col0]; split_ifs <;> norm_num
    · have h1 : ‖(col' - col0) 1‖ = 1 / 100 := by simp [col', col0]
      exact h1 ▸ norm_le_pi_norm (col' - col0) 1
  have hcol0_bin : IsBinaryVec col0 := (isBinaryVec_iff col0).mpr fun _ ↦ Or.inl rfl
  have hcol'_mem : ∀ i : Fin 12, col' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp [col']; split_ifs <;> constructor <;> norm_num
  have hcol0_norm : ‖col0 - col'‖ ≤ ε / (2 * (12 : ℝ)) := by
    rw [norm_sub_rev, hnorm]; dsimp [ε]; norm_num
  have hLcol : |Lcol - (lowReal col0 : ℝ)| < δ :=
    hLowApprox col0 col' hcol0_bin hcol'_mem hcol0_norm
  have hprev_err : ∀ j₀ : Fin 12, |prevL j₀ - (lowReal (prev j₀) : ℝ)| < δ := fun j₀ ↦ by
    have hbin := isBinaryVec_zmodTwoToRealVec ((reduce (boundaryMatrix squareOrdering)).col j₀)
    have hmem : ∀ i : Fin 12, prev j₀ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      rcases (isBinaryVec_iff (prev j₀)).mp hbin i with hi | hi <;> rw [hi] <;>
        constructor <;> norm_num
    exact hLowApprox (prev j₀) (prev j₀) hbin hmem
      (by rw [sub_self, norm_zero]; dsimp [ε]; norm_num)
  have hOmega : ∀ j₀ : Fin 12,
      |omegas j₀ - lowcomp (lowReal (prev j₀)).val (lowReal col0).val| < η ∧
        omegas j₀ ∈ Set.Ioo (0 : ℝ) 1 := fun j₀ ↦ by
    refine lowcomp_parms (by norm_num) (by norm_num) (by norm_num) hαC_pos hαC_eta
      (hprev_err j₀) hLcol (by decide) ?_ ?_ ?_
    · simpa [cC] using htC.le
    · simpa [cC] using hdC'.le
    · simpa [cC] using hdC.le
  have hprev_eq : ∀ j₀ : Fin 12, (j₀ = 0 ∨ j₀ = 2) → prev j₀ = col0 := by
    intro j₀ hj₀; ext i
    dsimp [prev, col0]
    rw [reduce_boundaryMatrix_squareOrdering, zmodTwoToRealVec_apply, Matrix.col_apply,
      squareReducedExpected_apply]
    rcases hj₀ with rfl | rfl <;> simp
  have hprev_row1 : ∀ j₀ : Fin 12, j₀.val < 3 → prev j₀ 1 = 0 := by
    intro j₀ hj₀
    dsimp [prev]
    rw [reduce_boundaryMatrix_squareOrdering, zmodTwoToRealVec_apply, Matrix.col_apply,
      squareReducedExpected_apply]
    have hj : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 := by omega
    rcases hj with rfl | rfl | rfl <;> simp
  have hmatch : ∀ j₀ : Fin 12, j₀ = 0 ∨ j₀ = 2 →
      lowcomp (lowReal (prev j₀)).val (lowReal col0).val = 1 ∧
        |omegas j₀ - lowcomp (lowReal (prev j₀)).val (lowReal col0).val| < 1 / 10 := by
    intro j₀ hj₀
    rw [hprev_eq j₀ hj₀, lowcomp_self]
    refine ⟨rfl, ?_⟩
    have h0 := (hOmega j₀).1
    rw [hprev_eq j₀ hj₀, lowcomp_self] at h0
    exact h0
  have hfilt : Finset.univ.filter (fun x : Fin 12 ↦ x.val < 3) = {0, 1, 2} := by decide
  have hom0 : 9 / 10 < omegas 0 ∧ omegas 0 < 1 := by
    have h1 := (hmatch 0 (Or.inl rfl)).2; rw [(hmatch 0 (Or.inl rfl)).1] at h1
    exact ⟨(abs_sub_lt_iff.mp h1).2 |> fun h ↦ by linarith, (hOmega 0).2.2⟩
  have hom1 : 0 < omegas 1 ∧ omegas 1 < 1 := (hOmega 1).2
  have hom2 : 9 / 10 < omegas 2 ∧ omegas 2 < 1 := by
    have h1 := (hmatch 2 (Or.inr rfl)).2; rw [(hmatch 2 (Or.inr rfl)).1] at h1
    exact ⟨(abs_sub_lt_iff.mp h1).2 |> fun h ↦ by linarith, (hOmega 2).2.2⟩
  have hsum_eq : ∑ j₀ ∈ Finset.univ.filter (fun x : Fin 12 ↦ x.val < 3), omegas j₀ =
      omegas 0 + omegas 1 + omegas 2 := by
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
  have hcum_gt : 9 / 5 < ∑ j₀ ∈ Finset.univ.filter (fun x : Fin 12 ↦ x.val < 3), omegas j₀ := by
    rw [hsum_eq]; linarith
  have hcum_lt : ∑ j₀ ∈ Finset.univ.filter (fun x : Fin 12 ↦ x.val < 3), omegas j₀ < 3 := by
    rw [hsum_eq]; linarith
  have hupd : heReduceOptInner prev prevL col' Lcol (optimalPhi 12 δ) dC dC' 2 tC 3 1 < 0 := by
    rw [heReduceOptInner_eq_cumModTwoUpdate prev prevL col' Lcol (optimalPhi 12 δ)
      dC dC' 2 tC 3 (by decide), cumModTwoUpdate_apply]
    have hsq : ∑ j₀ ∈ Finset.univ.filter (fun x : Fin 12 ↦ x.val < 3),
          omegas j₀ * (col' 1 - prev j₀ 1) ^ 2 =
        (∑ j₀ ∈ Finset.univ.filter (fun x : Fin 12 ↦ x.val < 3), omegas j₀) * (1 / 10000) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
      rw [hprev_row1 j₀ (Finset.mem_filter.mp hj₀).2]
      dsimp [col']; simp; norm_num
    change (∑ j₀ ∈ Finset.univ.filter (fun x : Fin 12 ↦ x.val < 3),
        omegas j₀ * (col' 1 - prev j₀ 1) ^ 2) +
      (1 - ∑ j₀ ∈ Finset.univ.filter (fun x : Fin 12 ↦ x.val < 3), omegas j₀) * col' 1 < 0
    rw [hsq]
    have hcol'1 : col' 1 = 1 / 100 := by simp [col']
    rw [hcol'1]
    linarith
  exact ⟨hnorm, by linarith, hmatch, hcum_gt, by linarith, hupd⟩

end

end

end Papers.arxiv_2307_01923
