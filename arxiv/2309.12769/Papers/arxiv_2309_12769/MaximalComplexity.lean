module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiru Chen, Zhixiong Chen, Jakob Obrovsky,
   Arne Winterhof, "Maximum-Order Complexity and 2-Adic Complexity", arXiv:2309.12769,
   https://arxiv.org/abs/2309.12769, DOI: https://doi.org/10.1109/tit.2024.3405946. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12769.PeriodicBound
import Mathlib.Order.Interval.Finset.Nat

/-!
# Periodic Binary Sequences with Maximal Maximum-Order Complexity

This module formalizes Subsection 4.3 of Zhiru Chen, Zhixiong Chen, Jakob Obrovsky, and Arne
Winterhof, *Maximum-Order Complexity and 2-Adic Complexity* (`arXiv:2309.12769`), proving that
every $T$-periodic binary sequence ($T \ge 2$) with $M(\mathcal{S}) = T - 1$ also has maximal
$2$-adic complexity $\Phi_2(\mathcal{S}) = \log_2(2^T - 1)$.

## Main declarations

- `Papers.arxiv_2309_12769.eq_fcsrSeq_of_periodic`,
  `Papers.arxiv_2309_12769.exists_neg_num_fcsr_formula_mismatch`
- `Papers.arxiv_2309_12769.connectionInt_eq_or_mul_three_of_maxOrderComplexity_eq_pred`,
  `Papers.arxiv_2309_12769.twoAdicComplexity_eq_or_div_three_of_maxOrderComplexity_eq_pred`
- `Papers.arxiv_2309_12769.exists_shift_lag_of_maxOrderComplexity_eq_pred`,
  `Papers.arxiv_2309_12769.coprime_lag_period_of_shift_diff`
- `Papers.arxiv_2309_12769.connectionInt_eq_two_pow_sub_one_of_maxOrderComplexity_eq_pred`,
  `Papers.arxiv_2309_12769.twoAdicComplexity_eq_of_maxOrderComplexity_eq_pred`
- `Papers.arxiv_2309_12769.submaximalWitnessSeq`,
  `Papers.arxiv_2309_12769.submaximalWitnessSeq_properties`

## Source correspondence

- Subsection 4.3, Equation `\label{FCSR-seq}`, and examples ($q = 31, 127, 255$):
  `eq_fcsrSeq_of_periodic`, `fcsrSeq_three_thirtyOne`, `fcsrSeq_five_thirtyOne`,
  `fcsrSeq_thirtySeven_oneTwentySeven`, `fcsrSeq_oneSeventyThree_twoFiftyFive`.
- Candidate narrowing, Sun-Zeng-Lin-Hu shift-difference structure, and maximal $2$-adic complexity
  theorem in Subsection 4.3: `connectionInt_eq_or_mul_three_of_maxOrderComplexity_eq_pred`,
  `twoAdicComplexity_eq_or_div_three_of_maxOrderComplexity_eq_pred`,
  `minimalPeriodOf_eq_of_maxOrderComplexity_eq_pred`, `coprime_lag_period_of_shift_diff`,
  `exists_shift_lag_of_maxOrderComplexity_eq_pred`,
  `connectionInt_eq_two_pow_sub_one_of_maxOrderComplexity_eq_pred`,
  `twoAdicComplexity_eq_of_maxOrderComplexity_eq_pred`.
- Sharpness witness ($T = 8$, $M(\mathcal{S}) = T - 2$): `submaximalWitnessSeq`,
  `submaximalWitnessSeq_properties`,
  `exists_periodic_maxOrderComplexity_eq_sub_two_twoAdicComplexity_lt`.

## Formalization Notes

- Around `\label{FCSR-seq}`, the prose writes $-q < A < 0$ for $\mathcal{S}$ corresponding to
  $A / q$ while defining $s_n = (A 2^{-n} \bmod q) \bmod 2$ and substituting positive
  $A = 3, 5, 37, 173$. Since $\sum_{n \ge 0} s_n 2^n = -A / q$ for $0 < A < q$, substituting
  $A_{\mathrm{neg}} \in (-q, 0)$ into $((A_{\mathrm{neg}} 2^{-n}) \bmod q) \bmod 2$ flips parity
  for odd $q$ (`exists_neg_num_fcsr_formula_mismatch`); `eq_fcsrSeq_of_periodic` uses
  `connectionNum s` (`0 < A < q`, sum `-A / q` in `ℚ_[2]`).

All declarations are proved under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2309_12769

/-! ## FCSR Modular Digit Representation and Concrete Examples -/

private lemma periodic_minimalPeriodOf_of_one_le {s : ℕ → ZMod 2} (h : 1 ≤ minimalPeriodOf s) :
    Function.Periodic s (minimalPeriodOf s) := by
  have hne : ({T : ℕ | 0 < T ∧ Function.Periodic s T}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [minimalPeriodOf_def, hemp, Nat.sInf_empty] at h; omega
  rw [minimalPeriodOf_def]; exact (Nat.sInf_mem hne).2
private lemma periodic_shift_local {s : ℕ → ZMod 2} {T : ℕ} (hs : Function.Periodic s T) (τ : ℕ) :
    Function.Periodic (fun n ↦ s (n + τ)) T := fun n ↦ by
  dsimp only; rw [show n + T + τ = (n + τ) + T by omega, hs (n + τ)]
private lemma periodic_mod_eq_local {s : ℕ → ZMod 2} {T : ℕ}
    (hs : Function.Periodic s T) (n : ℕ) : s n = s (n % T) := by
  conv_lhs => rw [← Nat.div_add_mod n T, Nat.add_comm, Nat.mul_comm]
  exact hs.nat_mul (n / T) (n % T)
private lemma zmod_mul_inv_of_coprime {q x : ℕ} (hx : x < q) (hcop : Nat.Coprime x q) :
    (x : ZMod q) * (x : ZMod q)⁻¹ = 1 := by
  rw [ZMod.mul_inv_eq_gcd (x : ZMod q), ZMod.val_natCast_of_lt hx, hcop.gcd_eq_one, Nat.cast_one]
private lemma two_inv_zmod_odd {m : ℕ} (hm : 1 ≤ m) :
    (2 : ZMod (2 * m + 1))⁻¹ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) := by
  set q := 2 * m + 1; have hodd : Odd q := ⟨m, rfl⟩
  have hcop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat
  have hinv : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := by
    simpa using zmod_mul_inv_of_coprime (q := q) (x := 2) (by omega) hcop
  have hmul : (2 : ZMod q) * ((m + 1 : ℕ) : ZMod q) = 1 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, show 2 * (m + 1) = q + 1 by omega, Nat.cast_add,
      ZMod.natCast_self, zero_add, Nat.cast_one]
  linear_combination -(2 : ZMod q)⁻¹ * hmul + ((m + 1 : ℕ) : ZMod q) * hinv
private lemma fcsrSeq_odd_eq (A : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    fcsrSeq A (2 * m + 1) = fun n ↦ (((A * (m + 1) ^ n) % (2 * m + 1) : ℕ) : ZMod 2) := by
  ext n; rw [fcsrSeq_apply, two_inv_zmod_odd hm]
  rw [show (A : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) ^ n =
    ((A * (m + 1) ^ n : ℕ) : ZMod (2 * m + 1)) by simp, ZMod.val_natCast]

/-- Every non-constant periodic binary sequence `s` (`2 ≤ minimalPeriodOf s`) equals the modular
FCSR digit sequence `fcsrSeq (connectionNum s) (connectionInt s)`. -/
theorem eq_fcsrSeq_of_periodic {s : ℕ → ZMod 2} (hT₀ : 2 ≤ minimalPeriodOf s) (n : ℕ) :
    s n = fcsrSeq (connectionNum s) (connectionInt s) n := by
  set T₀ := minimalPeriodOf s
  have hper₀ : Function.Periodic s T₀ := periodic_minimalPeriodOf_of_one_le (by omega)
  obtain ⟨_, _, hq3⟩ := connectionNum_pos_and_lt_of_two_le_minimalPeriodOf hT₀
  set q := connectionInt s; set A := connectionNum s
  have hodd : Odd q := odd_connectionInt (by omega) hper₀
  have hcop2 : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat
  have hpow_inv : (2 : ZMod q) ^ n * ((2 : ZMod q)⁻¹) ^ n = 1 := by
    rw [← mul_pow, show (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 by
      simpa using zmod_mul_inv_of_coprime (q := q) (x := 2) (by omega) hcop2, one_pow]
  set sn : ℕ → ZMod 2 := fun k ↦ s (k + n)
  have hT₀_sn : 2 ≤ minimalPeriodOf sn := by
    dsimp [sn]; rwa [minimalPeriodOf_shift (by omega) hper₀ n]
  have hAn_lt : connectionNum sn < q := by
    have hlt := (connectionNum_pos_and_lt_of_two_le_minimalPeriodOf hT₀_sn).2.1
    dsimp [sn] at hlt ⊢; rwa [connectionInt_shift (by omega) hper₀ n] at hlt
  set An := connectionNum sn
  have hzmod_mul : (2 : ZMod q) ^ n * (An : ZMod q) = (A : ZMod q) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff (2 ^ n * An) A q).mpr
      (mul_connectionNum_shift_mod (by omega) hper₀ n)
  have hzmod_An : (A : ZMod q) * ((2 : ZMod q)⁻¹) ^ n = (An : ZMod q) := by
    linear_combination -((2 : ZMod q)⁻¹) ^ n * hzmod_mul + (An : ZMod q) * hpow_inv
  have hstep := two_pow_mul_connectionNum_shift (s := sn) (T := T₀) (by omega)
    (periodic_shift_local hper₀ n) 1
  have hsum1 : prefixDyadicSum sn 1 = (s n).val := by
    rw [prefixDyadicSum_succ, prefixDyadicSum_zero]; simp [sn]
  rw [pow_one, connectionInt_shift (by omega) hper₀ n, hsum1] at hstep
  have hcast2 : ((2 * connectionNum (fun k ↦ sn (k + 1)) : ℕ) : ZMod 2) =
      ((An + q * (s n).val : ℕ) : ZMod 2) := congr_arg Nat.cast hstep
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hq_zmod2 : (q : ZMod 2) = 1 := by
    rcases hodd with ⟨m, hm⟩; rw [hm, Nat.cast_add, Nat.cast_mul]; simp [h2z]
  have h1 : ((2 * connectionNum (fun k ↦ sn (k + 1)) : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_mul]; simp [h2z]
  rw [h1, Nat.cast_add, Nat.cast_mul, hq_zmod2, one_mul, ZMod.natCast_zmod_val] at hcast2
  rw [fcsrSeq_apply, hzmod_An, ZMod.val_natCast_of_lt hAn_lt]
  exact (by decide : ∀ u v : ZMod 2, 0 = u + v → v = u) _ _ hcast2

private lemma periodic_fcsrSeq_odd {A m T : ℕ} (hm : 1 ≤ m)
    (hpow : ((m + 1) ^ T) % (2 * m + 1) = 1) :
    Function.Periodic (fcsrSeq A (2 * m + 1)) T := fun n ↦ by
  rw [fcsrSeq_odd_eq A hm]; dsimp only
  rw [pow_add, ← mul_assoc, Nat.mul_mod (A * (m + 1) ^ n), hpow, mul_one, Nat.mod_mod]
private lemma minimalPeriodOf_eq_prime {s : ℕ → ZMod 2} {p : ℕ} (hp : Nat.Prime p)
    (hs : Function.Periodic s p) (i : ℕ) (hne : s i ≠ s (i + 1)) : minimalPeriodOf s = p := by
  rcases hp.eq_one_or_self_of_dvd _ (minimalPeriodOf_dvd hs) with h1 | hp_eq
  · exact False.elim (hne ((h1 ▸ periodic_minimalPeriodOf hp.pos hs) i).symm)
  · exact hp_eq
private lemma minimalPeriodOf_eq_eight {s : ℕ → ZMod 2} (hs : Function.Periodic s 8)
    (i : ℕ) (hne4 : s i ≠ s (i + 4)) : minimalPeriodOf s = 8 := by
  set P := minimalPeriodOf s; have hP_dvd : P ∣ 8 := minimalPeriodOf_dvd hs
  have := minimalPeriodOf_pos (by omega) hs; have := Nat.le_of_dvd (by omega) hP_dvd
  by_contra hne8
  have hP_dvd4 : P ∣ 4 := by
    rcases (show P = 1 ∨ P = 2 ∨ P = 3 ∨ P = 4 ∨ P = 5 ∨ P = 6 ∨ P = 7 by omega) with
      h | h | h | h | h | h | h <;> rw [h] at hP_dvd ⊢ <;> revert hP_dvd <;> decide
  rcases hP_dvd4 with ⟨m, hm⟩; have hperP := periodic_minimalPeriodOf (by omega) hs
  exact hne4 (by rw [hm, Nat.mul_comm P m]; exact (hperP.nat_mul m i).symm)
private lemma maxOrderComplexity_ge_of_collision {s : ℕ → ZMod 2} {T k i j : ℕ}
    (hT : 1 ≤ T) (hs : Function.Periodic s T) (hmin : minimalPeriodOf s = T)
    (hik : i < j) (hjT : j < T) (hcol : ∀ r < k, s (i + r) = s (j + r)) :
    k + 1 ≤ maxOrderComplexity s := by
  by_contra hlt; have hdist := (isLeast_distinct_windows_maxOrderComplexity hT hs).1
  rw [hmin] at hdist; have := hdist i (by omega) j hjT fun r hr ↦ hcol r (by omega); omega

/-- Genuine-carrier counterexample to the literal negative-numerator phrasing `-q < A < 0` in the
modular digit formula: for `q = 31`, `A_neg = -5`, and `s = fcsrSeq 5 31` (`1, 0, 1, 0, 0`),
the 2-adic series sums to `A_neg / q = -5 / 31` in `ℚ_[2]`, whereas evaluating
`(((A_neg : ZMod 31) * ((2 : ZMod 31)⁻¹) ^ 0).val : ZMod 2)` yields `0 ≠ 1 = s 0`. -/
theorem exists_neg_num_fcsr_formula_mismatch :
    ∃ (s : ℕ → ZMod 2) (q : ℕ) (A_neg : ℤ),
      3 ≤ q ∧ Odd q ∧ Function.Periodic s 5 ∧ -(q : ℤ) < A_neg ∧ A_neg < 0 ∧
      IsCoprime A_neg (q : ℤ) ∧
      HasSum (fun n : ℕ ↦ ((s n).val : ℚ_[2]) * (2 : ℚ_[2]) ^ n)
        ((A_neg : ℚ_[2]) / (q : ℚ_[2])) ∧
      (((A_neg : ZMod q) * ((2 : ZMod q)⁻¹) ^ (0 : ℕ)).val : ZMod 2) ≠ s 0 := by
  let s : ℕ → ZMod 2 := fcsrSeq 5 31
  have hs_eq : s = fun n ↦ (((5 * 16 ^ n) % 31 : ℕ) : ZMod 2) :=
    fcsrSeq_odd_eq 5 (m := 15) (by omega)
  have hs : Function.Periodic s 5 := periodic_fcsrSeq_odd (m := 15) (by omega) (by decide)
  have hsum5 : prefixDyadicSum s 5 = 5 := by rw [prefixDyadicSum_def, hs_eq]; decide
  have hq31 : connectionInt s = 31 := by
    rw [connectionInt_eq_of_periodic (by omega) hs, hsum5]; decide
  have hA5 : connectionNum s = 5 := by
    rw [connectionNum_eq_of_periodic (by omega) hs, hsum5]; decide
  have hpadic := hasSum_twoAdic_periodic (by omega) hs; rw [hA5, hq31] at hpadic
  refine ⟨s, 31, -5, by omega, ⟨15, by omega⟩, hs, by omega, by omega,
    ⟨6, 1, by norm_num⟩, by simpa using hpadic, ?_⟩
  have hneg5 : ((-5 : ℤ) : ZMod 31) = ((26 : ℕ) : ZMod 31) :=
    add_right_cancel (b := (5 : ZMod 31)) (by norm_num; exact (ZMod.natCast_self 31).symm)
  rw [pow_zero, mul_one, hneg5, ZMod.val_natCast, hs_eq]; decide

/-- Concrete example `q = 31`, `A = 3`: `fcsrSeq 3 31` has minimal period `5`, initial block
`[1, 1, 0, 0, 0]`, and `maxOrderComplexity = 3` (`< 5 - 1`). -/
theorem fcsrSeq_three_thirtyOne :
    Function.Periodic (fcsrSeq 3 31) 5 ∧ minimalPeriodOf (fcsrSeq 3 31) = 5 ∧
      List.ofFn (fun i : Fin 5 ↦ fcsrSeq 3 31 i.val) = [1, 1, 0, 0, 0] ∧
      maxOrderComplexity (fcsrSeq 3 31) = 3 := by
  have heq := fcsrSeq_odd_eq 3 (m := 15) (by omega)
  have hs := periodic_fcsrSeq_odd (A := 3) (m := 15) (T := 5) (by omega) (by decide)
  have hmin := minimalPeriodOf_eq_prime (by decide) hs 1 (by rw [heq]; decide)
  refine ⟨hs, hmin, by rw [heq]; decide, le_antisymm
    ((isLeast_distinct_windows_maxOrderComplexity (by omega) hs).2
      (by rw [Set.mem_ofPred_eq, hmin, heq]; decide))
    (maxOrderComplexity_ge_of_collision (k := 2) (i := 2) (j := 3) (by omega) hs hmin
      (by omega) (by omega) (by rw [heq]; decide))⟩

/-- Concrete example `q = 31`, `A = 5`: `fcsrSeq 5 31` has minimal period `5`, initial block
`[1, 0, 1, 0, 0]`, and maximal `maxOrderComplexity = 4` (`= 5 - 1`). -/
theorem fcsrSeq_five_thirtyOne :
    Function.Periodic (fcsrSeq 5 31) 5 ∧ minimalPeriodOf (fcsrSeq 5 31) = 5 ∧
      List.ofFn (fun i : Fin 5 ↦ fcsrSeq 5 31 i.val) = [1, 0, 1, 0, 0] ∧
      maxOrderComplexity (fcsrSeq 5 31) = 4 := by
  have heq := fcsrSeq_odd_eq 5 (m := 15) (by omega)
  have hs := periodic_fcsrSeq_odd (A := 5) (m := 15) (T := 5) (by omega) (by decide)
  have hmin := minimalPeriodOf_eq_prime (by decide) hs 0 (by rw [heq]; decide)
  refine ⟨hs, hmin, by rw [heq]; decide, le_antisymm (maxOrderComplexity_le_pred_period
    (by omega) hs) (maxOrderComplexity_ge_of_collision (k := 3) (i := 1) (j := 4) (by omega) hs
    hmin (by omega) (by omega) (by rw [heq]; decide))⟩
/-- Concrete example `q = 127`, `A = 37`: `fcsrSeq 37 127` has minimal period `7`, initial
block `[1, 0, 1, 0, 0, 1, 0]`, and maximal `maxOrderComplexity = 6` (`= 7 - 1`). -/
theorem fcsrSeq_thirtySeven_oneTwentySeven :
    Function.Periodic (fcsrSeq 37 127) 7 ∧ minimalPeriodOf (fcsrSeq 37 127) = 7 ∧
      List.ofFn (fun i : Fin 7 ↦ fcsrSeq 37 127 i.val) = [1, 0, 1, 0, 0, 1, 0] ∧
      maxOrderComplexity (fcsrSeq 37 127) = 6 := by
  have heq := fcsrSeq_odd_eq 37 (m := 63) (by omega)
  have hs := periodic_fcsrSeq_odd (A := 37) (m := 63) (T := 7) (by omega) (by decide)
  have hmin := minimalPeriodOf_eq_prime (by decide) hs 0 (by rw [heq]; decide)
  refine ⟨hs, hmin, by rw [heq]; decide, le_antisymm (maxOrderComplexity_le_pred_period
    (by omega) hs) (maxOrderComplexity_ge_of_collision (k := 5) (i := 4) (j := 6) (by omega) hs
    hmin (by omega) (by omega) (by rw [heq]; decide))⟩
/-- Concrete example `q = 255`, `A = 173`: `fcsrSeq 173 255` has minimal period `8`, initial
block `[1, 0, 1, 1, 0, 1, 0, 1]`, and maximal `maxOrderComplexity = 7` (`= 8 - 1`). -/
theorem fcsrSeq_oneSeventyThree_twoFiftyFive :
    Function.Periodic (fcsrSeq 173 255) 8 ∧ minimalPeriodOf (fcsrSeq 173 255) = 8 ∧
      List.ofFn (fun i : Fin 8 ↦ fcsrSeq 173 255 i.val) = [1, 0, 1, 1, 0, 1, 0, 1] ∧
      maxOrderComplexity (fcsrSeq 173 255) = 7 := by
  have heq := fcsrSeq_odd_eq 173 (m := 127) (by omega)
  have hs := periodic_fcsrSeq_odd (A := 173) (m := 127) (T := 8) (by omega) (by decide)
  have hmin := minimalPeriodOf_eq_eight hs 0 (by rw [heq]; decide)
  refine ⟨hs, hmin, by rw [heq]; decide, le_antisymm (maxOrderComplexity_le_pred_period
    (by omega) hs) (maxOrderComplexity_ge_of_collision (k := 6) (i := 0) (j := 5) (by omega) hs
    hmin (by omega) (by omega) (by rw [heq]; decide))⟩

/-! ## Preliminary Narrowing of the Connection Integer -/
private lemma odd_two_pow_sub_one_local {T : ℕ} (hT : 1 ≤ T) : Odd (2 ^ T - 1) := by
  refine ⟨2 ^ (T - 1) - 1, ?_⟩
  have hpow : 2 ^ T = 2 * 2 ^ (T - 1) := by
    conv_lhs => rw [show T = 1 + (T - 1) by omega, Nat.pow_add, pow_one]
  have := Nat.one_le_pow (T - 1) 2 (by omega); omega

/-- Preliminary narrowing via the periodic upper bound: if `s` has period `T ≥ 2` and
`maxOrderComplexity s = T - 1`, then `connectionInt s` is either `2 ^ T - 1` or
`(2 ^ T - 1) / 3` (expressed multiplicatively as `3 * connectionInt s = 2 ^ T - 1`). -/
theorem connectionInt_eq_or_mul_three_of_maxOrderComplexity_eq_pred
    {s : ℕ → ZMod 2} {T : ℕ} (hT : 2 ≤ T) (hs : Function.Periodic s T)
    (hM : maxOrderComplexity s = T - 1) :
    connectionInt s = 2 ^ T - 1 ∨ 3 * connectionInt s = 2 ^ T - 1 := by
  have hT1 : 1 ≤ T := by omega
  set q := connectionInt s; have hq_pos : 1 ≤ q := one_le_connectionInt hT1 hs
  have hceil : ((T - 1 : ℕ) : ℤ) ≤ ⌈twoAdicComplexity s⌉ :=
    hM ▸ maxOrderComplexity_le_ceil_twoAdicComplexity s hT1 hs
  have hlt_log : ((T - 2 : ℕ) : ℝ) < Real.logb 2 (q : ℝ) := by
    have h1 := Int.le_ceil_iff.mp hceil; rw [twoAdicComplexity_def] at h1
    have hsub : ((T - 2 : ℕ) : ℝ) = (((T - 1 : ℕ) : ℤ) : ℝ) - 1 := by
      have : T - 1 = (T - 2) + 1 := by omega
      push_cast [this]; ring
    linarith
  have hpow_lt : 2 ^ (T - 2) < q := by
    have hrpow := (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mp hlt_log
    rw [Real.rpow_natCast] at hrpow; exact_mod_cast hrpow
  obtain ⟨k, hk⟩ := connectionInt_dvd_two_pow_sub_one hT1 hs; change 2 ^ T - 1 = q * k at hk
  have h2T : 2 ^ T = 4 * 2 ^ (T - 2) := by
    conv_lhs => rw [show T = 2 + (T - 2) by omega, Nat.pow_add]
  have h1_pow : 1 ≤ 2 ^ (T - 2) := Nat.one_le_pow _ 2 (by omega)
  have hk_lt4 : k < 4 := by
    by_contra hge4
    have := Nat.mul_le_mul (by omega : 2 ^ (T - 2) + 1 ≤ q) (by omega : 4 ≤ k); omega
  have hk_pos : 0 < k := by by_contra hk0; rw [show k = 0 by omega, mul_zero] at hk; omega
  rcases Odd.of_dvd_nat (odd_two_pow_sub_one_local hT1) ⟨q, by rw [hk, mul_comm]⟩ with ⟨m, rfl⟩
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> [left; right] <;> omega

/-- Preliminary narrowing of the $2$-adic complexity: if `s` has period `T ≥ 2` and
`maxOrderComplexity s = T - 1`, then `twoAdicComplexity s` is either
`log₂((2 ^ T - 1) / 3)` or `log₂(2 ^ T - 1)`. -/
theorem twoAdicComplexity_eq_or_div_three_of_maxOrderComplexity_eq_pred
    {s : ℕ → ZMod 2} {T : ℕ} (hT : 2 ≤ T) (hs : Function.Periodic s T)
    (hM : maxOrderComplexity s = T - 1) :
    twoAdicComplexity s = Real.logb 2 (((2 : ℝ) ^ T - 1) / 3) ∨
      twoAdicComplexity s = Real.logb 2 ((2 : ℝ) ^ T - 1) := by
  have h1 : 1 ≤ 2 ^ T := Nat.one_le_pow _ 2 (by omega)
  rcases connectionInt_eq_or_mul_three_of_maxOrderComplexity_eq_pred hT hs hM with hq | h3q
  · right
    rw [twoAdicComplexity_def, hq, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  · left
    have hcast : (3 : ℝ) * (connectionInt s : ℝ) = (2 : ℝ) ^ T - 1 := by
      simpa [Nat.cast_sub h1] using congr_arg (Nat.cast (R := ℝ)) h3q
    rw [twoAdicComplexity_def, show (connectionInt s : ℝ) = ((2 : ℝ) ^ T - 1) / 3 by linarith]

/-! ## Shift-Difference Structure, Coprimality, Orbit Partition, and Maximal 2-Adic Complexity -/

/-- Any `T`-periodic sequence (`2 ≤ T`) achieving `maxOrderComplexity s = T - 1` has minimal
period `minimalPeriodOf s = T`. -/
theorem minimalPeriodOf_eq_of_maxOrderComplexity_eq_pred
    {s : ℕ → ZMod 2} {T : ℕ} (hT : 2 ≤ T) (hs : Function.Periodic s T)
    (hM : maxOrderComplexity s = T - 1) : minimalPeriodOf s = T := by
  have hpos := minimalPeriodOf_pos (by omega) hs; have hle := minimalPeriodOf_le (by omega) hs
  have := maxOrderComplexity_le_pred_period hpos (periodic_minimalPeriodOf (by omega) hs); omega

private lemma zmod2_eq_one_sub_of_ne {x y : ZMod 2} (h : x ≠ y) : x = 1 - y := by
  revert x y; decide
private lemma zmod2_one_sub_one_sub (u : ZMod 2) : u = 1 - (1 - u) := by revert u; decide
private lemma zmod2_eq_one_or_zero (u : ZMod 2) : u = 1 ∨ u = 0 := by revert u; decide
private lemma zmod2_cancel_last {s0 x y z : ZMod 2}
    (h : s0 + (1 - x) + y = s0 + x + z) : y = 1 - z := by revert s0 x y z; decide
private lemma sum_range_shift_periodic {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (d : ℕ) :
    ∑ i ∈ Finset.range T, s (i + d) = ∑ i ∈ Finset.range T, s i := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlast : s (T - 1 + (d + 1)) = s (0 + d) := by
      rw [show T - 1 + (d + 1) = d + T by omega, hs d, zero_add]
    rw [← ih, show T = (T - 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ', hlast,
      Finset.sum_congr rfl fun k _ ↦ by rw [show k + (d + 1) = k + 1 + d by omega]]

/-- Shift-difference structure for maximal maximum-order complexity: if `s` has period `T ≥ 2` and
`maxOrderComplexity s = T - 1`, there exist a shift `a < T` and a lag `1 ≤ d < T` such that the
shifted sequence `n ↦ s (n + a)` agrees with its `d`-shift on `{0, ..., T - 3}` and complements
its `d`-shift at both `T - 2` and `T - 1`. -/
theorem exists_shift_lag_of_maxOrderComplexity_eq_pred
    {s : ℕ → ZMod 2} {T : ℕ} (hT : 2 ≤ T) (hs : Function.Periodic s T)
    (hM : maxOrderComplexity s = T - 1) :
    ∃ a d : ℕ, a < T ∧ 1 ≤ d ∧ d < T ∧ (∀ i < T - 2, s (i + a) = s (i + d + a)) ∧
      s (T - 2 + a) = 1 - s (T - 2 + d + a) ∧ s (T - 1 + a) = 1 - s (T - 1 + d + a) := by
  have hT1 : 1 ≤ T := by omega
  have hleast := isLeast_distinct_windows_maxOrderComplexity hT1 hs
  rw [minimalPeriodOf_eq_of_maxOrderComplexity_eq_pred hT hs hM, hM] at hleast
  have hnot_sep : ¬ (∀ i < T, ∀ j < T, (∀ r < T - 2, s (i + r) = s (j + r)) → i = j) :=
    fun hsep ↦ by have := hleast.2 hsep; omega
  push Not at hnot_sep; rcases hnot_sep with ⟨i₀, hi₀, j₀, hj₀, hwin₀, hne₀⟩
  obtain ⟨a, b, hab, hbT, hwin⟩ :
      ∃ a b : ℕ, a < b ∧ b < T ∧ ∀ r < T - 2, s (a + r) = s (b + r) := by
    rcases lt_or_gt_of_ne hne₀ with hij | hji
    · exact ⟨i₀, j₀, hij, hj₀, hwin₀⟩
    · exact ⟨j₀, i₀, hji, hi₀, fun r hr ↦ (hwin₀ r hr).symm⟩
  have hdiff_T2 : s (a + (T - 2)) ≠ s (b + (T - 2)) := fun heq ↦
    Nat.ne_of_lt hab <| hleast.1 a (by omega) b hbT fun r hr ↦ by
      rcases lt_or_eq_of_le (by omega : r ≤ T - 2) with h | rfl <;> [exact hwin r h; exact heq]
  set d := b - a
  have hs_eq : ∀ i < T - 2, s (i + a) = s (i + d + a) := fun i hi ↦ by
    rw [Nat.add_comm i a, show i + d + a = b + i by omega]; exact hwin i hi
  have hs_T2 : s (T - 2 + a) = 1 - s (T - 2 + d + a) := zmod2_eq_one_sub_of_ne <| by
    rw [Nat.add_comm (T - 2) a, show T - 2 + d + a = b + (T - 2) by omega]; exact hdiff_T2
  have hsum_eq := (sum_range_shift_periodic hT1 (periodic_shift_local hs a) d).symm
  rw [show T = (T - 2) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, show T - 2 + 1 = T - 1 by omega,
    Finset.sum_congr rfl fun i hi ↦ hs_eq i (Finset.mem_range.mp hi), hs_T2] at hsum_eq
  exact ⟨a, d, by omega, by omega, by omega, hs_eq, hs_T2, zmod2_cancel_last hsum_eq⟩

private lemma zmod2_telescope_sum (f : ℕ → ZMod 2) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f k + f (k + 1)) = f 0 + f n := by
  induction n with
  | zero => exact (by decide : ∀ u : ZMod 2, 0 = u + u) (f 0)
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact (by decide : ∀ a b c : ZMod 2, (a + b) + (b + c) = a + c) (f 0) (f n) (f (n + 1))

/-- Coprimality of the shift lag `d` and period `T`: if a `T`-periodic sequence (`2 ≤ T`)
satisfies `s i = s (i + d)` for all `i < T - 2` and `s (T - 2) = 1 - s (T - 2 + d)` with
`1 ≤ d < T`, then `Nat.Coprime d T`. -/
theorem coprime_lag_period_of_shift_diff
    {s : ℕ → ZMod 2} {T d : ℕ} (hT : 2 ≤ T) (hs : Function.Periodic s T)
    (hd1 : 1 ≤ d) (hdT : d < T) (heq : ∀ i < T - 2, s i = s (i + d))
    (hT2 : s (T - 2) = 1 - s (T - 2 + d)) : Nat.Coprime d T := by
  rw [Nat.Coprime]; set g := Nat.gcd d T
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (by omega)
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d T
  have hg_dvd_T : g ∣ T := Nat.gcd_dvd_right d T
  by_contra hg_ne1; have ⟨m, hgm⟩ := hg_dvd_T
  have hg_le_d : g ≤ d := Nat.le_of_dvd (by omega) hg_dvd_d
  have hm_ge2 : 2 ≤ m := by
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm2
    · rw [mul_zero] at hgm; omega
    · rw [mul_one] at hgm; omega
    · exact hm2
  let x : ℕ → ℕ := fun k ↦ (T - 2 + k * d) % T
  have hx0 : x 0 = T - 2 := by dsimp [x]; rw [zero_mul, add_zero, Nat.mod_eq_of_lt (by omega)]
  have hxm : x m = T - 2 := by
    dsimp [x]; have hmd : m * d = (d / g) * T := Nat.eq_of_mul_eq_mul_left hg_pos <| by
      rw [show g * (m * d) = (g * m) * d by ring, ← hgm,
        show T * d = T * (g * (d / g)) by rw [Nat.mul_div_cancel' hg_dvd_d]]; ring
    rw [hmd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hx_step : ∀ k : ℕ, s (x (k + 1)) = s (x k + d) := fun k ↦ by
    dsimp [x]; rw [periodic_mod_eq_local hs ((T - 2 + k * d) % T + d), Nat.mod_add_mod,
      show T - 2 + (k + 1) * d = T - 2 + k * d + d by ring]
  have hx_ne_T1 : ∀ k : ℕ, x k ≠ T - 1 := fun k hxk ↦ by
    have hmod_g : (x k) % g = (T - 1) % g := congr_arg (· % g) hxk
    have h1 : (x k) % g = (T - 2) % g := by
      dsimp [x]; rw [Nat.mod_mod_of_dvd _ hg_dvd_T]; rcases hg_dvd_d with ⟨q, hq⟩
      rw [hq, show T - 2 + k * (g * q) = T - 2 + (k * q) * g by ring, Nat.add_mul_mod_self_right]
    set u := (T - 2) % g; have hu_lt : u < g := Nat.mod_lt _ hg_pos
    rw [h1, show T - 1 = (T - 2) + 1 by omega, ← Nat.mod_add_mod] at hmod_g
    rcases lt_or_eq_of_le (by omega : u + 1 ≤ g) with hlt | heq_g
    · rw [Nat.mod_eq_of_lt hlt] at hmod_g; omega
    · rw [heq_g, Nat.mod_self] at hmod_g; omega
  have hx_ne_T2 : ∀ k : ℕ, 1 ≤ k → k < m → x k ≠ T - 2 := fun k hk1 hkm hxk ↦ by
    dsimp [x] at hxk; set r := (k * d) % T; have hr_lt : r < T := Nat.mod_lt _ (by omega)
    have hmod_r : (T - 2 + r) % T = T - 2 := by rwa [Nat.add_mod_mod]
    have hr0 : r = 0 := by
      by_contra hr_ne; rcases lt_or_ge (T - 2 + r) T with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hmod_r; omega
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod_r; omega
    have hmul_dvd : g * m ∣ g * (k * (d / g)) := by
      rw [← hgm, show g * (k * (d / g)) = k * (g * (d / g)) by ring, Nat.mul_div_cancel' hg_dvd_d]
      exact Nat.dvd_of_mod_eq_zero hr0
    have hm_eq : m = T / g := by rw [hgm, Nat.mul_div_right m hg_pos]
    have hcop_dm : Nat.Coprime m (d / g) := hm_eq ▸ (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    have := Nat.le_of_dvd (by omega)
      (hcop_dm.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hg_pos hmul_dvd))
    omega
  have hsum_zero : ∑ k ∈ Finset.range m, (s (x k) + s (x (k + 1))) = 0 := by
    rw [zmod2_telescope_sum (fun k ↦ s (x k)) m, hx0, hxm]
    exact (by decide : ∀ u : ZMod 2, u + u = 0) _
  have hsum_one : ∑ k ∈ Finset.range m, (s (x k) + s (x (k + 1))) = 1 := by
    rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
    have hterm0 : s (x 0) + s (x 1) = 1 := by
      rw [hx_step 0, hx0, hT2]; exact (by decide : ∀ u : ZMod 2, (1 - u) + u = 1) _
    have hrest : ∑ k ∈ Finset.range (m - 1), (s (x (k + 1)) + s (x (k + 1 + 1))) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk; have := hx_ne_T1 (k + 1)
        have := hx_ne_T2 (k + 1) (by omega) (by omega)
        have : x (k + 1) < T := Nat.mod_lt _ (by omega)
        rw [hx_step (k + 1), ← heq (x (k + 1)) (by omega)]
        exact (by decide : ∀ u : ZMod 2, u + u = 0) _
    rw [hrest, zero_add, hterm0]
  exact zero_ne_one (hsum_zero.symm.trans hsum_one)

private lemma eq_of_zmod_eq_of_lt {T x y : ℕ} (hx : x < T) (hy : y < T)
    (h : (x : ZMod T) = (y : ZMod T)) : x = y := by
  have v := congr_arg ZMod.val h; rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at v
private lemma nat_eq_of_mul_zmod_eq {T d e u v : ℕ}
    (hed : (e : ZMod T) * (d : ZMod T) = 1) (hu : u < T) (hv : v < T)
    (h : (u : ZMod T) * (d : ZMod T) = (v : ZMod T) * (d : ZMod T)) : u = v :=
  eq_of_zmod_eq_of_lt hu hv
    (by linear_combination h * (e : ZMod T) - ((u : ZMod T) - (v : ZMod T)) * hed)
private lemma zmod_orbit_val_eq {T d : ℕ} (hT : 2 ≤ T) (i : ℕ) :
    (((i * d + T - 1 : ℕ) % T : ℕ) : ZMod T) = (i : ZMod T) * (d : ZMod T) - 1 := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega : 1 ≤ i * d + T)]; simp
private lemma zmod_orbit2_val_eq {T d : ℕ} (hT : 2 ≤ T) (j : ℕ) :
    (((j * d + 2 * T - 2 : ℕ) % T : ℕ) : ZMod T) = (j : ZMod T) * (d : ZMod T) - 2 := by
  rw [ZMod.natCast_mod, show (2 : ZMod T) = ((2 : ℕ) : ZMod T) by norm_num,
    Nat.cast_sub (by omega : 2 ≤ j * d + 2 * T)]; simp
private lemma orbit_const_on_Icc {s : ℕ → ZMod 2} {T d L : ℕ} {x : ℕ → ℕ}
    (heq : ∀ i < T - 2, s i = s (i + d)) (hstep : ∀ k, s (x (k + 1)) = s (x k + d))
    (h0 : s (x 0) = 1 - s (x 0 + d)) (havoid : ∀ k, 1 ≤ k → k < L → x k < T - 2) :
    ∀ i ∈ Finset.Icc 1 L, s (x i) = 1 - s (x 0) := by
  have hval : ∀ k < L, s (x (k + 1)) = 1 - s (x 0) := fun k hk ↦ by
    induction k with
    | zero => rw [hstep 0, h0]; exact zmod2_one_sub_one_sub _
    | succ k ih =>
      rw [hstep (k + 1), ← heq (x (k + 1)) (havoid (k + 1) (by omega) hk)]; exact ih (by omega)
  intro i hi; rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
  rw [show i = (i - 1) + 1 by omega]; exact hval (i - 1) (by omega)

private lemma orbit_partition_of_shift_diff
    {s : ℕ → ZMod 2} {T d e : ℕ} (hT : 2 ≤ T) (hs : Function.Periodic s T)
    (he1 : 1 ≤ e) (heT : e < T) (hed : (e * d) % T = 1)
    (heq : ∀ i < T - 2, s i = s (i + d)) (hT2 : s (T - 2) = 1 - s (T - 2 + d))
    (hT1 : s (T - 1) = 1 - s (T - 1 + d)) :
    (∀ i ∈ Finset.Icc 1 (T - e), s ((i * d + T - 1) % T) = 1 - s (T - 1)) ∧
      (∀ j ∈ Finset.Icc 1 e, s ((j * d + 2 * T - 2) % T) = 1 - s (T - 2)) ∧
      s (T - 1) = 1 - s (T - 2) ∧
      Set.InjOn (fun j ↦ (j * d + 2 * T - 2) % T) (Finset.Icc 1 e : Set ℕ) ∧
      Disjoint ((Finset.Icc 1 (T - e)).image (fun i ↦ (i * d + T - 1) % T))
        ((Finset.Icc 1 e).image (fun j ↦ (j * d + 2 * T - 2) % T)) ∧
      (Finset.Icc 1 (T - e)).image (fun i ↦ (i * d + T - 1) % T) ∪
        (Finset.Icc 1 e).image (fun j ↦ (j * d + 2 * T - 2) % T) = Finset.range T := by
  have hed' : (e : ZMod T) * (d : ZMod T) = 1 := by
    have hmod : e * d ≡ 1 [MOD T] := by change (e * d) % T = 1 % T; rw [hed, Nat.mod_eq_of_lt hT]
    simpa using (ZMod.natCast_eq_natCast_iff (e * d) 1 T).mpr hmod
  let a : ℕ → ℕ := fun i ↦ (i * d + T - 1) % T
  let b : ℕ → ℕ := fun j ↦ (j * d + 2 * T - 2) % T
  have ha_step : ∀ i : ℕ, s (a (i + 1)) = s (a i + d) := fun i ↦ by
    dsimp [a]; have : (i + 1) * d = i * d + d := by ring
    rw [periodic_mod_eq_local hs ((i * d + T - 1) % T + d), Nat.mod_add_mod,
      show (i + 1) * d + T - 1 = (i * d + T - 1) + d by omega]
  have hT1_zmod : ((T - 1 : ℕ) : ZMod T) = -1 := by rw [Nat.cast_sub (by omega : 1 ≤ T)]; simp
  have hT2_zmod : ((T - 2 : ℕ) : ZMod T) = -2 := by
    rw [show (2 : ZMod T) = ((2 : ℕ) : ZMod T) by norm_num, Nat.cast_sub hT]; simp
  have hTe_mul : ((T - e : ℕ) : ZMod T) * (d : ZMod T) = -1 := by
    rw [Nat.cast_sub (by omega : e ≤ T), ZMod.natCast_self, zero_sub, neg_mul, hed']
  have hb_eq_a : ∀ j : ℕ, b j = a (T - e + j) := fun j ↦
    eq_of_zmod_eq_of_lt (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) <| by
      rw [zmod_orbit2_val_eq hT j, zmod_orbit_val_eq hT (T - e + j), Nat.cast_add, add_mul,
        hTe_mul]; ring
  have ha0 : a 0 = T - 1 := by dsimp [a]; rw [zero_mul, zero_add, Nat.mod_eq_of_lt (by omega)]
  have ha_Te : a (T - e) = T - 2 := eq_of_zmod_eq_of_lt (Nat.mod_lt _ (by omega)) (by omega)
    (by rw [zmod_orbit_val_eq hT (T - e), hT2_zmod, hTe_mul]; ring)
  have hb_e : b e = T - 1 := eq_of_zmod_eq_of_lt (Nat.mod_lt _ (by omega)) (by omega)
    (by rw [zmod_orbit2_val_eq hT e, hT1_zmod, hed']; ring)
  have ha_lt_sub_two : ∀ i : ℕ, 1 ≤ i → i < T → i ≠ T - e → a i < T - 2 := fun i hi1 hiT hne ↦ by
    have hlt_T : a i < T := Nat.mod_lt _ (by omega)
    have hne1 : a i ≠ T - 1 := fun h ↦ by
      have hz := congr_arg (Nat.cast (R := ZMod T)) h; rw [zmod_orbit_val_eq hT i, hT1_zmod] at hz
      have := nat_eq_of_mul_zmod_eq (u := i) (v := 0) hed' hiT (by omega)
        (by rw [Nat.cast_zero, zero_mul]; linear_combination hz)
      omega
    have hne2 : a i ≠ T - 2 := fun h ↦ hne <| by
      have hz := congr_arg (Nat.cast (R := ZMod T)) h; rw [zmod_orbit_val_eq hT i, hT2_zmod] at hz
      exact nat_eq_of_mul_zmod_eq (u := i) (v := T - e) hed' hiT (by omega)
        (by rw [hTe_mul]; linear_combination hz)
    omega
  have ha_Icc : ∀ i ∈ Finset.Icc 1 (T - e), s (a i) = 1 - s (T - 1) := by
    rw [← ha0]; exact orbit_const_on_Icc heq ha_step (by rw [ha0]; exact hT1)
      fun k hk1 hklt ↦ ha_lt_sub_two k hk1 (by omega) (by omega)
  have hb0 : b 0 = T - 2 := by rw [hb_eq_a 0, add_zero, ha_Te]
  have hb_step : ∀ j : ℕ, s (b (j + 1)) = s (b j + d) := fun j ↦ by
    rw [hb_eq_a (j + 1), hb_eq_a j, show T - e + (j + 1) = (T - e + j) + 1 by omega, ha_step]
  have hb_Icc : ∀ j ∈ Finset.Icc 1 e, s (b j) = 1 - s (T - 2) := by
    rw [← hb0]; exact orbit_const_on_Icc heq hb_step (by rw [hb0]; exact hT2) fun j hj1 hjlt ↦ by
      rw [hb_eq_a j]; exact ha_lt_sub_two (T - e + j) (by omega) (by omega) (by omega)
  have ha_inj : Set.InjOn a (Finset.Icc 1 T : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq_a ↦ by
    rcases Finset.mem_Icc.mp hi₁ with ⟨_, h1_hi⟩; rcases Finset.mem_Icc.mp hi₂ with ⟨_, h2_hi⟩
    have hz := congr_arg (Nat.cast (R := ZMod T)) heq_a
    rw [zmod_orbit_val_eq hT i₁, zmod_orbit_val_eq hT i₂] at hz
    have hi_z : (i₁ : ZMod T) = (i₂ : ZMod T) := by
      linear_combination hz * (e : ZMod T) - ((i₁ : ZMod T) - (i₂ : ZMod T)) * hed'
    have hmod_eq : i₁ % T = i₂ % T := by simpa [ZMod.val_natCast] using congr_arg ZMod.val hi_z
    rcases eq_or_lt_of_le h1_hi with rfl | h1_lt <;> rcases eq_or_lt_of_le h2_hi with rfl | h2_lt
    · rfl
    · rw [Nat.mod_self, Nat.mod_eq_of_lt h2_lt] at hmod_eq; omega
    · rw [Nat.mod_eq_of_lt h1_lt, Nat.mod_self] at hmod_eq; omega
    · rwa [Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt h2_lt] at hmod_eq
  have hb_inj : Set.InjOn b (Finset.Icc 1 e : Set ℕ) := fun j₁ hj₁ j₂ hj₂ heq_b ↦ by
    rcases Finset.mem_Icc.mp hj₁ with ⟨_, _⟩; rcases Finset.mem_Icc.mp hj₂ with ⟨_, _⟩
    rw [hb_eq_a j₁, hb_eq_a j₂] at heq_b
    have := ha_inj (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) heq_b; omega
  have hdisj : Disjoint ((Finset.Icc 1 (T - e)).image a) ((Finset.Icc 1 e).image b) := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j, hj, hbj⟩
    rcases Finset.mem_Icc.mp hi with ⟨_, _⟩; rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
    rw [hb_eq_a j] at hbj
    have := ha_inj (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hbj.symm; omega
  have hunion : (Finset.Icc 1 (T - e)).image a ∪ (Finset.Icc 1 e).image b = Finset.range T := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rw [Finset.mem_range]; rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩; exact Nat.mod_lt _ (by omega)
      · rcases Finset.mem_image.mp hx₂ with ⟨_, _, rfl⟩; exact Nat.mod_lt _ (by omega)
    · have ha_inj1 : Set.InjOn a (Finset.Icc 1 (T - e) : Set ℕ) := ha_inj.mono fun i hi ↦ by
        rcases Finset.mem_Icc.mp hi with ⟨h1, _⟩; exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn ha_inj1,
        Finset.card_image_of_injOn hb_inj, Nat.card_Icc, Nat.card_Icc, Finset.card_range]; omega
  exact ⟨ha_Icc, hb_Icc, hb_e ▸ hb_Icc e (Finset.mem_Icc.mpr ⟨he1, le_rfl⟩),
    hb_inj, hdisj, hunion⟩

private lemma geom_sum_two_pow (T : ℕ) : ∑ n ∈ Finset.range T, 2 ^ n = 2 ^ T - 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]; have := Nat.one_le_pow T 2 (by omega)
    have : 2 ^ (T + 1) = 2 ^ T + 2 ^ T := by ring
    omega
private lemma geom_sum_mul_ring {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    (∑ t ∈ Finset.range n, r ^ t) * (r - 1) = r ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

private lemma gcd_two_pow_sub_one_eq_one_of_mul_eq_pow {T P d : ℕ} (hT : 2 ≤ T)
    {c : ZMod (2 ^ T - 1)}
    (hmul : (P : ZMod (2 ^ T - 1)) * c = ((2 ^ d : ℕ) : ZMod (2 ^ T - 1))) :
    Nat.gcd (2 ^ T - 1) P = 1 := by
  have h22 : 2 ^ 2 ≤ 2 ^ T := Nat.pow_le_pow_right (by omega) hT
  have hM_ne0 : NeZero (2 ^ T - 1) := ⟨by omega⟩
  rw [← ZMod.natCast_zmod_val c, ← Nat.cast_mul] at hmul
  have hmod := (ZMod.natCast_eq_natCast_iff (P * c.val) (2 ^ d) (2 ^ T - 1)).mp hmul
  set g := Nat.gcd (2 ^ T - 1) P; have hg_dvd_M : g ∣ 2 ^ T - 1 := Nat.gcd_dvd_left (2 ^ T - 1) P
  have hPc_zero : (P * c.val) % g = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2 ^ T - 1) P) c.val)
  have hg_dvd_pow : g ∣ 2 ^ d := Nat.dvd_of_mod_eq_zero (by rw [← hmod.of_dvd hg_dvd_M, hPc_zero])
  have hodd_g : Odd g := Odd.of_dvd_nat (odd_two_pow_sub_one_local (by omega)) hg_dvd_M
  have hcop : Nat.Coprime g (2 ^ d) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_g.not_two_dvd_nat).symm.pow_right d
  exact Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by simpa using hg_dvd_pow))

/-- If a `T`-periodic binary sequence `s` (`2 ≤ T`) attains maximal maximum-order complexity
`maxOrderComplexity s = T - 1`, then its minimal connection integer is maximal:
`connectionInt s = 2 ^ T - 1`. -/
theorem connectionInt_eq_two_pow_sub_one_of_maxOrderComplexity_eq_pred
    {s : ℕ → ZMod 2} {T : ℕ} (hT : 2 ≤ T) (hs : Function.Periodic s T)
    (hM : maxOrderComplexity s = T - 1) : connectionInt s = 2 ^ T - 1 := by
  have hT1 : 1 ≤ T := by omega
  obtain ⟨a, d, _, hd1, hdT, heq_a, hT2_a, hT1_a⟩ :=
    exists_shift_lag_of_maxOrderComplexity_eq_pred hT hs hM
  let s' : ℕ → ZMod 2 := fun n ↦ s (n + a)
  have hs' : Function.Periodic s' T := periodic_shift_local hs a
  have hd_cop : Nat.Coprime d T := coprime_lag_period_of_shift_diff hT hs' hd1 hdT heq_a hT2_a
  have hT_ne0 : NeZero T := ⟨by omega⟩
  set e : ℕ := ((d : ZMod T)⁻¹).val; have he_lt : e < T := ZMod.val_lt _
  have hed : (e * d) % T = 1 := by
    have hinv : ((d : ZMod T)⁻¹) * (d : ZMod T) = ((1 : ℕ) : ZMod T) := by
      rw [mul_comm, zmod_mul_inv_of_coprime hdT hd_cop, Nat.cast_one]
    have hval := congr_arg ZMod.val hinv
    rwa [ZMod.val_mul, ZMod.val_natCast_of_lt hdT, ZMod.val_natCast_of_lt hT] at hval
  have he1 : 1 ≤ e := by
    by_contra he0; rw [show e = 0 by omega, zero_mul, Nat.zero_mod] at hed; omega
  obtain ⟨ha_Icc, hb_Icc, hs'_rel, hb_inj, hdisj, hunion⟩ :=
    orbit_partition_of_shift_diff hT hs' he1 he_lt hed heq_a hT2_a hT1_a
  set H₁ := (Finset.Icc 1 (T - e)).image (fun i ↦ (i * d + T - 1) % T)
  set H₂ := (Finset.Icc 1 e).image (fun j ↦ (j * d + 2 * T - 2) % T)
  set M_T := 2 ^ T - 1; have h1_powT : 1 ≤ 2 ^ T := Nat.one_le_pow _ 2 (by omega)
  have h22 : 2 ^ 2 ≤ 2 ^ T := Nat.pow_le_pow_right (by omega) hT
  have hMT_ne0 : NeZero M_T := ⟨by omega⟩
  have h2_pow_T : (2 : ZMod M_T) ^ T = 1 := by
    have hz : ((2 ^ T - 1 : ℕ) : ZMod M_T) = 0 := ZMod.natCast_self M_T
    rwa [Nat.cast_sub h1_powT, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
  have h2_pow_mod : ∀ x : ℕ, (2 : ZMod M_T) ^ (x % T) = (2 : ZMod M_T) ^ x := fun x ↦ by
    conv_rhs => rw [← Nat.div_add_mod x T, pow_add, pow_mul, h2_pow_T, one_pow, one_mul]
  set S₂ : ℕ := ∑ n ∈ H₂, 2 ^ n; set c₀ : ZMod M_T := 4 * ((2 : ZMod M_T) ^ d - 1)
  have hS₂_mul : (S₂ : ZMod M_T) * c₀ = ((2 ^ d : ℕ) : ZMod M_T) := by
    have hS₂_cast : (S₂ : ZMod M_T) =
        ∑ j ∈ Finset.Icc 1 e, (2 : ZMod M_T) ^ (j * d + 2 * T - 2) := by
      dsimp [S₂, H₂]; rw [Nat.cast_sum, Finset.sum_image hb_inj]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Nat.cast_pow, Nat.cast_ofNat]; exact h2_pow_mod (j * d + 2 * T - 2)
    have h4_S₂ : 4 * (S₂ : ZMod M_T) = ∑ j ∈ Finset.Icc 1 e, (2 : ZMod M_T) ^ (j * d) := by
      rw [hS₂_cast, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (4 : ZMod M_T) = (2 : ZMod M_T) ^ 2 by norm_num, ← pow_add,
        show 2 + (j * d + 2 * T - 2) = j * d + T * 2 by omega,
        pow_add, pow_mul (2 : ZMod M_T) T 2, h2_pow_T, one_pow, mul_one]
    have hIcc_eq : Finset.Icc 1 e = (Finset.range e).image (· + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
    have hgeom : (∑ j ∈ Finset.Icc 1 e, (2 : ZMod M_T) ^ (j * d)) *
        ((2 : ZMod M_T) ^ d - 1) = (2 : ZMod M_T) ^ d := by
      rw [hIcc_eq, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
      have hfactor : ∑ t ∈ Finset.range e, (2 : ZMod M_T) ^ ((t + 1) * d) =
          (2 : ZMod M_T) ^ d * ∑ t ∈ Finset.range e, ((2 : ZMod M_T) ^ d) ^ t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [show (t + 1) * d = d + d * t by ring, pow_add, pow_mul]
      rw [hfactor, mul_assoc, geom_sum_mul_ring ((2 : ZMod M_T) ^ d) e, ← pow_mul,
        mul_comm d e, ← h2_pow_mod (e * d), hed, pow_one,
        show (2 : ZMod M_T) - 1 = 1 by norm_num, mul_one]
    rw [show (S₂ : ZMod M_T) * c₀ = (4 * (S₂ : ZMod M_T)) * ((2 : ZMod M_T) ^ d - 1) by
      dsimp [c₀]; ring, h4_S₂, hgeom]; simp
  have hH₁_val : ∀ n ∈ H₁, s' n = 1 - s' (T - 1) := fun n hn ↦ by
    rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩; exact ha_Icc i hi
  have hH₂_val : ∀ n ∈ H₂, s' n = s' (T - 1) := fun n hn ↦ by
    rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩; rw [hb_Icc j hj, hs'_rel]
  have hsplit_sum : prefixDyadicSum s' T =
      (∑ n ∈ H₁, (s' n).val * 2 ^ n) + (∑ n ∈ H₂, (s' n).val * 2 ^ n) := by
    rw [prefixDyadicSum_def, ← hunion, Finset.sum_union hdisj]
  have hgcd_one : Nat.gcd M_T (prefixDyadicSum s' T) = 1 := by
    rcases zmod2_eq_one_or_zero (s' (T - 1)) with h1 | h0
    · rw [hsplit_sum, Finset.sum_eq_zero (s := H₁) fun n hn ↦ by rw [hH₁_val n hn, h1]; simp,
        zero_add, show ∑ n ∈ H₂, (s' n).val * 2 ^ n = S₂ from
          Finset.sum_congr rfl fun n hn ↦ by rw [hH₂_val n hn, h1, ZMod.val_one, one_mul]]
      exact gcd_two_pow_sub_one_eq_one_of_mul_eq_pow hT hS₂_mul
    · have htot : prefixDyadicSum s' T + S₂ = M_T := by
        rw [hsplit_sum, Finset.sum_congr (s₁ := H₁) rfl fun n hn ↦ by
          rw [hH₁_val n hn, h0, sub_zero, ZMod.val_one, one_mul],
          Finset.sum_eq_zero (s := H₂) fun n hn ↦ by rw [hH₂_val n hn, h0]; simp, add_zero]
        dsimp only [S₂]; rw [← Finset.sum_union hdisj, hunion, geom_sum_two_pow]
      have hcast := congr_arg (Nat.cast (R := ZMod M_T)) htot
      rw [Nat.cast_add, ZMod.natCast_self] at hcast
      exact gcd_two_pow_sub_one_eq_one_of_mul_eq_pow (c := -c₀) hT (by
        rw [show (prefixDyadicSum s' T : ZMod M_T) = -(S₂ : ZMod M_T) by linear_combination hcast,
          neg_mul_neg, hS₂_mul])
  rw [← connectionInt_shift hT1 hs a, connectionInt_eq_of_periodic hT1 hs', hgcd_one, Nat.div_one]

/-- Maximal maximum-order complexity implies maximal $2$-adic complexity: if `s` has period
`T ≥ 2` and `maxOrderComplexity s = T - 1`, then
`twoAdicComplexity s = Real.logb 2 (2 ^ T - 1)`. -/
theorem twoAdicComplexity_eq_of_maxOrderComplexity_eq_pred
    {s : ℕ → ZMod 2} {T : ℕ} (hT : 2 ≤ T) (hs : Function.Periodic s T)
    (hM : maxOrderComplexity s = T - 1) :
    twoAdicComplexity s = Real.logb 2 ((2 : ℝ) ^ T - 1) := by
  have h1 : 1 ≤ 2 ^ T := Nat.one_le_pow _ 2 (by omega)
  rw [twoAdicComplexity_def,
    connectionInt_eq_two_pow_sub_one_of_maxOrderComplexity_eq_pred hT hs hM,
    Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-! ## Sharpness Witness at $M(\mathcal{S}) = T - 2$ -/

/-- The `8`-periodic binary sequence repeating `[0, 0, 1, 0, 0, 1, 0, 0]`, which attains
`maxOrderComplexity = 6 = 8 - 2` while having non-maximal $2$-adic complexity
`log₂((2 ^ 8 - 1) / 3) = log₂ 85`. -/
def submaximalWitnessSeq (n : ℕ) : ZMod 2 := if n % 8 = 2 ∨ n % 8 = 5 then 1 else 0
theorem submaximalWitnessSeq_def :
    submaximalWitnessSeq = fun n ↦ if n % 8 = 2 ∨ n % 8 = 5 then (1 : ZMod 2) else 0 := Eq.refl _
@[simp] theorem submaximalWitnessSeq_apply (n : ℕ) :
    submaximalWitnessSeq n = if n % 8 = 2 ∨ n % 8 = 5 then 1 else 0 := Eq.refl _

/-- Full complexity verification for `submaximalWitnessSeq`: minimal period `8`, initial block
`[0, 0, 1, 0, 0, 1, 0, 0]`, `maxOrderComplexity = 6` (`= 8 - 2`), `connectionInt = 85`
(`= (2 ^ 8 - 1) / 3`), and `twoAdicComplexity = log₂((2 ^ 8 - 1) / 3) < log₂(2 ^ 8 - 1)`. -/
theorem submaximalWitnessSeq_properties :
    Function.Periodic submaximalWitnessSeq 8 ∧ minimalPeriodOf submaximalWitnessSeq = 8 ∧
      List.ofFn (fun i : Fin 8 ↦ submaximalWitnessSeq i.val) = [0, 0, 1, 0, 0, 1, 0, 0] ∧
      maxOrderComplexity submaximalWitnessSeq = 6 ∧ connectionInt submaximalWitnessSeq = 85 ∧
      twoAdicComplexity submaximalWitnessSeq = Real.logb 2 (((2 : ℝ) ^ 8 - 1) / 3) ∧
      twoAdicComplexity submaximalWitnessSeq < Real.logb 2 ((2 : ℝ) ^ 8 - 1) := by
  have hs : Function.Periodic submaximalWitnessSeq 8 := fun n ↦ by simp [Nat.add_mod_right]
  have hmin := minimalPeriodOf_eq_eight hs 2 (by decide)
  have hM : maxOrderComplexity submaximalWitnessSeq = 6 := le_antisymm
    ((isLeast_distinct_windows_maxOrderComplexity (by omega) hs).2
      (by rw [Set.mem_ofPred_eq, hmin]; decide))
    (maxOrderComplexity_ge_of_collision (k := 5) (i := 0) (j := 3) (by omega) hs hmin
      (by omega) (by omega) (by decide))
  have hsum8 : prefixDyadicSum submaximalWitnessSeq 8 = 36 := by rw [prefixDyadicSum_def]; decide
  have hq85 : connectionInt submaximalWitnessSeq = 85 := by
    rw [connectionInt_eq_of_periodic (by omega) hs, hsum8]; decide
  have hphi : twoAdicComplexity submaximalWitnessSeq = Real.logb 2 (((2 : ℝ) ^ 8 - 1) / 3) := by
    rw [twoAdicComplexity_def, hq85]; norm_num
  exact ⟨hs, hmin, by decide, hM, hq85, hphi,
    hphi ▸ Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)⟩

/-- Sharpness of `maxOrderComplexity s = T - 1`: at `T = 8`, there exists an `8`-periodic binary
sequence of minimal period `8` with `maxOrderComplexity s = 8 - 2` whose $2$-adic complexity
equals `log₂((2 ^ 8 - 1) / 3)` and is strictly smaller than `log₂(2 ^ 8 - 1)`. -/
theorem exists_periodic_maxOrderComplexity_eq_sub_two_twoAdicComplexity_lt :
    ∃ s : ℕ → ZMod 2, Function.Periodic s 8 ∧ minimalPeriodOf s = 8 ∧
      maxOrderComplexity s = 8 - 2 ∧
      twoAdicComplexity s = Real.logb 2 (((2 : ℝ) ^ 8 - 1) / 3) ∧
      twoAdicComplexity s < Real.logb 2 ((2 : ℝ) ^ 8 - 1) := by
  obtain ⟨hs, hmin, _, hM, _, hphi, hlt⟩ := submaximalWitnessSeq_properties
  exact ⟨submaximalWitnessSeq, hs, hmin, hM, hphi, hlt⟩

end Papers.arxiv_2309_12769
