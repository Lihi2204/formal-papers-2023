module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhu Prasad Tripathy, Bijan Kumar Patel,
   "Common terms of generalized Pell and Narayana's cows sequences", arXiv:2307.03919,
   https://arxiv.org/abs/2307.03919v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Int.KPellBinet
public import PaperLib.NumberTheory.Real.SupergoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_03919.Narayana

import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Papers.arxiv_2307_03919.GeneralBounds
import Papers.arxiv_2307_03919.KPellTheory
import Papers.arxiv_2307_03919.LogBounds
import Papers.arxiv_2307_03919.ReductionLemmas

/-!
# Small-$k$ Diophantine Reduction Engine (`2 ≤ k ≤ 360`) for $P_n^{(k)} = N_m$

This module formalizes the analytic setup, asymptotic tail reduction (`165 ≤ k ≤ 360`), and
kernel-verifiable fixed-scale (`10 ^ 74`) Dujella–Pethő verifier (`2 ≤ k ≤ 164`) for Section 3.3
("The case of small $k$") of Bibhu Prasad Tripathy and Bijan Kumar Patel, *"Common terms of
generalized Pell and Narayana's cows sequences"* (`arXiv:2307.03919v1`). The linear form
inequality, root bounds, and fixed-scale verifier are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), combining with `GeneralBounds.lemma_3_1` to prove
that every solution of `Int.kPellStdSeq k n = (narayana m : ℤ)` with `2 ≤ k ≤ 360` and `k + 2 ≤ n`
satisfies `m ≤ 329` (completed for `2 ≤ k ≤ 164` by the kernel check in `SmallKCert.lean`).

## Main declarations

* `Papers.arxiv_2307_03919.small_k_linear_form_lt`: linear form inequality (eq. `(3.24)` with
  repaired shift `- 3`), `0 < |n τ(k) - m + μ(k)| < 12.1 * α ^ (-m)`.
* `Papers.arxiv_2307_03919.small_k_n_le`: polynomial bound `n ≤ 114048 * 10 ^ 14 * k ^ 5` for
  `2 ≤ k ≤ 360`.
* `Papers.arxiv_2307_03919.phi_sq_sub_pow_lt_kPellRoot`: sharp exponential root lower bound
  `φ ^ 2 - φ ^ (-(2 * (k - 1))) < Int.kPellRoot k` for `10 ≤ k`.
* `Papers.arxiv_2307_03919.small_k_tail_m_le_329`: one-shot Dujella–Pethő reduction proving
  `m ≤ 329` for all `165 ≤ k ≤ 360`.
* `Papers.arxiv_2307_03919.verifySmallKEntry`, `Papers.arxiv_2307_03919.checkSmallKCerts`,
  `Papers.arxiv_2307_03919.m_le_329_of_verifySmallKEntry`,
  `Papers.arxiv_2307_03919.forall_verifySmallKEntry_of_checkSmallKCerts`: fixed-scale `10 ^ 74`
  computable verifier and soundness theorems for `2 ≤ k ≤ 164`.

## Source correspondence

* `main.tex` (`arXiv:2307.03919v1`), Section 3.3 (lines 337–376),
  equations `(3.22)`–`(3.25)` and the Dujella–Pethő reduction for `2 ≤ k ≤ 360`.

## Formalization Notes

* Following the Binet shift correction documented in `Narayana.lean` (`N_m ≈ c_α α^{m+3}` rather
  than `c_α α^{m+2}`), equation `(3.24)` has constant shift `- 3` instead of `- 2` in
  `small_k_linear_form_lt`; the Dujella–Pethő reduction still yields `m ≤ 329` for all
  `2 ≤ k ≤ 360`.
-/

namespace Papers.arxiv_2307_03919

public section

open Real

/-! ### 1. Linear Form Inequality and Polynomial Index Bound (`2 ≤ k ≤ 360`) -/

/-- Repaired linear form inequality (eq. `(3.24)` of `arXiv:2307.03919v1` with shift `- 3`): for
every solution of `Int.kPellStdSeq k n = (narayana m : ℤ)` with `2 ≤ k` and `k + 2 ≤ n`, the
linear form `n * (log γ(k) / log α) - m + (log (c_α⁻¹ * g_k(γ(k))) / log α - 3)` is strictly
positive in absolute value and strictly bounded above by `12.1 * α ^ (-m)`. -/
theorem small_k_linear_form_lt {k n m : ℕ} (hk : 2 ≤ k) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) :
    0 < |(n : ℝ) * (Real.log (Int.kPellRoot k) / Real.log Real.supergoldenRatio) - (m : ℝ) +
          (Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k (Int.kPellRoot k)) /
            Real.log Real.supergoldenRatio - 3)| ∧
      |(n : ℝ) * (Real.log (Int.kPellRoot k) / Real.log Real.supergoldenRatio) - (m : ℝ) +
          (Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k (Int.kPellRoot k)) /
            Real.log Real.supergoldenRatio - 3)| <
        12.1 * Real.supergoldenRatio ^ (-(m : ℝ)) := by
  set γ : ℝ := Int.kPellRoot k
  set α : ℝ := Real.supergoldenRatio
  have hγ_pos : 0 < γ := Int.kPellRoot_pos hk
  have hα_pos : 0 < α := Real.supergoldenRatio_pos
  have hlogα_pos : 0 < Real.log α := Real.log_pos Real.one_lt_supergoldenRatio
  have hcg_pos : 0 < cAlphaReal⁻¹ * Int.kPellBinetCoeff k γ :=
    mul_pos (inv_pos.mpr (by linarith [one_sixth_lt_cAlphaReal]))
      (Int.kPellBinetCoeff_kPellRoot_pos hk)
  obtain ⟨_, hm7⟩ := five_le_of_kPellStdSeq_eq_narayana hk hn hsol
  set Γ : ℝ := (n : ℝ) * Real.log γ - ((m : ℝ) + 3) * Real.log α +
    Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k γ)
  have hexpΓ : Real.exp Γ - 1 = lambda1 k n m := by
    rw [lambda1_def]
    have h1 : Real.exp Γ = (cAlphaReal⁻¹ * Int.kPellBinetCoeff k γ) *
        (γ ^ (n : ℤ) * α ^ (-(m + 3 : ℤ))) := by
      dsimp [Γ]
      rw [Real.exp_add, Real.exp_sub, Real.exp_log hcg_pos, mul_comm ((n : ℝ)) (Real.log γ),
        mul_comm ((m : ℝ) + 3) (Real.log α), ← Real.rpow_def_of_pos hγ_pos,
        ← Real.rpow_def_of_pos hα_pos, Real.rpow_natCast, ← zpow_natCast γ n,
        show α ^ ((m : ℝ) + 3) = α ^ ((m + 3 : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast, div_eq_mul_inv, ← zpow_natCast α (m + 3), ← zpow_neg]
      push_cast; ring
    rw [h1]; ring
  have hdivΓ : Γ / Real.log α =
      (n : ℝ) * (Real.log γ / Real.log α) - (m : ℝ) +
        (Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k γ) / Real.log α - 3) := by
    dsimp [Γ]; field_simp [hlogα_pos.ne']; ring
  rw [← hdivΓ, abs_div, abs_of_pos hlogα_pos]
  refine ⟨div_pos (abs_pos.mpr fun h0 ↦ lambda1_ne_zero hk hn
    (by rw [← hexpΓ, h0, Real.exp_zero, sub_self])) hlogα_pos, ?_⟩
  have hlam_lt : |Real.exp Γ - 1| < 2.4 * α ^ (-(m : ℝ)) := by
    have h := abs_lambda1_lt hk hsol
    rw [← Real.rpow_intCast α (-(m : ℤ)), Int.cast_neg, Int.cast_natCast] at h
    rwa [hexpΓ]
  have hpow7 : (10 : ℝ) < α ^ (m : ℝ) := by
    have h1 : (10 : ℝ) < ((7 : ℝ) / 5) ^ 7 := by norm_num
    have h2 : ((7 : ℝ) / 5) ^ 7 < α ^ 7 :=
      pow_lt_pow_left₀ Real.seven_fifths_lt_supergoldenRatio (by norm_num) (by omega)
    rw [Real.rpow_natCast]; linarith [pow_le_pow_right₀ Real.one_lt_supergoldenRatio.le hm7]
  have hb_le : 2.4 * α ^ (-(m : ℝ)) ≤ 77 / 100 := by
    rw [Real.rpow_neg hα_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have hΓ_lt := abs_lt_neg_log_one_sub_div_mul_of_abs_exp_sub_one_lt
    (a := 77 / 100) (by norm_num) (by norm_num) hlam_lt hb_le
  have hlog23 : -Real.log (1 - 77 / 100 : ℝ) < 1.4733 := by
    have hdecomp : -Real.log (1 - 77 / 100 : ℝ) = 2 * Real.log 2 + Real.log (25 / 23 : ℝ) := by
      rw [show (1 - 77 / 100 : ℝ) = ((2 : ℝ) ^ 2 * (25 / 23 : ℝ))⁻¹ by norm_num, Real.log_inv,
        neg_neg, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast; rfl
    rw [hdecomp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 23), Real.log_two_lt_d9]
  have hlogα_gt : (0.382245 : ℝ) < Real.log α := by
    have h := logAlpha_lo_lt; rw [logAlpha_lo_def] at h; push_cast at h; linarith
  have hcoeff : (-Real.log (1 - 77 / 100 : ℝ) / (77 / 100)) * 2.4 / Real.log α < 12.1 := by
    rw [div_lt_iff₀ hlogα_pos]; nlinarith
  calc |Γ| / Real.log α
      < (-Real.log (1 - 77 / 100 : ℝ) / (77 / 100)) * (2.4 * α ^ (-(m : ℝ))) / Real.log α :=
        div_lt_div_of_pos_right hΓ_lt hlogα_pos
    _ = ((-Real.log (1 - 77 / 100 : ℝ) / (77 / 100)) * 2.4 / Real.log α) * α ^ (-(m : ℝ)) := by
        ring
    _ < 12.1 * α ^ (-(m : ℝ)) :=
        mul_lt_mul_of_pos_right hcoeff (Real.rpow_pos_of_pos hα_pos _)

/-- Polynomial index upper bound `n ≤ 114048 * 10 ^ 14 * k ^ 5` for every solution of
`Int.kPellStdSeq k n = (narayana m : ℤ)` with `2 ≤ k ≤ 360` and `k + 2 ≤ n`. -/
theorem small_k_n_le {k n m : ℕ} (hk2 : 2 ≤ k) (hk360 : k ≤ 360) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) :
    (n : ℝ) ≤ ((114048 * 10 ^ 14 * k ^ 5 : ℕ) : ℝ) := by
  have h31 := (lemma_3_1 hk2 hn hsol).2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hlogk_lt6 : Real.log (k : ℝ) < 6 := by
    have h360 : (360 : ℝ) < Real.exp 6 := by
      have h1 : (360 : ℝ) < (2.7 : ℝ) ^ 6 := by norm_num
      have h2 : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by omega)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h2; linarith
    have hk_lt : (k : ℝ) < Real.exp 6 := lt_of_le_of_lt (by exact_mod_cast hk360) h360
    simpa [Real.log_exp] using Real.log_lt_log hk_pos hk_lt
  have h528 : 5.28e16 * (k : ℝ) ^ 5 * Real.log (k : ℝ) ^ 3 <
      5.28e16 * (k : ℝ) ^ 5 * (6 : ℝ) ^ 3 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlogk_lt6 hlogk_nn (by omega)) (by positivity)
  exact (h31.trans h528).le.trans_eq (by push_cast; ring)

/-! ### 2. Parametric Fixed-Scale Arithmetic, Root Verifier, and `atanh` Engine -/

/-- Fixed-point decimal scale `10 ^ 74` for kernel-verified small-$k$ reductions. -/
@[expose] def scale74 : ℕ := 10 ^ 74
/-- Definitional formula for `scale74`. -/
theorem scale74_def : scale74 = 10 ^ 74 := rfl
/-- Root enclosure width `10 ^ 4` in units of `scale74⁻¹`. -/
@[expose] def delta74 : ℕ := 10 ^ 4
/-- Definitional formula for `delta74`. -/
theorem delta74_def : delta74 = 10 ^ 4 := rfl
/-- Certified integer lower bound `6 * 10 ^ 54 < Real.supergoldenRatio ^ 330`. -/
@[expose] def alpha330Lb : ℕ := 6 * 10 ^ 54
/-- Definitional formula for `alpha330Lb`. -/
theorem alpha330Lb_def : alpha330Lb = 6 * 10 ^ 54 := rfl
/-- Fixed-scale downward-rounded multiplication `⌊a * b / S⌋`. -/
@[expose] def mulLoS (S a b : ℕ) : ℕ := (a * b) / S
/-- Fixed-scale upward-rounded multiplication `⌈a * b / S⌉`. -/
@[expose] def mulHiS (S a b : ℕ) : ℕ := (a * b + S - 1) / S
/-- Structurally recursive binary exponentiation (lower bound) at scale `S`. -/
@[expose] def powLoAuxS (S : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, a, n, acc =>
    if n = 0 then acc
    else powLoAuxS S fuel (mulLoS S a a) (n / 2) (if n % 2 = 1 then mulLoS S acc a else acc)
/-- Structurally recursive binary exponentiation (upper bound) at scale `S`. -/
@[expose] def powHiAuxS (S : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, a, n, acc =>
    if n = 0 then acc
    else powHiAuxS S fuel (mulHiS S a a) (n / 2) (if n % 2 = 1 then mulHiS S acc a else acc)
/-- Upper-endpoint sign check for `verifyRootS`. -/
@[expose] def verifyRootHiS (S k gHi : ℕ) : Bool :=
  let hi2Lo := mulLoS S gHi gHi
  if decide (3 * gHi ≤ hi2Lo + S) then true
  else decide (mulHiS S (powHiAuxS S 9 gHi (k - 1) S) (3 * gHi - hi2Lo - S) < S)
/-- Computable sign-change verifier checking `Int.kPellRoot k ∈ [gLo / S, (gLo + d) / S)`. -/
@[expose] def verifyRootS (S d k gLo : ℕ) : Bool :=
  let lo2Hi := mulHiS S gLo gLo
  decide (2 * S ≤ gLo ∧ gLo + d < 3 * S ∧ lo2Hi + S ≤ 3 * gLo) &&
    decide (S ≤ mulLoS S (powLoAuxS S 9 gLo (k - 1) S) (3 * gLo - lo2Hi - S)) &&
    verifyRootHiS S k (gLo + d)
/-- Fixed-scale lower loop for `2 * ∑ u^(2j+1) / (2j+1)` at scale `S`. -/
@[expose] def atanhLoopLoS (S v2Lo : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, j, p, acc => atanhLoopLoS S v2Lo n (j + 1) (mulLoS S p v2Lo) (acc + p / (2 * j + 1))
/-- Fixed-scale upper loop for `2 * ∑ u^(2j+1) / (2j+1)` at scale `S`. -/
@[expose] def atanhLoopHiS (S v2Hi : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, p, acc => (p, acc)
  | n + 1, j, p, acc =>
    atanhLoopHiS S v2Hi n (j + 1) (mulHiS S p v2Hi) (acc + (p + 2 * j) / (2 * j + 1))
/-- Fixed-scale lower bound for `log ((den + num) / (den - num))` via `N` terms of `atanh`. -/
@[expose] def atanhLoS (S num den N : ℕ) : ℕ :=
  let vLo := (num * S) / den
  atanhLoopLoS S (mulLoS S vLo vLo) N 0 (2 * vLo) 0
/-- Fixed-scale upper bound for `log ((den + num) / (den - num))` via `N` terms of `atanh` plus
the geometric tail bound, returning `none` if `v2Hi ≥ S`. -/
@[expose] def atanhHiS (S num den N : ℕ) : Option ℕ :=
  let vHi := (num * S + den - 1) / den
  let v2Hi := mulHiS S vHi vHi
  if v2Hi < S then
    let res := atanhLoopHiS S v2Hi N 0 (2 * vHi) 0
    let remDen := (2 * N + 1) * (S - v2Hi)
    some (res.2 + (res.1 * S + remDen - 1) / remDen)
  else none
/-- Fixed-scale enclosure for `log x` when `x ∈ [xLo / S, xHi / S]` near `rp / rq`. -/
@[expose] def logNearRefS (S xLo xHi rp rq : ℕ) (refLo refHi : ℤ) (N : ℕ) : Option (ℤ × ℤ) :=
  let loOpt : Option ℤ :=
    if rp * S ≤ rq * xLo then
      some (refLo + (atanhLoS S (rq * xLo - rp * S) (rq * xLo + rp * S) N : ℤ))
    else match atanhHiS S (rp * S - rq * xLo) (rp * S + rq * xLo) N with
      | some a => some (refLo - (a : ℤ)) | none => none
  let hiOpt : Option ℤ :=
    if rp * S ≤ rq * xHi then
      match atanhHiS S (rq * xHi - rp * S) (rq * xHi + rp * S) N with
      | some a => some (refHi + (a : ℤ)) | none => none
    else some (refHi - (atanhLoS S (rp * S - rq * xHi) (rp * S + rq * xHi) N : ℤ))
  match loOpt, hiOpt with
  | some lo, some hi => some (lo, hi)
  | _, _ => none

/-- Parametric Dujella–Pethő check on `S`-scaled intervals `[tauLo, tauHi]` and `[muLo, muHi]`. -/
@[expose] def checkDPBoundsS (S Mk q tauLo tauHi : ℕ) (muLo muHi : ℤ) : Bool :=
  let p : ℤ := (((tauLo * q + S / 2) / S : ℕ) : ℤ)
  let dTau : ℕ := max ((tauLo : ℤ) * (q : ℤ) - p * (S : ℤ)).natAbs
                      ((tauHi : ℤ) * (q : ℤ) - p * (S : ℤ)).natAbs
  let m0 : ℤ := (2 * muLo * (q : ℤ) + (S : ℤ)) / (2 * (S : ℤ))
  let sLo : ℤ := muLo * (q : ℤ) - m0 * (S : ℤ)
  let sHi : ℤ := muHi * (q : ℤ) - m0 * (S : ℤ)
  if decide (0 ≤ sLo * sHi ∧ 2 * sLo.natAbs < S ∧ 2 * sHi.natAbs < S) then
    let dMu : ℕ := min sLo.natAbs sHi.natAbs
    if decide (Mk * dTau < dMu) then
      decide (121 * q * S < 10 * (dMu - Mk * dTau) * alpha330Lb)
    else false
  else false

/-! ### 3. Soundness Proofs for the Parametric Fixed-Scale Engine -/

private lemma nat_div_le_div_real (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]; exact_mod_cast Nat.div_mul_le_self a b

private lemma div_real_le_ceil_div (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
  exact_mod_cast (by omega : a ≤ (a + b - 1) / b * b)

private lemma mulLoS_le {S : ℕ} (hS : 0 < S) (a b : ℕ) :
    ((mulLoS S a b : ℕ) : ℝ) / (S : ℝ) ≤ ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  rw [mulLoS, div_le_iff₀ hSR]
  exact (nat_div_le_div_real (a * b) S).trans_eq (by rw [Nat.cast_mul]; field_simp [hSR.ne'])

private lemma le_mulHiS {S : ℕ} (hS : 0 < S) (a b : ℕ) :
    ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ)) ≤ ((mulHiS S a b : ℕ) : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  rw [mulHiS, le_div_iff₀ hSR]
  exact Eq.trans_le (by rw [Nat.cast_mul]; field_simp [hSR.ne']) (div_real_le_ceil_div (a * b) S hS)

private lemma powLoAuxS_sound {S : ℕ} (hS : 0 < S) : ∀ (fuel a n acc : ℕ) {r x : ℝ},
    n < 2 ^ fuel → (acc : ℝ) / (S : ℝ) ≤ r → (a : ℝ) / (S : ℝ) ≤ x → 0 ≤ r → 0 ≤ x →
    ((powLoAuxS S fuel a n acc : ℕ) : ℝ) / (S : ℝ) ≤ r * x ^ n
  | 0, _, n, acc, r, _, hn, hacc, _, _, _ => by
    have hn0 : n = 0 := by omega
    subst hn0; simp [powLoAuxS, hacc]
  | fuel + 1, a, n, acc, r, x, hn, hacc, ha, hr, hx => by
    unfold powLoAuxS
    by_cases hn0 : n = 0
    · subst hn0; simp [hacc]
    · rw [ite_eq_right hn0]
      have hn2 : n / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
      have ha2 : ((mulLoS S a a : ℕ) : ℝ) / (S : ℝ) ≤ x ^ 2 :=
        (mulLoS_le hS a a).trans ((mul_le_mul ha ha (by positivity) hx).trans_eq (sq x).symm)
      by_cases hodd : n % 2 = 1
      · rw [ite_eq_left hodd]
        have hacc' : ((mulLoS S acc a : ℕ) : ℝ) / (S : ℝ) ≤ r * x :=
          (mulLoS_le hS acc a).trans (mul_le_mul hacc ha (by positivity) hr)
        exact (powLoAuxS_sound hS fuel (mulLoS S a a) (n / 2) (mulLoS S acc a) hn2 hacc' ha2
          (mul_nonneg hr hx) (sq_nonneg x)).trans_eq
          (by rw [← pow_mul, mul_assoc, ← pow_succ', show 2 * (n / 2) + 1 = n by omega])
      · rw [ite_eq_right hodd]
        exact (powLoAuxS_sound hS fuel (mulLoS S a a) (n / 2) acc hn2 hacc ha2 hr
          (sq_nonneg x)).trans_eq (by rw [← pow_mul, show 2 * (n / 2) = n by omega])

private lemma powHiAuxS_sound {S : ℕ} (hS : 0 < S) : ∀ (fuel a n acc : ℕ) {r x : ℝ},
    n < 2 ^ fuel → r ≤ (acc : ℝ) / (S : ℝ) → x ≤ (a : ℝ) / (S : ℝ) → 0 ≤ r → 0 ≤ x →
    r * x ^ n ≤ ((powHiAuxS S fuel a n acc : ℕ) : ℝ) / (S : ℝ)
  | 0, _, n, acc, r, _, hn, hacc, _, _, _ => by
    have hn0 : n = 0 := by omega
    subst hn0; simp [powHiAuxS, hacc]
  | fuel + 1, a, n, acc, r, x, hn, hacc, ha, hr, hx => by
    unfold powHiAuxS
    by_cases hn0 : n = 0
    · subst hn0; simp [hacc]
    · rw [ite_eq_right hn0]
      have hn2 : n / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
      have ha2 : x ^ 2 ≤ ((mulHiS S a a : ℕ) : ℝ) / (S : ℝ) :=
        (sq x).symm ▸ (mul_le_mul ha ha hx (by positivity)).trans (le_mulHiS hS a a)
      by_cases hodd : n % 2 = 1
      · rw [ite_eq_left hodd]
        have hacc' : r * x ≤ ((mulHiS S acc a : ℕ) : ℝ) / (S : ℝ) :=
          (mul_le_mul hacc ha hx (by positivity)).trans (le_mulHiS hS acc a)
        exact Eq.trans_le
          (by rw [← pow_mul, mul_assoc, ← pow_succ', show 2 * (n / 2) + 1 = n by omega])
          (powHiAuxS_sound hS fuel (mulHiS S a a) (n / 2) (mulHiS S acc a) hn2 hacc' ha2
            (mul_nonneg hr hx) (sq_nonneg x))
      · rw [ite_eq_right hodd]
        exact Eq.trans_le (by rw [← pow_mul, show 2 * (n / 2) = n by omega])
          (powHiAuxS_sound hS fuel (mulHiS S a a) (n / 2) acc hn2 hacc ha2 hr (sq_nonneg x))

private lemma verifyRootHiS_sound {S k gHi : ℕ} (hS : 0 < S) (hk360 : k ≤ 360)
    (hv : verifyRootHiS S k gHi = true) :
    0 < ((gHi : ℝ) / (S : ℝ)) ^ (k - 1) *
        (((gHi : ℝ) / (S : ℝ)) ^ 2 - 3 * ((gHi : ℝ) / (S : ℝ)) + 1) + 1 := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  set hi : ℝ := (gHi : ℝ) / (S : ℝ)
  have hhi_nn : 0 ≤ hi := by positivity
  have hsq : (mulLoS S gHi gHi : ℝ) / (S : ℝ) ≤ hi ^ 2 := by
    simpa [sq, hi] using mulLoS_le hS gHi gHi
  unfold verifyRootHiS at hv; dsimp only at hv
  split_ifs at hv with h3
  · rw [decide_eq_true_iff] at h3
    have hdiv := div_le_div_of_nonneg_right
      (by exact_mod_cast h3 : 3 * (gHi : ℝ) ≤ (mulLoS S gHi gHi : ℝ) + (S : ℝ)) hSR.le
    rw [add_div, mul_div_assoc, div_self hSR.ne'] at hdiv
    linarith [mul_nonneg (pow_nonneg hhi_nn (k - 1)) (by linarith : 0 ≤ hi ^ 2 - 3 * hi + 1)]
  · rw [decide_eq_true_iff] at h3 hv
    have hqHi : 3 * hi - hi ^ 2 - 1 ≤ ((3 * gHi - mulLoS S gHi gHi - S : ℕ) : ℝ) / (S : ℝ) := by
      have hcast : ((3 * gHi - mulLoS S gHi gHi - S : ℕ) : ℝ) =
          3 * (gHi : ℝ) - (mulLoS S gHi gHi : ℝ) - (S : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      rw [hcast, sub_div, sub_div, mul_div_assoc, div_self hSR.ne']; linarith
    have hpHi : hi ^ (k - 1) ≤ ((powHiAuxS S 9 gHi (k - 1) S : ℕ) : ℝ) / (S : ℝ) := by
      simpa using powHiAuxS_sound hS 9 gHi (k - 1) S (by omega : k - 1 < 2 ^ 9) (r := 1) (x := hi)
        (by rw [div_self hSR.ne']) le_rfl zero_le_one hhi_nn
    have hlt1 : ((mulHiS S (powHiAuxS S 9 gHi (k - 1) S)
        (3 * gHi - mulLoS S gHi gHi - S) : ℕ) : ℝ) / (S : ℝ) < 1 := by
      rw [div_lt_iff₀ hSR, one_mul]; exact_mod_cast hv
    rcases le_or_gt (3 * hi - hi ^ 2 - 1) 0 with hneg | hpos
    · linarith [mul_nonneg (pow_nonneg hhi_nn (k - 1)) (by linarith : 0 ≤ hi ^ 2 - 3 * hi + 1)]
    · have hmul : hi ^ (k - 1) * (3 * hi - hi ^ 2 - 1) < 1 :=
        (mul_le_mul hpHi hqHi hpos.le (by positivity)).trans_lt ((le_mulHiS hS _ _).trans_lt hlt1)
      linarith

private lemma verifyRootS_sound {S d k gLo : ℕ} (hS : 0 < S) (hd : 0 < d) (hk2 : 2 ≤ k)
    (hk360 : k ≤ 360) (hv : verifyRootS S d k gLo = true) :
    (2 : ℝ) ≤ (gLo : ℝ) / (S : ℝ) ∧
    (gLo : ℝ) / (S : ℝ) ≤ Int.kPellRoot k ∧
    Int.kPellRoot k < ((gLo + d : ℕ) : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  unfold verifyRootS at hv; dsimp only at hv
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hv
  rcases hv with ⟨⟨h1, h2⟩, hhi_ok⟩
  set lo : ℝ := (gLo : ℝ) / (S : ℝ)
  set hi : ℝ := ((gLo + d : ℕ) : ℝ) / (S : ℝ)
  have hlo2 : (2 : ℝ) ≤ lo := by rw [le_div_iff₀ hSR]; exact_mod_cast h1.1
  have hlohi : lo < hi := by
    rw [div_lt_div_iff_of_pos_right hSR]; exact_mod_cast (by omega : gLo < gLo + d)
  have hqLo : ((3 * gLo - mulHiS S gLo gLo - S : ℕ) : ℝ) / (S : ℝ) ≤ 3 * lo - lo ^ 2 - 1 := by
    have hsub := h1.2.2
    have hcast : ((3 * gLo - mulHiS S gLo gLo - S : ℕ) : ℝ) =
        3 * (gLo : ℝ) - (mulHiS S gLo gLo : ℝ) - (S : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    have hsq : lo ^ 2 ≤ (mulHiS S gLo gLo : ℝ) / (S : ℝ) := by
      simpa [sq, lo] using le_mulHiS hS gLo gLo
    rw [hcast, sub_div, sub_div, mul_div_assoc, div_self hSR.ne']; linarith
  have hpLo : ((powLoAuxS S 9 gLo (k - 1) S : ℕ) : ℝ) / (S : ℝ) ≤ lo ^ (k - 1) := by
    simpa using powLoAuxS_sound hS 9 gLo (k - 1) S (by omega : k - 1 < 2 ^ 9) (r := 1) (x := lo)
      (by rw [div_self hSR.ne']) le_rfl zero_le_one (by linarith)
  have hpoly_lo : lo ^ (k - 1) * (lo ^ 2 - 3 * lo + 1) + 1 ≤ 0 := by
    have h1le : (1 : ℝ) ≤
        ((mulLoS S (powLoAuxS S 9 gLo (k - 1) S) (3 * gLo - mulHiS S gLo gLo - S) : ℕ) : ℝ) /
          (S : ℝ) := by rw [le_div_iff₀ hSR, one_mul]; exact_mod_cast h2
    linarith [h1le.trans ((mulLoS_le hS _ _).trans
      (mul_le_mul hpLo hqLo (by positivity) (pow_nonneg (by linarith) _)))]
  have hpoly_hi := verifyRootHiS_sound hS hk360 hhi_ok
  have haeval_lo : Polynomial.aeval lo (Int.kPellCharPoly k) ≤ 0 := by
    nlinarith [Int.sub_one_mul_aeval_kPellCharPoly_factored hk2 lo]
  have haeval_hi : 0 < Polynomial.aeval hi (Int.kPellCharPoly k) := by
    nlinarith [Int.sub_one_mul_aeval_kPellCharPoly_factored hk2 hi]
  have hcont : ContinuousOn (fun x : ℝ ↦ Polynomial.aeval x (Int.kPellCharPoly k))
      (Set.Icc lo hi) :=
    Continuous.continuousOn (by simp_rw [Int.aeval_kPellCharPoly_eq (by omega : 1 ≤ k)]; fun_prop)
  obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc hlohi.le hcont ⟨haeval_lo, haeval_hi.le⟩
  rw [Int.kPellRoot_unique hk2 (by linarith [hxIcc.1]) hx0] at hxIcc
  refine ⟨hlo2, hxIcc.1, lt_of_le_of_ne hxIcc.2 fun heq ↦ ?_⟩
  rw [← heq, Int.aeval_kPellRoot hk2] at haeval_hi; exact lt_irrefl 0 haeval_hi

private lemma atanh_sum_split (u : ℝ) (n j : ℕ) :
    ∑ i ∈ Finset.range (n + 1), u ^ (2 * (j + i) + 1) / (2 * ((j + i : ℕ) : ℝ) + 1) =
      u ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
      ∑ i ∈ Finset.range n, u ^ (2 * (j + 1 + i) + 1) / (2 * ((j + 1 + i : ℕ) : ℝ) + 1) := by
  rw [Finset.sum_range_succ', add_comm, Nat.add_zero]
  exact congrArg (u ^ (2 * j + 1) / (2 * (j : ℝ) + 1) + ·)
    (Finset.sum_congr rfl fun i _ ↦ by rw [show j + (i + 1) = j + 1 + i by omega])

private lemma atanhLoopLoS_le {S : ℕ} (hS : 0 < S) (v2Lo : ℕ) {u : ℝ} (hu0 : 0 ≤ u)
    (hv2 : (v2Lo : ℝ) / (S : ℝ) ≤ u ^ 2) :
    ∀ (n j p acc : ℕ), (p : ℝ) ≤ 2 * (S : ℝ) * u ^ (2 * j + 1) →
      ((atanhLoopLoS S v2Lo n j p acc : ℕ) : ℝ) ≤
        (acc : ℝ) + (S : ℝ) * (2 * ∑ i ∈ Finset.range n,
          u ^ (2 * (j + i) + 1) / (2 * ((j + i : ℕ) : ℝ) + 1))
  | 0, _, _, _, _ => by simp [atanhLoopLoS]
  | n + 1, j, p, acc, hp => by
    unfold atanhLoopLoS
    have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hp' : ((mulLoS S p v2Lo : ℕ) : ℝ) ≤ 2 * (S : ℝ) * u ^ (2 * (j + 1) + 1) := by
      have h1 := (div_le_iff₀ hSR).mp (mulLoS_le hS p v2Lo)
      have h3 : ((p : ℝ) / (S : ℝ)) * ((v2Lo : ℝ) / (S : ℝ)) * (S : ℝ) =
          (p : ℝ) * ((v2Lo : ℝ) / (S : ℝ)) := by field_simp [hSR.ne']
      calc ((mulLoS S p v2Lo : ℕ) : ℝ) ≤ (p : ℝ) * ((v2Lo : ℝ) / (S : ℝ)) := h3 ▸ h1
        _ ≤ (2 * (S : ℝ) * u ^ (2 * j + 1)) * u ^ 2 :=
            mul_le_mul hp hv2 (by positivity) (by positivity)
        _ = 2 * (S : ℝ) * u ^ (2 * (j + 1) + 1) := by
            rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]; ring
    have ih := atanhLoopLoS_le hS v2Lo hu0 hv2 n (j + 1) (mulLoS S p v2Lo)
      (acc + p / (2 * j + 1)) hp'
    have hterm : ((p / (2 * j + 1) : ℕ) : ℝ) ≤
        (S : ℝ) * (2 * (u ^ (2 * j + 1) / (2 * (j : ℝ) + 1))) :=
      ((nat_div_le_div_real p (2 * j + 1)).trans
        (div_le_div_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ (2 * j + 1 : ℕ)))).trans_eq
        (by push_cast; ring)
    rw [atanh_sum_split]; rw [Nat.cast_add] at ih; linarith

private lemma atanhLoopHiS_ge {S : ℕ} (hS : 0 < S) (v2Hi : ℕ) {u : ℝ} (hu0 : 0 ≤ u)
    (hv2 : u ^ 2 ≤ (v2Hi : ℝ) / (S : ℝ)) :
    ∀ (n j p acc : ℕ), 2 * (S : ℝ) * u ^ (2 * j + 1) ≤ (p : ℝ) →
      2 * (S : ℝ) * u ^ (2 * (j + n) + 1) ≤ ((atanhLoopHiS S v2Hi n j p acc).1 : ℝ) ∧
      (acc : ℝ) + (S : ℝ) * (2 * ∑ i ∈ Finset.range n,
          u ^ (2 * (j + i) + 1) / (2 * ((j + i : ℕ) : ℝ) + 1)) ≤
        ((atanhLoopHiS S v2Hi n j p acc).2 : ℝ)
  | 0, _, _, _, hp => by simpa [atanhLoopHiS] using hp
  | n + 1, j, p, acc, hp => by
    unfold atanhLoopHiS
    have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hp' : 2 * (S : ℝ) * u ^ (2 * (j + 1) + 1) ≤ ((mulHiS S p v2Hi : ℕ) : ℝ) := by
      have h1 := (le_div_iff₀ hSR).mp (le_mulHiS hS p v2Hi)
      have h3 : ((p : ℝ) / (S : ℝ)) * ((v2Hi : ℝ) / (S : ℝ)) * (S : ℝ) =
          (p : ℝ) * ((v2Hi : ℝ) / (S : ℝ)) := by field_simp [hSR.ne']
      calc 2 * (S : ℝ) * u ^ (2 * (j + 1) + 1)
          = (2 * (S : ℝ) * u ^ (2 * j + 1)) * u ^ 2 := by
            rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]; ring
        _ ≤ (p : ℝ) * ((v2Hi : ℝ) / (S : ℝ)) := mul_le_mul hp hv2 (sq_nonneg u) (by positivity)
        _ ≤ ((mulHiS S p v2Hi : ℕ) : ℝ) := h3 ▸ h1
    have ih := atanhLoopHiS_ge hS v2Hi hu0 hv2 n (j + 1) (mulHiS S p v2Hi)
      (acc + (p + 2 * j) / (2 * j + 1)) hp'
    have hterm : (S : ℝ) * (2 * (u ^ (2 * j + 1) / (2 * (j : ℝ) + 1))) ≤
        (((p + 2 * j) / (2 * j + 1) : ℕ) : ℝ) := by
      have heq : (S : ℝ) * (2 * (u ^ (2 * j + 1) / (2 * (j : ℝ) + 1))) =
          2 * (S : ℝ) * u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
      exact (heq.trans_le ((div_le_div_of_nonneg_right hp
        (by positivity : (0 : ℝ) ≤ (2 * j + 1 : ℕ))).trans
        (div_real_le_ceil_div p (2 * j + 1) (by omega)))).trans_eq
        (congrArg Nat.cast (congrArg (· / (2 * j + 1)) (by omega)))
    refine ⟨(show j + (n + 1) = j + 1 + n by omega) ▸ ih.1, ?_⟩
    rw [atanh_sum_split]; rw [Nat.cast_add] at ih; linarith [ih.2]

private lemma log_one_add_div_sub_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1) :
    Real.log ((1 + a) / (1 - a)) ≤ Real.log ((1 + b) / (1 - b)) := by
  apply Real.log_le_log (div_pos (by linarith) (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma one_add_div_one_sub_nat {num den : ℕ} (hnd : num < den) :
    (1 + (num : ℝ) / (den : ℝ)) / (1 - (num : ℝ) / (den : ℝ)) =
      ((den : ℝ) + (num : ℝ)) / ((den : ℝ) - (num : ℝ)) := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : (den : ℝ) - (num : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnd.ne')
  field_simp [hdenR.ne', hsub]

private lemma atanhLoS_sound {S num den N : ℕ} (hS : 0 < S) (hnd : num < den) :
    ((atanhLoS S num den N : ℕ) : ℝ) / (S : ℝ) ≤
      Real.log (((den : ℝ) + (num : ℝ)) / ((den : ℝ) - (num : ℝ))) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr (by omega)
  set vLo : ℕ := (num * S) / den
  have huLo_cast : ((mkRat vLo S : ℚ) : ℝ) = (vLo : ℝ) / (S : ℝ) := by
    rw [Rat.mkRat_eq_div]; push_cast; rfl
  have huLo_le : (vLo : ℝ) / (S : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
    rw [div_le_iff₀ hSR]
    exact (nat_div_le_div_real (num * S) den).trans_eq (by rw [Nat.cast_mul]; ring)
  have hu_lt1 : (num : ℝ) / (den : ℝ) < 1 := (div_lt_one hdenR).mpr (by exact_mod_cast hnd)
  have huLo_lt1 : mkRat vLo S < 1 := by
    have : ((mkRat vLo S : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by rw [huLo_cast, Rat.cast_one]; linarith
    exact_mod_cast this
  have hlow := atanhLower_le_log_div (N := N) (Rat.mkRat_nonneg (Int.natCast_nonneg _) S) huLo_lt1
  have hlow' : 2 * ∑ j ∈ Finset.range N,
      ((vLo : ℝ) / (S : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ≤
      Real.log ((1 + (vLo : ℝ) / (S : ℝ)) / (1 - (vLo : ℝ) / (S : ℝ))) := by
    simpa only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
      Rat.cast_add, Rat.cast_one, Rat.cast_natCast, Rat.cast_sub, huLo_cast] using hlow
  have hmono : Real.log ((1 + (vLo : ℝ) / (S : ℝ)) / (1 - (vLo : ℝ) / (S : ℝ))) ≤
      Real.log (((den : ℝ) + (num : ℝ)) / ((den : ℝ) - (num : ℝ))) := by
    rw [← one_add_div_one_sub_nat hnd]
    exact log_one_add_div_sub_mono (by positivity) huLo_le hu_lt1
  rw [atanhLoS, div_le_iff₀ hSR]
  have hloop := atanhLoopLoS_le hS (mulLoS S vLo vLo) (u := (vLo : ℝ) / (S : ℝ))
    (by positivity) (by simpa [sq] using mulLoS_le hS vLo vLo) N 0 (2 * vLo) 0
    (by push_cast; field_simp [hSR.ne']; rfl)
  simp only [Nat.cast_zero, zero_add] at hloop
  exact hloop.trans ((mul_le_mul_of_nonneg_left (hlow'.trans hmono) hSR.le).trans_eq (mul_comm _ _))

private lemma atanhHiS_sound {S num den N ans : ℕ} (hS : 0 < S) (hnd : num < den)
    (hres : atanhHiS S num den N = some ans) :
    Real.log (((den : ℝ) + (num : ℝ)) / ((den : ℝ) - (num : ℝ))) ≤ ((ans : ℕ) : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hden0 : 0 < den := by omega
  set vHi : ℕ := (num * S + den - 1) / den
  set v2Hi : ℕ := mulHiS S vHi vHi
  unfold atanhHiS at hres; dsimp only at hres
  split_ifs at hres with hv2_lt
  injection hres with hans
  have hv2_lt' : v2Hi < S := hv2_lt
  have hvHi_lt : vHi < S := by
    by_contra! hge
    have h1 : S * S ≤ vHi * vHi := Nat.mul_le_mul hge hge
    have h2 : S ≤ (vHi * vHi + S - 1) / S := by rw [Nat.le_div_iff_mul_le hS]; omega
    have h3 : v2Hi = (vHi * vHi + S - 1) / S := rfl
    omega
  have huHi_cast : ((mkRat vHi S : ℚ) : ℝ) = (vHi : ℝ) / (S : ℝ) := by
    rw [Rat.mkRat_eq_div]; push_cast; rfl
  have hu_le : (num : ℝ) / (den : ℝ) ≤ (vHi : ℝ) / (S : ℝ) := by
    rw [le_div_iff₀ hSR]
    exact Eq.trans_le (by rw [Nat.cast_mul]; ring) (div_real_le_ceil_div (num * S) den hden0)
  have huHi_lt1R : (vHi : ℝ) / (S : ℝ) < 1 := (div_lt_one hSR).mpr (by exact_mod_cast hvHi_lt)
  have huHi_lt1 : mkRat vHi S < 1 := by
    have : ((mkRat vHi S : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by
      rw [huHi_cast, Rat.cast_one]; exact huHi_lt1R
    exact_mod_cast this
  have hhigh := log_div_le_atanhUpper (N := N) (Rat.mkRat_nonneg (Int.natCast_nonneg _) S) huHi_lt1
  have hhigh' : Real.log ((1 + (vHi : ℝ) / (S : ℝ)) / (1 - (vHi : ℝ) / (S : ℝ))) ≤
      2 * ∑ j ∈ Finset.range N, ((vHi : ℝ) / (S : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
        2 * ((vHi : ℝ) / (S : ℝ)) ^ (2 * N + 1) /
          ((2 * (N : ℝ) + 1) * (1 - ((vHi : ℝ) / (S : ℝ)) ^ 2)) := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_div,
      Rat.cast_pow, Rat.cast_one, Rat.cast_natCast, Rat.cast_sub, huHi_cast] using hhigh
  have hmono : Real.log (((den : ℝ) + (num : ℝ)) / ((den : ℝ) - (num : ℝ))) ≤
      Real.log ((1 + (vHi : ℝ) / (S : ℝ)) / (1 - (vHi : ℝ) / (S : ℝ))) := by
    rw [← one_add_div_one_sub_nat hnd]
    exact log_one_add_div_sub_mono (by positivity) hu_le huHi_lt1R
  have hloop := atanhLoopHiS_ge hS v2Hi (u := (vHi : ℝ) / (S : ℝ))
    (by positivity) (by simpa [sq] using le_mulHiS hS vHi vHi) N 0 (2 * vHi) 0
    (by push_cast; field_simp [hSR.ne']; rfl)
  simp only [Nat.cast_zero, zero_add] at hloop
  set res := atanhLoopHiS S v2Hi N 0 (2 * vHi) 0
  set remDen : ℕ := (2 * N + 1) * (S - v2Hi)
  have hremDen_pos : 0 < remDen := Nat.mul_pos (by omega) (by omega)
  have h1u2 : ((S - v2Hi : ℕ) : ℝ) / (S : ℝ) ≤ 1 - ((vHi : ℝ) / (S : ℝ)) ^ 2 := by
    rw [Nat.cast_sub hv2_lt'.le, sub_div, div_self hSR.ne']
    linarith [show ((vHi : ℝ) / (S : ℝ)) ^ 2 ≤ (v2Hi : ℝ) / (S : ℝ) by
      simpa [sq] using le_mulHiS hS vHi vHi]
  have hrem : (S : ℝ) * (2 * ((vHi : ℝ) / (S : ℝ)) ^ (2 * N + 1) /
      ((2 * (N : ℝ) + 1) * (1 - ((vHi : ℝ) / (S : ℝ)) ^ 2))) ≤
      (((res.1 * S + remDen - 1) / remDen : ℕ) : ℝ) := by
    have hden_le : ((remDen : ℕ) : ℝ) / (S : ℝ) ≤
        (2 * (N : ℝ) + 1) * (1 - ((vHi : ℝ) / (S : ℝ)) ^ 2) := by
      rw [show ((remDen : ℕ) : ℝ) / (S : ℝ) =
        (2 * (N : ℝ) + 1) * (((S - v2Hi : ℕ) : ℝ) / (S : ℝ)) by dsimp [remDen]; push_cast; ring]
      exact mul_le_mul_of_nonneg_left h1u2 (by positivity)
    have hstep : (S : ℝ) * (2 * ((vHi : ℝ) / (S : ℝ)) ^ (2 * N + 1) /
        ((2 * (N : ℝ) + 1) * (1 - ((vHi : ℝ) / (S : ℝ)) ^ 2))) ≤
        (res.1 : ℝ) / (((remDen : ℕ) : ℝ) / (S : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div₀ (by positivity) (by linarith [hloop.1])
        (div_pos (Nat.cast_pos.mpr hremDen_pos) hSR) hden_le
    refine hstep.trans (Eq.trans_le ?_ (div_real_le_ceil_div (res.1 * S) remDen hremDen_pos))
    rw [div_div_eq_mul_div, Nat.cast_mul res.1 S]
  rw [← hans, le_div_iff₀ hSR, Nat.cast_add]
  linarith [hloop.2, hrem, mul_le_mul_of_nonneg_left (hmono.trans hhigh') hSR.le]

private lemma logNearRefS_sound {S xLo xHi rp rq N : ℕ} {refLo refHi lLo lHi : ℤ} {x : ℝ}
    (hS : 0 < S) (hxLo0 : 0 < xLo) (hrp : 0 < rp) (hrq : 0 < rq)
    (hxlo : (xLo : ℝ) / (S : ℝ) ≤ x) (hxhi : x ≤ (xHi : ℝ) / (S : ℝ))
    (hrefLo : (refLo : ℝ) / (S : ℝ) ≤ Real.log ((rp : ℝ) / (rq : ℝ)))
    (hrefHi : Real.log ((rp : ℝ) / (rq : ℝ)) ≤ (refHi : ℝ) / (S : ℝ))
    (hres : logNearRefS S xLo xHi rp rq refLo refHi N = some (lLo, lHi)) :
    (lLo : ℝ) / (S : ℝ) ≤ Real.log x ∧ Real.log x ≤ (lHi : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hxLoR : (0 : ℝ) < (xLo : ℝ) / (S : ℝ) := div_pos (Nat.cast_pos.mpr hxLo0) hSR
  have hx_pos : 0 < x := hxLoR.trans_le hxlo
  have hxHi0 : 0 < xHi := Nat.cast_pos.mp ((div_pos_iff_of_pos_right hSR).mp (hx_pos.trans_le hxhi))
  have hrpR : (0 : ℝ) < (rp : ℝ) := Nat.cast_pos.mpr hrp
  have hrqR : (0 : ℝ) < (rq : ℝ) := Nat.cast_pos.mpr hrq
  have hlog_ge : ∀ (a : ℕ), 0 < a → rp * S ≤ rq * a →
      Real.log ((a : ℝ) / (S : ℝ)) = Real.log ((rp : ℝ) / (rq : ℝ)) +
        Real.log ((((rq * a + rp * S : ℕ) : ℝ) + ((rq * a - rp * S : ℕ) : ℝ)) /
          (((rq * a + rp * S : ℕ) : ℝ) - ((rq * a - rp * S : ℕ) : ℝ))) := fun a ha hle ↦ by
    have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hfrac : (((rq * a + rp * S : ℕ) : ℝ) + ((rq * a - rp * S : ℕ) : ℝ)) /
        (((rq * a + rp * S : ℕ) : ℝ) - ((rq * a - rp * S : ℕ) : ℝ)) =
        ((a : ℝ) / (S : ℝ)) / ((rp : ℝ) / (rq : ℝ)) := by
      rw [Nat.cast_sub hle]; push_cast
      have : (2 : ℝ) * (rp : ℝ) * (S : ℝ) ≠ 0 := by positivity
      field_simp [hSR.ne', hrpR.ne', hrqR.ne']; ring
    rw [hfrac, Real.log_div (div_pos haR hSR).ne' (div_pos hrpR hrqR).ne']; ring
  have hlog_lt : ∀ (a : ℕ), 0 < a → rq * a < rp * S →
      Real.log ((a : ℝ) / (S : ℝ)) = Real.log ((rp : ℝ) / (rq : ℝ)) -
        Real.log ((((rp * S + rq * a : ℕ) : ℝ) + ((rp * S - rq * a : ℕ) : ℝ)) /
          (((rp * S + rq * a : ℕ) : ℝ) - ((rp * S - rq * a : ℕ) : ℝ))) := fun a ha hlt ↦ by
    have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hfrac : (((rp * S + rq * a : ℕ) : ℝ) + ((rp * S - rq * a : ℕ) : ℝ)) /
        (((rp * S + rq * a : ℕ) : ℝ) - ((rp * S - rq * a : ℕ) : ℝ)) =
        ((rp : ℝ) / (rq : ℝ)) / ((a : ℝ) / (S : ℝ)) := by
      rw [Nat.cast_sub hlt.le]; push_cast
      field_simp [hSR.ne', hrpR.ne', hrqR.ne', haR.ne']; ring
    rw [hfrac, Real.log_div (div_pos hrpR hrqR).ne' (div_pos haR hSR).ne']; ring
  unfold logNearRefS at hres; dsimp only at hres
  cases hL : (if rp * S ≤ rq * xLo then
        some (refLo + (atanhLoS S (rq * xLo - rp * S) (rq * xLo + rp * S) N : ℤ))
      else match atanhHiS S (rp * S - rq * xLo) (rp * S + rq * xLo) N with
        | some a => some (refLo - (a : ℤ)) | none => none) with
  | none => rw [hL] at hres; cases hres
  | some loV =>
    cases hH : (if rp * S ≤ rq * xHi then
        match atanhHiS S (rq * xHi - rp * S) (rq * xHi + rp * S) N with
        | some a => some (refHi + (a : ℤ)) | none => none
      else some (refHi - (atanhLoS S (rp * S - rq * xHi) (rp * S + rq * xHi) N : ℤ))) with
    | none => rw [hL, hH] at hres; cases hres
    | some hiV =>
      rw [hL, hH] at hres
      have hpair : loV = lLo ∧ hiV = lHi := by injection hres with h; exact Prod.mk.inj h
      rw [hpair.1] at hL; rw [hpair.2] at hH
      constructor
      · refine le_trans ?_ (Real.log_le_log hxLoR hxlo)
        split_ifs at hL with hcmp
        · injection hL with hEq; rw [← hEq, Int.cast_add, Int.cast_natCast, add_div]
          have ha := atanhLoS_sound hS (N := N) (num := rq * xLo - rp * S)
            (den := rq * xLo + rp * S) (by have := Nat.mul_pos hrp hS; omega)
          rw [hlog_ge xLo hxLo0 hcmp]; linarith
        · cases hA : atanhHiS S (rp * S - rq * xLo) (rp * S + rq * xLo) N with
          | none => rw [hA] at hL; cases hL
          | some a =>
            rw [hA] at hL; injection hL with hEq
            rw [← hEq, Int.cast_sub, Int.cast_natCast, sub_div]
            have ha := atanhHiS_sound hS (by have := Nat.mul_pos hrq hxLo0; omega) hA
            rw [hlog_lt xLo hxLo0 (by omega)]; linarith
      · refine le_trans (Real.log_le_log hx_pos hxhi) ?_
        split_ifs at hH with hcmp
        · cases hA : atanhHiS S (rq * xHi - rp * S) (rq * xHi + rp * S) N with
          | none => rw [hA] at hH; cases hH
          | some a =>
            rw [hA] at hH; injection hH with hEq
            rw [← hEq, Int.cast_add, Int.cast_natCast, add_div]
            have ha := atanhHiS_sound hS (by have := Nat.mul_pos hrp hS; omega) hA
            rw [hlog_ge xHi hxHi0 hcmp]; linarith
        · injection hH with hEq; rw [← hEq, Int.cast_sub, Int.cast_natCast, sub_div]
          have ha := atanhLoS_sound hS (N := N) (num := rp * S - rq * xHi)
            (den := rp * S + rq * xHi) (by have := Nat.mul_pos hrq hxHi0; omega)
          rw [hlog_lt xHi hxHi0 (by omega)]; linarith

private lemma natAbs_cast_eq_abs_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private lemma distInt_eq_abs_of_lt_half {y : ℝ} {m0 : ℤ} (h : |y - (m0 : ℝ)| < 1 / 2) :
    Real.distInt y = |y - (m0 : ℝ)| := by
  obtain ⟨n, hn⟩ := Real.exists_int_distInt_eq y
  have hnhalf : |y - (n : ℝ)| ≤ 1 / 2 := hn ▸ Real.distInt_le_half y
  have hdiff : |((m0 - n : ℤ) : ℝ)| < 1 := by
    rw [Int.cast_sub, show (m0 : ℝ) - (n : ℝ) = (y - (n : ℝ)) - (y - (m0 : ℝ)) by ring]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hmn : m0 = n := sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hdiff))
  rw [hn, hmn]

private lemma checkDPBoundsS_sound {S Mk q tauLo tauHi : ℕ} {muLo muHi : ℤ} {τ μ : ℝ}
    (hS : 0 < S) (hq : 0 < q)
    (hτ : (tauLo : ℝ) / (S : ℝ) ≤ τ ∧ τ ≤ (tauHi : ℝ) / (S : ℝ))
    (hμ : (muLo : ℝ) / (S : ℝ) ≤ μ ∧ μ ≤ (muHi : ℝ) / (S : ℝ))
    (hv : checkDPBoundsS S Mk q tauLo tauHi muLo muHi = true) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ Real.distInt (μ * (q : ℝ)) - (Mk : ℝ) * Real.distInt (τ * (q : ℝ)) ∧
      12.1 * (q : ℝ) < ε * (alpha330Lb : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  unfold checkDPBoundsS at hv; dsimp only at hv
  set p : ℤ := (((tauLo * q + S / 2) / S : ℕ) : ℤ)
  set dTau : ℕ := max ((tauLo : ℤ) * (q : ℤ) - p * (S : ℤ)).natAbs
                      ((tauHi : ℤ) * (q : ℤ) - p * (S : ℤ)).natAbs
  set m0 : ℤ := (2 * muLo * (q : ℤ) + (S : ℤ)) / (2 * (S : ℤ))
  set sLo : ℤ := muLo * (q : ℤ) - m0 * (S : ℤ)
  set sHi : ℤ := muHi * (q : ℤ) - m0 * (S : ℤ)
  split_ifs at hv with hsign hdMu
  · rw [decide_eq_true_iff] at hsign hdMu hv
    have hτ_dist : Real.distInt (τ * (q : ℝ)) ≤ (dTau : ℝ) / (S : ℝ) := by
      have hd1 : |(((tauLo : ℤ) * (q : ℤ) - p * (S : ℤ) : ℤ) : ℝ)| ≤ (dTau : ℝ) := by
        rw [← natAbs_cast_eq_abs_real]; exact_mod_cast le_max_left _ _
      have hd2 : |(((tauHi : ℤ) * (q : ℤ) - p * (S : ℤ) : ℤ) : ℝ)| ≤ (dTau : ℝ) := by
        rw [← natAbs_cast_eq_abs_real]; exact_mod_cast le_max_right _ _
      have hlo' : -((dTau : ℝ) / (S : ℝ)) ≤ (tauLo : ℝ) / (S : ℝ) * (q : ℝ) - (p : ℝ) := by
        have h2 := div_le_div_of_nonneg_right (abs_le.mp hd1).1 hSR.le
        rw [neg_div] at h2
        exact h2.trans_eq (by push_cast; field_simp [hSR.ne'])
      have hhi' : (tauHi : ℝ) / (S : ℝ) * (q : ℝ) - (p : ℝ) ≤ (dTau : ℝ) / (S : ℝ) :=
        Eq.trans_le (by push_cast; field_simp [hSR.ne'])
          (div_le_div_of_nonneg_right (abs_le.mp hd2).2 hSR.le)
      exact (Real.distInt_le_abs_sub_int _ p).trans (abs_le.mpr
        ⟨by linarith [mul_le_mul_of_nonneg_right hτ.1 hqR.le],
         by linarith [mul_le_mul_of_nonneg_right hτ.2 hqR.le]⟩)
    set dMu : ℕ := min sLo.natAbs sHi.natAbs
    have hμ_dist : (dMu : ℝ) / (S : ℝ) ≤ Real.distInt (μ * (q : ℝ)) := by
      have hsLo_eq : (sLo : ℝ) / (S : ℝ) = (muLo : ℝ) / (S : ℝ) * (q : ℝ) - (m0 : ℝ) := by
        dsimp [sLo]; push_cast; field_simp [hSR.ne']
      have hsHi_eq : (sHi : ℝ) / (S : ℝ) = (muHi : ℝ) / (S : ℝ) * (q : ℝ) - (m0 : ℝ) := by
        dsimp [sHi]; push_cast; field_simp [hSR.ne']
      have hLo_le : (sLo : ℝ) / (S : ℝ) ≤ μ * (q : ℝ) - (m0 : ℝ) := by
        rw [hsLo_eq]; linarith [mul_le_mul_of_nonneg_right hμ.1 hqR.le]
      have hHi_ge : μ * (q : ℝ) - (m0 : ℝ) ≤ (sHi : ℝ) / (S : ℝ) := by
        rw [hsHi_eq]; linarith [mul_le_mul_of_nonneg_right hμ.2 hqR.le]
      have hsLo_lt : |(sLo : ℝ)| < (S : ℝ) / 2 := by
        have h1 : 2 * (sLo.natAbs : ℝ) < (S : ℝ) := by exact_mod_cast hsign.2.1
        rw [← natAbs_cast_eq_abs_real]; linarith
      have hsHi_lt : |(sHi : ℝ)| < (S : ℝ) / 2 := by
        have h1 : 2 * (sHi.natAbs : ℝ) < (S : ℝ) := by exact_mod_cast hsign.2.2
        rw [← natAbs_cast_eq_abs_real]; linarith
      have hlt_half : |μ * (q : ℝ) - (m0 : ℝ)| < 1 / 2 := by
        have h1 : -(1 / 2 : ℝ) < (sLo : ℝ) / (S : ℝ) := by
          rw [show -(1 / 2 : ℝ) = (-1 : ℝ) / 2 by ring, div_lt_div_iff₀ (by norm_num) hSR]
          linarith [(abs_lt.mp hsLo_lt).1]
        have h2 : (sHi : ℝ) / (S : ℝ) < 1 / 2 := by
          rw [div_lt_div_iff₀ hSR (by norm_num)]; linarith [(abs_lt.mp hsHi_lt).2]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [distInt_eq_abs_of_lt_half hlt_half]
      have hdMu1 : (dMu : ℝ) ≤ |(sLo : ℝ)| := by
        rw [← natAbs_cast_eq_abs_real]; exact_mod_cast Nat.min_le_left sLo.natAbs sHi.natAbs
      have hdMu2 : (dMu : ℝ) ≤ |(sHi : ℝ)| := by
        rw [← natAbs_cast_eq_abs_real]; exact_mod_cast Nat.min_le_right sLo.natAbs sHi.natAbs
      have hprod_nn : (0 : ℝ) ≤ (sLo : ℝ) * (sHi : ℝ) := by exact_mod_cast hsign.1
      rcases le_or_gt (0 : ℝ) (sLo : ℝ) with hsLo_nn | hsLo_neg
      · rw [abs_of_nonneg hsLo_nn] at hdMu1
        rw [abs_of_nonneg (by linarith [div_nonneg hsLo_nn hSR.le])]
        exact (div_le_div_of_nonneg_right hdMu1 hSR.le).trans hLo_le
      · have hsHi_np : (sHi : ℝ) ≤ 0 := by nlinarith
        rw [abs_of_nonpos hsHi_np] at hdMu2
        rw [abs_of_nonpos (hHi_ge.trans (div_nonpos_of_nonpos_of_nonneg hsHi_np hSR.le))]
        have h1 := div_le_div_of_nonneg_right hdMu2 hSR.le; rw [neg_div] at h1; linarith
    set epsS : ℕ := dMu - Mk * dTau
    refine ⟨(epsS : ℝ) / (S : ℝ), div_pos (Nat.cast_pos.mpr (by omega)) hSR, ?_, ?_⟩
    · have hcast : (epsS : ℝ) = (dMu : ℝ) - (Mk : ℝ) * (dTau : ℝ) := by
        dsimp [epsS]; rw [Nat.cast_sub hdMu.le, Nat.cast_mul]
      rw [hcast, sub_div, mul_div_assoc]
      linarith [mul_le_mul_of_nonneg_left hτ_dist (Nat.cast_nonneg (α := ℝ) Mk)]
    · have hvR : 121 * (q : ℝ) * (S : ℝ) < 10 * (epsS : ℝ) * (alpha330Lb : ℝ) := by
        exact_mod_cast hv
      rw [div_mul_eq_mul_div, lt_div_iff₀ hSR]; linarith

private lemma ratio_nat_boundsS {S aLo aHi numLo numHi : ℕ} {x y : ℝ}
    (hS : 0 < S) (haLo : 0 < aLo) (haHi : 0 < aHi)
    (hnumLo : (numLo : ℝ) / (S : ℝ) ≤ x) (hnumHi : x ≤ (numHi : ℝ) / (S : ℝ))
    (hyLo : (aLo : ℝ) / (S : ℝ) < y) (hyHi : y < (aHi : ℝ) / (S : ℝ)) :
    (((numLo * S) / aHi : ℕ) : ℝ) / (S : ℝ) ≤ x / y ∧
    x / y ≤ (((numHi * S + aLo - 1) / aLo : ℕ) : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have haLoR : (0 : ℝ) < (aLo : ℝ) := Nat.cast_pos.mpr haLo
  have haHiR : (0 : ℝ) < (aHi : ℝ) := Nat.cast_pos.mpr haHi
  have hy_pos : 0 < y := (div_pos haLoR hSR).trans hyLo
  constructor
  · have h1 := div_le_div_of_nonneg_right (nat_div_le_div_real (numLo * S) aHi) hSR.le
    have h2 : ((numLo : ℝ) / (S : ℝ)) / ((aHi : ℝ) / (S : ℝ)) ≤ x / y :=
      div_le_div₀ ((div_nonneg (Nat.cast_nonneg _) hSR.le).trans hnumLo) hnumLo hy_pos hyHi.le
    refine (h1.trans_eq ?_).trans h2; rw [Nat.cast_mul]; field_simp [hSR.ne', haHiR.ne']
  · have h1 := div_le_div_of_nonneg_right (div_real_le_ceil_div (numHi * S) aLo haLo) hSR.le
    have h2 : x / y ≤ ((numHi : ℝ) / (S : ℝ)) / ((aLo : ℝ) / (S : ℝ)) :=
      div_le_div₀ (div_nonneg (Nat.cast_nonneg _) hSR.le) hnumHi (div_pos haLoR hSR) hyLo.le
    exact h2.trans (Eq.trans_le (by rw [Nat.cast_mul]; field_simp [hSR.ne', haLoR.ne']) h1)

/-! ### 4. Certified `10 ^ 74`-Scaled Constants -/

/-- `10 ^ 74`-scaled lower bound for `log α` (`Real.supergoldenRatio`). -/
@[expose] def logAlphaLo74 : ℕ :=
  38224508584003564132935849918485739375941642242019543002928393836165489055
/-- `10 ^ 74`-scaled upper bound for `log α` (`Real.supergoldenRatio`). -/
@[expose] def logAlphaHi74 : ℕ :=
  38224508584003564132935849918485739375941642242019543002928393836165489056
/-- `10 ^ 74`-scaled lower bound for `log 5`. -/
@[expose] def log5Lo74 : ℕ :=
  160943791243410037460075933322618763952560135426851772191264789147417898770
/-- `10 ^ 74`-scaled upper bound for `log 5`. -/
@[expose] def log5Hi74 : ℕ :=
  160943791243410037460075933322618763952560135426851772191264789147417898771
/-- `10 ^ 74`-scaled lower bound for `log 2`. -/
@[expose] def log2Lo74 : ℕ :=
  69314718055994530941723212145817656807550013436025525412068000949339362196
/-- `10 ^ 74`-scaled upper bound for `log 2`. -/
@[expose] def log2Hi74 : ℕ :=
  69314718055994530941723212145817656807550013436025525412068000949339362197
/-- `10 ^ 74`-scaled lower bound for `log (α ^ 3 + 2) = log (c_α⁻¹)`. -/
@[expose] def logCInvLo74 : ℕ :=
  163858867720759850299699118317006973573796545659681455812341326049259447706
/-- `10 ^ 74`-scaled upper bound for `log (α ^ 3 + 2) = log (c_α⁻¹)`. -/
@[expose] def logCInvHi74 : ℕ :=
  163858867720759850299699118317006973573796545659681455812341326049259447731

private lemma scale74_pos_nat : 0 < scale74 := by rw [scale74_def]; positivity
private lemma scale74_pos : (0 : ℝ) < (scale74 : ℝ) := Nat.cast_pos.mpr scale74_pos_nat
private lemma scale80_to_74 {x : ℝ} {n74 n80 : ℕ}
    (hle : n74 * 10 ^ 6 ≤ n80) (hx : (n80 : ℝ) / (10 ^ 80 : ℝ) < x) :
    (n74 : ℝ) / (scale74 : ℝ) < x := by
  refine lt_of_le_of_lt ?_ hx
  rw [scale74_def, div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_pow, Nat.cast_ofNat,
    show (10 ^ 80 : ℝ) = (10 ^ 6 : ℝ) * (10 ^ 74 : ℝ) by norm_num]
  have hR : (n74 : ℝ) * (10 ^ 6 : ℝ) ≤ (n80 : ℝ) := by exact_mod_cast hle
  nlinarith [show (0 : ℝ) < 10 ^ 74 by positivity]
private lemma scale80_to_74_hi {x : ℝ} {n74 n80 : ℕ}
    (hle : n80 ≤ n74 * 10 ^ 6) (hx : x < (n80 : ℝ) / (10 ^ 80 : ℝ)) :
    x < (n74 : ℝ) / (scale74 : ℝ) := by
  refine lt_of_lt_of_le hx ?_
  rw [scale74_def, div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_pow, Nat.cast_ofNat,
    show (10 ^ 80 : ℝ) = (10 ^ 6 : ℝ) * (10 ^ 74 : ℝ) by norm_num]
  have hR : (n80 : ℝ) ≤ (n74 : ℝ) * (10 ^ 6 : ℝ) := by exact_mod_cast hle
  nlinarith [show (0 : ℝ) < 10 ^ 74 by positivity]
private lemma logAlpha74_bounds :
    (logAlphaLo74 : ℝ) / (scale74 : ℝ) < Real.log Real.supergoldenRatio ∧
    Real.log Real.supergoldenRatio < (logAlphaHi74 : ℝ) / (scale74 : ℝ) := by
  have hlo := logAlpha_lo_lt; rw [logAlpha_lo_def] at hlo; push_cast at hlo
  have hhi := lt_logAlpha_hi; rw [logAlpha_hi_def] at hhi; push_cast at hhi
  exact ⟨scale80_to_74 (by decide +kernel) hlo, scale80_to_74_hi (by decide +kernel) hhi⟩
private lemma log5_74_bounds :
    (log5Lo74 : ℝ) / (scale74 : ℝ) < Real.log 5 ∧ Real.log 5 < (log5Hi74 : ℝ) / (scale74 : ℝ) := by
  have hlo := log5_lo_lt; rw [log5_lo_def] at hlo; push_cast at hlo
  have hhi := lt_log5_hi; rw [log5_hi_def] at hhi; push_cast at hhi
  exact ⟨scale80_to_74 (by decide +kernel) hlo, scale80_to_74_hi (by decide +kernel) hhi⟩
private lemma log2_74_bounds :
    (log2Lo74 : ℝ) / (scale74 : ℝ) < Real.log 2 ∧ Real.log 2 < (log2Hi74 : ℝ) / (scale74 : ℝ) := by
  have hlo := log2_lo_lt; rw [log2_lo_def] at hlo; push_cast at hlo
  have hhi := lt_log2_hi; rw [log2_hi_def] at hhi; push_cast at hhi
  exact ⟨scale80_to_74 (by decide +kernel) hlo, scale80_to_74_hi (by decide +kernel) hhi⟩

private def a3p2Lo74 : ℕ :=
  514789903570478735402621496493098736491676615037028427944691171788915967537
private def a3p2Hi74 : ℕ :=
  514789903570478735402621496493098736491676615037028427944691171788915967538

private lemma logCInv74_bounds :
    (logCInvLo74 : ℝ) / (scale74 : ℝ) ≤ Real.log (cAlphaReal⁻¹) ∧
    Real.log (cAlphaReal⁻¹) ≤ (logCInvHi74 : ℝ) / (scale74 : ℝ) := by
  rw [show cAlphaReal⁻¹ = Real.supergoldenRatio ^ 3 + 2 by rw [cAlphaReal_def, one_div, inv_inv]]
  set bLo : ℕ := 146557123187676802665673122521993910802557756847228570164318311124926299668501784
  set bHi : ℕ := 146557123187676802665673122521993910802557756847228570164318311124926299668501785
  have hα_lo := alpha_lo_lt; rw [alpha_lo_def] at hα_lo; push_cast at hα_lo
  have hα_hi := lt_alpha_hi; rw [alpha_hi_def] at hα_hi; push_cast at hα_hi
  have h3_lo : ((bLo : ℝ) / 10 ^ 80) ^ 3 + 2 ≤ Real.supergoldenRatio ^ 3 + 2 := by
    have : (bLo : ℝ) / 10 ^ 80 ≤ Real.supergoldenRatio := hα_lo.le; gcongr
  have h3_hi : Real.supergoldenRatio ^ 3 + 2 ≤ ((bHi : ℝ) / 10 ^ 80) ^ 3 + 2 := by
    have : Real.supergoldenRatio ≤ (bHi : ℝ) / 10 ^ 80 := hα_hi.le
    have : 0 ≤ Real.supergoldenRatio := Real.supergoldenRatio_pos.le; gcongr
  have hcube_rw : ∀ (b : ℕ), ((b : ℝ) / 10 ^ 80) ^ 3 + 2 =
      ((b : ℝ) ^ 3 + 2 * (10 ^ 80 : ℝ) ^ 3) / (10 ^ 80 : ℝ) ^ 3 := fun b ↦ by
    rw [div_pow]; field_simp [(by positivity : (0 : ℝ) < (10 ^ 80 : ℝ) ^ 3).ne']
  have haLo_le : (a3p2Lo74 : ℝ) / (scale74 : ℝ) ≤ Real.supergoldenRatio ^ 3 + 2 := by
    refine le_trans ?_ h3_lo
    rw [hcube_rw, div_le_div_iff₀ scale74_pos (by positivity)]
    exact_mod_cast (by decide +kernel :
      a3p2Lo74 * (10 ^ 80) ^ 3 ≤ (bLo ^ 3 + 2 * (10 ^ 80) ^ 3) * scale74)
  have haHi_ge : Real.supergoldenRatio ^ 3 + 2 ≤ (a3p2Hi74 : ℝ) / (scale74 : ℝ) := by
    refine le_trans h3_hi ?_
    rw [hcube_rw, div_le_div_iff₀ (by positivity) scale74_pos]
    exact_mod_cast (by decide +kernel :
      (bHi ^ 3 + 2 * (10 ^ 80) ^ 3) * scale74 ≤ a3p2Hi74 * (10 ^ 80) ^ 3)
  have h5 := log5_74_bounds
  have hres : logNearRefS scale74 a3p2Lo74 a3p2Hi74 5 1 (log5Lo74 : ℤ) (log5Hi74 : ℤ) 22 =
      some ((logCInvLo74 : ℤ), (logCInvHi74 : ℤ)) := by decide +kernel
  simpa only [Int.cast_natCast] using
    logNearRefS_sound scale74_pos_nat (by decide +kernel) (by omega) (by omega) haLo_le haHi_ge
      (by simpa using h5.1.le) (by simpa using h5.2.le) hres

private lemma alpha330Lb_lt_pow : (alpha330Lb : ℝ) < Real.supergoldenRatio ^ (330 : ℕ) := by
  have hα : (1465571 / 10 ^ 6 : ℝ) < Real.supergoldenRatio := by
    have h := alpha_lo_lt; rw [alpha_lo_def] at h; push_cast at h; linarith
  have hpow : ((1465571 / 10 ^ 6 : ℝ) ^ 110) ^ 3 < Real.supergoldenRatio ^ (330 : ℕ) := by
    rw [← pow_mul]; exact pow_lt_pow_left₀ hα (by positivity) (by omega)
  have hR : (alpha330Lb : ℝ) * (((10 ^ 6 : ℝ) ^ 110) ^ 3) < ((1465571 : ℝ) ^ 110) ^ 3 := by
    exact_mod_cast (by decide +kernel : alpha330Lb * ((10 ^ 6) ^ 110) ^ 3 < (1465571 ^ 110) ^ 3)
  exact (by rw [div_pow, div_pow, lt_div_iff₀ (by positivity)]; exact hR :
    (alpha330Lb : ℝ) < ((1465571 / 10 ^ 6 : ℝ) ^ 110) ^ 3).trans hpow

private lemma m_le_329_of_dujella_petho {k n m q : ℕ} {M ε : ℝ} (hk2 : 2 ≤ k) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) (hq : 0 < q) (hnM : (n : ℝ) ≤ M) (hε : 0 < ε)
    (hε_le : ε ≤ Real.distInt ((Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k (Int.kPellRoot k)) /
        Real.log Real.supergoldenRatio - 3) * (q : ℝ)) -
      M * Real.distInt ((Real.log (Int.kPellRoot k) / Real.log Real.supergoldenRatio) * (q : ℝ)))
    (hsmall : 12.1 * (q : ℝ) < ε * (alpha330Lb : ℝ)) : m ≤ 329 := by
  by_contra! hm330
  set α : ℝ := Real.supergoldenRatio
  set τk : ℝ := Real.log (Int.kPellRoot k) / Real.log α
  set μk : ℝ := Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k (Int.kPellRoot k)) / Real.log α - 3
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlow := dujella_petho_lower_bound hq τk μk M (r := (n : ℤ)) (by omega)
    (by simpa using hnM) (m : ℤ)
  have hlf : |((n : ℤ) : ℝ) * τk - ((m : ℤ) : ℝ) + μk| < 12.1 * α ^ (-(m : ℝ)) := by
    simpa only [Int.cast_natCast, τk, μk] using (small_k_linear_form_lt hk2 hn hsol).2
  have hα330 : (alpha330Lb : ℝ) < α ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact alpha330Lb_lt_pow.trans_le (pow_le_pow_right₀ Real.one_lt_supergoldenRatio.le (by omega))
  have hrhs : (q : ℝ) * (12.1 * α ^ (-(m : ℝ))) < ε := by
    rw [Real.rpow_neg Real.supergoldenRatio_pos.le,
      show (q : ℝ) * (12.1 * (α ^ (m : ℝ))⁻¹) = (12.1 * (q : ℝ)) / α ^ (m : ℝ) by ring,
      div_lt_iff₀ (Real.rpow_pos_of_pos Real.supergoldenRatio_pos _)]
    nlinarith
  linarith [mul_lt_mul_of_pos_left hlf hqR]

/-! ### 5. Exponential Root Proximity and Asymptotic Tail (`165 ≤ k ≤ 360`) -/

private lemma two_mul_sub_one_lt_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 * (k - 1) < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 2 ≤ 2 ^ k := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by omega) hk
    rw [pow_succ]; omega

/-- Sharp exponential lower bound `φ ^ 2 - φ ^ (-(2 * (k - 1))) < Int.kPellRoot k` for all
`k ≥ 10`. -/
theorem phi_sq_sub_pow_lt_kPellRoot {k : ℕ} (hk : 10 ≤ k) :
    Real.goldenRatio ^ 2 - Real.goldenRatio ^ (-(2 * (k - 1) : ℤ)) < Int.kPellRoot k := by
  set φ : ℝ := Real.goldenRatio
  set δ : ℝ := φ ^ (-(2 * (k - 1) : ℤ))
  set x : ℝ := φ ^ 2 - δ
  have hk2 : 2 ≤ k := by omega
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ2_gt2 : (2 : ℝ) < φ ^ 2 := by
    have hs : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hφ32 : (3 : ℝ) / 2 < φ := by dsimp [φ]; rw [Real.goldenRatio]; linarith
    nlinarith
  have hφ2_pos : 0 < φ ^ 2 := by linarith
  have hδ_eq : δ = ((φ ^ 2) ^ (k - 1))⁻¹ := by
    dsimp [δ]
    rw [show (2 * (k - 1) : ℤ) = ((2 * (k - 1) : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, pow_mul]
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_lt_fifth : δ < 1 / 5 := by
    have hpow_gt : (2 : ℝ) ^ (k - 1) < (φ ^ 2) ^ (k - 1) :=
      pow_lt_pow_left₀ hφ2_gt2 (by norm_num) (by omega)
    have h512 : (512 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      have : (2 : ℝ) ^ 9 ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    rw [hδ_eq, inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
  have hsqrt5 : (11 : ℝ) / 5 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hquad : x ^ 2 - 3 * x + 1 = -δ * (Real.sqrt 5 - δ) := by
    have h2φ2 : 2 * φ ^ 2 - 3 = Real.sqrt 5 := by
      have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
      have hdef : φ = (1 + Real.sqrt 5) / 2 := rfl; linarith
    dsimp [x]; linear_combination Real.goldenRatio_quad_eq_zero - δ * h2φ2
  have hratio_gt : (1 : ℝ) / 2 < (1 - δ / φ ^ 2) ^ (k - 1) := by
    have hbern := one_add_mul_le_pow (a := -(δ / φ ^ 2))
      (by have := (div_le_one hφ2_pos).mpr (by linarith : δ ≤ φ ^ 2); linarith) (k - 1)
    have hsmall : ((k - 1 : ℕ) : ℝ) * (δ / φ ^ 2) < 1 / 2 := by
      have hprod : δ / φ ^ 2 = ((φ ^ 2) ^ k)⁻¹ := by
        rw [hδ_eq, div_eq_mul_inv, ← mul_inv, ← pow_succ, show k - 1 + 1 = k by omega]
      rw [hprod, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      have h2k : (2 : ℝ) ^ k < (φ ^ 2) ^ k := pow_lt_pow_left₀ hφ2_gt2 (by norm_num) (by omega)
      have hnatR : 2 * ((k - 1 : ℕ) : ℝ) < (2 : ℝ) ^ k := by
        exact_mod_cast two_mul_sub_one_lt_two_pow (by omega)
      linarith
    have hge : 1 - ((k - 1 : ℕ) : ℝ) * (δ / φ ^ 2) ≤ (1 - δ / φ ^ 2) ^ (k - 1) := by
      simpa [sub_eq_add_neg, mul_neg] using hbern
    linarith
  have hx_pow : x ^ (k - 1) = (φ ^ 2) ^ (k - 1) * (1 - δ / φ ^ 2) ^ (k - 1) := by
    rw [← mul_pow]; congr 1; dsimp [x]; field_simp [hφ2_pos.ne']
  have hprod_neg : x ^ (k - 1) * (x ^ 2 - 3 * x + 1) + 1 < 0 := by
    have hcancel : (φ ^ 2) ^ (k - 1) * δ = 1 := by
      rw [hδ_eq, mul_inv_cancel₀ (pow_ne_zero _ hφ2_pos.ne')]
    have hid : x ^ (k - 1) * (x ^ 2 - 3 * x + 1) + 1 =
        1 - (1 - δ / φ ^ 2) ^ (k - 1) * (Real.sqrt 5 - δ) := by
      rw [hx_pow, hquad]
      linear_combination -((1 - δ / φ ^ 2) ^ (k - 1) * (Real.sqrt 5 - δ)) * hcancel
    rw [hid]
    have hmul := mul_lt_mul'' hratio_gt (by linarith : 2 < Real.sqrt 5 - δ)
      (by norm_num) (by norm_num)
    linarith
  have haeval_x : Polynomial.aeval x (Int.kPellCharPoly k) < 0 := by
    nlinarith [Int.sub_one_mul_aeval_kPellCharPoly_factored hk2 x]
  have haeval_φ2 : 0 < Polynomial.aeval (φ ^ 2) (Int.kPellCharPoly k) := by
    have h := Int.sub_one_mul_aeval_kPellCharPoly_factored hk2 (φ ^ 2)
    rw [Real.goldenRatio_quad_eq_zero, mul_zero, zero_add] at h; nlinarith
  have hcont : ContinuousOn (fun t : ℝ ↦ Polynomial.aeval t (Int.kPellCharPoly k))
      (Set.Icc x (φ ^ 2)) :=
    Continuous.continuousOn (by simp_rw [Int.aeval_kPellCharPoly_eq (by omega : 1 ≤ k)]; fun_prop)
  obtain ⟨r, hrIcc, hr0⟩ :=
    intermediate_value_Icc (by dsimp [x]; linarith) hcont ⟨haeval_x.le, haeval_φ2.le⟩
  rw [Int.kPellRoot_unique hk2 (by dsimp [x] at hrIcc; linarith [hrIcc.1]) hr0] at hrIcc
  refine lt_of_le_of_ne hrIcc.1 fun heq ↦ ?_
  rw [heq, Int.aeval_kPellRoot hk2] at haeval_x; exact lt_irrefl 0 haeval_x

private lemma phi_add_two_eq_goldenRatio_mul_sqrt_five :
    Real.goldenRatio + 2 = Real.goldenRatio * Real.sqrt 5 := by
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  rw [Real.goldenRatio]; ring_nf; linarith

private lemma kPell_tail_perturbation {k : ℕ} (hk165 : 165 ≤ k) (hk360 : k ≤ 360) :
    let δ := Real.goldenRatio ^ (-(2 * (k - 1) : ℤ))
    δ < 1 / (3 * 10 ^ 68 : ℝ) ∧
    |Real.log (Int.kPellRoot k) / Real.log Real.supergoldenRatio -
      2 * Real.log Real.goldenRatio / Real.log Real.supergoldenRatio| ≤ 2 * δ ∧
    |(Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k (Int.kPellRoot k)) /
        Real.log Real.supergoldenRatio - 3) -
      ((Real.log cAlphaReal⁻¹ - Real.log (Real.goldenRatio + 2)) /
        Real.log Real.supergoldenRatio - 3)| ≤ 4 * (k : ℝ) * δ := by
  have hk2 : 2 ≤ k := by omega
  set γ : ℝ := Int.kPellRoot k; set φ : ℝ := Real.goldenRatio; set α : ℝ := Real.supergoldenRatio
  set δ : ℝ := φ ^ (-(2 * (k - 1) : ℤ))
  have hγ_pos : 0 < γ := Int.kPellRoot_pos hk2
  have hγ_gt2 : 2 < γ := Int.two_lt_kPellRoot hk2
  have hγ_ltφ2 : γ < φ ^ 2 := Int.kPellRoot_lt_goldenRatio_sq hk2
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hlogα_pos : 0 < Real.log α := Real.log_pos Real.one_lt_supergoldenRatio
  have hlogα_gt : (0.38 : ℝ) < Real.log α := by
    have h := logAlpha74_bounds.1; rw [logAlphaLo74, scale74_def] at h; norm_num at h; linarith
  have hc_pos : 0 < cAlphaReal := by linarith [one_sixth_lt_cAlphaReal]
  have hg_pos : 0 < Int.kPellBinetCoeff k γ := Int.kPellBinetCoeff_kPellRoot_pos hk2
  have hδ_pos : 0 < δ := zpow_pos hφ_pos _
  have hδ_inv : δ = (φ ^ (2 * (k - 1)))⁻¹ := by
    dsimp [δ]
    rw [show (2 * (k - 1) : ℤ) = ((2 * (k - 1) : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hprox : φ ^ 2 - δ < γ := phi_sq_sub_pow_lt_kPellRoot (by omega)
  have hδ_bound : δ < 1 / (3 * 10 ^ 68 : ℝ) := by
    have h1618 : (1618 / 1000 : ℝ) < φ := by
      have h := phi_lo_lt; rw [phi_lo_def] at h; push_cast at h; linarith
    have h328 : (3 * 10 ^ 68 : ℝ) < φ ^ (328 : ℕ) := by
      have hpow : ((1618 / 1000 : ℝ) ^ 164) ^ 2 < φ ^ (328 : ℕ) := by
        rw [← pow_mul]; exact pow_lt_pow_left₀ h1618 (by positivity) (by omega)
      have hR : (3 * 10 ^ 68 : ℝ) * (((1000 : ℝ) ^ 164) ^ 2) < ((1618 : ℝ) ^ 164) ^ 2 := by
        exact_mod_cast (by decide +kernel : 3 * 10 ^ 68 * ((1000 ^ 164) ^ 2) < (1618 ^ 164) ^ 2)
      exact (by rw [div_pow, div_pow, lt_div_iff₀ (by positivity)]; exact hR :
        (3 * 10 ^ 68 : ℝ) < ((1618 / 1000 : ℝ) ^ 164) ^ 2).trans hpow
    rw [hδ_inv, one_div]
    exact inv_strictAnti₀ (by positivity)
      (h328.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)))
  refine ⟨hδ_bound, ?_, ?_⟩
  · have hτ_lt : Real.log γ / Real.log α < 2 * Real.log φ / Real.log α := by
      rw [div_lt_div_iff_of_pos_right hlogα_pos]
      have hlt := Real.log_lt_log hγ_pos hγ_ltφ2; rwa [Real.log_pow, Nat.cast_ofNat] at hlt
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hτ_lt), ← sub_div,
      show 2 * Real.log φ - Real.log γ = Real.log (φ ^ 2 / γ) by
        rw [Real.log_div (pow_ne_zero 2 hφ_pos.ne') hγ_pos.ne', Real.log_pow, Nat.cast_ofNat],
      div_le_iff₀ hlogα_pos]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (pow_pos hφ_pos 2) hγ_pos)
    have h2 : φ ^ 2 / γ - 1 = (φ ^ 2 - γ) / γ := by field_simp [hγ_pos.ne']
    have h3 : (φ ^ 2 - γ) / γ < δ / 2 := by rw [div_lt_div_iff₀ hγ_pos (by norm_num)]; nlinarith
    nlinarith
  · have hγpow_gt : 1 / (2 * δ) < γ ^ (k - 1) := by
      have hφ2_gt2 : (2 : ℝ) < φ ^ 2 := by
        have h := phi_lo_lt; rw [phi_lo_def] at h; push_cast at h; nlinarith
      have hφ2_pos : 0 < φ ^ 2 := by linarith
      have hδ_eq : δ = ((φ ^ 2) ^ (k - 1))⁻¹ := by rw [hδ_inv, pow_mul]
      have hbern := one_add_mul_le_pow (a := -(δ / φ ^ 2))
        (by have := (div_le_one hφ2_pos).mpr (by linarith : δ ≤ φ ^ 2); linarith) (k - 1)
      have hsmall : ((k - 1 : ℕ) : ℝ) * (δ / φ ^ 2) < 1 / 2 := by
        have hk1R : ((k - 1 : ℕ) : ℝ) ≤ 360 := by exact_mod_cast (by omega : k - 1 ≤ 360)
        have : δ / φ ^ 2 < 1 / (6 * 10 ^ 68 : ℝ) := by rw [div_lt_iff₀ hφ2_pos]; linarith
        nlinarith
      have hge : 1 / 2 < (1 - δ / φ ^ 2) ^ (k - 1) := by
        have : 1 - ((k - 1 : ℕ) : ℝ) * (δ / φ ^ 2) ≤ (1 - δ / φ ^ 2) ^ (k - 1) := by
          simpa [sub_eq_add_neg, mul_neg] using hbern
        linarith
      have hx_eq : (φ ^ 2 - δ) ^ (k - 1) = (φ ^ 2) ^ (k - 1) * (1 - δ / φ ^ 2) ^ (k - 1) := by
        rw [← mul_pow]; congr 1; field_simp [hφ2_pos.ne']
      have hinv : 1 / (2 * δ) = (φ ^ 2) ^ (k - 1) * (1 / 2) := by
        rw [hδ_eq]; field_simp [(pow_pos hφ2_pos (k - 1)).ne']
      exact (by rw [hinv, hx_eq]; exact mul_lt_mul_of_pos_left hge (pow_pos hφ2_pos (k - 1)) :
        1 / (2 * δ) < (φ ^ 2 - δ) ^ (k - 1)).trans (pow_lt_pow_left₀ hprox (by linarith) (by omega))
    have hden_id : ((k : ℝ) + 1) * γ ^ 2 - 3 * (k : ℝ) * γ + ((k : ℝ) - 1) =
        (γ - 1) * (γ + 1 - (k : ℝ) / (γ ^ (k - 1) * (γ - 1))) := by
      field_simp [show γ - 1 ≠ 0 by linarith, pow_ne_zero (k - 1) hγ_pos.ne']
      linear_combination (k : ℝ) * Int.kPellRoot_pow_sub_one_mul_quad hk2
    have hginv : (Int.kPellBinetCoeff k γ)⁻¹ = γ + 1 - (k : ℝ) / (γ ^ (k - 1) * (γ - 1)) := by
      rw [Int.kPellBinetCoeff_def, hden_id, inv_div]
      exact mul_div_cancel_left₀ _ (by linarith : γ - 1 ≠ 0)
    have hφ2_add : φ ^ 2 + 1 = φ + 2 := by linarith [Real.goldenRatio_sq]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hdiff_inv_pos : 0 < (φ + 2) - (Int.kPellBinetCoeff k γ)⁻¹ := by
      rw [hginv, ← hφ2_add]
      have : 0 < (k : ℝ) / (γ ^ (k - 1) * (γ - 1)) :=
        div_pos hkpos (mul_pos (pow_pos hγ_pos (k - 1)) (by linarith))
      linarith
    have hdiff_inv_le : (φ + 2) - (Int.kPellBinetCoeff k γ)⁻¹ < 3 * (k : ℝ) * δ := by
      rw [hginv, ← hφ2_add]
      have hterm : (k : ℝ) / (γ ^ (k - 1) * (γ - 1)) < 2 * (k : ℝ) * δ := by
        have hpos_d : 0 < 1 / (2 * δ) := by positivity
        have hden : 1 / (2 * δ) < γ ^ (k - 1) * (γ - 1) := by nlinarith
        rw [div_lt_iff₀ (mul_pos (pow_pos hγ_pos (k - 1)) (by linarith))]
        have hmul := mul_lt_mul_of_pos_left hden (by positivity : 0 < 2 * (k : ℝ) * δ)
        have hlhs : 2 * (k : ℝ) * δ * (1 / (2 * δ)) = (k : ℝ) := by field_simp [hδ_pos.ne']
        linarith
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    have hprod_gt1 : 1 < (φ + 2) * Int.kPellBinetCoeff k γ := by
      simpa [inv_mul_cancel₀ hg_pos.ne'] using
        mul_lt_mul_of_pos_right (by linarith : (Int.kPellBinetCoeff k γ)⁻¹ < φ + 2) hg_pos
    have hlog_eq : (Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k γ) / Real.log α - 3) -
        ((Real.log cAlphaReal⁻¹ - Real.log (φ + 2)) / Real.log α - 3) =
        Real.log ((φ + 2) * Int.kPellBinetCoeff k γ) / Real.log α := by
      rw [Real.log_mul (inv_pos.mpr hc_pos).ne' hg_pos.ne',
        Real.log_mul (by linarith : φ + 2 ≠ 0) hg_pos.ne']; ring
    have hlog_le : Real.log ((φ + 2) * Int.kPellBinetCoeff k γ) ≤ 1.5 * (k : ℝ) * δ := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < (φ + 2) * Int.kPellBinetCoeff k γ)
      have h2 : (φ + 2) * Int.kPellBinetCoeff k γ - 1 =
          ((φ + 2) - (Int.kPellBinetCoeff k γ)⁻¹) * Int.kPellBinetCoeff k γ := by
        rw [sub_mul, inv_mul_cancel₀ hg_pos.ne']
      nlinarith [kPellBinetCoeff_kPellRoot_lt hk2]
    rw [hlog_eq, abs_of_pos (div_pos (Real.log_pos hprod_gt1) hlogα_pos), div_le_iff₀ hlogα_pos]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith

private def q70Tail : ℕ := 621613298085804656413911353633305
private def M360Tail : ℕ := 69 * 10 ^ 30
private def lpLo74 : ℕ :=
  48121182505960344749775891342436842313518433438566051966101816884016386760
private def lpHi74 : ℕ :=
  48121182505960344749775891342436842313518433438566051966101816884016386761
private def tailTauLo74 : ℕ := (2 * lpLo74 * scale74) / logAlphaHi74 - 10 ^ 6
private def tailTauHi74 : ℕ := (2 * lpHi74 * scale74 + logAlphaLo74 - 1) / logAlphaLo74 + 10 ^ 6
private def tailNumLo74 : ℕ := logCInvLo74 - lpHi74 - (log5Hi74 + 1) / 2
private def tailNumHi74 : ℕ := logCInvHi74 - lpLo74 - log5Lo74 / 2
private def tailMuLo74 : ℤ :=
  (((tailNumLo74 * scale74) / logAlphaHi74 : ℕ) : ℤ) - 3 * (scale74 : ℤ) - 10 ^ 9
private def tailMuHi74 : ℤ :=
  (((tailNumHi74 * scale74 + logAlphaLo74 - 1) / logAlphaLo74 : ℕ) : ℤ) - 3 * (scale74 : ℤ) + 10 ^ 9

/-- Asymptotic tail reduction for `165 ≤ k ≤ 360`: using the single convergent denominator `q_70`
of `τ_∞ = 2 log φ / log α` and exponential proximity of `γ(k)` and `g_k(γ(k))` to their limits
`φ ^ 2` and `1 / (φ + 2)`, every solution of `Int.kPellStdSeq k n = (narayana m : ℤ)` with
`165 ≤ k ≤ 360` and `k + 2 ≤ n` satisfies `m ≤ 329`. -/
theorem small_k_tail_m_le_329 {k n m : ℕ} (hk165 : 165 ≤ k) (hk360 : k ≤ 360) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) : m ≤ 329 := by
  have hk2 : 2 ≤ k := by omega
  have hS := scale74_pos
  obtain ⟨hδ_bound, hτ_diff, hμ_diff⟩ := kPell_tail_perturbation hk165 hk360
  have hα := logAlpha74_bounds; have h5 := log5_74_bounds; have hc := logCInv74_bounds
  have hφ_lo : (lpLo74 : ℝ) / (scale74 : ℝ) < Real.log Real.goldenRatio := by
    have h := logPhi_lo_lt; rw [logPhi_lo_def] at h; push_cast at h
    exact scale80_to_74 (by decide +kernel) h
  have hφ_hi : Real.log Real.goldenRatio < (lpHi74 : ℝ) / (scale74 : ℝ) := by
    have h := lt_logPhi_hi; rw [logPhi_hi_def] at h; push_cast at h
    exact scale80_to_74_hi (by decide +kernel) h
  have hτInf := ratio_nat_boundsS (numLo := 2 * lpLo74) (numHi := 2 * lpHi74)
    (x := 2 * Real.log Real.goldenRatio) scale74_pos_nat
    (by decide +kernel) (by decide +kernel)
    (by push_cast; rw [mul_div_assoc]; linarith) (by push_cast; rw [mul_div_assoc]; linarith)
    hα.1 hα.2
  have hlogφ2 : Real.log (Real.goldenRatio + 2) = Real.log Real.goldenRatio + Real.log 5 / 2 := by
    rw [phi_add_two_eq_goldenRatio_mul_sqrt_five,
      Real.log_mul Real.goldenRatio_pos.ne' (Real.sqrt_pos.mpr (by norm_num)).ne',
      Real.log_sqrt (by norm_num)]
  have hnum_lo : (tailNumLo74 : ℝ) / (scale74 : ℝ) ≤
      Real.log cAlphaReal⁻¹ - Real.log (Real.goldenRatio + 2) := by
    have hcast : (tailNumLo74 : ℝ) =
        (logCInvLo74 : ℝ) - (lpHi74 : ℝ) - (((log5Hi74 + 1) / 2 : ℕ) : ℝ) := by
      unfold tailNumLo74; rw [Nat.cast_sub (by decide +kernel), Nat.cast_sub (by decide +kernel)]
    have h5d : (log5Hi74 : ℝ) / (scale74 : ℝ) / 2 ≤
        (((log5Hi74 + 1) / 2 : ℕ) : ℝ) / (scale74 : ℝ) := by
      have h := div_real_le_ceil_div log5Hi74 2 (by omega)
      rw [div_right_comm]; exact div_le_div_of_nonneg_right (by simpa using h) hS.le
    rw [hcast, sub_div, sub_div, hlogφ2]; linarith [hc.1, hφ_hi, h5.2]
  have hnum_hi : Real.log cAlphaReal⁻¹ - Real.log (Real.goldenRatio + 2) ≤
      (tailNumHi74 : ℝ) / (scale74 : ℝ) := by
    have hcast : (tailNumHi74 : ℝ) =
        (logCInvHi74 : ℝ) - (lpLo74 : ℝ) - ((log5Lo74 / 2 : ℕ) : ℝ) := by
      unfold tailNumHi74; rw [Nat.cast_sub (by decide +kernel), Nat.cast_sub (by decide +kernel)]
    have h5d : ((log5Lo74 / 2 : ℕ) : ℝ) / (scale74 : ℝ) ≤ (log5Lo74 : ℝ) / (scale74 : ℝ) / 2 := by
      have h := nat_div_le_div_real log5Lo74 2
      rw [div_right_comm]; simpa using div_le_div_of_nonneg_right h hS.le
    rw [hcast, sub_div, sub_div, hlogφ2]; linarith [hc.2, hφ_lo, h5.1]
  have hμInf := ratio_nat_boundsS (x := Real.log cAlphaReal⁻¹ - Real.log (Real.goldenRatio + 2))
    scale74_pos_nat (by decide +kernel) (by decide +kernel) hnum_lo hnum_hi hα.1 hα.2
  have hδ6 : 2 * Real.goldenRatio ^ (-(2 * (k - 1) : ℤ)) ≤ (10 ^ 6 : ℝ) / (scale74 : ℝ) := by
    have h1 : (10 ^ 6 : ℝ) / (scale74 : ℝ) = 1 / 10 ^ 68 := by rw [scale74_def]; norm_num
    linarith
  have hδ9 : 4 * (k : ℝ) * Real.goldenRatio ^ (-(2 * (k - 1) : ℤ)) ≤
      (10 ^ 9 : ℝ) / (scale74 : ℝ) := by
    have hkR : (k : ℝ) ≤ 360 := by exact_mod_cast hk360
    have h360 : 4 * (k : ℝ) * Real.goldenRatio ^ (-(2 * (k - 1) : ℤ)) ≤
        4 * 360 * (1 / (3 * 10 ^ 68 : ℝ)) := by
      have : 0 ≤ Real.goldenRatio ^ (-(2 * (k - 1) : ℤ)) := (zpow_pos Real.goldenRatio_pos _).le
      nlinarith
    have h1 : (10 ^ 9 : ℝ) / (scale74 : ℝ) = 1000 / 10 ^ 68 := by rw [scale74_def]; norm_num
    linarith
  have hτk : (tailTauLo74 : ℝ) / (scale74 : ℝ) ≤
        Real.log (Int.kPellRoot k) / Real.log Real.supergoldenRatio ∧
      Real.log (Int.kPellRoot k) / Real.log Real.supergoldenRatio ≤
        (tailTauHi74 : ℝ) / (scale74 : ℝ) := by
    have hloC : (tailTauLo74 : ℝ) = (((2 * lpLo74 * scale74) / logAlphaHi74 : ℕ) : ℝ) - 10 ^ 6 := by
      unfold tailTauLo74; rw [Nat.cast_sub (by decide +kernel)]; norm_num
    have hhiC : (tailTauHi74 : ℝ) =
        (((2 * lpHi74 * scale74 + logAlphaLo74 - 1) / logAlphaLo74 : ℕ) : ℝ) + 10 ^ 6 := by
      unfold tailTauHi74; rw [Nat.cast_add]; norm_num
    rw [hloC, hhiC, sub_div, add_div]
    have hτa := abs_le.mp hτ_diff
    exact ⟨by linarith [hτInf.1], by linarith [hτInf.2]⟩
  have hμk : (tailMuLo74 : ℝ) / (scale74 : ℝ) ≤
        Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k (Int.kPellRoot k)) /
          Real.log Real.supergoldenRatio - 3 ∧
      Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k (Int.kPellRoot k)) /
          Real.log Real.supergoldenRatio - 3 ≤
        (tailMuHi74 : ℝ) / (scale74 : ℝ) := by
    have hloC : (tailMuLo74 : ℝ) / (scale74 : ℝ) =
        (((tailNumLo74 * scale74) / logAlphaHi74 : ℕ) : ℝ) / (scale74 : ℝ) - 3 -
          (10 ^ 9 : ℝ) / (scale74 : ℝ) := by
      unfold tailMuLo74
      rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, sub_div, sub_div,
        mul_div_cancel_right₀ _ hS.ne']
    have hhiC : (tailMuHi74 : ℝ) / (scale74 : ℝ) =
        (((tailNumHi74 * scale74 + logAlphaLo74 - 1) / logAlphaLo74 : ℕ) : ℝ) / (scale74 : ℝ) - 3 +
          (10 ^ 9 : ℝ) / (scale74 : ℝ) := by
      unfold tailMuHi74
      rw [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, add_div, sub_div,
        mul_div_cancel_right₀ _ hS.ne']
    rw [hloC, hhiC]
    have hμa := abs_le.mp hμ_diff
    exact ⟨by linarith [hμInf.1], by linarith [hμInf.2]⟩
  have hv : checkDPBoundsS scale74 M360Tail q70Tail tailTauLo74 tailTauHi74
      tailMuLo74 tailMuHi74 = true := by decide +kernel
  have hn_le_M : (n : ℝ) ≤ (M360Tail : ℝ) :=
    (small_k_n_le hk2 hk360 hn hsol).trans (by
      exact_mod_cast (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk360 5)).trans
        (by decide +kernel : 114048 * 10 ^ 14 * 360 ^ 5 ≤ M360Tail))
  obtain ⟨ε, hε, hε_le, hsmall⟩ := checkDPBoundsS_sound scale74_pos_nat (by decide) hτk hμk hv
  exact m_le_329_of_dujella_petho hk2 hn hsol (by decide) hn_le_M hε hε_le hsmall

/-! ### 6. Computable Fixed-Scale Verifier for `2 ≤ k ≤ 164` and Soundness -/

/-- Parametric core of the small-$k$ certificate verifier (abstracting scale `S` and constants). -/
@[expose] def verifySmallKCore (S d aLo aHi l5Lo l5Hi l2Lo l2Hi cLo cHi k gLo q : ℕ) : Bool :=
  if decide (0 < q) && verifyRootS S d k gLo then
    let gHi := gLo + d
    let t1Lo := (k + 1) * mulLoS S gLo gLo + (k - 1) * S
    let t1Hi := (k + 1) * mulHiS S gHi gHi + (k - 1) * S
    if decide (3 * k * gLo < t1Lo ∧ 3 * k * gHi < t1Hi) then
      let denLo := t1Lo - 3 * k * gLo
      let denHi := t1Hi - 3 * k * gHi
      let bLo := ((gLo - S) * S) / denHi
      let bHi := ((gHi - S) * S + denLo - 1) / denLo
      if decide (0 < bLo ∧ bLo ≤ bHi) then
        match logNearRefS S gLo gHi 5 2 ((l5Lo : ℤ) - (l2Hi : ℤ)) ((l5Hi : ℤ) - (l2Lo : ℤ)) 23,
              logNearRefS S bLo bHi 5 16
                ((l5Lo : ℤ) - 4 * (l2Hi : ℤ)) ((l5Hi : ℤ) - 4 * (l2Lo : ℤ)) 31 with
        | some (lgLo, lgHi), some (lbLo, lbHi) =>
          if decide (0 < lgLo ∧ lgLo ≤ lgHi ∧ lbLo ≤ lbHi) then
            let numMuLo : ℤ := lbLo + (cLo : ℤ)
            let numMuHi : ℤ := lbHi + (cHi : ℤ)
            if decide (0 < numMuLo ∧ numMuLo ≤ numMuHi) then
              checkDPBoundsS S (114048 * 10 ^ 14 * k ^ 5) q
                ((lgLo.toNat * S) / aHi) ((lgHi.toNat * S + aLo - 1) / aLo)
                (((numMuLo.toNat * S) / aHi : ℕ) - 3 * (S : ℤ))
                ((((numMuHi.toNat * S + aLo - 1) / aLo) : ℕ) - 3 * (S : ℤ))
            else false
          else false
        | _, _ => false
      else false
    else false
  else false

/-- Computable fixed-scale (`10 ^ 74`) Dujella–Pethő verifier for a single `(k, gLo, q)`
certificate, certifying `m ≤ 329` for `2 ≤ k ≤ 360`. -/
@[expose] def verifySmallKEntry (k gLo q : ℕ) : Bool :=
  verifySmallKCore scale74 delta74 logAlphaLo74 logAlphaHi74 log5Lo74 log5Hi74
    log2Lo74 log2Hi74 logCInvLo74 logCInvHi74 k gLo q

/-- Definitional formula for `verifySmallKEntry`. -/
theorem verifySmallKEntry_def (k gLo q : ℕ) :
    verifySmallKEntry k gLo q =
      verifySmallKCore scale74 delta74 logAlphaLo74 logAlphaHi74 log5Lo74 log5Hi74
        log2Lo74 log2Hi74 logCInvLo74 logCInvHi74 k gLo q := rfl

private lemma binet_bounds_of_scale {S d k gLo : ℕ} (hS : 0 < S) (hk2 : 2 ≤ k)
    (hgLo2 : (2 : ℝ) ≤ (gLo : ℝ) / (S : ℝ))
    (hγ_lo : (gLo : ℝ) / (S : ℝ) ≤ Int.kPellRoot k)
    (hγ_hi : Int.kPellRoot k < ((gLo + d : ℕ) : ℝ) / (S : ℝ))
    (hden1 : 3 * k * gLo < (k + 1) * mulLoS S gLo gLo + (k - 1) * S)
    (hden2 : 3 * k * (gLo + d) < (k + 1) * mulHiS S (gLo + d) (gLo + d) + (k - 1) * S) :
    let denLo := (k + 1) * mulLoS S gLo gLo + (k - 1) * S - 3 * k * gLo
    let denHi := (k + 1) * mulHiS S (gLo + d) (gLo + d) + (k - 1) * S - 3 * k * (gLo + d)
    ((((gLo - S) * S) / denHi : ℕ) : ℝ) / (S : ℝ) ≤ Int.kPellBinetCoeff k (Int.kPellRoot k) ∧
    Int.kPellBinetCoeff k (Int.kPellRoot k) ≤
      ((((gLo + d - S) * S + denLo - 1) / denLo : ℕ) : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  set γ : ℝ := Int.kPellRoot k; set gHi : ℕ := gLo + d
  set denLo : ℕ := (k + 1) * mulLoS S gLo gLo + (k - 1) * S - 3 * k * gLo
  set denHi : ℕ := (k + 1) * mulHiS S gHi gHi + (k - 1) * S - 3 * k * gHi
  have hdenLo_pos : 0 < denLo := by omega
  have hdenHi_pos : 0 < denHi := by omega
  set D : ℝ → ℝ := fun x ↦ ((k : ℝ) + 1) * x ^ 2 - 3 * (k : ℝ) * x + ((k : ℝ) - 1)
  have hdenLo_le : (denLo : ℝ) / (S : ℝ) ≤ D ((gLo : ℝ) / (S : ℝ)) := by
    have hcast : (denLo : ℝ) = ((k : ℝ) + 1) * (mulLoS S gLo gLo : ℝ) +
        ((k : ℝ) - 1) * (S : ℝ) - 3 * (k : ℝ) * (gLo : ℝ) := by
      dsimp [denLo]; rw [Nat.cast_sub hden1.le, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    rw [hcast, sub_div, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hSR.ne', mul_div_assoc]
    dsimp [D]; nlinarith [show (mulLoS S gLo gLo : ℝ) / (S : ℝ) ≤ ((gLo : ℝ) / (S : ℝ)) ^ 2 by
      simpa [sq] using mulLoS_le hS gLo gLo]
  have hdenHi_ge : D ((gHi : ℝ) / (S : ℝ)) ≤ (denHi : ℝ) / (S : ℝ) := by
    have hcast : (denHi : ℝ) = ((k : ℝ) + 1) * (mulHiS S gHi gHi : ℝ) +
        ((k : ℝ) - 1) * (S : ℝ) - 3 * (k : ℝ) * (gHi : ℝ) := by
      dsimp [denHi]; rw [Nat.cast_sub hden2.le, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    rw [hcast, sub_div, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hSR.ne', mul_div_assoc]
    dsimp [D]; nlinarith [show ((gHi : ℝ) / (S : ℝ)) ^ 2 ≤ (mulHiS S gHi gHi : ℝ) / (S : ℝ) by
      simpa [sq] using le_mulHiS hS gHi gHi]
  have hD_mono : ∀ x y : ℝ, 2 ≤ x → x ≤ y → D x ≤ D y := fun x y hx hxy ↦ by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hid : D y - D x = (y - x) * (((k : ℝ) + 1) * (y + x) - 3 * (k : ℝ)) := by dsimp [D]; ring
    have hnn : 0 ≤ (y - x) * (((k : ℝ) + 1) * (y + x) - 3 * (k : ℝ)) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hD_lo : (denLo : ℝ) / (S : ℝ) ≤ D γ := hdenLo_le.trans (hD_mono _ _ hgLo2 hγ_lo)
  have hD_hi : D γ ≤ (denHi : ℝ) / (S : ℝ) :=
    (hD_mono _ _ (hgLo2.trans hγ_lo) hγ_hi.le).trans hdenHi_ge
  have hD_pos : 0 < D γ := (div_pos (Nat.cast_pos.mpr hdenLo_pos) hSR).trans_le hD_lo
  have hgLo_geS : S ≤ gLo := by
    exact_mod_cast (by linarith [(le_div_iff₀ hSR).mp hgLo2] : (S : ℝ) ≤ (gLo : ℝ))
  have hgHi_geS : S ≤ gHi := by dsimp [gHi]; omega
  dsimp only; rw [Int.kPellBinetCoeff_def]
  change _ ≤ (γ - 1) / D γ ∧ (γ - 1) / D γ ≤ _
  constructor
  · have h1 := div_le_div_of_nonneg_right (nat_div_le_div_real ((gLo - S) * S) denHi) hSR.le
    have h2 : ((gLo : ℝ) / (S : ℝ) - 1) / ((denHi : ℝ) / (S : ℝ)) ≤ (γ - 1) / D γ :=
      div_le_div₀ (by linarith) (by linarith) hD_pos hD_hi
    refine (h1.trans_eq ?_).trans h2
    rw [Nat.cast_mul, Nat.cast_sub hgLo_geS]
    field_simp [hSR.ne', (Nat.cast_pos.mpr hdenHi_pos).ne']
  · have h1 := div_le_div_of_nonneg_right
      (div_real_le_ceil_div ((gHi - S) * S) denLo hdenLo_pos) hSR.le
    have h2 : (γ - 1) / D γ ≤ ((gHi : ℝ) / (S : ℝ) - 1) / ((denLo : ℝ) / (S : ℝ)) :=
      div_le_div₀ (by linarith) (by linarith) (div_pos (Nat.cast_pos.mpr hdenLo_pos) hSR) hD_lo
    refine h2.trans (Eq.trans_le ?_ h1)
    rw [Nat.cast_mul, Nat.cast_sub hgHi_geS]
    field_simp [hSR.ne', (Nat.cast_pos.mpr hdenLo_pos).ne']

private lemma verifySmallKCore_sound {S d aLo aHi l5Lo l5Hi l2Lo l2Hi cLo cHi k n m gLo q : ℕ}
    (hv : verifySmallKCore S d aLo aHi l5Lo l5Hi l2Lo l2Hi cLo cHi k gLo q = true)
    (hS : 0 < S) (hd : 0 < d) (haLo : 0 < aLo) (haHi : 0 < aHi)
    (hk2 : 2 ≤ k) (hk360 : k ≤ 360) (hn : k + 2 ≤ n)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ))
    (hα : (aLo : ℝ) / (S : ℝ) < Real.log Real.supergoldenRatio ∧
      Real.log Real.supergoldenRatio < (aHi : ℝ) / (S : ℝ))
    (h5 : (l5Lo : ℝ) / (S : ℝ) < Real.log 5 ∧ Real.log 5 < (l5Hi : ℝ) / (S : ℝ))
    (h2 : (l2Lo : ℝ) / (S : ℝ) < Real.log 2 ∧ Real.log 2 < (l2Hi : ℝ) / (S : ℝ))
    (hc : (cLo : ℝ) / (S : ℝ) ≤ Real.log cAlphaReal⁻¹ ∧
      Real.log cAlphaReal⁻¹ ≤ (cHi : ℝ) / (S : ℝ)) : m ≤ 329 := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  unfold verifySmallKCore at hv
  split_ifs at hv with hq_root
  · rw [Bool.and_eq_true, decide_eq_true_iff] at hq_root
    rcases hq_root with ⟨hq_pos, hroot_ok⟩
    obtain ⟨hgLo2, hγ_lo, hγ_hi⟩ := verifyRootS_sound hS hd hk2 hk360 hroot_ok
    dsimp only at hv
    split_ifs at hv with hden_ok hb_ok
    · rw [decide_eq_true_iff] at hden_ok hb_ok
      set gHi : ℕ := gLo + d
      set denLo : ℕ := (k + 1) * mulLoS S gLo gLo + (k - 1) * S - 3 * k * gLo
      set denHi : ℕ := (k + 1) * mulHiS S gHi gHi + (k - 1) * S - 3 * k * gHi
      set bLo : ℕ := ((gLo - S) * S) / denHi
      set bHi : ℕ := ((gHi - S) * S + denLo - 1) / denLo
      have hgB_bounds := binet_bounds_of_scale hS hk2 hgLo2 hγ_lo hγ_hi hden_ok.1 hden_ok.2
      cases hlg : logNearRefS S gLo gHi 5 2
          ((l5Lo : ℤ) - (l2Hi : ℤ)) ((l5Hi : ℤ) - (l2Lo : ℤ)) 23 with
      | none => rw [hlg] at hv; cases hv
      | some lgP =>
        rcases lgP with ⟨lgLo, lgHi⟩
        cases hlb : logNearRefS S bLo bHi 5 16
            ((l5Lo : ℤ) - 4 * (l2Hi : ℤ)) ((l5Hi : ℤ) - 4 * (l2Lo : ℤ)) 31 with
        | none => rw [hlg, hlb] at hv; cases hv
        | some lbP =>
          rcases lbP with ⟨lbLo, lbHi⟩
          rw [hlg, hlb] at hv; dsimp only at hv
          have hlogγ := logNearRefS_sound hS
            (by exact_mod_cast (by linarith [(le_div_iff₀ hSR).mp hgLo2] : (0 : ℝ) < (gLo : ℝ)))
            (by omega) (by omega) hγ_lo hγ_hi.le
            (by rw [Real.log_div (by norm_num) (by norm_num)]; push_cast; rw [sub_div]; linarith)
            (by rw [Real.log_div (by norm_num) (by norm_num)]; push_cast; rw [sub_div]; linarith)
            hlg
          have h16 : Real.log (((5 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) = Real.log 5 - 4 * Real.log 2 := by
            rw [show ((5 : ℕ) : ℝ) / ((16 : ℕ) : ℝ) = 5 / 2 ^ 4 by norm_num,
              Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; rfl
          have hloggB := logNearRefS_sound hS hb_ok.1 (by omega) (by omega)
            hgB_bounds.1 hgB_bounds.2
            (by rw [h16]; push_cast; rw [sub_div, mul_div_assoc]; linarith)
            (by rw [h16]; push_cast; rw [sub_div, mul_div_assoc]; linarith) hlb
          split_ifs at hv with hlg_ok hmu_ok
          · rw [decide_eq_true_iff] at hlg_ok hmu_ok
            have htau := ratio_nat_boundsS (x := Real.log (Int.kPellRoot k)) hS haLo haHi
              (by rw [show (lgLo.toNat : ℝ) = (lgLo : ℝ) by
                    exact_mod_cast Int.toNat_of_nonneg hlg_ok.1.le]; exact hlogγ.1)
              (by rw [show (lgHi.toNat : ℝ) = (lgHi : ℝ) by
                    exact_mod_cast Int.toNat_of_nonneg (hlg_ok.1.le.trans hlg_ok.2.1)]
                  exact hlogγ.2) hα.1 hα.2
            have hlog_prod : Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k (Int.kPellRoot k)) =
                Real.log cAlphaReal⁻¹ + Real.log (Int.kPellBinetCoeff k (Int.kPellRoot k)) :=
              Real.log_mul (inv_pos.mpr (by linarith [one_sixth_lt_cAlphaReal])).ne'
                (Int.kPellBinetCoeff_kPellRoot_pos hk2).ne'
            have hmu_r := ratio_nat_boundsS
              (x := Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k (Int.kPellRoot k)))
              hS haLo haHi
              (by rw [show ((lbLo + (cLo : ℤ)).toNat : ℝ) = ((lbLo + (cLo : ℤ) : ℤ) : ℝ) by
                    exact_mod_cast Int.toNat_of_nonneg hmu_ok.1.le, hlog_prod]
                  push_cast; rw [add_div]; linarith [hc.1, hloggB.1])
              (by rw [show ((lbHi + (cHi : ℤ)).toNat : ℝ) = ((lbHi + (cHi : ℤ) : ℤ) : ℝ) by
                    exact_mod_cast Int.toNat_of_nonneg (hmu_ok.1.le.trans hmu_ok.2), hlog_prod]
                  push_cast; rw [add_div]; linarith [hc.2, hloggB.2]) hα.1 hα.2
            have hmu : (((((lbLo + (cLo : ℤ)).toNat * S) / aHi : ℕ) - 3 * (S : ℤ) : ℤ) : ℝ) /
                  (S : ℝ) ≤
                Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k (Int.kPellRoot k)) /
                  Real.log Real.supergoldenRatio - 3 ∧
                Real.log (cAlphaReal⁻¹ * Int.kPellBinetCoeff k (Int.kPellRoot k)) /
                  Real.log Real.supergoldenRatio - 3 ≤
                ((((((lbHi + (cHi : ℤ)).toNat * S + aLo - 1) / aLo) : ℕ) - 3 * (S : ℤ) : ℤ) : ℝ) /
                  (S : ℝ) := by
              rw [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
                sub_div, mul_div_cancel_right₀ _ hSR.ne', Int.cast_sub, Int.cast_natCast,
                Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, sub_div,
                mul_div_cancel_right₀ _ hSR.ne']
              exact ⟨by linarith [hmu_r.1], by linarith [hmu_r.2]⟩
            obtain ⟨ε, hε, hε_le, hsmall⟩ := checkDPBoundsS_sound hS hq_pos htau hmu hv
            exact m_le_329_of_dujella_petho hk2 hn hsol hq_pos
              (small_k_n_le hk2 hk360 hn hsol) hε hε_le hsmall

/-- Soundness of `verifySmallKEntry`: if `verifySmallKEntry k gLo q = true`, then every solution
of `Int.kPellStdSeq k n = (narayana m : ℤ)` with `2 ≤ k ≤ 360` and `k + 2 ≤ n` satisfies
`m ≤ 329`. -/
theorem m_le_329_of_verifySmallKEntry {k n m gLo q : ℕ} (hk2 : 2 ≤ k) (hk360 : k ≤ 360)
    (hn : k + 2 ≤ n) (hsol : Int.kPellStdSeq k n = (narayana m : ℤ))
    (hv : verifySmallKEntry k gLo q = true) : m ≤ 329 :=
  verifySmallKCore_sound (by rwa [verifySmallKEntry_def] at hv)
    scale74_pos_nat (by rw [delta74_def]; positivity)
    (by decide +kernel) (by decide +kernel)
    hk2 hk360 hn hsol logAlpha74_bounds log5_74_bounds log2_74_bounds logCInv74_bounds

/-- List verifier checking `verifySmallKEntry` on consecutive values `k, k + 1, ...` for a table
of `(gLo, q)` certificates. -/
@[expose] def checkSmallKCerts (k : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (gLo, q) :: rest => verifySmallKEntry k gLo q && checkSmallKCerts (k + 1) rest
/-- Definitional recursion equation for `checkSmallKCerts`. -/
theorem checkSmallKCerts_def (k : ℕ) (certs : List (ℕ × ℕ)) :
    checkSmallKCerts k certs = match certs with
      | [] => true
      | (gLo, q) :: rest => verifySmallKEntry k gLo q && checkSmallKCerts (k + 1) rest := by
  cases certs <;> rfl

/-- Soundness of `checkSmallKCerts`: if `checkSmallKCerts k0 certs = true`, then every `k` in
`[k0, k0 + certs.length)` admits a verified certificate `(gLo, q)`. -/
theorem forall_verifySmallKEntry_of_checkSmallKCerts {k0 : ℕ} {certs : List (ℕ × ℕ)}
    (h : checkSmallKCerts k0 certs = true) :
    ∀ k, k0 ≤ k → k < k0 + certs.length → ∃ gLo q, verifySmallKEntry k gLo q = true := by
  induction certs generalizing k0 with
  | nil => intro k hk1 hk2; simp only [List.length_nil, add_zero] at hk2; omega
  | cons hd tl ih =>
    rcases hd with ⟨gLo, q⟩
    rw [checkSmallKCerts_def, Bool.and_eq_true] at h
    intro k hk1 hk2
    rcases eq_or_lt_of_le hk1 with rfl | hlt
    · exact ⟨gLo, q, h.1⟩
    · simp only [List.length_cons] at hk2
      exact ih h.2 k (by omega) (by omega)

end
end Papers.arxiv_2307_03919
