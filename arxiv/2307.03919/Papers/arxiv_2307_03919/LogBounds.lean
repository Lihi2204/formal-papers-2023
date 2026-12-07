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
public import Papers.arxiv_2307_03919.LogEngine

import Mathlib.Tactic

/-!
# Certified Rational Interval Arithmetic for Logarithms and Dujella–Pethő Reduction

Kernel-verifiable $80$-digit enclosures for $\varphi$, $\log \varphi$, $\psi$
(`Real.supergoldenRatio`), and $\log \psi$, root/Binet enclosures, and the Dujella–Pethő
Diophantine reduction verifier `verifyDujellaPetho` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for `arXiv:2307.03919` (re-exporting `LogTaylor` and
`LogEngine`).

## Main declarations

- `phi_lo`, `phi_hi`, `phi_lo_lt`, `lt_phi_hi`, `logPhi_lo`, `logPhi_hi`, `logPhi_lo_lt`,
  `lt_logPhi_hi`, `alpha_lo`, `alpha_hi`, `alpha_lo_lt`, `lt_alpha_hi`, `logAlpha_lo`,
  `logAlpha_hi`, `logAlpha_lo_lt`, `lt_logAlpha_hi`
- `verifyRootInterval`, `verifyRootInterval_def`, `kPellRoot_mem_of_verifyRootInterval`,
  `kPellBinetCoeffInterval`, `kPellBinetCoeffInterval_def`, `kPellBinetCoeff_mem_of_bounds`,
  `supergoldenBinetCoeffInterval`, `supergoldenBinetCoeffInterval_def`,
  `supergoldenBinetCoeff_mem_of_bounds`
- `verifyDujellaPetho`, `verifyDujellaPetho_def`, `not_exists_of_verifyDujellaPetho`,
  `not_exists_zpow_of_verifyDujellaPetho`

## Source correspondence

Supports the numerical logarithm enclosures, continued-fraction reduction steps, and Binet
parameter estimates in `arXiv:2307.03919` (`Sections 2 and 3`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03919

open Finset

private lemma qpToRat_intCast (z : ℤ) : qpToRat (z, 1) = (z : ℚ) := by
  rw [qpToRat_def, Rat.mkRat_eq_div]; simp

/-! ### 4. Certified 80-Digit Bounds for $\varphi$, $\log \varphi$, $\psi$, and $\log \psi$ -/

private lemma rat_lt_goldenRatio {q : ℚ} (hq0 : 0 ≤ q) (hq : q ^ 2 < q + 1) :
    (q : ℝ) < Real.goldenRatio := by
  have hqR : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq0
  have hsq : (q : ℝ) ^ 2 < (q : ℝ) + 1 := by exact_mod_cast hq
  have hfac : ((q : ℝ) - Real.goldenRatio) * ((q : ℝ) + Real.goldenRatio - 1) =
      (q : ℝ) ^ 2 - (q : ℝ) - 1 := by linear_combination -Real.goldenRatio_sq
  have hpos : 0 < (q : ℝ) + Real.goldenRatio - 1 := by linarith [Real.one_lt_goldenRatio]
  nlinarith

private lemma goldenRatio_lt_rat {q : ℚ} (hq0 : 0 ≤ q) (hq : q + 1 < q ^ 2) :
    Real.goldenRatio < (q : ℝ) := by
  have hqR : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq0
  have hsq : (q : ℝ) + 1 < (q : ℝ) ^ 2 := by exact_mod_cast hq
  have hfac : ((q : ℝ) - Real.goldenRatio) * ((q : ℝ) + Real.goldenRatio - 1) =
      (q : ℝ) ^ 2 - (q : ℝ) - 1 := by linear_combination -Real.goldenRatio_sq
  have hpos : 0 < (q : ℝ) + Real.goldenRatio - 1 := by linarith [Real.one_lt_goldenRatio]
  nlinarith

/-- Certified $80$-digit rational lower bound for the golden ratio $\varphi$. -/
abbrev phi_lo : ℚ :=
  mkRat 161803398874989484820458683436563811772030917980576286213544862270526046281890244 (10 ^ 80)
/-- Definitional formula for `phi_lo`. -/
theorem phi_lo_def : phi_lo =
    161803398874989484820458683436563811772030917980576286213544862270526046281890244 /
      10 ^ 80 := by
  rw [phi_lo, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit rational upper bound for the golden ratio $\varphi$. -/
abbrev phi_hi : ℚ :=
  mkRat 161803398874989484820458683436563811772030917980576286213544862270526046281890245 (10 ^ 80)
/-- Definitional formula for `phi_hi`. -/
theorem phi_hi_def : phi_hi =
    161803398874989484820458683436563811772030917980576286213544862270526046281890245 /
      10 ^ 80 := by
  rw [phi_hi, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit lower bound `(phi_lo : ℝ) < Real.goldenRatio`. -/
theorem phi_lo_lt : (phi_lo : ℝ) < Real.goldenRatio :=
  rat_lt_goldenRatio (by norm_num [phi_lo_def]) (by norm_num [phi_lo_def])

/-- Certified $80$-digit upper bound `Real.goldenRatio < (phi_hi : ℝ)`. -/
theorem lt_phi_hi : Real.goldenRatio < (phi_hi : ℝ) :=
  goldenRatio_lt_rat (by norm_num [phi_hi_def]) (by norm_num [phi_hi_def])

private abbrev phi85_lo : ℚ :=
  mkRat 16180339887498948482045868343656381177203091798057628621354486227052604628189024497072
    (10 ^ 85)
private abbrev phi85_hi : ℚ :=
  mkRat 16180339887498948482045868343656381177203091798057628621354486227052604628189024497073
    (10 ^ 85)

/-- Certified $80$-digit rational lower bound for $\log \varphi$. -/
abbrev logPhi_lo : ℚ :=
  mkRat 48121182505960344749775891342436842313518433438566051966101816884016386760822177 (10 ^ 80)
/-- Definitional formula for `logPhi_lo`. -/
theorem logPhi_lo_def : logPhi_lo =
    48121182505960344749775891342436842313518433438566051966101816884016386760822177 /
      10 ^ 80 := by
  rw [logPhi_lo, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit rational upper bound for $\log \varphi$. -/
abbrev logPhi_hi : ℚ :=
  mkRat 48121182505960344749775891342436842313518433438566051966101816884016386760822178 (10 ^ 80)
/-- Definitional formula for `logPhi_hi`. -/
theorem logPhi_hi_def : logPhi_hi =
    48121182505960344749775891342436842313518433438566051966101816884016386760822178 /
      10 ^ 80 := by
  rw [logPhi_hi, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit lower bound `(logPhi_lo : ℝ) < Real.log Real.goldenRatio`. -/
theorem logPhi_lo_lt : (logPhi_lo : ℝ) < Real.log Real.goldenRatio := by
  have hlt : phi85_lo ^ 2 < phi85_lo + 1 := by
    have h : qpToRat (qpPow (qpOfRat phi85_lo) 2) <
        qpToRat (qpAdd (qpOfRat phi85_lo) (1, 1)) :=
      (qpLt_iff (qpPow_den_ne_zero (qpOfRat_den_ne_zero _) 2)
        (qpAdd_den_ne_zero (qpOfRat_den_ne_zero _) one_ne_zero)).mp (by decide)
    rwa [qpToRat_qpPow, qpToRat_qpAdd (qpOfRat_den_ne_zero _) one_ne_zero,
      qpToRat_qpOfRat, qpToRat_intCast, Int.cast_one] at h
  have hpos : 0 < phi85_lo := by
    have h : qpToRat (0, 1) < qpToRat (qpOfRat phi85_lo) :=
      (qpLt_iff one_ne_zero (qpOfRat_den_ne_zero _)).mp (by decide)
    rwa [qpToRat_intCast, Int.cast_zero, qpToRat_qpOfRat] at h
  have hlog := Real.log_lt_log (Rat.cast_pos.mpr hpos) (rat_lt_goldenRatio hpos.le hlt)
  have hiv := (mem_logRatInterval hpos).1
  have hq : (logPhi_lo : ℝ) < ((logRatInterval phi85_lo).1 : ℝ) := by
    exact_mod_cast (qpLt_iff (qpOfRat_den_ne_zero _) (qpOfRat_den_ne_zero _)).mp
      (by decide : qpLt (qpOfRat logPhi_lo) (qpOfRat (logRatInterval phi85_lo).1) = true)
  exact hq.trans_le (hiv.trans hlog.le)

/-- Certified $80$-digit upper bound `Real.log Real.goldenRatio < (logPhi_hi : ℝ)`. -/
theorem lt_logPhi_hi : Real.log Real.goldenRatio < (logPhi_hi : ℝ) := by
  have hlt : phi85_hi + 1 < phi85_hi ^ 2 := by
    have h : qpToRat (qpAdd (qpOfRat phi85_hi) (1, 1)) <
        qpToRat (qpPow (qpOfRat phi85_hi) 2) :=
      (qpLt_iff (qpAdd_den_ne_zero (qpOfRat_den_ne_zero _) one_ne_zero)
        (qpPow_den_ne_zero (qpOfRat_den_ne_zero _) 2)).mp (by decide)
    rwa [qpToRat_qpPow, qpToRat_qpAdd (qpOfRat_den_ne_zero _) one_ne_zero,
      qpToRat_qpOfRat, qpToRat_intCast, Int.cast_one] at h
  have hpos : 0 < phi85_hi := by
    have h : qpToRat (0, 1) < qpToRat (qpOfRat phi85_hi) :=
      (qpLt_iff one_ne_zero (qpOfRat_den_ne_zero _)).mp (by decide)
    rwa [qpToRat_intCast, Int.cast_zero, qpToRat_qpOfRat] at h
  have hlog := Real.log_lt_log Real.goldenRatio_pos (goldenRatio_lt_rat hpos.le hlt)
  have hiv := (mem_logRatInterval hpos).2
  have hq : ((logRatInterval phi85_hi).2 : ℝ) < (logPhi_hi : ℝ) := by
    exact_mod_cast (qpLt_iff (qpOfRat_den_ne_zero _) (qpOfRat_den_ne_zero _)).mp
      (by decide : qpLt (qpOfRat (logRatInterval phi85_hi).2) (qpOfRat logPhi_hi) = true)
  exact (hlog.trans_le hiv).trans hq

/-- Certified $80$-digit rational lower bound for the supergolden ratio $\psi$. -/
abbrev alpha_lo : ℚ :=
  mkRat 146557123187676802665673122521993910802557756847228570164318311124926299668501784 (10 ^ 80)
/-- Definitional formula for `alpha_lo`. -/
theorem alpha_lo_def : alpha_lo =
    146557123187676802665673122521993910802557756847228570164318311124926299668501784 /
      10 ^ 80 := by
  rw [alpha_lo, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit rational upper bound for the supergolden ratio $\psi$. -/
abbrev alpha_hi : ℚ :=
  mkRat 146557123187676802665673122521993910802557756847228570164318311124926299668501785 (10 ^ 80)
/-- Definitional formula for `alpha_hi`. -/
theorem alpha_hi_def : alpha_hi =
    146557123187676802665673122521993910802557756847228570164318311124926299668501785 /
      10 ^ 80 := by
  rw [alpha_hi, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit lower bound `(alpha_lo : ℝ) < Real.supergoldenRatio`. -/
theorem alpha_lo_lt : (alpha_lo : ℝ) < Real.supergoldenRatio :=
  Real.lt_supergoldenRatio_iff.mpr (by norm_num [alpha_lo_def])

/-- Certified $80$-digit upper bound `Real.supergoldenRatio < (alpha_hi : ℝ)`. -/
theorem lt_alpha_hi : Real.supergoldenRatio < (alpha_hi : ℝ) :=
  Real.supergoldenRatio_lt_iff.mpr (by norm_num [alpha_hi_def])

private abbrev alpha85_lo : ℚ :=
  mkRat 14655712318767680266567312252199391080255775684722857016431831112492629966850178404781
    (10 ^ 85)
private abbrev alpha85_hi : ℚ :=
  mkRat 14655712318767680266567312252199391080255775684722857016431831112492629966850178404782
    (10 ^ 85)

/-- Certified $80$-digit rational lower bound for $\log \psi$. -/
abbrev logAlpha_lo : ℚ :=
  mkRat 38224508584003564132935849918485739375941642242019543002928393836165489055058318 (10 ^ 80)
/-- Definitional formula for `logAlpha_lo`. -/
theorem logAlpha_lo_def : logAlpha_lo =
    38224508584003564132935849918485739375941642242019543002928393836165489055058318 /
      10 ^ 80 := by
  rw [logAlpha_lo, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit rational upper bound for $\log \psi$. -/
abbrev logAlpha_hi : ℚ :=
  mkRat 38224508584003564132935849918485739375941642242019543002928393836165489055058319 (10 ^ 80)
/-- Definitional formula for `logAlpha_hi`. -/
theorem logAlpha_hi_def : logAlpha_hi =
    38224508584003564132935849918485739375941642242019543002928393836165489055058319 /
      10 ^ 80 := by
  rw [logAlpha_hi, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit lower bound `(logAlpha_lo : ℝ) < Real.log Real.supergoldenRatio`. -/
theorem logAlpha_lo_lt : (logAlpha_lo : ℝ) < Real.log Real.supergoldenRatio := by
  have hlt : (alpha85_lo : ℝ) ^ 3 < (alpha85_lo : ℝ) ^ 2 + 1 := by
    have hq : alpha85_lo ^ 3 < alpha85_lo ^ 2 + 1 := by
      have h : qpToRat (qpPow (qpOfRat alpha85_lo) 3) <
          qpToRat (qpAdd (qpPow (qpOfRat alpha85_lo) 2) (1, 1)) :=
        (qpLt_iff (qpPow_den_ne_zero (qpOfRat_den_ne_zero _) 3)
          (qpAdd_den_ne_zero (qpPow_den_ne_zero (qpOfRat_den_ne_zero _) 2) one_ne_zero)).mp
          (by decide)
      rwa [qpToRat_qpPow, qpToRat_qpAdd (qpPow_den_ne_zero (qpOfRat_den_ne_zero _) 2) one_ne_zero,
        qpToRat_qpPow, qpToRat_qpOfRat, qpToRat_intCast, Int.cast_one] at h
    exact_mod_cast hq
  have hpos : 0 < alpha85_lo := by
    have h : qpToRat (0, 1) < qpToRat (qpOfRat alpha85_lo) :=
      (qpLt_iff one_ne_zero (qpOfRat_den_ne_zero _)).mp (by decide)
    rwa [qpToRat_intCast, Int.cast_zero, qpToRat_qpOfRat] at h
  have hlog := Real.log_lt_log (Rat.cast_pos.mpr hpos) (Real.lt_supergoldenRatio_iff.mpr hlt)
  have hiv := (mem_logRatInterval hpos).1
  have hq : (logAlpha_lo : ℝ) < ((logRatInterval alpha85_lo).1 : ℝ) := by
    exact_mod_cast (qpLt_iff (qpOfRat_den_ne_zero _) (qpOfRat_den_ne_zero _)).mp
      (by decide : qpLt (qpOfRat logAlpha_lo) (qpOfRat (logRatInterval alpha85_lo).1) = true)
  exact hq.trans_le (hiv.trans hlog.le)

/-- Certified $80$-digit upper bound `Real.log Real.supergoldenRatio < (logAlpha_hi : ℝ)`. -/
theorem lt_logAlpha_hi : Real.log Real.supergoldenRatio < (logAlpha_hi : ℝ) := by
  have hlt : (alpha85_hi : ℝ) ^ 2 + 1 < (alpha85_hi : ℝ) ^ 3 := by
    have hq : alpha85_hi ^ 2 + 1 < alpha85_hi ^ 3 := by
      have h : qpToRat (qpAdd (qpPow (qpOfRat alpha85_hi) 2) (1, 1)) <
          qpToRat (qpPow (qpOfRat alpha85_hi) 3) :=
        (qpLt_iff (qpAdd_den_ne_zero (qpPow_den_ne_zero (qpOfRat_den_ne_zero _) 2) one_ne_zero)
          (qpPow_den_ne_zero (qpOfRat_den_ne_zero _) 3)).mp (by decide)
      rwa [qpToRat_qpPow, qpToRat_qpAdd (qpPow_den_ne_zero (qpOfRat_den_ne_zero _) 2) one_ne_zero,
        qpToRat_qpPow, qpToRat_qpOfRat, qpToRat_intCast, Int.cast_one] at h
    exact_mod_cast hq
  have hpos : 0 < alpha85_hi := by
    have h : qpToRat (0, 1) < qpToRat (qpOfRat alpha85_hi) :=
      (qpLt_iff one_ne_zero (qpOfRat_den_ne_zero _)).mp (by decide)
    rwa [qpToRat_intCast, Int.cast_zero, qpToRat_qpOfRat] at h
  have hlog := Real.log_lt_log Real.supergoldenRatio_pos (Real.supergoldenRatio_lt_iff.mpr hlt)
  have hiv := (mem_logRatInterval hpos).2
  have hq : ((logRatInterval alpha85_hi).2 : ℝ) < (logAlpha_hi : ℝ) := by
    exact_mod_cast (qpLt_iff (qpOfRat_den_ne_zero _) (qpOfRat_den_ne_zero _)).mp
      (by decide : qpLt (qpOfRat (logRatInterval alpha85_hi).2) (qpOfRat logAlpha_hi) = true)
  exact (hlog.trans_le hiv).trans hq

/-! ### 5. Root Enclosures, Binet Coefficients, and Dujella–Pethő Reduction Verifier -/

/-- Decidable verifier checking whether $[lo, hi]$ is a strict sign-change enclosure for the
dominant $k$-Pell root $\alpha(k)$ ($k \ge 2$). -/
abbrev verifyRootInterval (k : ℕ) (lo hi : ℚ) : Bool :=
  let loQP := qpOfRat lo
  let hiQP := qpOfRat hi
  let pLo := qpAdd (qpMul (qpPow loQP (k - 1))
    (qpAdd (qpSub (qpPow loQP 2) (qpMul (3, 1) loQP)) (1, 1))) (1, 1)
  let pHi := qpAdd (qpMul (qpPow hiQP (k - 1))
    (qpAdd (qpSub (qpPow hiQP 2) (qpMul (3, 1) hiQP)) (1, 1))) (1, 1)
  qpLt (1, 1) loQP && qpLt loQP hiQP && qpLe pLo (0, 1) && qpLt (0, 1) pHi

/-- Definitional formula for `verifyRootInterval`. -/
theorem verifyRootInterval_def (k : ℕ) (lo hi : ℚ) :
    verifyRootInterval k lo hi =
      decide (1 < lo ∧ lo < hi ∧
        lo ^ (k - 1) * (lo ^ 2 - 3 * lo + 1) + 1 ≤ 0 ∧
        0 < hi ^ (k - 1) * (hi ^ 2 - 3 * hi + 1) + 1) := by
  dsimp only [verifyRootInterval]
  have hlo := qpOfRat_den_ne_zero lo
  have hhi := qpOfRat_den_ne_zero hi
  have hpLo : (qpAdd (qpMul (qpPow (qpOfRat lo) (k - 1))
      (qpAdd (qpSub (qpPow (qpOfRat lo) 2) (qpMul (3, 1) (qpOfRat lo))) (1, 1))) (1, 1)).2 ≠ 0 :=
    qpAdd_den_ne_zero (qpMul_den_ne_zero (qpPow_den_ne_zero hlo _)
      (qpAdd_den_ne_zero (qpSub_den_ne_zero (qpPow_den_ne_zero hlo 2)
        (qpMul_den_ne_zero one_ne_zero hlo)) one_ne_zero)) one_ne_zero
  have hpHi : (qpAdd (qpMul (qpPow (qpOfRat hi) (k - 1))
      (qpAdd (qpSub (qpPow (qpOfRat hi) 2) (qpMul (3, 1) (qpOfRat hi))) (1, 1))) (1, 1)).2 ≠ 0 :=
    qpAdd_den_ne_zero (qpMul_den_ne_zero (qpPow_den_ne_zero hhi _)
      (qpAdd_den_ne_zero (qpSub_den_ne_zero (qpPow_den_ne_zero hhi 2)
        (qpMul_den_ne_zero one_ne_zero hhi)) one_ne_zero)) one_ne_zero
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  rw [qpLt_iff one_ne_zero hlo, qpLt_iff hlo hhi, qpLe_iff hpLo one_ne_zero,
    qpLt_iff one_ne_zero hpHi, decide_eq_true_iff]
  rw [qpToRat_qpAdd (qpMul_den_ne_zero (qpPow_den_ne_zero hlo _)
      (qpAdd_den_ne_zero (qpSub_den_ne_zero (qpPow_den_ne_zero hlo 2)
        (qpMul_den_ne_zero one_ne_zero hlo)) one_ne_zero)) one_ne_zero,
    qpToRat_qpAdd (qpMul_den_ne_zero (qpPow_den_ne_zero hhi _)
      (qpAdd_den_ne_zero (qpSub_den_ne_zero (qpPow_den_ne_zero hhi 2)
        (qpMul_den_ne_zero one_ne_zero hhi)) one_ne_zero)) one_ne_zero,
    qpToRat_qpMul, qpToRat_qpMul,
    qpToRat_qpAdd (qpSub_den_ne_zero (qpPow_den_ne_zero hlo 2)
      (qpMul_den_ne_zero one_ne_zero hlo)) one_ne_zero,
    qpToRat_qpAdd (qpSub_den_ne_zero (qpPow_den_ne_zero hhi 2)
      (qpMul_den_ne_zero one_ne_zero hhi)) one_ne_zero,
    qpToRat_qpSub (qpPow_den_ne_zero hlo 2) (qpMul_den_ne_zero one_ne_zero hlo),
    qpToRat_qpSub (qpPow_den_ne_zero hhi 2) (qpMul_den_ne_zero one_ne_zero hhi),
    qpToRat_qpPow, qpToRat_qpPow, qpToRat_qpPow, qpToRat_qpPow, qpToRat_qpMul, qpToRat_qpMul,
    qpToRat_qpOfRat, qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast, qpToRat_intCast]
  simp [and_assoc]

/-- If `verifyRootInterval k lo hi = true` for $k \ge 2$, then `Int.kPellRoot k` lies in
`[lo, hi)`. -/
theorem kPellRoot_mem_of_verifyRootInterval {k : ℕ} (hk : 2 ≤ k) {lo hi : ℚ}
    (hv : verifyRootInterval k lo hi = true) :
    (lo : ℝ) ≤ Int.kPellRoot k ∧ Int.kPellRoot k < (hi : ℝ) := by
  rw [verifyRootInterval_def, decide_eq_true_iff] at hv
  rcases hv with ⟨h1, hlohi, hlo_poly, hhi_poly⟩
  have h1R : (1 : ℝ) < (lo : ℝ) := by exact_mod_cast h1
  have hlohiR : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlohi
  have hloR : (lo : ℝ) ^ (k - 1) * ((lo : ℝ) ^ 2 - 3 * (lo : ℝ) + 1) + 1 ≤ 0 := by
    exact_mod_cast hlo_poly
  have hhiR : 0 < (hi : ℝ) ^ (k - 1) * ((hi : ℝ) ^ 2 - 3 * (hi : ℝ) + 1) + 1 := by
    exact_mod_cast hhi_poly
  have hfac_lo := Int.sub_one_mul_aeval_kPellCharPoly_factored hk (lo : ℝ)
  have hfac_hi := Int.sub_one_mul_aeval_kPellCharPoly_factored hk (hi : ℝ)
  have haeval_lo : Polynomial.aeval (lo : ℝ) (Int.kPellCharPoly k) ≤ 0 := by nlinarith
  have haeval_hi : 0 < Polynomial.aeval (hi : ℝ) (Int.kPellCharPoly k) := by nlinarith
  have hcont : ContinuousOn (fun x : ℝ ↦ Polynomial.aeval x (Int.kPellCharPoly k))
      (Set.Icc (lo : ℝ) (hi : ℝ)) := by
    refine Continuous.continuousOn ?_
    simp_rw [Int.aeval_kPellCharPoly_eq (by omega : 1 ≤ k)]; fun_prop
  obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc hlohiR.le hcont ⟨haeval_lo, haeval_hi.le⟩
  have hx_eq : x = Int.kPellRoot k := Int.kPellRoot_unique hk (by linarith [hxIcc.1]) hx0
  rw [hx_eq] at hxIcc
  refine ⟨hxIcc.1, lt_of_le_of_ne hxIcc.2 fun heq ↦ ?_⟩
  rw [← heq, Int.aeval_kPellRoot hk] at haeval_hi
  exact lt_irrefl 0 haeval_hi

/-- Computable rational enclosure for $f_k(\alpha(k)) = \frac{\alpha(k) - 1}{(k+1)\alpha(k)^2 -
3k\alpha(k) + k - 1}$ from a root enclosure $[lo, hi]$ of $\alpha(k)$. -/
abbrev kPellBinetCoeffInterval (k : ℕ) (lo hi : ℚ) : ℚ × ℚ :=
  let loQP := qpOfRat lo
  let hiQP := qpOfRat hi
  let k1 : QPair := (k + 1, 1)
  let k3 : QPair := (3 * k, 1)
  let km1 : QPair := ((k : ℤ) - 1, 1)
  let denLo := qpAdd (qpSub (qpMul k1 (qpPow loQP 2)) (qpMul k3 loQP)) km1
  let denHi := qpAdd (qpSub (qpMul k1 (qpPow hiQP 2)) (qpMul k3 hiQP)) km1
  (qpToRat (qpDiv (qpSub loQP (1, 1)) denHi), qpToRat (qpDiv (qpSub hiQP (1, 1)) denLo))

/-- Definitional formula for `kPellBinetCoeffInterval`. -/
theorem kPellBinetCoeffInterval_def (k : ℕ) (lo hi : ℚ) :
    kPellBinetCoeffInterval k lo hi =
      ((lo - 1) / ((k + 1 : ℚ) * hi ^ 2 - 3 * (k : ℚ) * hi + (k - 1 : ℚ)),
       (hi - 1) / ((k + 1 : ℚ) * lo ^ 2 - 3 * (k : ℚ) * lo + (k - 1 : ℚ))) := by
  dsimp only [kPellBinetCoeffInterval]
  have hlo := qpOfRat_den_ne_zero lo
  have hhi := qpOfRat_den_ne_zero hi
  have hsLo : (qpSub (qpMul (k + 1, 1) (qpPow (qpOfRat lo) 2))
      (qpMul (3 * k, 1) (qpOfRat lo))).2 ≠ 0 :=
    qpSub_den_ne_zero (qpMul_den_ne_zero one_ne_zero (qpPow_den_ne_zero hlo 2))
      (qpMul_den_ne_zero one_ne_zero hlo)
  have hsHi : (qpSub (qpMul (k + 1, 1) (qpPow (qpOfRat hi) 2))
      (qpMul (3 * k, 1) (qpOfRat hi))).2 ≠ 0 :=
    qpSub_den_ne_zero (qpMul_den_ne_zero one_ne_zero (qpPow_den_ne_zero hhi 2))
      (qpMul_den_ne_zero one_ne_zero hhi)
  have hdLo : (qpAdd (qpSub (qpMul (k + 1, 1) (qpPow (qpOfRat lo) 2))
      (qpMul (3 * k, 1) (qpOfRat lo))) ((k : ℤ) - 1, 1)).2 ≠ 0 :=
    qpAdd_den_ne_zero hsLo one_ne_zero
  have hdHi : (qpAdd (qpSub (qpMul (k + 1, 1) (qpPow (qpOfRat hi) 2))
      (qpMul (3 * k, 1) (qpOfRat hi))) ((k : ℤ) - 1, 1)).2 ≠ 0 :=
    qpAdd_den_ne_zero hsHi one_ne_zero
  rw [qpToRat_qpDiv (qpSub_den_ne_zero hlo one_ne_zero) hdHi,
    qpToRat_qpDiv (qpSub_den_ne_zero hhi one_ne_zero) hdLo,
    qpToRat_qpSub hlo one_ne_zero, qpToRat_qpSub hhi one_ne_zero,
    qpToRat_qpAdd hsHi one_ne_zero, qpToRat_qpAdd hsLo one_ne_zero,
    qpToRat_qpSub (qpMul_den_ne_zero one_ne_zero (qpPow_den_ne_zero hhi 2))
      (qpMul_den_ne_zero one_ne_zero hhi),
    qpToRat_qpSub (qpMul_den_ne_zero one_ne_zero (qpPow_den_ne_zero hlo 2))
      (qpMul_den_ne_zero one_ne_zero hlo),
    qpToRat_qpMul, qpToRat_qpMul, qpToRat_qpMul, qpToRat_qpMul, qpToRat_qpPow, qpToRat_qpPow,
    qpToRat_qpOfRat, qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast, qpToRat_intCast,
    qpToRat_intCast]
  simp

/-- If $k \ge 2$, $2 \le lo \le \alpha(k) \le hi$, and the denominator at $lo$ is positive, then
`Int.kPellBinetCoeff k (Int.kPellRoot k)` lies in `kPellBinetCoeffInterval k lo hi`. -/
theorem kPellBinetCoeff_mem_of_bounds {k : ℕ} (hk : 2 ≤ k) {lo hi : ℚ} (h2 : (2 : ℚ) ≤ lo)
    (hden : (0 : ℚ) < (k + 1 : ℚ) * lo ^ 2 - 3 * (k : ℚ) * lo + (k - 1 : ℚ))
    (hlo : (lo : ℝ) ≤ Int.kPellRoot k) (hhi : Int.kPellRoot k ≤ (hi : ℝ)) :
    ((kPellBinetCoeffInterval k lo hi).1 : ℝ) ≤ Int.kPellBinetCoeff k (Int.kPellRoot k) ∧
      Int.kPellBinetCoeff k (Int.kPellRoot k) ≤ ((kPellBinetCoeffInterval k lo hi).2 : ℝ) := by
  set α := Int.kPellRoot k
  let den : ℝ → ℝ := fun x ↦ ((k : ℝ) + 1) * x ^ 2 - 3 * (k : ℝ) * x + ((k : ℝ) - 1)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2R : (2 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast h2
  have hden_lo : 0 < den (lo : ℝ) := by
    have h := (Rat.cast_pos (K := ℝ)).mpr hden; push_cast at h; exact h
  have hdiff1 : den α - den (lo : ℝ) =
      (α - (lo : ℝ)) * (((k : ℝ) + 1) * (α + (lo : ℝ)) - 3 * (k : ℝ)) := by simp only [den]; ring
  have hdiff2 : den (hi : ℝ) - den α =
      ((hi : ℝ) - α) * (((k : ℝ) + 1) * ((hi : ℝ) + α) - 3 * (k : ℝ)) := by simp only [den]; ring
  have hslope1 : 0 ≤ ((k : ℝ) + 1) * (α + (lo : ℝ)) - 3 * (k : ℝ) := by nlinarith
  have hslope2 : 0 ≤ ((k : ℝ) + 1) * ((hi : ℝ) + α) - 3 * (k : ℝ) := by nlinarith
  have hden_le1 : den (lo : ℝ) ≤ den α := by nlinarith
  have hden_le2 : den α ≤ den (hi : ℝ) := by nlinarith
  rw [kPellBinetCoeffInterval_def, Int.kPellBinetCoeff_def]; push_cast
  exact ⟨div_le_div₀ (by linarith) (by linarith) (hden_lo.trans_le hden_le1) hden_le2,
    div_le_div₀ (by linarith) (by linarith) hden_lo hden_le1⟩

/-- Computable rational enclosure for $c_\psi = (\psi^3 + 2)^{-1}$ from $0 \le lo \le \psi \le hi$.
-/
abbrev supergoldenBinetCoeffInterval (lo hi : ℚ) : ℚ × ℚ :=
  (qpToRat (qpDiv (1, 1) (qpAdd (qpPow (qpOfRat hi) 3) (2, 1))),
   qpToRat (qpDiv (1, 1) (qpAdd (qpPow (qpOfRat lo) 3) (2, 1))))

/-- Definitional formula for `supergoldenBinetCoeffInterval`. -/
theorem supergoldenBinetCoeffInterval_def (lo hi : ℚ) :
    supergoldenBinetCoeffInterval lo hi = (1 / (hi ^ 3 + 2), 1 / (lo ^ 3 + 2)) := by
  dsimp only [supergoldenBinetCoeffInterval]
  have hlo := qpOfRat_den_ne_zero lo
  have hhi := qpOfRat_den_ne_zero hi
  rw [qpToRat_qpDiv one_ne_zero (qpAdd_den_ne_zero (qpPow_den_ne_zero hhi 3) one_ne_zero),
    qpToRat_qpDiv one_ne_zero (qpAdd_den_ne_zero (qpPow_den_ne_zero hlo 3) one_ne_zero),
    qpToRat_qpAdd (qpPow_den_ne_zero hhi 3) one_ne_zero,
    qpToRat_qpAdd (qpPow_den_ne_zero hlo 3) one_ne_zero, qpToRat_qpPow, qpToRat_qpPow,
    qpToRat_qpOfRat, qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast]
  simp

/-- If $0 \le lo \le \psi \le hi$, then $(\psi^3 + 2)^{-1}$ lies in
`supergoldenBinetCoeffInterval lo hi`. -/
theorem supergoldenBinetCoeff_mem_of_bounds {lo hi : ℚ} (hlo0 : (0 : ℚ) ≤ lo)
    (hlo : (lo : ℝ) ≤ Real.supergoldenRatio) (hhi : Real.supergoldenRatio ≤ (hi : ℝ)) :
    ((supergoldenBinetCoeffInterval lo hi).1 : ℝ) ≤ 1 / (Real.supergoldenRatio ^ 3 + 2) ∧
      1 / (Real.supergoldenRatio ^ 3 + 2) ≤ ((supergoldenBinetCoeffInterval lo hi).2 : ℝ) := by
  have hlo0R : (0 : ℝ) ≤ (lo : ℝ) := Rat.cast_nonneg.mpr hlo0
  have hpow1 : (lo : ℝ) ^ 3 ≤ Real.supergoldenRatio ^ 3 := pow_le_pow_left₀ hlo0R hlo 3
  have hpow2 : Real.supergoldenRatio ^ 3 ≤ (hi : ℝ) ^ 3 :=
    pow_le_pow_left₀ (hlo0R.trans hlo) hhi 3
  have hden_lo : 0 < (lo : ℝ) ^ 3 + 2 := by positivity
  rw [supergoldenBinetCoeffInterval_def]; push_cast
  exact ⟨div_le_div₀ zero_le_one le_rfl (by linarith) (by linarith),
    div_le_div₀ zero_le_one le_rfl hden_lo (by linarith)⟩

/-- Computable Dujella–Pethő Diophantine reduction verifier. Given upper bound
$A_{\mathrm{hi}}$, lower base bound $C_{\mathrm{lo}} > 1$, rational intervals
$[\tau_{\mathrm{lo}}, \tau_{\mathrm{hi}}]$ and $[\mu_{\mathrm{lo}}, \mu_{\mathrm{hi}}]$,
bound $M \ge 0$, convergent denominator $q \ge 1$, and threshold $T \ge 0$, verifies that no
integers $0 \le r \le M$, $s \in \mathbb{Z}$, and $t \ge T$ satisfy
$|r\tau - s + \mu| < A C^{-t}$. -/
@[expose] def verifyDujellaPetho (A_hi C_lo tau_lo tau_hi mu_lo mu_hi M : ℚ)
    (q : ℕ) (T : ℚ) : Bool :=
  let aQP := qpOfRat A_hi
  let cQP := qpOfRat C_lo
  let tLo := qpOfRat tau_lo
  let tHi := qpOfRat tau_hi
  let mLo := qpOfRat mu_lo
  let mHi := qpOfRat mu_hi
  let mQP := qpOfRat M
  let qQP : QPair := (q, 1)
  let p : ℤ := qpRound (qpDiv (qpMul (qpAdd tLo tHi) qQP) (2, 1))
  let dTau_hi := qpMax (qpAbs (qpSub (qpMul tLo qQP) (p, 1)))
    (qpAbs (qpSub (qpMul tHi qQP) (p, 1)))
  let m : ℤ := qpRound (qpDiv (qpMul (qpAdd mLo mHi) qQP) (2, 1))
  let sLo := qpSub (qpMul mLo qQP) (m, 1)
  let sHi := qpSub (qpMul mHi qQP) (m, 1)
  let dMu_lo : QPair :=
    if qpLe (0, 1) (qpMul sLo sHi) then qpMin (qpAbs sLo) (qpAbs sHi) else (0, 1)
  let eps_lo := qpSub dMu_lo (qpMul mQP dTau_hi)
  let logC := logRatInterval C_lo
  let logArg := logRatInterval (qpToRat (qpDiv (qpMul aQP qQP) eps_lo))
  qpLt (0, 1) aQP && qpLt (1, 1) cQP && qpLe (0, 1) mQP && decide (1 ≤ q) &&
    qpLe tLo tHi && qpLe mLo mHi &&
    qpLe (qpSub (qpMul mHi qQP) (qpMul mLo qQP)) (1, 2) &&
    qpLt (qpAbs sLo) (1, 2) && qpLt (qpAbs sHi) (1, 2) &&
    qpLt (0, 1) eps_lo && qpLe (0, 1) (qpOfRat T) &&
    qpLt (0, 1) (qpOfRat logC.1) &&
    qpLt (qpOfRat logArg.2) (qpMul (qpOfRat T) (qpOfRat logC.1))

/-- Definitional formula for `verifyDujellaPetho`. -/
theorem verifyDujellaPetho_def (A_hi C_lo tau_lo tau_hi mu_lo mu_hi M : ℚ)
    (q : ℕ) (T : ℚ) :
    verifyDujellaPetho A_hi C_lo tau_lo tau_hi mu_lo mu_hi M q T =
      let qQ : ℚ := (q : ℚ)
      let p : ℤ := round ((tau_lo + tau_hi) * qQ / 2)
      let dTau_hi : ℚ := max |tau_lo * qQ - (p : ℚ)| |tau_hi * qQ - (p : ℚ)|
      let m : ℤ := round ((mu_lo + mu_hi) * qQ / 2)
      let dMu_lo : ℚ :=
        if 0 ≤ (mu_lo * qQ - (m : ℚ)) * (mu_hi * qQ - (m : ℚ)) then
          min |mu_lo * qQ - (m : ℚ)| |mu_hi * qQ - (m : ℚ)|
        else 0
      let eps_lo : ℚ := dMu_lo - M * dTau_hi
      decide (0 < A_hi ∧ 1 < C_lo ∧ 0 ≤ M ∧ 1 ≤ q ∧ tau_lo ≤ tau_hi ∧ mu_lo ≤ mu_hi ∧
        mu_hi * qQ - mu_lo * qQ ≤ 1 / 2 ∧
        |mu_lo * qQ - (m : ℚ)| < 1 / 2 ∧ |mu_hi * qQ - (m : ℚ)| < 1 / 2 ∧
        0 < eps_lo ∧ 0 ≤ T) &&
      decide (0 < (logRatInterval C_lo).1 ∧
        (logRatInterval (A_hi * qQ / eps_lo)).2 < T * (logRatInterval C_lo).1) := by
  dsimp only [verifyDujellaPetho]
  have ha := qpOfRat_den_ne_zero A_hi
  have hc := qpOfRat_den_ne_zero C_lo
  have htLo := qpOfRat_den_ne_zero tau_lo
  have htHi := qpOfRat_den_ne_zero tau_hi
  have hmLo := qpOfRat_den_ne_zero mu_lo
  have hmHi := qpOfRat_den_ne_zero mu_hi
  have hm := qpOfRat_den_ne_zero M
  have hT := qpOfRat_den_ne_zero T
  have hq : ((q : ℤ), (1 : ℕ)).2 ≠ 0 := one_ne_zero
  have hp_den : (qpDiv (qpMul (qpAdd (qpOfRat tau_lo) (qpOfRat tau_hi)) (q, 1)) (2, 1)).2 ≠ 0 :=
    qpDiv_den_ne_zero (qpMul_den_ne_zero (qpAdd_den_ne_zero htLo htHi) hq)
  have hm_den : (qpDiv (qpMul (qpAdd (qpOfRat mu_lo) (qpOfRat mu_hi)) (q, 1)) (2, 1)).2 ≠ 0 :=
    qpDiv_den_ne_zero (qpMul_den_ne_zero (qpAdd_den_ne_zero hmLo hmHi) hq)
  have hp_eq : qpRound (qpDiv (qpMul (qpAdd (qpOfRat tau_lo) (qpOfRat tau_hi)) (q, 1)) (2, 1)) =
      round ((tau_lo + tau_hi) * (q : ℚ) / 2) := by
    rw [qpRound_eq hp_den,
      qpToRat_qpDiv (qpMul_den_ne_zero (qpAdd_den_ne_zero htLo htHi) hq) one_ne_zero,
      qpToRat_qpMul, qpToRat_qpAdd htLo htHi, qpToRat_qpOfRat, qpToRat_qpOfRat, qpToRat_intCast,
      qpToRat_intCast]
    simp
  have hm_eq : qpRound (qpDiv (qpMul (qpAdd (qpOfRat mu_lo) (qpOfRat mu_hi)) (q, 1)) (2, 1)) =
      round ((mu_lo + mu_hi) * (q : ℚ) / 2) := by
    rw [qpRound_eq hm_den,
      qpToRat_qpDiv (qpMul_den_ne_zero (qpAdd_den_ne_zero hmLo hmHi) hq) one_ne_zero,
      qpToRat_qpMul, qpToRat_qpAdd hmLo hmHi, qpToRat_qpOfRat, qpToRat_qpOfRat, qpToRat_intCast,
      qpToRat_intCast]
    simp
  rw [hp_eq, hm_eq]
  set p : ℤ := round ((tau_lo + tau_hi) * (q : ℚ) / 2)
  set m : ℤ := round ((mu_lo + mu_hi) * (q : ℚ) / 2)
  set sLo := qpSub (qpMul (qpOfRat mu_lo) (q, 1)) (m, 1)
  set sHi := qpSub (qpMul (qpOfRat mu_hi) (q, 1)) (m, 1)
  have hsLo_den : sLo.2 ≠ 0 := qpSub_den_ne_zero (qpMul_den_ne_zero hmLo hq) one_ne_zero
  have hsHi_den : sHi.2 ≠ 0 := qpSub_den_ne_zero (qpMul_den_ne_zero hmHi hq) one_ne_zero
  have haTauLo : (qpAbs (qpSub (qpMul (qpOfRat tau_lo) (q, 1)) (p, 1))).2 ≠ 0 :=
    qpSub_den_ne_zero (qpMul_den_ne_zero htLo hq) one_ne_zero
  have haTauHi : (qpAbs (qpSub (qpMul (qpOfRat tau_hi) (q, 1)) (p, 1))).2 ≠ 0 :=
    qpSub_den_ne_zero (qpMul_den_ne_zero htHi hq) one_ne_zero
  have hdTau_den : (qpMax (qpAbs (qpSub (qpMul (qpOfRat tau_lo) (q, 1)) (p, 1)))
      (qpAbs (qpSub (qpMul (qpOfRat tau_hi) (q, 1)) (p, 1)))).2 ≠ 0 :=
    qpMax_den_ne_zero haTauLo haTauHi
  have hdMu_den : (if qpLe (0, 1) (qpMul sLo sHi) = true
      then qpMin (qpAbs sLo) (qpAbs sHi) else (0, 1)).2 ≠ 0 := by
    split_ifs
    · exact qpMin_den_ne_zero hsLo_den hsHi_den
    · exact one_ne_zero
  have heps_den : (qpSub (if qpLe (0, 1) (qpMul sLo sHi) = true
      then qpMin (qpAbs sLo) (qpAbs sHi) else (0, 1))
      (qpMul (qpOfRat M) (qpMax (qpAbs (qpSub (qpMul (qpOfRat tau_lo) (q, 1)) (p, 1)))
        (qpAbs (qpSub (qpMul (qpOfRat tau_hi) (q, 1)) (p, 1)))))).2 ≠ 0 :=
    qpSub_den_ne_zero hdMu_den (qpMul_den_ne_zero hm hdTau_den)
  have hsLo_rat : qpToRat sLo = mu_lo * (q : ℚ) - (m : ℚ) := by
    rw [qpToRat_qpSub (qpMul_den_ne_zero hmLo hq) one_ne_zero, qpToRat_qpMul,
      qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast]
    simp
  have hsHi_rat : qpToRat sHi = mu_hi * (q : ℚ) - (m : ℚ) := by
    rw [qpToRat_qpSub (qpMul_den_ne_zero hmHi hq) one_ne_zero, qpToRat_qpMul,
      qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast]
    simp
  have hdTau_rat : qpToRat (qpMax (qpAbs (qpSub (qpMul (qpOfRat tau_lo) (q, 1)) (p, 1)))
      (qpAbs (qpSub (qpMul (qpOfRat tau_hi) (q, 1)) (p, 1)))) =
      max |tau_lo * (q : ℚ) - (p : ℚ)| |tau_hi * (q : ℚ) - (p : ℚ)| := by
    rw [qpToRat_qpMax haTauLo haTauHi, qpToRat_qpAbs, qpToRat_qpAbs,
      qpToRat_qpSub (qpMul_den_ne_zero htLo hq) one_ne_zero,
      qpToRat_qpSub (qpMul_den_ne_zero htHi hq) one_ne_zero, qpToRat_qpMul, qpToRat_qpMul,
      qpToRat_qpOfRat, qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast]
    simp
  have hdMu_rat : qpToRat (if qpLe (0, 1) (qpMul sLo sHi) = true
      then qpMin (qpAbs sLo) (qpAbs sHi) else (0, 1)) =
      if 0 ≤ (mu_lo * (q : ℚ) - (m : ℚ)) * (mu_hi * (q : ℚ) - (m : ℚ)) then
        min |mu_lo * (q : ℚ) - (m : ℚ)| |mu_hi * (q : ℚ) - (m : ℚ)|
      else 0 := by
    have hsign_iff : qpLe (0, 1) (qpMul sLo sHi) = true ↔
        0 ≤ (mu_lo * (q : ℚ) - (m : ℚ)) * (mu_hi * (q : ℚ) - (m : ℚ)) := by
      rw [qpLe_iff one_ne_zero (qpMul_den_ne_zero hsLo_den hsHi_den), qpToRat_qpMul,
        hsLo_rat, hsHi_rat, qpToRat_intCast]
      simp only [Int.cast_zero]
    by_cases hsign : qpLe (0, 1) (qpMul sLo sHi) = true
    · rw [ite_eq_left hsign, ite_eq_left (hsign_iff.mp hsign)]
      have haLo : (qpAbs sLo).2 ≠ 0 := hsLo_den
      have haHi : (qpAbs sHi).2 ≠ 0 := hsHi_den
      rw [qpToRat_qpMin haLo haHi, qpToRat_qpAbs, qpToRat_qpAbs, hsLo_rat, hsHi_rat]
    · rw [ite_eq_right hsign, ite_eq_right (mt hsign_iff.mpr hsign), qpToRat_intCast]
      simp
  have heps_rat : qpToRat (qpSub (if qpLe (0, 1) (qpMul sLo sHi) = true
      then qpMin (qpAbs sLo) (qpAbs sHi) else (0, 1))
      (qpMul (qpOfRat M) (qpMax (qpAbs (qpSub (qpMul (qpOfRat tau_lo) (q, 1)) (p, 1)))
        (qpAbs (qpSub (qpMul (qpOfRat tau_hi) (q, 1)) (p, 1)))))) =
      (if 0 ≤ (mu_lo * (q : ℚ) - (m : ℚ)) * (mu_hi * (q : ℚ) - (m : ℚ)) then
        min |mu_lo * (q : ℚ) - (m : ℚ)| |mu_hi * (q : ℚ) - (m : ℚ)|
      else 0) - M * max |tau_lo * (q : ℚ) - (p : ℚ)| |tau_hi * (q : ℚ) - (p : ℚ)| := by
    rw [qpToRat_qpSub hdMu_den (qpMul_den_ne_zero hm hdTau_den), hdMu_rat, qpToRat_qpMul,
      hdTau_rat, qpToRat_qpOfRat]
  have harg_rat : qpToRat (qpDiv (qpMul (qpOfRat A_hi) (q, 1))
      (qpSub (if qpLe (0, 1) (qpMul sLo sHi) = true
        then qpMin (qpAbs sLo) (qpAbs sHi) else (0, 1))
        (qpMul (qpOfRat M) (qpMax (qpAbs (qpSub (qpMul (qpOfRat tau_lo) (q, 1)) (p, 1)))
          (qpAbs (qpSub (qpMul (qpOfRat tau_hi) (q, 1)) (p, 1))))))) =
      A_hi * (q : ℚ) /
        ((if 0 ≤ (mu_lo * (q : ℚ) - (m : ℚ)) * (mu_hi * (q : ℚ) - (m : ℚ)) then
          min |mu_lo * (q : ℚ) - (m : ℚ)| |mu_hi * (q : ℚ) - (m : ℚ)|
        else 0) - M * max |tau_lo * (q : ℚ) - (p : ℚ)| |tau_hi * (q : ℚ) - (p : ℚ)|) := by
    rw [qpToRat_qpDiv (qpMul_den_ne_zero ha hq) heps_den, qpToRat_qpMul, heps_rat,
      qpToRat_qpOfRat, qpToRat_intCast]
    simp
  rw [harg_rat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  rw [qpLt_iff one_ne_zero ha, qpLt_iff one_ne_zero hc, qpLe_iff one_ne_zero hm,
    qpLe_iff htLo htHi, qpLe_iff hmLo hmHi,
    qpLe_iff (qpSub_den_ne_zero (qpMul_den_ne_zero hmHi hq) (qpMul_den_ne_zero hmLo hq))
      (by decide : (1, 2).2 ≠ 0),
    qpLt_iff (show (qpAbs sLo).2 ≠ 0 from hsLo_den) (by decide : (1, 2).2 ≠ 0),
    qpLt_iff (show (qpAbs sHi).2 ≠ 0 from hsHi_den) (by decide : (1, 2).2 ≠ 0),
    qpLt_iff one_ne_zero heps_den, qpLe_iff one_ne_zero hT,
    qpLt_iff one_ne_zero (qpOfRat_den_ne_zero _),
    qpLt_iff (qpOfRat_den_ne_zero _) (qpMul_den_ne_zero hT (qpOfRat_den_ne_zero _)),
    heps_rat, qpToRat_qpAbs, qpToRat_qpAbs, hsLo_rat, hsHi_rat,
    qpToRat_qpSub (qpMul_den_ne_zero hmHi hq) (qpMul_den_ne_zero hmLo hq),
    qpToRat_qpMul, qpToRat_qpMul, qpToRat_qpMul]
  simp only [decide_eq_true_iff, qpToRat_qpOfRat]
  have h12 : qpToRat (1, 2) = 1 / 2 := by rw [qpToRat_def, Rat.mkRat_eq_div]; simp
  have h01 : qpToRat (0, 1) = 0 := by simp [qpToRat_intCast]
  have h11 : qpToRat (1, 1) = 1 := by simp [qpToRat_intCast]
  have hq1 : qpToRat (q, 1) = (q : ℚ) := by simp [qpToRat_intCast]
  rw [h12, h01, h11, hq1]
  tauto

private lemma abs_sub_le_max_of_mem_Icc {a b x p : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    |x - p| ≤ max |a - p| |b - p| :=
  abs_le.mpr ⟨by linarith [neg_le_abs (a - p), le_max_left |a - p| |b - p|],
    by linarith [le_abs_self (b - p), le_max_right |a - p| |b - p|]⟩

private lemma min_abs_sub_le_of_mem_Icc {a b x m : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    (if 0 ≤ (a - m) * (b - m) then min |a - m| |b - m| else 0) ≤ |x - m| := by
  split_ifs with hsign
  · rcases lt_trichotomy (a - m) 0 with ha_neg | ha_zero | ha_pos
    · have hb : b - m ≤ 0 := by nlinarith
      have hx : x - m ≤ 0 := by linarith
      rw [abs_of_nonpos hb, abs_of_nonpos hx]
      exact (min_le_right _ _).trans (by linarith)
    · have ha_abs : |a - m| = 0 := by rw [ha_zero, abs_zero]
      exact (min_le_left _ _).trans (ha_abs ▸ abs_nonneg _)
    · have hb : 0 ≤ b - m := by linarith
      have hx : 0 ≤ x - m := by linarith
      rw [abs_of_nonneg ha_pos.le, abs_of_nonneg hx]
      exact (min_le_left _ _).trans (by linarith)
  · exact abs_nonneg _

/-- Soundness of `verifyDujellaPetho`: if
`verifyDujellaPetho A_hi C_lo tau_lo tau_hi mu_lo mu_hi M q T` evaluates to `true`, then no integers
$0 \le r \le M$, $s \in \mathbb{Z}$, and real $t \ge T$ can satisfy
$|r\tau - s + \mu| < A C^{-t}$. -/
theorem not_exists_of_verifyDujellaPetho
    {A_hi C_lo tau_lo tau_hi mu_lo mu_hi M : ℚ} {q : ℕ} {T : ℚ}
    (hv : verifyDujellaPetho A_hi C_lo tau_lo tau_hi mu_lo mu_hi M q T = true)
    {A C τ μ t : ℝ} (hA : A ≤ A_hi) (hC : (C_lo : ℝ) ≤ C)
    (hτ_lo : (tau_lo : ℝ) ≤ τ) (hτ_hi : τ ≤ (tau_hi : ℝ))
    (hμ_lo : (mu_lo : ℝ) ≤ μ) (hμ_hi : μ ≤ (mu_hi : ℝ))
    {r s : ℤ} (hr0 : 0 ≤ r) (hrM : (r : ℝ) ≤ M) (ht : (T : ℝ) ≤ t) :
    ¬ (|(r : ℝ) * τ - (s : ℝ) + μ| < A * C ^ (-t)) := by
  rw [verifyDujellaPetho_def, Bool.and_eq_true, decide_eq_true_iff] at hv
  rcases hv with ⟨⟨hA_pos, hC_gt1, hM_nonneg, hq_ge1, _, _, _, hmu_lo_lt, hmu_hi_lt, heps_pos,
    hT_nonneg⟩, hlog_dec⟩
  set qQ : ℚ := (q : ℚ)
  set p : ℤ := round ((tau_lo + tau_hi) * qQ / 2)
  set dTau_hi : ℚ := max |tau_lo * qQ - (p : ℚ)| |tau_hi * qQ - (p : ℚ)|
  set m : ℤ := round ((mu_lo + mu_hi) * qQ / 2)
  set dMu_lo : ℚ :=
    if 0 ≤ (mu_lo * qQ - (m : ℚ)) * (mu_hi * qQ - (m : ℚ)) then
      min |mu_lo * qQ - (m : ℚ)| |mu_hi * qQ - (m : ℚ)|
    else 0
  set eps_lo : ℚ := dMu_lo - M * dTau_hi
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have htau_bound : |τ * (q : ℝ) - (p : ℝ)| ≤ (dTau_hi : ℝ) := by
    have hle := abs_sub_le_max_of_mem_Icc (mul_le_mul_of_nonneg_right hτ_lo hqR_pos.le)
      (mul_le_mul_of_nonneg_right hτ_hi hqR_pos.le) (p := (p : ℝ))
    convert hle using 1; dsimp only [dTau_hi, qQ]; push_cast; rfl
  have hmu_loR : |(mu_lo : ℝ) * (q : ℝ) - (m : ℝ)| < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hmu_lo_lt; push_cast at h; exact h
  have hmu_hiR : |(mu_hi : ℝ) * (q : ℝ) - (m : ℝ)| < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hmu_hi_lt; push_cast at h; exact h
  have hmu_upper : |μ * (q : ℝ) - (m : ℝ)| < 1 / 2 :=
    lt_of_le_of_lt (abs_sub_le_max_of_mem_Icc (mul_le_mul_of_nonneg_right hμ_lo hqR_pos.le)
      (mul_le_mul_of_nonneg_right hμ_hi hqR_pos.le) (p := (m : ℝ))) (max_lt hmu_loR hmu_hiR)
  have hmu_lower : (dMu_lo : ℝ) ≤ |μ * (q : ℝ) - (m : ℝ)| := by
    have hle := min_abs_sub_le_of_mem_Icc (mul_le_mul_of_nonneg_right hμ_lo hqR_pos.le)
      (mul_le_mul_of_nonneg_right hμ_hi hqR_pos.le) (m := (m : ℝ))
    have hsign_iff : (0 : ℚ) ≤ (mu_lo * qQ - (m : ℚ)) * (mu_hi * qQ - (m : ℚ)) ↔
        (0 : ℝ) ≤ ((mu_lo : ℝ) * (q : ℝ) - (m : ℝ)) * ((mu_hi : ℝ) * (q : ℝ) - (m : ℝ)) := by
      dsimp only [qQ]
      exact_mod_cast Iff.rfl
    dsimp only [dMu_lo]
    by_cases hsign : (0 : ℚ) ≤ (mu_lo * qQ - (m : ℚ)) * (mu_hi * qQ - (m : ℚ))
    · rw [ite_eq_left hsign]
      rw [ite_eq_left (hsign_iff.mp hsign)] at hle
      dsimp only [qQ]; push_cast; exact hle
    · rw [ite_eq_right hsign, Rat.cast_zero]; exact abs_nonneg _
  have hrdTau : |(r : ℝ) * (τ * (q : ℝ) - (p : ℝ))| ≤ (M : ℝ) * (dTau_hi : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Int.cast_nonneg hr0)]
    exact mul_le_mul hrM htau_bound (abs_nonneg _) (Rat.cast_nonneg.mpr hM_nonneg)
  set K : ℤ := r * p - (q : ℤ) * s + m
  have hident : (q : ℝ) * ((r : ℝ) * τ - (s : ℝ) + μ) =
      (K : ℝ) + (μ * (q : ℝ) - (m : ℝ)) + (r : ℝ) * (τ * (q : ℝ) - (p : ℝ)) := by
    dsimp only [K]; push_cast; ring
  have hq_abs_ge : (eps_lo : ℝ) ≤ (q : ℝ) * |(r : ℝ) * τ - (s : ℝ) + μ| := by
    rw [← abs_of_pos hqR_pos, ← abs_mul, hident]
    have heps_cast : (eps_lo : ℝ) = (dMu_lo : ℝ) - (M : ℝ) * (dTau_hi : ℝ) := by
      dsimp only [eps_lo]; push_cast; rfl
    rw [heps_cast]
    by_cases hK : K = 0
    · rw [hK, Int.cast_zero, zero_add]
      have hrev := abs_sub_abs_le_abs_add (μ * (q : ℝ) - (m : ℝ))
        ((r : ℝ) * (τ * (q : ℝ) - (p : ℝ)))
      linarith
    · have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK
      have h1 := abs_add_le ((K : ℝ) + (μ * (q : ℝ) - (m : ℝ)) +
        (r : ℝ) * (τ * (q : ℝ) - (p : ℝ))) (-(μ * (q : ℝ) - (m : ℝ)) -
        (r : ℝ) * (τ * (q : ℝ) - (p : ℝ)))
      have h2 := abs_add_le (-(μ * (q : ℝ) - (m : ℝ))) (-((r : ℝ) * (τ * (q : ℝ) - (p : ℝ))))
      simp only [abs_neg] at h2
      have hsum : (K : ℝ) + (μ * (q : ℝ) - (m : ℝ)) + (r : ℝ) * (τ * (q : ℝ) - (p : ℝ)) +
          (-(μ * (q : ℝ) - (m : ℝ)) - (r : ℝ) * (τ * (q : ℝ) - (p : ℝ))) = (K : ℝ) := by ring
      rw [hsum, sub_eq_add_neg (-(μ * (q : ℝ) - (m : ℝ)))] at h1
      linarith
  intro hlt
  have hepsR_pos : (0 : ℝ) < (eps_lo : ℝ) := Rat.cast_pos.mpr heps_pos
  have hC1 : (1 : ℝ) < C := lt_of_lt_of_le (by exact_mod_cast hC_gt1) hC
  have hCpos : 0 < C := zero_lt_one.trans hC1
  have hCt_pos : 0 < C ^ t := Real.rpow_pos_of_pos hCpos t
  have hstep12 : (eps_lo : ℝ) < (q : ℝ) * ((A_hi : ℝ) * C ^ (-t)) :=
    (lt_of_le_of_lt hq_abs_ge (mul_lt_mul_of_pos_left hlt hqR_pos)).trans_le
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hCpos.le _)) hqR_pos.le)
  have hstep3 : C ^ t < ((A_hi * qQ / eps_lo : ℚ) : ℝ) := by
    have hmul : (eps_lo : ℝ) * C ^ t < (q : ℝ) * (A_hi : ℝ) := by
      calc
        (eps_lo : ℝ) * C ^ t < (q : ℝ) * ((A_hi : ℝ) * C ^ (-t)) * C ^ t :=
          mul_lt_mul_of_pos_right hstep12 hCt_pos
        _ = (q : ℝ) * (A_hi : ℝ) * (C ^ (-t) * C ^ t) := by ring
        _ = (q : ℝ) * (A_hi : ℝ) := by
          rw [Real.rpow_neg hCpos.le, inv_mul_cancel₀ hCt_pos.ne', mul_one]
    have hdiv : C ^ t < (A_hi : ℝ) * (q : ℝ) / (eps_lo : ℝ) := by
      rw [lt_div_iff₀ hepsR_pos]; linarith
    convert hdiv using 1; dsimp only [qQ]; push_cast; rfl
  have hlog_step : t * Real.log C < Real.log ((A_hi * qQ / eps_lo : ℚ) : ℝ) := by
    rw [← Real.log_rpow hCpos t]; exact Real.log_lt_log hCt_pos hstep3
  rw [decide_eq_true_iff] at hlog_dec
  rcases hlog_dec with ⟨hlogC_pos, hlog_lt⟩
  have hqQ_pos : 0 < qQ := Nat.cast_pos.mpr (by omega : 0 < q)
  have hiv_arg := (mem_logRatInterval (div_pos (mul_pos hA_pos hqQ_pos) heps_pos)).2
  have hiv_C := (mem_logRatInterval (zero_lt_one.trans hC_gt1)).1
  have hlogC_le : ((logRatInterval C_lo).1 : ℝ) ≤ Real.log C :=
    hiv_C.trans (Real.log_le_log (by exact_mod_cast (zero_lt_one.trans hC_gt1)) hC)
  have hT_le_t : (T : ℝ) * ((logRatInterval C_lo).1 : ℝ) ≤ t * Real.log C :=
    (mul_le_mul_of_nonneg_right ht (Rat.cast_nonneg.mpr hlogC_pos.le)).trans
      (mul_le_mul_of_nonneg_left hlogC_le ((Rat.cast_nonneg.mpr hT_nonneg).trans ht))
  have hlog_ltR : ((logRatInterval (A_hi * qQ / eps_lo)).2 : ℝ) <
      (T : ℝ) * ((logRatInterval C_lo).1 : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hlog_lt
    push_cast at h
    exact h
  exact lt_asymm (lt_of_lt_of_le (lt_of_le_of_lt hT_le_t hlog_step) hiv_arg) hlog_ltR

/-- Integer-exponent variant of `not_exists_of_verifyDujellaPetho` for $C^{-(t : \mathbb{Z})}$. -/
theorem not_exists_zpow_of_verifyDujellaPetho
    {A_hi C_lo tau_lo tau_hi mu_lo mu_hi M : ℚ} {q : ℕ} {T : ℚ}
    (hv : verifyDujellaPetho A_hi C_lo tau_lo tau_hi mu_lo mu_hi M q T = true)
    {A C τ μ : ℝ} (hA : A ≤ A_hi) (hC : (C_lo : ℝ) ≤ C)
    (hτ_lo : (tau_lo : ℝ) ≤ τ) (hτ_hi : τ ≤ (tau_hi : ℝ))
    (hμ_lo : (mu_lo : ℝ) ≤ μ) (hμ_hi : μ ≤ (mu_hi : ℝ))
    {r s t : ℤ} (hr0 : 0 ≤ r) (hrM : (r : ℝ) ≤ M) (ht : (T : ℝ) ≤ (t : ℝ)) :
    ¬ (|(r : ℝ) * τ - (s : ℝ) + μ| < A * C ^ (-t)) := by
  have hmain := not_exists_of_verifyDujellaPetho hv hA hC hτ_lo hτ_hi hμ_lo hμ_hi
    (s := s) hr0 hrM ht
  rwa [← Real.rpow_intCast C (-t), Int.cast_neg]

end Papers.arxiv_2307_03919
