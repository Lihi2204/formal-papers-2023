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

public import Papers.arxiv_2307_03919.LogTaylor

import Mathlib.Tactic

/-!
# Computable Rational Interval Logarithm Engine

Kernel-verifiable rational interval logarithm engine `logRatInterval` and `logIntervalOfRatBounds`
with soundness proofs `mem_logRatInterval` and `mem_logIntervalOfRatBounds` for
`arXiv:2307.03919`.

## Main declarations

- `pow2Rat`, `pow2Rat_def`, `logScaleTable`, `logScaleTable_def`, `logRatInterval`,
  `logRatInterval_def`, `mem_logRatInterval`, `logIntervalOfRatBounds`,
  `logIntervalOfRatBounds_def`, `mem_logIntervalOfRatBounds`

## Source correspondence

Supports the numerical logarithm enclosures and Diophantine reduction bounds in
`arXiv:2307.03919` (`Sections 2 and 3`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03919

open Finset

private lemma qpToRat_intCast (z : ℤ) : qpToRat (z, 1) = (z : ℚ) := by
  rw [qpToRat_def, Rat.mkRat_eq_div]; simp

/-- $85$-digit integer numerator lower bound for $\log 2$. -/
abbrev log2_85_num_lo : ℤ :=
  6931471805599453094172321214581765680755001343602552541206800094933936219696947156058
/-- $85$-digit integer numerator upper bound for $\log 2$. -/
abbrev log2_85_num_hi : ℤ :=
  6931471805599453094172321214581765680755001343602552541206800094933936219696947156060
/-- $85$-digit rational lower bound for $\log 2$. -/
abbrev log2_85_lo : ℚ :=
  mkRat log2_85_num_lo (10 ^ 85)
/-- $85$-digit rational upper bound for $\log 2$. -/
abbrev log2_85_hi : ℚ :=
  mkRat log2_85_num_hi (10 ^ 85)

/-- Fast integer power of $2$ in $\mathbb{Q}$. -/
abbrev pow2Rat (k : ℤ) : ℚ :=
  qpToRat (pow2QPair k)

private lemma pow2Rat_eq_zpow (k : ℤ) : pow2Rat k = (2 : ℚ) ^ k :=
  qpToRat_pow2QPair k

/-- Definitional formula for `pow2Rat`. -/
theorem pow2Rat_def (k : ℤ) :
    pow2Rat k =
      if 0 ≤ k then (((2 ^ k.toNat : ℕ) : ℤ) : ℚ)
      else (1 : ℚ) / (((2 ^ (-k).toNat : ℕ) : ℤ) : ℚ) := by
  rw [pow2Rat_eq_zpow]
  split_ifs with hk
  · push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg hk]
  · have hk_eq : k = -((-k).toNat : ℤ) := by omega
    conv_lhs => rw [hk_eq, zpow_neg, zpow_natCast, ← one_div]
    push_cast
    rfl

/-- Precomputed $85$-digit table of dyadic scaling ratios and $\log f$ integer bounds. -/
abbrev logScaleTableQP : List (QPair × ℤ × ℤ) :=
[
  ((3, 2),
   4054651081081643819780131154643491365719904234624941976140143241441006712489142512675,
   4054651081081643819780131154643491365719904234624941976140143241441006712489142512680),
  ((5, 4),
   2231435513142097557662950903098345033746010855480072136712878724873917437682683334180,
   2231435513142097557662950903098345033746010855480072136712878724873917437682683334188),
  ((9, 8),
   1177830356563834545387941094705217050684807125647331411073486387948077205281337869291,
   1177830356563834545387941094705217050684807125647331411073486387948077205281337869302),
  ((17, 16),
   606246218164348425806061320404202632862024751447237708145176999087180879221524184886,
   606246218164348425806061320404202632862024751447237708145176999087180879221524184887),
  ((33, 32),
   307716586667536883710282075967721640916967399588903563498619953010998072833721019193,
   307716586667536883710282075967721640916967399588903563498619953010998072833721019194),
  ((65, 64),
   155041865359652541508540460424468358778684928671933136076133451772819232138996503945,
   155041865359652541508540460424468358778684928671933136076133451772819232138996503946),
  ((129, 128),
   77821404420549489474629000611367636781258021825180880816195321065981133037323961701,
   77821404420549489474629000611367636781258021825180880816195321065981133037323961702),
  ((257, 256),
   38986404156573230139373430958429070107237541049028050776797502699872088637985516678,
   38986404156573230139373430958429070107237541049028050776797502699872088637985516679),
  ((513, 512),
   19512201312617494396740495318415385003497255250798866559231518812329839927717488822,
   19512201312617494396740495318415385003497255250798866559231518812329839927717488823),
  ((1025, 1024),
   9760859730554588959608249080171866726118343337845362377585982744003721240258791639,
   9760859730554588959608249080171866726118343337845362377585982744003721240258791640),
  ((2049, 2048),
   4881620795013511885370496926454098503176794270011750054142419477607331522632238541,
   4881620795013511885370496926454098503176794270011750054142419477607331522632238542),
  ((4097, 4096),
   2441108275273627091604790858234536994611642789295755204798851732656240694041403476,
   2441108275273627091604790858234536994611642789295755204798851732656240694041403477)]

/-- Precomputed $85$-digit rational enclosures `(f, lo, hi)` for $\log f$ at the dyadic scaling
ratios $f = \frac{2^{m+1} + 1}{2^{m+1} - 1} = 1 + 2^{-m}$ ($1 \le m \le 12$). -/
abbrev logScaleTable : List (ℚ × ℚ × ℚ) :=
  logScaleTableQP.map (fun e ↦ (qpToRat e.1, (e.2.1 : ℚ) / 10 ^ 85, (e.2.2 : ℚ) / 10 ^ 85))

/-- Definitional formula for `logScaleTable`. -/
theorem logScaleTable_def :
    logScaleTable =
      logScaleTableQP.map (fun e ↦ (qpToRat e.1, (e.2.1 : ℚ) / 10 ^ 85, (e.2.2 : ℚ) / 10 ^ 85)) :=
  rfl

private lemma rat_le_lincomb3 {q x y z : ℚ} {a b c : ℤ}
    (h : qpLe (qpOfRat q) (qpAdd (qpAdd (qpMul (a, 1) (qpOfRat x))
      (qpMul (b, 1) (qpOfRat y))) (qpMul (c, 1) (qpOfRat z))) = true) :
    q ≤ (a : ℚ) * x + (b : ℚ) * y + (c : ℚ) * z := by
  have hq := (qpLe_iff (qpOfRat_den_ne_zero q) (qpAdd_den_ne_zero
    (qpAdd_den_ne_zero (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero x))
      (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero y)))
    (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero z)))).mp h
  rw [qpToRat_qpOfRat, qpToRat_qpAdd (qpAdd_den_ne_zero (qpMul_den_ne_zero one_ne_zero
    (qpOfRat_den_ne_zero x)) (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero y)))
    (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero z)),
    qpToRat_qpAdd (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero x))
      (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero y)),
    qpToRat_qpMul, qpToRat_qpMul, qpToRat_qpMul, qpToRat_qpOfRat, qpToRat_qpOfRat,
    qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast, qpToRat_intCast] at hq
  exact hq

private lemma lincomb3_le_rat {q x y z : ℚ} {a b c : ℤ}
    (h : qpLe (qpAdd (qpAdd (qpMul (a, 1) (qpOfRat x))
      (qpMul (b, 1) (qpOfRat y))) (qpMul (c, 1) (qpOfRat z))) (qpOfRat q) = true) :
    (a : ℚ) * x + (b : ℚ) * y + (c : ℚ) * z ≤ q := by
  have hq := (qpLe_iff (qpAdd_den_ne_zero
    (qpAdd_den_ne_zero (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero x))
      (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero y)))
    (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero z))) (qpOfRat_den_ne_zero q)).mp h
  rw [qpToRat_qpOfRat, qpToRat_qpAdd (qpAdd_den_ne_zero (qpMul_den_ne_zero one_ne_zero
    (qpOfRat_den_ne_zero x)) (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero y)))
    (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero z)),
    qpToRat_qpAdd (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero x))
      (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero y)),
    qpToRat_qpMul, qpToRat_qpMul, qpToRat_qpMul, qpToRat_qpOfRat, qpToRat_qpOfRat,
    qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast, qpToRat_intCast] at hq
  exact hq

private lemma log2_85_bounds :
    (log2_85_lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (log2_85_hi : ℝ) := by
  have h1 : (log2_85_lo : ℝ) ≤
      7 * (atanh31_lo86 : ℝ) + 5 * (atanh49_lo86 : ℝ) + 3 * (atanh161_lo86 : ℝ) := by
    exact_mod_cast rat_le_lincomb3 (q := log2_85_lo) (a := 7) (b := 5) (c := 3)
      (x := atanh31_lo86) (y := atanh49_lo86) (z := atanh161_lo86) (by decide)
  have h2 : 7 * (atanh31_hi86 : ℝ) + 5 * (atanh49_hi86 : ℝ) + 3 * (atanh161_hi86 : ℝ) ≤
      (log2_85_hi : ℝ) := by
    exact_mod_cast lincomb3_le_rat (q := log2_85_hi) (a := 7) (b := 5) (c := 3)
      (x := atanh31_hi86) (y := atanh49_hi86) (z := atanh161_hi86) (by decide)
  rw [log_two_eq]
  exact ⟨by linarith [atanh31_bounds.1, atanh49_bounds.1, atanh161_bounds.1],
    by linarith [atanh31_bounds.2, atanh49_bounds.2, atanh161_bounds.2]⟩

private lemma log_combo_bounds (f : ℚ) (a b c : ℤ)
    (hlog : Real.log (f : ℝ) = a * Real.log ((32 / 30 : ℚ) : ℝ) +
      b * Real.log ((50 / 48 : ℚ) : ℝ) + c * Real.log ((162 / 160 : ℚ) : ℝ))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (lo hi : ℚ)
    (hlo : lo ≤ a * atanh31_lo86 + b * atanh49_lo86 + c * atanh161_lo86)
    (hhi : a * atanh31_hi86 + b * atanh49_hi86 + c * atanh161_hi86 ≤ hi) :
    (lo : ℝ) ≤ Real.log (f : ℝ) ∧ Real.log (f : ℝ) ≤ (hi : ℝ) := by
  have haR : (0 : ℝ) ≤ (a : ℝ) := Int.cast_nonneg ha
  have hbR : (0 : ℝ) ≤ (b : ℝ) := Int.cast_nonneg hb
  have hcR : (0 : ℝ) ≤ (c : ℝ) := Int.cast_nonneg hc
  have hloR : (lo : ℝ) ≤ (a : ℝ) * (atanh31_lo86 : ℝ) + (b : ℝ) * (atanh49_lo86 : ℝ) +
      (c : ℝ) * (atanh161_lo86 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hlo
    push_cast at h
    exact h
  have hhiR : (a : ℝ) * (atanh31_hi86 : ℝ) + (b : ℝ) * (atanh49_hi86 : ℝ) +
      (c : ℝ) * (atanh161_hi86 : ℝ) ≤ (hi : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hhi
    push_cast at h
    exact h
  have ha_lo := mul_le_mul_of_nonneg_left atanh31_bounds.1 haR
  have hb_lo := mul_le_mul_of_nonneg_left atanh49_bounds.1 hbR
  have hc_lo := mul_le_mul_of_nonneg_left atanh161_bounds.1 hcR
  have ha_hi := mul_le_mul_of_nonneg_left atanh31_bounds.2 haR
  have hb_hi := mul_le_mul_of_nonneg_left atanh49_bounds.2 hbR
  have hc_hi := mul_le_mul_of_nonneg_left atanh161_bounds.2 hcR
  rw [hlog]
  exact ⟨hloR.trans (add_le_add (add_le_add ha_lo hb_lo) hc_lo),
    (add_le_add (add_le_add ha_hi hb_hi) hc_hi).trans hhiR⟩

private lemma int_div_ten_pow85 (n : ℤ) : (n : ℚ) / 10 ^ 85 = mkRat n (10 ^ 85) := by
  rw [Rat.mkRat_eq_div]; push_cast; rfl

private lemma mem_logScaleTable :
    ∀ entry ∈ logScaleTable,
      (1 : ℚ) < entry.1 ∧
        (entry.2.1 : ℝ) ≤ Real.log (entry.1 : ℝ) ∧ Real.log (entry.1 : ℝ) ≤ (entry.2.2 : ℝ) := by
  intro entry hentry
  dsimp only [logScaleTable, logScaleTableQP] at hentry
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by rw [qpToRat_def]; norm_num, log_combo_bounds (qpToRat (3, 2)) 4 3 2 ?_
      (by omega) (by omega) (by omega) _ _
      (rat_le_lincomb3 (a := 4) (b := 3) (c := 2) (by dsimp only; rw [int_div_ten_pow85]; decide))
      (lincomb3_le_rat (a := 4) (b := 3) (c := 2) (by dsimp only; rw [int_div_ten_pow85]; decide))⟩
    have hid : ((qpToRat (3, 2) : ℚ) : ℝ) = (3 : ℝ) / 2 := by rw [qpToRat_def]; norm_num
    rw [hid, Real.log_div (by norm_num) (by norm_num), log_three_eq, log_two_eq]; ring
  · refine ⟨by rw [qpToRat_def]; norm_num, log_combo_bounds (qpToRat (5, 4)) 2 2 1 ?_
      (by omega) (by omega) (by omega) _ _
      (rat_le_lincomb3 (a := 2) (b := 2) (c := 1) (by dsimp only; rw [int_div_ten_pow85]; decide))
      (lincomb3_le_rat (a := 2) (b := 2) (c := 1) (by dsimp only; rw [int_div_ten_pow85]; decide))⟩
    have hid : ((qpToRat (5, 4) : ℚ) : ℝ) = (5 : ℝ) / 2 ^ 2 := by rw [qpToRat_def]; norm_num
    rw [hid, Real.log_div (by norm_num) (by norm_num), Real.log_pow, log_five_eq, log_two_eq]
    norm_num; ring
  · refine ⟨by rw [qpToRat_def]; norm_num, log_combo_bounds (qpToRat (9, 8)) 1 1 1 ?_
      (by omega) (by omega) (by omega) _ _
      (rat_le_lincomb3 (a := 1) (b := 1) (c := 1) (by dsimp only; rw [int_div_ten_pow85]; decide))
      (lincomb3_le_rat (a := 1) (b := 1) (c := 1) (by dsimp only; rw [int_div_ten_pow85]; decide))⟩
    have hid : ((qpToRat (9, 8) : ℚ) : ℝ) = (3 : ℝ) ^ 2 / 2 ^ 3 := by rw [qpToRat_def]; norm_num
    rw [hid, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow,
      log_three_eq, log_two_eq]; norm_num; ring
  · refine ⟨by rw [qpToRat_def]; norm_num, ?_⟩
    have hid : ((qpToRat (17, 16) : ℚ) : ℝ) =
        ((((33 : ℕ) + 1 : ℚ) / ((33 : ℕ) - 1 : ℚ) : ℚ) : ℝ) := by rw [qpToRat_def]; norm_num
    rw [hid]
    exact log_div_bounds_of_atanh 33 (by omega) _ _
      (by dsimp only; rw [int_div_ten_pow85]; decide)
      (by dsimp only; rw [int_div_ten_pow85]; decide)
  · refine ⟨by rw [qpToRat_def]; norm_num, ?_⟩
    have hid : ((qpToRat (33, 32) : ℚ) : ℝ) =
        ((((65 : ℕ) + 1 : ℚ) / ((65 : ℕ) - 1 : ℚ) : ℚ) : ℝ) := by rw [qpToRat_def]; norm_num
    rw [hid]
    exact log_div_bounds_of_atanh 65 (by omega) _ _
      (by dsimp only; rw [int_div_ten_pow85]; decide)
      (by dsimp only; rw [int_div_ten_pow85]; decide)
  · refine ⟨by rw [qpToRat_def]; norm_num, ?_⟩
    have hid : ((qpToRat (65, 64) : ℚ) : ℝ) =
        ((((129 : ℕ) + 1 : ℚ) / ((129 : ℕ) - 1 : ℚ) : ℚ) : ℝ) := by rw [qpToRat_def]; norm_num
    rw [hid]
    exact log_div_bounds_of_atanh 129 (by omega) _ _
      (by dsimp only; rw [int_div_ten_pow85]; decide)
      (by dsimp only; rw [int_div_ten_pow85]; decide)
  · refine ⟨by rw [qpToRat_def]; norm_num, ?_⟩
    have hid : ((qpToRat (129, 128) : ℚ) : ℝ) =
        ((((257 : ℕ) + 1 : ℚ) / ((257 : ℕ) - 1 : ℚ) : ℚ) : ℝ) := by rw [qpToRat_def]; norm_num
    rw [hid]
    exact log_div_bounds_of_atanh 257 (by omega) _ _
      (by dsimp only; rw [int_div_ten_pow85]; decide)
      (by dsimp only; rw [int_div_ten_pow85]; decide)
  · refine ⟨by rw [qpToRat_def]; norm_num, ?_⟩
    have hid : ((qpToRat (257, 256) : ℚ) : ℝ) =
        ((((513 : ℕ) + 1 : ℚ) / ((513 : ℕ) - 1 : ℚ) : ℚ) : ℝ) := by rw [qpToRat_def]; norm_num
    rw [hid]
    exact log_div_bounds_of_atanh 513 (by omega) _ _
      (by dsimp only; rw [int_div_ten_pow85]; decide)
      (by dsimp only; rw [int_div_ten_pow85]; decide)
  · refine ⟨by rw [qpToRat_def]; norm_num, ?_⟩
    have hid : ((qpToRat (513, 512) : ℚ) : ℝ) =
        ((((1025 : ℕ) + 1 : ℚ) / ((1025 : ℕ) - 1 : ℚ) : ℚ) : ℝ) := by rw [qpToRat_def]; norm_num
    rw [hid]
    exact log_div_bounds_of_atanh 1025 (by omega) _ _
      (by dsimp only; rw [int_div_ten_pow85]; decide)
      (by dsimp only; rw [int_div_ten_pow85]; decide)
  · refine ⟨by rw [qpToRat_def]; norm_num, ?_⟩
    have hid : ((qpToRat (1025, 1024) : ℚ) : ℝ) =
        ((((2049 : ℕ) + 1 : ℚ) / ((2049 : ℕ) - 1 : ℚ) : ℚ) : ℝ) := by rw [qpToRat_def]; norm_num
    rw [hid]
    exact log_div_bounds_of_atanh 2049 (by omega) _ _
      (by dsimp only; rw [int_div_ten_pow85]; decide)
      (by dsimp only; rw [int_div_ten_pow85]; decide)
  · refine ⟨by rw [qpToRat_def]; norm_num, ?_⟩
    have hid : ((qpToRat (2049, 2048) : ℚ) : ℝ) =
        ((((4097 : ℕ) + 1 : ℚ) / ((4097 : ℕ) - 1 : ℚ) : ℚ) : ℝ) := by rw [qpToRat_def]; norm_num
    rw [hid]
    exact log_div_bounds_of_atanh 4097 (by omega) _ _
      (by dsimp only; rw [int_div_ten_pow85]; decide)
      (by dsimp only; rw [int_div_ten_pow85]; decide)
  · refine ⟨by rw [qpToRat_def]; norm_num, ?_⟩
    have hid : ((qpToRat (4097, 4096) : ℚ) : ℝ) =
        ((((8193 : ℕ) + 1 : ℚ) / ((8193 : ℕ) - 1 : ℚ) : ℚ) : ℝ) := by rw [qpToRat_def]; norm_num
    rw [hid]
    exact log_div_bounds_of_atanh 8193 (by omega) _ _
      (by dsimp only; rw [int_div_ten_pow85]; decide)
      (by dsimp only; rw [int_div_ten_pow85]; decide)

/-- Computable rational interval `[lo, hi]` enclosing $\log r$ for $r > 0$ via dyadic scaling,
table reduction over `logScaleTable`, $2^{-288}$ grid clamping, and Horner evaluation of
`logOneAddLower 12` and `logOneAddUpper 12`. -/
@[expose] def logRatInterval (r : ℚ) : ℚ × ℚ :=
  if r ≤ 0 then (0, 0)
  else
    let k0 : ℤ := (bitLog2 r.num.natAbs r.num.natAbs : ℤ) - (bitLog2 r.den r.den : ℤ)
    let rQP := qpOfRat r
    let e : ℤ := if qpLe (pow2QPair k0) rQP then k0 else k0 - 1
    let cur0 := qpDiv rQP (pow2QPair e)
    let accLo0 : ℤ := if 0 ≤ e then e * log2_85_num_lo else e * log2_85_num_hi
    let accHi0 : ℤ := if 0 ≤ e then e * log2_85_num_hi else e * log2_85_num_lo
    let final := logScaleFoldQP logScaleTableQP cur0 accLo0 accHi0
    let S : ℕ := (2 ^ 144) * (2 ^ 144)
    let n : ℤ := qpFloor (qpMul final.1 (S, 1))
    let loQP := qpAdd (final.2.1, 10 ^ 85)
      (logOneAddHornerQP (qpSub (n, S) (1, 1)) 24 (0, 1))
    let hiQP := qpAdd (final.2.2, 10 ^ 85)
      (logOneAddHornerQP (qpSub (n + 1, S) (1, 1)) 25 (0, 1))
    (qpToRat loQP, qpToRat hiQP)

private lemma logOneAddHornerQP_den_ne_zero (x : QPair) (hx : x.2 ≠ 0) :
    ∀ (M : ℕ) (acc : QPair), acc.2 ≠ 0 → (logOneAddHornerQP x M acc).2 ≠ 0
  | 0, _, hacc => qpMul_den_ne_zero hx hacc
  | j + 1, _, hacc =>
    logOneAddHornerQP_den_ne_zero x hx j _
      (qpAdd_den_ne_zero (Nat.succ_ne_zero j) (qpMul_den_ne_zero hx hacc))

private lemma logOneAddHorner_eq_lower (N : ℕ) (x : ℚ) :
    logOneAddHorner x (2 * N) 0 = logOneAddLower N x := rfl

private lemma logOneAddHorner_eq_upper (N : ℕ) (x : ℚ) :
    logOneAddHorner x (2 * N + 1) 0 = logOneAddUpper N x := rfl

/-- Definitional formula for `logRatInterval`. -/
theorem logRatInterval_def (r : ℚ) :
    logRatInterval r =
      if r ≤ 0 then (0, 0)
      else
        let k0 : ℤ := (r.num.natAbs.log2 : ℤ) - (r.den.log2 : ℤ)
        let e : ℤ := if pow2Rat k0 ≤ r then k0 else k0 - 1
        let cur0 : ℚ := r / pow2Rat e
        let accLo0 : ℚ := if 0 ≤ e then e * log2_85_lo else e * log2_85_hi
        let accHi0 : ℚ := if 0 ≤ e then e * log2_85_hi else e * log2_85_lo
        let step : ℚ × ℚ × ℚ → ℚ × ℚ × ℚ → ℚ × ℚ × ℚ := fun st entry ↦
          if entry.1 ≤ st.1 then (st.1 / entry.1, st.2.1 + entry.2.1, st.2.2 + entry.2.2) else st
        let final := logScaleTable.foldl step (cur0, accLo0, accHi0)
        let S : ℕ := 2 ^ 288
        let n : ℤ := ⌊final.1 * (S : ℚ)⌋
        (final.2.1 + logOneAddHorner ((n : ℚ) / (S : ℚ) - 1) 24 0,
         final.2.2 + logOneAddHorner (((n + 1 : ℤ) : ℚ) / (S : ℚ) - 1) 25 0) := by
  dsimp only [logRatInterval]
  by_cases hr : r ≤ 0
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    have hk0 : (bitLog2 r.num.natAbs r.num.natAbs : ℤ) - (bitLog2 r.den r.den : ℤ) =
        (r.num.natAbs.log2 : ℤ) - (r.den.log2 : ℤ) := by
      rw [bitLog2_eq le_rfl, bitLog2_eq le_rfl]
    rw [hk0]
    set k0 : ℤ := (r.num.natAbs.log2 : ℤ) - (r.den.log2 : ℤ)
    have he : (if qpLe (pow2QPair k0) (qpOfRat r) = true then k0 else k0 - 1) =
        (if pow2Rat k0 ≤ r then k0 else k0 - 1) := by
      simp only [qpLe_iff (pow2QPair_den_ne_zero k0) (qpOfRat_den_ne_zero r), qpToRat_qpOfRat]
    rw [he]
    set e : ℤ := if pow2Rat k0 ≤ r then k0 else k0 - 1
    have hcur0_den : (qpDiv (qpOfRat r) (pow2QPair e)).2 ≠ 0 :=
      qpDiv_den_ne_zero (qpOfRat_den_ne_zero r)
    have hcur0_rat : qpToRat (qpDiv (qpOfRat r) (pow2QPair e)) = r / pow2Rat e := by
      rw [qpToRat_qpDiv (qpOfRat_den_ne_zero r) (pow2QPair_den_ne_zero e), qpToRat_qpOfRat]
    have haccLo : ((if 0 ≤ e then e * log2_85_num_lo else e * log2_85_num_hi : ℤ) : ℚ) / 10 ^ 85 =
        if 0 ≤ e then e * log2_85_lo else e * log2_85_hi := by
      split_ifs <;>
        (dsimp only [log2_85_lo, log2_85_hi]; rw [Rat.mkRat_eq_div, Int.cast_mul, mul_div_assoc];
          push_cast; norm_num)
    have haccHi : ((if 0 ≤ e then e * log2_85_num_hi else e * log2_85_num_lo : ℤ) : ℚ) / 10 ^ 85 =
        if 0 ≤ e then e * log2_85_hi else e * log2_85_lo := by
      split_ifs <;>
        (dsimp only [log2_85_lo, log2_85_hi]; rw [Rat.mkRat_eq_div, Int.cast_mul, mul_div_assoc];
          push_cast; norm_num)
    have htbl : ∀ entry ∈ logScaleTableQP, entry.1.2 ≠ 0 := by
      intro entry hentry
      dsimp only [logScaleTableQP] at hentry
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
      rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    have hfold := logScaleFoldQP_eq logScaleTableQP htbl (qpDiv (qpOfRat r) (pow2QPair e))
      hcur0_den (if 0 ≤ e then e * log2_85_num_lo else e * log2_85_num_hi)
      (if 0 ≤ e then e * log2_85_num_hi else e * log2_85_num_lo) (10 ^ 85)
    dsimp only at hfold
    rw [hcur0_rat, haccLo, haccHi] at hfold
    rcases hfold with ⟨_, hfin_rat, hfin_lo, hfin_hi⟩
    set S : ℕ := (2 ^ 144) * (2 ^ 144)
    have hS_nat : S = 2 ^ 288 := by simp only [S, ← pow_add]
    have hS_eq : (S : ℚ) = ((2 ^ 288 : ℕ) : ℚ) := congrArg Nat.cast hS_nat
    have hS_ne : S ≠ 0 := by positivity
    have hn_eq : qpFloor (qpMul (logScaleFoldQP logScaleTableQP (qpDiv (qpOfRat r) (pow2QPair e))
        (if 0 ≤ e then e * log2_85_num_lo else e * log2_85_num_hi)
        (if 0 ≤ e then e * log2_85_num_hi else e * log2_85_num_lo)).1 (S, 1)) =
        ⌊(logScaleTable.foldl (fun (st : ℚ × ℚ × ℚ) (entry : ℚ × ℚ × ℚ) ↦
          if entry.1 ≤ st.1 then (st.1 / entry.1, st.2.1 + entry.2.1, st.2.2 + entry.2.2) else st)
          (r / pow2Rat e, if 0 ≤ e then e * log2_85_lo else e * log2_85_hi,
            if 0 ≤ e then e * log2_85_hi else e * log2_85_lo)).1 * ((2 ^ 288 : ℕ) : ℚ)⌋ := by
      rw [qpFloor_eq, qpToRat_qpMul, hfin_rat, qpToRat_intCast, Int.cast_natCast, hS_eq]
    rw [hn_eq]
    set finalQ := logScaleTable.foldl (fun (st : ℚ × ℚ × ℚ) (entry : ℚ × ℚ × ℚ) ↦
      if entry.1 ≤ st.1 then (st.1 / entry.1, st.2.1 + entry.2.1, st.2.2 + entry.2.2) else st)
      (r / pow2Rat e, if 0 ≤ e then e * log2_85_lo else e * log2_85_hi,
        if 0 ≤ e then e * log2_85_hi else e * log2_85_lo)
    set n : ℤ := ⌊finalQ.1 * ((2 ^ 288 : ℕ) : ℚ)⌋
    have hd85 : (10 ^ 85 : ℕ) ≠ 0 := by positivity
    have hxLo_den : (qpSub (n, S) (1, 1)).2 ≠ 0 := qpSub_den_ne_zero hS_ne one_ne_zero
    have hxHi_den : (qpSub (n + 1, S) (1, 1)).2 ≠ 0 := qpSub_den_ne_zero hS_ne one_ne_zero
    have hhLo_den : (logOneAddHornerQP (qpSub (n, S) (1, 1)) 24 (0, 1)).2 ≠ 0 :=
      logOneAddHornerQP_den_ne_zero _ hxLo_den 24 (0, 1) one_ne_zero
    have hhHi_den : (logOneAddHornerQP (qpSub (n + 1, S) (1, 1)) 25 (0, 1)).2 ≠ 0 :=
      logOneAddHornerQP_den_ne_zero _ hxHi_den 25 (0, 1) one_ne_zero
    ext
    · dsimp only
      rw [qpToRat_qpAdd hd85 hhLo_den, qpToRat_logOneAddHornerQP _ hxLo_den 24 (0, 1) one_ne_zero]
      have h1 : qpToRat ((logScaleFoldQP logScaleTableQP (qpDiv (qpOfRat r) (pow2QPair e))
          (if 0 ≤ e then e * log2_85_num_lo else e * log2_85_num_hi)
          (if 0 ≤ e then e * log2_85_num_hi else e * log2_85_num_lo)).2.1, 10 ^ 85) =
          finalQ.2.1 := by
        rw [qpToRat_def, Rat.mkRat_eq_div]; push_cast; exact hfin_lo
      have h2 : qpToRat (qpSub (n, S) (1, 1)) = (n : ℚ) / ((2 ^ 288 : ℕ) : ℚ) - 1 := by
        rw [qpToRat_qpSub hS_ne one_ne_zero, qpToRat_intCast, qpToRat_def, Rat.mkRat_eq_div,
          Int.cast_one, hS_eq]
      rw [h1, h2, logOneAddHorner_eq_lower 12, logOneAddLower_def, qpToRat_intCast]
      simp only [Int.cast_zero, mul_zero, add_zero]
    · dsimp only
      rw [qpToRat_qpAdd hd85 hhHi_den, qpToRat_logOneAddHornerQP _ hxHi_den 25 (0, 1) one_ne_zero]
      have h1 : qpToRat ((logScaleFoldQP logScaleTableQP (qpDiv (qpOfRat r) (pow2QPair e))
          (if 0 ≤ e then e * log2_85_num_lo else e * log2_85_num_hi)
          (if 0 ≤ e then e * log2_85_num_hi else e * log2_85_num_lo)).2.2, 10 ^ 85) =
          finalQ.2.2 := by
        rw [qpToRat_def, Rat.mkRat_eq_div]; push_cast; exact hfin_hi
      have h2 : qpToRat (qpSub (n + 1, S) (1, 1)) =
          ((n + 1 : ℤ) : ℚ) / ((2 ^ 288 : ℕ) : ℚ) - 1 := by
        rw [qpToRat_qpSub hS_ne one_ne_zero, qpToRat_intCast, qpToRat_def, Rat.mkRat_eq_div,
          Int.cast_one, hS_eq]
      rw [h1, h2, logOneAddHorner_eq_upper 12, logOneAddUpper_def, qpToRat_intCast]
      simp only [Int.cast_zero, mul_zero, add_zero]

private lemma two_zpow_le_of_pos {r : ℚ} (hr : 0 < r) :
    let k0 : ℤ := (r.num.natAbs.log2 : ℤ) - (r.den.log2 : ℤ)
    let e : ℤ := if pow2Rat k0 ≤ r then k0 else k0 - 1
    pow2Rat e ≤ r := by
  intro k0 e
  by_cases hk0 : pow2Rat k0 ≤ r
  · simp [e, hk0]
  · dsimp only [e]
    rw [ite_eq_right hk0, pow2Rat_eq_zpow]
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
    have ha : 2 ^ r.num.natAbs.log2 ≤ r.num.natAbs :=
      Nat.log2_self_le (Int.natAbs_ne_zero.mpr hnum_pos.ne')
    have hb : r.den < 2 ^ (r.den.log2 + 1) := Nat.lt_log2_self
    have hr_eq : r = (r.num.natAbs : ℚ) / (r.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den r, ← abs_of_pos hnum_pos, Int.abs_eq_natAbs]
      rfl
    conv_rhs => rw [hr_eq]
    have hdiv : ((2 : ℚ) ^ r.num.natAbs.log2) / ((2 : ℚ) ^ (r.den.log2 + 1)) ≤
        (r.num.natAbs : ℚ) / (r.den : ℚ) :=
      div_le_div₀ (by positivity) (by exact_mod_cast ha) (by positivity) (by exact_mod_cast hb.le)
    refine le_trans (le_of_eq ?_) hdiv
    have hsub : k0 - 1 = (r.num.natAbs.log2 : ℤ) - ((r.den.log2 + 1 : ℕ) : ℤ) := by
      simp only [k0]; push_cast; ring
    rw [hsub, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]

private lemma foldl_logScaleTable_invariant (rLog : ℝ)
    (l : List (ℚ × ℚ × ℚ))
    (hl : ∀ entry ∈ l, (1 : ℚ) < entry.1 ∧
      (entry.2.1 : ℝ) ≤ Real.log (entry.1 : ℝ) ∧ Real.log (entry.1 : ℝ) ≤ (entry.2.2 : ℝ))
    (st : ℚ × ℚ × ℚ)
    (hst : 1 ≤ st.1 ∧ (st.2.1 : ℝ) + Real.log (st.1 : ℝ) ≤ rLog ∧
      rLog ≤ (st.2.2 : ℝ) + Real.log (st.1 : ℝ)) :
    let step : ℚ × ℚ × ℚ → ℚ × ℚ × ℚ → ℚ × ℚ × ℚ := fun s entry ↦
      if entry.1 ≤ s.1 then (s.1 / entry.1, s.2.1 + entry.2.1, s.2.2 + entry.2.2) else s
    let res := l.foldl step st
    1 ≤ res.1 ∧ (res.2.1 : ℝ) + Real.log (res.1 : ℝ) ≤ rLog ∧
      rLog ≤ (res.2.2 : ℝ) + Real.log (res.1 : ℝ) := by
  induction l generalizing st with
  | nil => exact hst
  | cons entry tl ih =>
    simp only [List.foldl_cons]
    have hentry := hl entry List.mem_cons_self
    have htl : ∀ e ∈ tl, (1 : ℚ) < e.1 ∧
        (e.2.1 : ℝ) ≤ Real.log (e.1 : ℝ) ∧ Real.log (e.1 : ℝ) ≤ (e.2.2 : ℝ) :=
      fun e he ↦ hl e (List.mem_cons_of_mem entry he)
    by_cases hle : entry.1 ≤ st.1
    · simp only [hle, ↓reduceIte]
      have hfpos : (0 : ℝ) < (entry.1 : ℝ) := by
        exact_mod_cast (by linarith [hentry.1] : 0 < entry.1)
      have hcurpos : (0 : ℝ) < (st.1 : ℝ) := by
        exact_mod_cast (by linarith [hst.1] : 0 < st.1)
      refine ih htl _ ⟨(one_le_div (by linarith [hentry.1])).mpr hle, ?_, ?_⟩
      · push_cast; rw [Real.log_div hcurpos.ne' hfpos.ne']; linarith [hentry.2.1, hst.2.1]
      · push_cast; rw [Real.log_div hcurpos.ne' hfpos.ne']; linarith [hentry.2.2, hst.2.2]
    · simp only [hle, ↓reduceIte]; exact ih htl st hst

/-- For any positive rational $r > 0$, $\log r$ lies in the certified interval returned by
`logRatInterval r`. -/
theorem mem_logRatInterval {r : ℚ} (hr : 0 < r) :
    ((logRatInterval r).1 : ℝ) ≤ Real.log r ∧ Real.log r ≤ ((logRatInterval r).2 : ℝ) := by
  rw [logRatInterval_def, ite_eq_right (not_le_of_gt hr)]; dsimp only
  set k0 : ℤ := (r.num.natAbs.log2 : ℤ) - (r.den.log2 : ℤ)
  set e : ℤ := if pow2Rat k0 ≤ r then k0 else k0 - 1
  set cur0 : ℚ := r / pow2Rat e
  set accLo0 : ℚ := if 0 ≤ e then e * log2_85_lo else e * log2_85_hi
  set accHi0 : ℚ := if 0 ≤ e then e * log2_85_hi else e * log2_85_lo
  have hcur0_ge : 1 ≤ cur0 :=
    (one_le_div (by rw [pow2Rat_eq_zpow]; positivity)).mpr (two_zpow_le_of_pos hr)
  have hrR : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hlog_cur0 : Real.log (cur0 : ℝ) = Real.log (r : ℝ) - (e : ℝ) * Real.log 2 := by
    have hcur0_eq : (cur0 : ℝ) = (r : ℝ) / (2 : ℝ) ^ e := by
      simp only [cur0, pow2Rat_eq_zpow]; push_cast; rfl
    rw [hcur0_eq, Real.log_div hrR.ne' (zpow_ne_zero e two_ne_zero), Real.log_zpow]
  have hl2 := log2_85_bounds
  have haccLo0 : (accLo0 : ℝ) ≤ (e : ℝ) * Real.log 2 := by
    by_cases he0 : 0 ≤ e
    · simp only [accLo0, he0, ↓reduceIte]; push_cast
      exact mul_le_mul_of_nonneg_left hl2.1 (Int.cast_nonneg he0)
    · simp only [accLo0, he0, ↓reduceIte]; push_cast
      exact mul_le_mul_of_nonpos_left hl2.2 (Int.cast_nonpos.mpr (le_of_not_ge he0))
  have haccHi0 : (e : ℝ) * Real.log 2 ≤ (accHi0 : ℝ) := by
    by_cases he0 : 0 ≤ e
    · simp only [accHi0, he0, ↓reduceIte]; push_cast
      exact mul_le_mul_of_nonneg_left hl2.2 (Int.cast_nonneg he0)
    · simp only [accHi0, he0, ↓reduceIte]; push_cast
      exact mul_le_mul_of_nonpos_left hl2.1 (Int.cast_nonpos.mpr (le_of_not_ge he0))
  have hfinal := foldl_logScaleTable_invariant (Real.log (r : ℝ)) logScaleTable mem_logScaleTable
    (cur0, accLo0, accHi0) ⟨hcur0_ge, by linarith, by linarith⟩
  dsimp only at hfinal
  set final := logScaleTable.foldl
    (fun (st : ℚ × ℚ × ℚ) (entry : ℚ × ℚ × ℚ) ↦
      if entry.1 ≤ st.1 then (st.1 / entry.1, st.2.1 + entry.2.1, st.2.2 + entry.2.2) else st)
    (cur0, accLo0, accHi0)
  set S : ℕ := 2 ^ 288
  set n : ℤ := ⌊final.1 * (S : ℚ)⌋
  set curLo : ℚ := (n : ℚ) / (S : ℚ)
  set curHi : ℚ := ((n + 1 : ℤ) : ℚ) / (S : ℚ)
  have hSpos : (0 : ℚ) < (S : ℚ) := by positivity
  have hn_ge : (S : ℤ) ≤ n := by rw [Int.le_floor]; push_cast; nlinarith [hfinal.1]
  have hcurLo_ge : 1 ≤ curLo := by rw [le_div_iff₀ hSpos, one_mul]; exact_mod_cast hn_ge
  have hcurLo_le : curLo ≤ final.1 := (div_le_iff₀ hSpos).mpr (Int.floor_le _)
  have hcurHi_ge : final.1 ≤ curHi := by
    rw [le_div_iff₀ hSpos]; push_cast; exact (Int.lt_floor_add_one _).le
  have hhornerLo : logOneAddHorner (curLo - 1) 24 0 = logOneAddLower 12 (curLo - 1) := rfl
  have hhornerHi : logOneAddHorner (curHi - 1) 25 0 = logOneAddUpper 12 (curHi - 1) := rfl
  rw [hhornerLo, hhornerHi]
  have hlogLo := logOneAddLower_le_log (N := 12) (sub_nonneg.mpr hcurLo_ge)
  have hlogHi := log_le_logOneAddUpper (N := 12)
    (sub_nonneg.mpr (hcurLo_ge.trans (hcurLo_le.trans hcurHi_ge)))
  have h1dLo : (1 : ℝ) + ((curLo - 1 : ℚ) : ℝ) = (curLo : ℝ) := by push_cast; ring
  have h1dHi : (1 : ℝ) + ((curHi - 1 : ℚ) : ℝ) = (curHi : ℝ) := by push_cast; ring
  rw [h1dLo] at hlogLo; rw [h1dHi] at hlogHi
  have hmonoLo : Real.log (curLo : ℝ) ≤ Real.log (final.1 : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by linarith : 0 < curLo)) (by exact_mod_cast hcurLo_le)
  have hmonoHi : Real.log (final.1 : ℝ) ≤ Real.log (curHi : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by linarith [hfinal.1] : 0 < final.1))
      (by exact_mod_cast hcurHi_ge)
  push_cast; exact ⟨by linarith [hfinal.2.1], by linarith [hfinal.2.2]⟩

/-- Certified rational interval for $\log x$ from positive rational bounds $lo \le x \le hi$. -/
@[expose] def logIntervalOfRatBounds (lo hi : ℚ) : ℚ × ℚ :=
  ((logRatInterval lo).1, (logRatInterval hi).2)

/-- Definitional formula for `logIntervalOfRatBounds`. -/
theorem logIntervalOfRatBounds_def (lo hi : ℚ) :
    logIntervalOfRatBounds lo hi = ((logRatInterval lo).1, (logRatInterval hi).2) := rfl

/-- If $0 < lo$ and $lo \le x \le hi$, then $\log x$ lies in `logIntervalOfRatBounds lo hi`. -/
theorem mem_logIntervalOfRatBounds {lo hi : ℚ} (hlo : 0 < lo) {x : ℝ}
    (hxlo : (lo : ℝ) ≤ x) (hxhi : x ≤ (hi : ℝ)) :
    ((logIntervalOfRatBounds lo hi).1 : ℝ) ≤ Real.log x ∧
      Real.log x ≤ ((logIntervalOfRatBounds lo hi).2 : ℝ) := by
  have hloR : (0 : ℝ) < (lo : ℝ) := Rat.cast_pos.mpr hlo
  have hhi : 0 < hi := (Rat.cast_pos (K := ℝ)).mp (hloR.trans_le (hxlo.trans hxhi))
  rw [logIntervalOfRatBounds_def]
  exact ⟨(mem_logRatInterval hlo).1.trans (Real.log_le_log hloR hxlo),
    (Real.log_le_log (hloR.trans_le hxlo) hxhi).trans (mem_logRatInterval hhi).2⟩

end Papers.arxiv_2307_03919
